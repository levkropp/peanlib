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
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
= 2 4
imp 14 10
= 2 5
imp 16 10
= 2 6
imp 18 10
= 2 7
imp 19 20
imp 17 21
imp 15 22
imp 13 23
all 24
s 8
s 26
s 27
s 28
= 3 29
imp 30 10
all 31
imp 32 10
imp 20 10
= 2 8
imp 35 10
= 2 26
imp 37 10
= 2 27
imp 39 10
= 2 28
imp 40 41
imp 38 42
imp 36 43
imp 34 44
imp 19 45
imp 17 46
imp 15 47
imp 33 48
all 49
v n3
s 51
+ 52 2
v n4
= 53 54
imp 55 10
all 56
imp 57 10
v n2
s 59
+ 60 2
= 61 54
imp 62 10
all 63
imp 64 10
* 51 2
+ 66 0
= 67 59
= 0 59
imp 68 69
imp 65 70
imp 58 71
all 72
all 73
all 74
all 75
v n7
* 6 54
= 77 78
v n8
v n6
* 77 81
v n5
+ 82 83
= 80 84
* 6 51
+ 86 59
= 80 87
* 6 0
+ 89 2
= 83 90
= 53 6
imp 92 10
all 93
imp 94 10
= 3 6
imp 96 10
all 97
imp 98 10
= 59 2
imp 99 100
imp 95 101
imp 91 102
imp 88 103
imp 85 104
imp 79 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
imp 115 10
imp 76 116
imp 117 10
imp 118 10
imp 50 119
imp 120 10
imp 121 10
imp 25 122
imp 123 10
* 81 83
+ 125 54
= 77 126
s 77
* 81 51
+ 129 59
= 128 130
s 54
* 81 0
+ 133 2
= 132 134
= 53 77
imp 136 10
all 137
imp 138 10
= 3 77
imp 140 10
all 141
imp 142 10
imp 143 100
imp 139 144
imp 135 145
imp 131 146
imp 127 147
all 148
all 149
all 150
all 151
all 152
all 153
all 154
all 155
* 77 54
= 80 157
v n9
* 80 81
+ 160 83
= 159 161
* 77 51
+ 163 59
= 159 164
* 77 0
+ 166 2
= 83 167
= 53 80
imp 169 10
all 170
imp 171 10
= 3 80
imp 173 10
all 174
imp 175 10
imp 176 100
imp 172 177
imp 168 178
imp 165 179
imp 162 180
imp 158 181
all 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
imp 192 10
imp 156 193
imp 194 10
imp 195 10
imp 124 196
imp 197 10"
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
imp 178 113
all 221
all 222
s 51
s 224
s 225
= 7 226
imp 227 89
all 228
imp 229 89
= 1 51
imp 231 89
= 1 224
imp 233 89
= 1 225
imp 234 235
imp 232 236
imp 197 237
imp 230 238
all 239
s 226
s 241
s 242
s 243
= 7 244
imp 245 89
all 246
imp 247 89
imp 235 89
= 1 226
imp 250 89
= 1 241
imp 252 89
= 1 242
imp 254 89
= 1 243
imp 255 256
imp 253 257
imp 251 258
imp 249 259
imp 234 260
imp 232 261
imp 197 262
imp 248 263
all 264
+ 51 1
= 266 5
imp 267 89
all 268
imp 269 89
= 25 69
imp 271 89
all 272
imp 273 89
imp 270 274
all 275
all 276
= 70 5
imp 278 89
all 279
imp 280 89
imp 197 113
imp 281 282
all 283
all 284
= 8 0
imp 286 89
all 287
imp 288 89
imp 289 196
all 290
* 117 1
= 292 17
imp 293 89
all 294
imp 295 89
= 292 18
imp 297 89
all 298
imp 299 89
= 292 5
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
all 308
imp 300 296
imp 304 310
all 311
all 312
all 313
+ 17 153
+ 0 292
= 315 316
imp 317 89
all 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 281
all 324
all 325
+ 17 132
v n5
* 328 5
+ 327 329
+ 17 117
* 328 1
+ 331 332
= 330 333
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
+ 132 329
+ 117 332
= 341 342
imp 343 89
all 344
imp 345 89
imp 346 89
all 347
imp 348 89
imp 340 349
all 350
all 351
all 352
all 353
* 132 5
+ 117 355
* 132 1
+ 17 357
= 356 358
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
+ 17 355
+ 117 357
= 366 367
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 365 374
all 375
all 376
all 377
imp 349 340
all 379
all 380
all 381
all 382
imp 281 323
all 384
all 385
+ 117 17
+ 387 357
= 356 388
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 304
imp 304 395
imp 397 89
imp 396 398
imp 399 89
all 400
all 401
all 402
+ 331 1
= 404 5
imp 405 89
all 406
imp 407 89
imp 191 408
imp 365 409
all 410
all 411
all 412
= 7 17
imp 414 89
all 415
imp 416 89
imp 205 417
all 418
all 419
+ 5 117
= 174 421
imp 422 89
all 423
imp 424 89
imp 425 113
imp 365 426
all 427
all 428
all 429
= 174 117
imp 431 89
all 432
imp 433 89
= 7 117
imp 435 89
all 436
imp 437 89
imp 438 109
imp 434 439
imp 365 440
all 441
all 442
all 443
s 117
+ 445 1
= 446 132
imp 447 89
all 448
imp 449 89
= 174 132
imp 451 89
all 452
imp 453 89
+ 292 5
= 455 17
= 5 17
imp 456 457
imp 454 458
imp 450 459
all 460
all 461
all 462
all 463
v n7
* 224 132
= 465 466
v n8
v n6
* 465 469
+ 470 328
= 468 471
* 224 117
+ 473 17
= 468 474
* 224 5
+ 476 1
= 328 477
= 446 224
imp 479 89
all 480
imp 481 89
= 7 224
imp 483 89
all 484
imp 485 89
= 17 1
imp 486 487
imp 482 488
imp 478 489
imp 475 490
imp 472 491
imp 467 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
imp 502 89
imp 464 503
imp 504 89
imp 505 89
imp 265 506
imp 507 89
imp 508 89
imp 240 509
imp 510 89
* 469 328
+ 512 132
= 465 513
s 465
* 469 117
+ 516 17
= 515 517
s 132
* 469 5
+ 520 1
= 519 521
= 446 465
imp 523 89
all 524
imp 525 89
= 7 465
imp 527 89
all 528
imp 529 89
imp 530 487
imp 526 531
imp 522 532
imp 518 533
imp 514 534
all 535
all 536
all 537
all 538
all 539
all 540
all 541
all 542
* 465 132
= 468 544
v n9
* 468 469
+ 547 328
= 546 548
* 465 117
+ 550 17
= 546 551
* 465 5
+ 553 1
= 328 554
= 446 468
imp 556 89
all 557
imp 558 89
= 7 468
imp 560 89
all 561
imp 562 89
imp 563 487
imp 559 564
imp 555 565
imp 552 566
imp 549 567
imp 545 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
all 577
all 578
imp 579 89
imp 543 580
imp 581 89
hyp
mp 511 583 583
mp 543 583 583
mp 579 585 583
intro 586
mp 582 584 587
intro 588
intro 589
* 546 5
+ 132 591
* 546 1
+ 17 593
= 592 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
v n10
* 602 5
+ 328 603
* 602 1
+ 17 605
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
+ 519 1
= 614 546
imp 615 89
all 616
imp 617 89
= 7 546
imp 619 89
all 620
imp 621 89
= 117 1
imp 622 623
imp 618 624
imp 613 625
v n11
* 627 5
+ 117 628
* 627 1
+ 17 630
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 174 602
imp 639 89
all 640
imp 641 89
= 7 602
imp 643 89
all 644
imp 645 89
imp 646 109
imp 642 647
imp 638 648
all 649
spec 443 465 583
spec 650 17 651
spec 626 1 652
* 468 132
+ 117 654
* 468 1
+ 5 656
= 655 657
imp 658 89
all 659
imp 660 89
spec 599 117 583
+ 17 550
* 132 469
+ 664 5
* 465 665
+ 1 666
= 663 667
spec 659 665 583
= 655 1
+ 654 117
= 671 1
= 602 1
* 546 465
+ 674 469
= 675 1
+ 547 554
* 468 17
+ 678 5
+ 674 679
= 680 1
* 544 469
+ 682 554
* 468 328
* 684 465
+ 685 679
= 686 1
* 5 465
* 469 465
* 132 689
+ 688 690
+ 1 691
* 328 465
+ 693 17
* 468 694
+ 5 695
= 1 696
= 696 8
= 695 1
+ 5 664
* 465 700
+ 17 693
* 468 702
= 703 1
* 465 664
+ 553 705
* 468 693
+ 678 707
= 708 1
+ 688 705
* 17 468
+ 711 707
+ 711 1
= 712 713
= 707 1
* 132 470
* 468 465
* 328 717
= 718 332
* 1 468
= 656 720
spec 66 465 583
spec 721 469 722
refl 716
law 724
subst 719 470 689 723 725
* 132 465
* 727 469
* 328 468
* 729 1
* 328 656
= 730 731
* 520 1
* 469 59
= 733 734
all 735
spec 86 132 583
spec 736 465 737
spec 732 469 738
* 1 465
= 685 740
spec 721 132 722
refl 682
law 743
subst 741 544 727 742 744
= 1 685
* 684 1
* 468 332
= 747 748
* 591 1
* 546 59
= 750 751
all 752
spec 86 465 583
spec 753 132 754
spec 749 469 755
subst 746 682 705 756 744
subst 715 682 728 745 757
subst 715 728 716 739 758
subst 715 716 690 726 759
refl 710
law 761
subst 714 705 690 760 762
+ 1 707
= 708 764
spec 721 5 722
refl 706
law 767
subst 765 553 688 766 768
subst 709 710 691 763 769
* 468 25
+ 678 656
= 771 772
* 546 8
+ 591 593
= 774 775
all 776
spec 74 465 583
spec 777 5 778
spec 773 664 779
subst 704 706 691 770 780
= 695 656
+ 693 1
+ 1 693
= 783 784
spec 15 664 583
spec 785 5 786
refl 666
law 788
subst 782 665 700 787 789
subst 699 701 691 781 790
refl 667
law 792
subst 698 666 691 791 793
subst 697 667 692 794 793
+ 1 688
+ 690 796
* 465 468
* 328 798
+ 5 711
+ 799 800
= 801 1
+ 690 688
+ 1 803
+ 799 711
+ 5 805
= 806 8
+ 799 1
+ 1 799
= 808 809
spec 15 690 583
spec 810 688 811
refl 804
law 813
subst 807 803 691 812 814
+ 799 8
+ 5 808
= 816 817
* 468 546
* 469 819
+ 820 8
+ 820 1
+ 5 822
= 821 823
all 824
spec 34 690 583
spec 825 1 826
spec 818 688 827
subst 802 804 692 815 828
+ 690 554
+ 799 679
= 831 808
= 679 1
+ 688 1
+ 1 711
= 713 835
spec 15 688 583
spec 836 1 837
= 679 13
refl 554
law 840
subst 839 553 688 766 841
subst 833 834 796 838 842
refl 830
law 844
subst 832 554 796 843 845
+ 1 679
= 686 847
= 685 1
* 729 465
= 850 1
subst 851 716 690 726 739
subst 849 728 690 852 745
refl 683
law 854
subst 848 682 690 853 855
subst 687 830 797 846 856
subst 687 797 692 829 857
subst 687 692 667 795 858
+ 740 679
= 680 860
refl 677
law 862
subst 861 468 544 583 863
subst 681 683 667 859 864
+ 674 1
= 675 866
refl 548
law 868
subst 867 328 554 583 869
subst 676 677 667 865 870
subst 673 548 667 871 583
= 1 602
refl 546
law 874
subst 873 546 551 583 875
subst 672 546 667 872 876
* 117 465
+ 17 878
= 1 671
+ 878 17
* 132 468
+ 882 1
+ 1 882
= 883 884
spec 15 878 583
spec 885 17 886
+ 1 117
= 671 888
spec 721 117 722
refl 551
law 891
subst 889 550 878 890 892
subst 672 881 879 887 893
subst 880 551 879 894 892
= 655 118
refl 663
law 897
subst 896 550 878 890 898
subst 670 879 551 895 899
subst 670 551 667 877 900
mp 668 669 901
intro 902
mp 661 662 903
intro 904
mp 601 653 905
mp 559 906 583
mp 563 907 583
intro 908
intro 909
intro 910
intro 911
intro 912
intro 913
gen 914
gen 915
gen 916
gen 917
gen 918
gen 919
gen 920
gen 921
gen 922
gen 923
mp 579 590 924
intro 925
* 468 5
+ 132 927
+ 17 656
= 928 929
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
+ 328 591
= 937 594
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 614 468
imp 945 89
all 946
imp 947 89
imp 563 623
imp 948 949
imp 944 950
+ 117 603
= 952 606
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
= 174 546
imp 960 89
all 961
imp 962 89
imp 622 109
imp 963 964
imp 959 965
all 966
spec 443 469 583
spec 967 17 968
spec 951 1 969
+ 117 544
* 465 1
+ 5 972
= 971 973
imp 974 89
all 975
imp 976 89
spec 934 117 583
+ 17 516
+ 328 5
* 469 980
+ 1 981
= 979 982
spec 975 980 583
= 971 1
+ 544 117
= 986 1
s 468
= 988 1
s 513
s 471
= 991 1
+ 512 519
s 328
+ 470 994
= 995 1
+ 512 521
* 465 17
+ 998 5
+ 470 999
= 1000 1
* 5 469
* 328 469
+ 1002 1003
+ 1 1004
+ 469 17
* 465 1006
+ 5 1007
= 1 1008
= 1008 8
= 1007 1
+ 5 328
* 469 1012
+ 17 469
* 465 1014
= 1015 1
+ 520 512
+ 998 470
= 1018 1
+ 1002 512
* 17 465
+ 1021 470
+ 1021 1
= 1022 1023
= 972 740
spec 66 469 583
spec 1025 328 1026
refl 1020
law 1028
subst 1024 512 1003 1027 1029
+ 1 470
= 1018 1031
spec 1025 5 1026
refl 1017
law 1034
subst 1032 520 1002 1033 1035
subst 1019 1020 1004 1030 1036
* 465 25
+ 998 972
= 1038 1039
* 468 8
+ 927 656
= 1041 1042
all 1043
spec 74 469 583
spec 1044 5 1045
spec 1040 328 1046
subst 1016 1017 1004 1037 1047
= 1007 972
+ 469 1
+ 1 469
= 1050 1051
spec 15 328 583
spec 1052 5 1053
refl 981
law 1055
subst 1049 980 1012 1054 1056
subst 1011 1013 1004 1048 1057
refl 982
law 1059
subst 1010 981 1004 1058 1060
subst 1009 982 1005 1061 1060
+ 1 1002
+ 1003 1063
+ 5 1021
+ 689 1065
= 1066 1
+ 1003 1002
+ 1 1068
+ 689 1021
+ 5 1070
= 1071 8
+ 689 1
+ 1 689
= 1073 1074
spec 15 1003 583
spec 1075 1002 1076
refl 1069
law 1078
subst 1072 1068 1004 1077 1079
+ 689 8
+ 5 1073
= 1081 1082
+ 798 8
+ 798 1
+ 5 1085
= 1084 1086
all 1087
spec 34 1003 583
spec 1088 1 1089
spec 1083 1002 1090
subst 1067 1069 1005 1080 1091
+ 1003 521
+ 689 999
= 1094 1073
= 999 1
+ 1002 1
+ 1 1021
= 1023 1098
spec 15 1002 583
spec 1099 1 1100
= 999 13
refl 521
law 1103
subst 1102 520 1002 1033 1104
subst 1096 1097 1063 1101 1105
refl 1093
law 1107
subst 1095 521 1063 1106 1108
+ 1 999
= 1000 1110
refl 997
law 1112
subst 1111 512 1003 1027 1113
subst 1001 1093 1064 1109 1114
subst 1001 1064 1005 1092 1115
subst 1001 1005 982 1062 1116
+ 470 1
= 995 1118
refl 993
law 1120
subst 1119 519 521 583 1121
subst 996 997 982 1117 1122
+ 132 1003
+ 51 1124
= 1 995
+ 51 132
+ 1003 1127
+ 51 328
+ 689 1129
= 1130 1
+ 1003 132
+ 51 1132
+ 689 328
+ 51 1134
= 1135 266
spec 1075 132 1076
refl 1133
law 1138
subst 1136 1132 1124 1137 1139
+ 689 266
+ 51 1073
= 1141 1142
spec 1088 51 1089
spec 1143 132 1144
subst 1131 1133 1125 1140 1145
+ 1003 519
+ 689 994
= 1148 1073
= 994 1
+ 132 51
+ 328 1
+ 1 328
= 1152 1153
spec 15 132 583
spec 1154 51 1155
+ 328 51
= 1 1157
= 1157 1
+ 132 0
s 1160
+ 328 0
s 1162
= 1163 198
add0 132
law 1165
refl 1161
law 1167
subst 1164 1160 132 1166 1168
addS 132 0
law 1170
subst 1159 1161 519 1169 1171
refl 1151
law 1173
subst 1158 1151 519 1172 1174
subst 1150 1151 1127 1156 1175
refl 1147
law 1177
subst 1149 519 1127 1176 1178
+ 1 994
= 995 1180
subst 1181 512 1003 1027 1121
subst 996 1147 1128 1179 1182
subst 996 1128 1125 1146 1183
subst 1126 993 1125 1184 1121
+ 1124 51
+ 328 689
+ 1187 51
= 1188 1
+ 51 1003
+ 132 1190
+ 328 266
+ 51 1152
= 1192 1193
+ 469 8
+ 5 1050
= 1195 1196
all 1197
spec 34 132 583
spec 1198 51 1199
spec 1194 1003 1200
+ 1003 51
+ 132 1202
+ 689 51
+ 328 1204
= 1205 1152
spec 1075 51 1076
refl 1203
law 1208
subst 1206 1202 1190 1207 1209
+ 1187 1
+ 328 1073
= 1211 1212
+ 469 5
+ 1214 1
= 1215 1195
all 1216
spec 23 132 583
spec 1217 1003 1218
spec 1213 51 1219
subst 1189 1203 1191 1210 1220
subst 1189 1191 1125 1201 1221
s 1124
= 1 1188
+ 1124 0
s 1225
+ 1187 0
s 1227
= 1228 198
add0 1124
law 1230
refl 1226
law 1232
subst 1229 1225 1124 1231 1233
addS 1124 0
law 1235
subst 1189 1226 1223 1234 1236
refl 1186
law 1238
subst 1224 1186 1223 1237 1239
= 991 198
= 471 1
= 471 1153
refl 513
law 1244
subst 1243 512 1003 1027 1245
subst 1242 1132 1124 1137 1246
refl 990
law 1248
subst 1241 513 1124 1247 1249
subst 992 1223 1186 1240 1250
subst 992 1186 1125 1222 1251
subst 992 1125 993 1185 1252
subst 992 993 982 1123 1253
= 988 198
refl 515
law 1256
subst 1255 465 513 583 1257
subst 989 990 982 1254 1258
= 1 988
subst 1260 515 517 583 1257
subst 987 515 982 1259 1261
* 117 469
+ 17 1263
= 1 986
+ 1263 17
+ 727 1
+ 1 727
= 1267 1268
spec 15 1263 583
spec 1269 17 1270
= 986 888
spec 1025 117 1026
refl 517
law 1274
subst 1272 516 1263 1273 1275
subst 987 1266 1264 1271 1276
subst 1265 517 1264 1277 1275
= 971 118
refl 979
law 1280
subst 1279 516 1263 1273 1281
subst 985 1264 517 1278 1282
subst 985 517 982 1262 1283
mp 983 984 1284
intro 1285
mp 977 978 1286
intro 1287
mp 936 970 1288
mp 526 1289 583
mp 530 1290 583
intro 1291
intro 1292
intro 1293
intro 1294
intro 1295
gen 1296
gen 1297
gen 1298
gen 1299
gen 1300
gen 1301
gen 1302
gen 1303
mp 543 926 1304
intro 1305
mp 240 583 583
mp 265 583 583
mp 464 583 583
mp 502 1309 583
intro 1310
mp 505 1308 1311
intro 1312
mp 508 1307 1313
intro 1314
mp 511 1306 1315
intro 1316
+ 132 476
* 224 1
+ 17 1319
= 1318 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
+ 328 476
= 1328 1320
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 614 224
imp 1336 89
all 1337
imp 1338 89
imp 486 623
imp 1339 1340
imp 1335 1341
+ 117 476
= 1343 1320
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
= 174 224
imp 1351 89
all 1352
imp 1353 89
imp 486 109
imp 1354 1355
imp 1350 1356
all 1357
spec 443 224 583
spec 1358 17 1359
spec 1342 1 1360
+ 117 466
+ 5 1319
= 1362 1363
imp 1364 89
all 1365
imp 1366 89
spec 1325 117 583
+ 17 473
* 224 665
+ 1 1370
= 1369 1371
spec 1365 665 583
= 1362 1
+ 466 117
= 1375 1
= 546 1
+ 717 469
= 1378 1
+ 470 477
* 224 17
+ 1381 5
+ 717 1382
= 1383 1
* 466 469
+ 1385 477
* 224 328
* 1387 465
+ 1388 1382
= 1389 1
+ 664 664
+ 5 1391
+ 5 1392
+ 1 1393
* 224 694
+ 5 1395
= 1 1396
= 1396 8
= 1395 1
+ 51 51
* 1400 700
* 1400 702
= 1402 1
+ 700 700
+ 702 702
= 1405 1
+ 664 700
+ 5 1407
+ 693 702
+ 17 1409
= 1410 25
+ 693 25
+ 17 783
= 1412 1413
* 469 468
+ 1415 8
+ 1415 1
+ 5 1417
= 1416 1418
all 1419
spec 34 664 583
spec 1420 5 1421
spec 1414 664 1422
refl 1408
law 1424
subst 1411 1407 1392 1423 1425
+ 702 1
= 1427 1413
+ 117 8
= 164 1429
all 1430
spec 23 5 583
spec 1431 664 1432
spec 1428 700 1433
subst 1406 1408 1393 1426 1434
* 51 700
+ 1436 1436
* 51 702
+ 1438 1438
= 1439 1
+ 700 1436
+ 702 1438
= 1442 1427
= 1438 1
* 51 5
* 51 664
+ 1445 1446
* 51 17
* 51 693
+ 1448 1449
= 1450 1
+ 5 1446
+ 17 1449
= 1453 25
spec 56 664 583
refl 1452
law 1456
subst 1454 1446 664 1455 1457
+ 1 1449
= 1450 1459
spec 56 5 583
refl 1447
law 1462
subst 1460 1445 5 1461 1463
subst 1451 1452 700 1458 1464
* 51 25
+ 1448 55
= 1466 1467
* 51 8
+ 1445 55
= 1469 1470
all 1471
spec 74 51 583
spec 1472 5 1473
spec 1468 664 1474
subst 1444 1447 700 1465 1475
refl 1441
law 1477
subst 1443 1436 700 1476 1478
+ 1 1438
= 1439 1480
refl 1437
law 1482
subst 1481 1436 700 1476 1483
subst 1440 1441 1404 1479 1484
* 1400 1
+ 55 55
= 1486 1487
+ 51 5
* 1489 1
+ 55 59
= 1490 1491
all 1492
spec 80 51 583
spec 1493 51 1494
spec 1488 700 1495
subst 1403 1437 1404 1485 1496
subst 1403 1404 1393 1435 1497
* 1400 665
* 1400 694
= 1500 1486
refl 1499
law 1502
subst 1501 665 700 787 1503
* 1 694
= 1395 1505
= 1 1400
= 1400 1
+ 51 0
s 1509
= 1510 198
add0 51
law 1512
refl 1510
law 1514
subst 1511 1509 51 1513 1515
addS 51 0
law 1517
subst 1508 1510 224 1516 1518
refl 1400
law 1520
subst 1507 1400 224 1519 1521
refl 1370
law 1523
subst 1506 224 1400 1522 1524
subst 1399 1499 1401 1504 1525
subst 1399 1401 1393 1498 1526
refl 1371
law 1528
subst 1398 1370 1393 1527 1529
subst 1397 1371 1394 1530 1529
+ 5 5
+ 1 1532
+ 1391 1533
+ 693 693
+ 17 17
+ 5 1536
+ 1535 1537
= 1538 1
+ 5 700
+ 1 1540
+ 664 1541
+ 17 702
+ 5 1543
+ 693 1544
= 1545 1
+ 664 1540
+ 1 1547
+ 693 1543
+ 5 1549
= 1550 8
= 1549 1
spec 1414 700 1422
subst 1552 1408 1393 1426 1553
refl 1548
law 1555
subst 1551 1547 1393 1554 1556
+ 693 8
+ 5 783
= 1558 1559
spec 1420 1 1421
spec 1560 1540 1561
subst 1546 1548 1394 1557 1562
+ 664 1533
+ 664 1564
+ 693 1537
+ 693 1566
= 1567 783
= 1566 1
+ 664 1532
+ 1 1570
+ 693 1536
+ 5 1572
= 1573 8
= 1572 1
+ 5 665
+ 17 694
= 1577 25
refl 1576
law 1579
subst 1578 665 700 787 1580
spec 1414 5 1422
subst 1575 1576 1540 1581 1582
refl 1571
law 1584
subst 1574 1570 1540 1583 1585
spec 1560 1532 1561
subst 1569 1571 1541 1586 1587
refl 1565
law 1589
subst 1568 1564 1541 1588 1590
+ 1535 1
+ 693 783
= 1592 1593
+ 1415 5
+ 1595 1
= 1596 1416
all 1597
spec 23 664 583
spec 1598 664 1599
spec 1594 1533 1600
subst 1539 1565 1542 1591 1601
subst 1539 1542 1394 1563 1602
+ 1391 477
+ 1535 1382
= 1605 1592
= 1382 1
+ 1532 1
+ 1536 5
= 1609 1
+ 5 13
+ 5 118
= 1429 1612
all 1613
spec 34 5 583
spec 1614 1 1615
spec 32 5 1616
+ 5 8
+ 17 18
= 1619 25
= 25 42
spec 15 5 583
spec 1621 1 1622
refl 1618
law 1624
subst 1620 8 13 1623 1625
+ 1536 1
+ 17 25
= 1627 1628
spec 1431 5 1432
spec 1629 1 1630
subst 1610 1618 1611 1626 1631
subst 1610 1611 1533 1617 1632
= 1382 13
= 1381 1
* 1400 5
* 1400 17
= 1637 1
+ 1445 1445
+ 1448 1448
= 1640 1
+ 5 1445
+ 17 1448
= 1643 25
refl 1642
law 1645
subst 1644 1445 5 1461 1646
+ 1 1448
= 1640 1648
refl 1639
law 1650
subst 1649 1445 5 1461 1651
subst 1641 1642 1532 1647 1652
spec 1488 5 1495
subst 1638 1639 1532 1653 1654
* 1 17
= 1381 1656
refl 476
law 1658
subst 1657 224 1400 1522 1659
subst 1635 1636 1532 1655 1660
refl 477
law 1662
subst 1634 476 1532 1661 1663
subst 1607 1608 1533 1633 1664
refl 1604
law 1666
subst 1606 477 1533 1665 1667
+ 1 1382
= 1389 1669
= 1388 1
+ 132 132
* 1672 469
+ 328 328
* 1674 1
+ 332 332
= 1675 1676
* 1214 1
* 469 1
+ 1679 59
= 1678 1680
all 1681
spec 80 132 583
spec 1682 132 1683
spec 1677 469 1684
= 1388 740
= 1387 1
* 1400 132
* 1400 328
= 1689 1
* 51 132
+ 1691 1691
* 51 328
+ 1693 1693
= 1694 1
+ 132 1691
+ 328 1693
= 1697 1152
spec 56 132 583
refl 1696
law 1700
subst 1698 1691 132 1699 1701
+ 1 1693
= 1694 1703
refl 1692
law 1705
subst 1704 1691 132 1699 1706
subst 1695 1696 1672 1702 1707
spec 1488 132 1495
subst 1690 1692 1672 1708 1709
* 1 328
= 1387 1711
refl 466
law 1713
subst 1712 224 1400 1522 1714
subst 1687 1688 1672 1710 1715
refl 1385
law 1717
subst 1686 466 1672 1716 1718
subst 1671 1673 1391 1685 1719
refl 1386
law 1721
subst 1670 1385 1391 1720 1722
subst 1390 1604 1534 1668 1723
subst 1390 1534 1394 1603 1724
subst 1390 1394 1371 1531 1725
+ 740 1382
= 1383 1727
refl 1380
law 1729
subst 1728 465 466 583 1730
subst 1384 1386 1371 1726 1731
+ 717 1
= 1378 1733
refl 471
law 1735
subst 1734 328 477 583 1736
subst 1379 1380 1371 1732 1737
subst 1377 471 1371 1738 583
= 1 546
refl 468
law 1741
subst 1740 468 474 583 1742
subst 1376 468 1371 1739 1743
+ 117 117
+ 17 1745
= 1 1375
+ 1745 17
+ 1672 117
= 1749 1
+ 117 331
+ 132 118
+ 117 133
= 1752 1753
+ 328 8
+ 5 1152
= 1755 1756
all 1757
spec 34 117 583
spec 1758 17 1759
spec 1754 117 1760
+ 117 387
+ 132 117
+ 132 1763
= 1764 133
+ 1 132
= 133 1766
spec 15 117 583
spec 1767 17 1768
refl 1762
law 1770
subst 1765 387 331 1769 1771
+ 1672 1
+ 132 133
= 1773 1774
+ 980 1
= 1776 1755
all 1777
spec 23 117 583
spec 1778 117 1779
spec 1775 17 1780
subst 1750 1762 1751 1772 1781
subst 1750 1751 1746 1761 1782
= 1375 888
= 466 1
* 1400 117
= 1688 1
* 51 117
+ 1788 1788
= 1692 1
+ 117 1788
= 1696 133
spec 56 117 583
refl 1791
law 1794
subst 1792 1788 117 1793 1795
+ 1 1691
= 1692 1797
refl 1789
law 1799
subst 1798 1788 117 1793 1800
subst 1790 1791 1745 1796 1801
spec 1488 117 1495
subst 1787 1789 1745 1802 1803
* 1 132
= 466 1805
refl 473
law 1807
subst 1806 224 1400 1522 1808
subst 1785 1786 1745 1804 1809
refl 474
law 1811
subst 1784 473 1745 1810 1812
subst 1376 1748 1746 1783 1813
subst 1747 474 1746 1814 1812
= 1362 118
refl 1369
law 1817
subst 1816 473 1745 1810 1818
subst 1374 1746 474 1815 1819
subst 1374 474 1371 1744 1820
mp 1372 1373 1821
intro 1822
mp 1367 1368 1823
intro 1824
mp 1327 1361 1825
mp 482 1826 583
mp 486 1827 583
intro 1828
intro 1829
intro 1830
intro 1831
intro 1832
intro 1833
gen 1834
gen 1835
gen 1836
gen 1837
gen 1838
gen 1839
gen 1840
gen 1841
gen 1842
mp 502 1317 1843
intro 1844
+ 117 329
+ 132 332
= 1846 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
+ 132 520
+ 17 1679
= 1855 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
= 446 328
imp 1864 89
all 1865
imp 1866 89
= 7 328
imp 1868 89
all 1869
imp 1870 89
imp 1871 487
imp 1867 1872
imp 1863 1873
+ 117 553
+ 17 972
= 1875 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 174 469
imp 1884 89
all 1885
imp 1886 89
= 7 469
imp 1888 89
all 1889
imp 1890 89
imp 1891 109
imp 1887 1892
imp 1883 1893
all 1894
spec 443 117 583
spec 1895 5 1896
spec 1874 17 1897
spec 1852 1 583
+ 5 292
* 117 0
+ 17 1901
= 1900 1902
spec 369 0 583
= 366 1
+ 355 17
= 1906 1
* 132 0
+ 117 1908
= 1 1909
= 1909 1
+ 17 0
add0 17
law 1913
= 1909 118
mul0 117
law 1916
refl 1902
law 1918
subst 1915 1901 0 1917 1919
subst 1911 1912 17 1914 1920
subst 1910 1902 17 1921 1919
subst 1907 17 1902 1922 583
* 1 117
+ 1924 5
= 1 1906
= 1906 42
= 357 1805
spec 66 117 583
spec 1928 1 1929
refl 455
law 1931
subst 1927 292 1924 1930 1932
subst 1926 455 1925 1933 1932
+ 5 1924
spec 1621 1924 1622
= 366 25
refl 1900
law 1938
subst 1937 292 1924 1930 1939
subst 1905 1935 1925 1936 1940
subst 1905 1925 455 1934 1941
subst 1905 455 1902 1923 1942
mp 1903 1904 1943
intro 1944
mp 371 1899 1945
intro 1946
mp 1854 1898 1947
mp 454 1948 583
mp 450 1949 583
intro 1950
intro 1951
intro 1952
gen 1953
gen 1954
gen 1955
gen 1956
mp 464 1845 1957
intro 1958
= 8 117
imp 1960 89
all 1961
imp 1962 89
imp 1963 487
imp 126 1964
spec 219 5 583
spec 1965 1 1966
+ 17 332
= 341 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 5 132
= 446 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 126
imp 1975 1981
+ 117 520
= 1983 1856
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 174 1012
imp 1991 89
all 1992
imp 1993 89
imp 1994 113
imp 1990 1995
all 1996
spec 429 17 583
spec 1997 5 1998
spec 1982 1 1999
mp 365 2000 583
= 118 421
imp 2002 89
all 2003
imp 2004 89
= 133 5
imp 2006 89
all 2007
imp 2008 89
= 446 5
imp 2010 89
all 2011
imp 2012 89
imp 2009 2013
imp 450 2014
= 614 17
imp 2016 89
all 2017
imp 2018 89
= 614 5
imp 2020 89
all 2021
imp 2022 89
imp 113 2023
imp 2019 2024
all 2025
spec 130 6 583
spec 2026 17 2027
spec 2015 42 2028
mp 434 2029 583
spec 2003 1 583
= 118 888
spec 15 17 583
spec 2032 1 2033
mp 1621 2031 2034
intro 2035
mp 2005 2030 2036
mp 425 2001 2037
mp 113 1967 2038
= 7 331
imp 2040 89
all 2041
imp 2042 89
= 1846 1968
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
= 174 1976
imp 2051 89
all 2052
imp 2053 89
imp 2054 113
imp 2050 2055
spec 1997 1 1998
spec 2056 5 2057
+ 17 329
= 2059 1847
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1975 2066
+ 17 520
+ 117 1679
= 2068 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1990 2076
all 2077
spec 377 17 583
spec 2078 5 2079
spec 2067 1 2080
mp 365 2081 583
mp 374 2058 2082
= 118 331
imp 2084 89
all 2085
imp 2086 89
imp 2009 191
imp 454 2088
+ 5 17
= 446 17
imp 2091 89
all 2092
imp 2093 89
imp 113 2013
imp 2094 2095
all 2096
spec 130 198 583
spec 2097 17 2098
spec 2089 2090 2099
mp 438 2100 583
= 18 2090
spec 2085 5 583
spec 2032 5 2033
mp 2102 2103 2104
intro 2105
mp 2087 2101 2106
mp 2043 2083 2107
mp 209 2039 2108
intro 2109
intro 2110
intro 2111
gen 2112
gen 2113
gen 2114
mp 444 1959 2115
intro 2116
= 174 17
imp 2118 89
all 2119
imp 2120 89
spec 186 5 583
+ 421 1
= 2123 17
imp 2124 89
all 2125
imp 2126 89
= 446 327
imp 2128 89
all 2129
imp 2130 89
+ 327 1
= 2132 5
imp 2133 89
all 2134
imp 2135 89
imp 2136 2013
imp 2131 2137
spec 2026 42 2027
spec 2138 5 2139
mp 425 2140 583
imp 191 2136
imp 2050 2142
+ 17 328
+ 2144 1
= 2145 5
imp 2146 89
all 2147
imp 2148 89
imp 191 2149
imp 1990 2150
all 2151
spec 412 17 583
spec 2152 1 2153
spec 2143 5 2154
mp 374 2155 2082
imp 126 89
imp 2157 438
spec 419 5 583
spec 2158 1 2159
mp 205 2160 583
mp 417 2156 2161
mp 2127 2141 2162
mp 2121 2122 2163
intro 2164
dne 2165
intro 2166
intro 2167
gen 2168
gen 2169
gen 2170
mp 430 2117 2171
intro 2172
= 1 5
imp 2174 89
spec 215 1 583
spec 214 5 2176
imp 2157 1963
spec 211 5 583
spec 2178 1 2179
mp 205 2180 583
mp 209 2177 2181
imp 487 126
spec 115 5 583
spec 2183 1 2184
refl 1
law 2186
subst 2174 1 5 583 2187
mp 109 2185 2188
mp 113 583 2189
intro 2190
mp 2175 2182 2191
intro 2192
gen 2193
gen 2194
mp 420 2173 2195
intro 2196
= 25 173
imp 2198 89
all 2199
imp 2200 89
= 118 445
imp 2202 89
all 2203
imp 2204 89
imp 2013 126
imp 2205 2206
= 133 17
imp 2208 89
all 2209
imp 2210 89
imp 113 2009
imp 2211 2212
all 2213
spec 130 5 583
spec 2214 6 2215
spec 2207 1 2216
spec 107 5 583
mp 2201 2217 2218
mp 191 2219 583
+ 117 132
+ 2221 1
= 2222 17
imp 2223 89
all 2224
imp 2225 89
= 164 17
imp 2227 89
all 2228
imp 2229 89
= 2222 140
imp 2231 89
all 2232
imp 2233 89
+ 132 328
+ 2235 1
= 2236 138
imp 2237 89
all 2238
imp 2239 89
= 139 5
imp 2241 89
all 2242
imp 2243 89
= 2236 5
imp 2245 89
all 2246
imp 2247 89
imp 2244 2248
imp 2240 2249
+ 328 469
+ 2251 1
= 2252 17
imp 2253 89
all 2254
imp 2255 89
= 2252 5
imp 2257 89
all 2258
imp 2259 89
imp 113 2260
imp 2256 2261
all 2262
spec 130 331 583
spec 2263 25 2264
spec 2250 5 2265
= 118 117
imp 2267 89
all 2268
imp 2269 89
= 133 132
imp 2271 89
all 2272
imp 2273 89
= 1152 5
imp 2275 89
all 2276
imp 2277 89
+ 132 5
= 2236 2279
imp 2280 89
all 2281
imp 2282 89
imp 2278 2283
imp 2274 2284
= 1152 328
imp 2286 89
all 2287
imp 2288 89
+ 328 17
+ 2290 1
= 2291 980
imp 2292 89
all 2293
imp 2294 89
imp 113 2295
imp 2289 2296
all 2297
= 1050 117
imp 2299 89
all 2300
imp 2301 89
+ 1006 1
= 2303 140
imp 2304 89
all 2305
imp 2306 89
imp 113 2307
imp 2302 2308
all 2309
all 2310
spec 149 17 583
spec 2311 17 2312
spec 2298 117 2313
spec 2285 1 2314
spec 97 17 583
mp 2270 2315 2316
= 357 5
imp 2318 89
all 2319
imp 2320 89
= 332 5
imp 2322 89
all 2323
imp 2324 89
imp 197 2278
imp 2325 2326
spec 284 117 583
spec 2327 1 2328
+ 138 332
= 341 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 2321
imp 2321 2337
imp 2339 89
imp 2338 2340
+ 328 520
+ 2290 1679
= 2342 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 2325
imp 2325 2350
imp 2352 89
imp 2351 2353
imp 2354 89
+ 387 972
= 1875 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 1679 5
imp 2364 89
all 2365
imp 2366 89
imp 2363 2367
imp 2367 2363
imp 2369 89
imp 2368 2370
imp 2371 89
all 2372
spec 402 117 583
spec 2373 17 2374
spec 2355 1 2375
mp 2338 583 583
intro 2377
intro 2378
mp 2341 2376 2379
intro 2380
dne 2381
= 2342 1856
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 1 140
refl 25
law 2391
subst 2390 25 5 583 2392
subst 2389 5 25 2393 583
mp 2337 2382 2394
mp 2321 2329 2395
mp 197 2396 583
mp 2009 2317 2397
mp 2234 2266 2398
= 140 1
imp 2400 2244
spec 115 25 583
spec 2401 5 2402
mp 110 2403 583
mp 2230 2399 2404
intro 2405
imp 623 89
imp 2023 2407
spec 194 17 583
spec 2408 5 2409
mp 2094 2410 583
+ 117 0
= 2412 1
= 2412 118
subst 2174 1 0 583 2187
refl 1912
law 2416
subst 2414 0 1 2415 2417
subst 2413 25 5 583 2418
= 1 2412
subst 2420 1912 17 1914 2417
subst 623 1912 5 2419 2421
mp 37 2411 2422
intro 2423
mp 197 2406 2424
mp 2226 583 2425
intro 2426
gen 2427
mp 112 2220 2428
intro 2429
dne 2430
intro 2431
intro 2432
gen 2433
gen 2434
gen 2435
mp 413 2197 2436
intro 2437
+ 0 357
= 366 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
+ 0 332
= 2059 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 2321
spec 325 17 583
spec 2455 1 2456
+ 387 355
+ 2412 357
= 2458 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
+ 331 329
+ 1912 332
= 2467 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 1846 2447
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2475 2482
+ 327 520
+ 331 1679
= 2484 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 1855 2069
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2492 2499
all 2500
+ 327 553
+ 331 972
= 2502 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
+ 132 553
+ 117 972
= 2511 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2510 2519
all 2520
all 2521
spec 353 17 583
spec 2522 1 2523
spec 2501 0 2524
spec 2483 5 2525
+ 1763 329
= 2527 1968
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
+ 5 0
= 1 1912
add0 5
law 2537
refl 2535
law 2539
subst 2536 2535 5 2538 2540
refl 8
law 2542
spec 2067 8 2080
mp 395 2544 583
subst 2066 8 8 2543 2545
subst 2534 5 2535 2541 2546
mp 2466 2526 2547
mp 2446 2457 2548
intro 2549
mp 396 583 2550
= 2458 367
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
+ 1763 332
= 2059 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2534 2566
spec 2078 8 2079
spec 2567 5 2568
+ 1160 332
= 2059 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2482 2475
imp 2499 2492
all 2579
imp 2519 2510
all 2581
all 2582
spec 382 17 583
spec 2583 1 2584
spec 2580 0 2585
spec 2578 5 2586
imp 2321 2454
spec 385 17 583
spec 2588 1 2589
mp 304 2590 583
mp 2446 2587 2591
subst 2577 8 8 2543 2592
subst 2534 2535 5 2538 2593
mp 2558 2569 2594
intro 2595
mp 397 2551 2596
intro 2597
gen 2598
gen 2599
gen 2600
mp 403 2438 2601
intro 2602
= 356 2439
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 1902 316
imp 2611 89
all 2612
imp 2613 89
spec 2608 0 583
* 17 0
+ 5 2616
+ 0 70
= 2617 2618
spec 2612 1 583
= 1902 1
= 153 1
+ 0 153
= 1 2623
= 2623 1
+ 0 1656
spec 3 1656 583
= 2623 2
= 292 1924
spec 66 17 583
spec 2629 1 2630
refl 2618
law 2632
subst 2628 70 1656 2631 2633
subst 2625 2626 1656 2627 2634
subst 2624 2618 1656 2635 2633
subst 2622 1656 2618 2636 2631
= 1 153
refl 70
law 2639
subst 2638 70 5 583 2640
subst 487 70 2618 2637 2641
= 1902 25
mul0 17
law 2644
refl 2617
law 2646
subst 2643 2616 0 2645 2647
subst 2621 2535 5 2538 2648
subst 2621 5 2618 2642 2649
mp 2619 2620 2650
intro 2651
mp 2614 2615 2652
intro 2653
mp 2610 583 2654
intro 2655
gen 2656
mp 280 583 2657
intro 2658
dne 2659
intro 2660
gen 2661
gen 2662
mp 386 2603 2663
intro 2664
+ 117 328
+ 2666 520
+ 2221 1679
= 2667 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
+ 132 469
+ 2676 553
+ 2235 972
= 2677 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
* 469 17
+ 2666 2686
= 2687 2668
imp 2688 89
all 2689
imp 2690 89
spec 2683 5 583
spec 2689 1 583
= 2687 1
+ 17 341
+ 328 2686
+ 117 2696
= 2697 1
+ 17 342
+ 117 1855
= 2700 1
+ 1711 331
+ 2221 520
= 1 2703
= 2703 1
+ 331 1711
+ 2221 1002
= 2707 1
+ 1711 117
+ 17 2709
+ 117 1097
+ 1002 118
= 2711 2712
+ 132 8
+ 5 133
= 2714 2715
all 2716
spec 34 17 583
spec 2717 1711 2718
spec 2713 117 2719
+ 117 1711
+ 17 2721
+ 132 1002
+ 117 2723
= 2724 118
spec 1767 1711 1768
refl 2722
law 2727
subst 2725 2721 2709 2726 2728
= 2222 1753
+ 2279 1
= 2731 2714
all 2732
spec 23 17 583
spec 2733 117 2734
spec 2730 1711 2735
subst 2708 2722 2710 2729 2736
subst 2708 2710 2702 2720 2737
= 2703 2222
* 1 469
= 1679 2740
spec 66 328 583
spec 2741 1 2742
refl 333
law 2744
subst 2739 332 1711 2743 2745
subst 2705 2706 2702 2738 2746
subst 2704 333 2702 2747 2745
= 2700 118
= 1855 1
= 1855 133
refl 342
law 2752
subst 2751 332 1711 2743 2753
subst 2750 2721 2709 2726 2754
refl 2699
law 2756
subst 2749 342 2709 2755 2757
subst 2701 2710 2702 2720 2758
subst 2701 2702 333 2748 2759
= 2697 118
refl 2695
law 2762
subst 2761 341 342 583 2763
subst 2698 2699 333 2760 2764
* 5 328
+ 2766 327
= 1 2697
+ 2766 132
+ 17 2769
* 17 469
+ 2771 1
+ 117 2772
+ 2771 118
= 2773 2774
spec 2717 2766 2718
spec 2775 132 2776
= 2696 1
+ 132 2766
spec 1154 2766 1155
= 2696 1152
spec 2741 5 2742
refl 341
law 2783
subst 2781 329 2766 2782 2784
subst 2778 2779 2769 2780 2785
subst 2761 341 2769 2786 2763
subst 2698 2770 2767 2777 2787
subst 2768 2695 2767 2788 2763
+ 327 2766
+ 2666 2771
= 2791 1
+ 17 2779
+ 328 2771
+ 117 2794
= 2795 118
refl 2793
law 2797
subst 2796 2779 2769 2780 2798
+ 2666 1
+ 117 1152
= 2800 2801
spec 2733 132 2734
spec 2802 2766 2803
subst 2792 2793 2770 2799 2804
subst 2792 2770 2767 2777 2805
= 2687 2800
refl 330
law 2808
subst 2807 329 2766 2782 2809
subst 2694 2790 2767 2806 2810
subst 2694 2767 2695 2789 2811
subst 2694 2695 333 2765 2812
mp 334 2693 2813
intro 2814
mp 2691 2692 2815
intro 2816
mp 2685 583 2817
intro 2818
gen 2819
mp 345 583 2820
intro 2821
dne 2822
mp 2675 583 2823
intro 2824
gen 2825
mp 348 583 2826
intro 2827
dne 2828
intro 2829
gen 2830
gen 2831
gen 2832
gen 2833
mp 383 2665 2834
intro 2835
+ 328 1679
= 1855 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
spec 2842 1 583
= 358 356
spec 1849 5 583
* 328 17
+ 132 2848
= 1 2849
refl 356
law 2851
subst 2850 356 358 583 2852
mp 2846 2847 2853
intro 2854
mp 1851 2845 2855
intro 2856
mp 2844 583 2857
intro 2858
gen 2859
mp 361 583 2860
intro 2861
dne 2862
mp 1854 583 2863
intro 2864
gen 2865
mp 364 583 2866
intro 2867
dne 2868
intro 2869
gen 2870
gen 2871
gen 2872
mp 378 2836 2873
intro 2874
+ 132 1679
= 2342 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
+ 469 553
+ 328 972
= 2884 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 2696 2876
imp 2893 89
all 2894
imp 2895 89
spec 2890 5 583
spec 2894 1 583
= 2695 2699
+ 1 2696
+ 1 1855
= 2900 2901
= 2696 1855
imp 2902 2903
+ 469 550
+ 1 2905
= 2906 13
= 2905 5
imp 2907 2908
all 2909
spec 46 341 583
spec 2910 342 2911
spec 2904 17 2912
= 1 2700
subst 2914 2699 2702 2759 2757
subst 2705 2702 2699 2915 2747
subst 2694 333 2699 2916 583
= 1 2687
subst 2918 330 2767 2811 2809
subst 2698 2767 330 2919 2788
subst 2698 330 2699 2917 2920
mp 2899 2913 2921
mp 343 2898 2922
intro 2923
mp 2896 2897 2924
intro 2925
mp 2892 583 2926
intro 2927
gen 2928
mp 336 583 2929
intro 2930
dne 2931
mp 2883 583 2932
intro 2933
gen 2934
mp 339 583 2935
intro 2936
dne 2937
intro 2938
gen 2939
gen 2940
gen 2941
gen 2942
mp 354 2875 2943
intro 2944
= 357 117
imp 2946 89
all 2947
imp 2948 89
+ 117 151
= 357 2950
imp 2951 89
all 2952
imp 2953 89
= 357 151
imp 2955 89
all 2956
imp 2957 89
= 332 2279
imp 2959 89
all 2960
imp 2961 89
= 332 132
imp 2963 89
all 2964
imp 2965 89
imp 2962 2966
imp 2325 2967
= 1679 18
imp 2969 89
all 2970
imp 2971 89
= 1679 17
imp 2973 89
all 2974
imp 2975 89
imp 2972 2976
imp 2367 2977
all 2978
spec 313 117 583
spec 2979 17 2980
spec 2968 153 2981
= 153 153
spec 2956 5 583
refl 153
law 2985
mp 2983 2984 2986
intro 2987
mp 2958 2982 2988
= 292 315
spec 2952 1 583
= 355 1
= 1 2950
refl 315
law 2994
subst 2993 315 316 583 2995
+ 0 355
= 1 2997
= 2997 1
+ 0 1924
spec 3 1924 583
= 2997 2
refl 316
law 3003
subst 3002 292 1924 1930 3004
subst 2999 3000 1924 3001 3005
subst 2998 316 1924 3006 3004
subst 2992 1924 316 3007 1930
subst 2992 316 315 2996 3008
mp 2990 2991 3009
intro 3010
mp 2954 2989 3011
mp 2949 583 3012
intro 3013
gen 3014
mp 319 583 3015
intro 3016
dne 3017
mp 296 583 3018
intro 3019
gen 3020
mp 322 583 3021
intro 3022
dne 3023
intro 3024
gen 3025
gen 3026
mp 326 2945 3027
intro 3028
= 292 2090
imp 3030 89
all 3031
imp 3032 89
= 357 17
imp 3034 89
all 3035
imp 3036 89
= 357 18
imp 3038 89
all 3039
imp 3040 89
imp 3041 2321
imp 3037 3042
= 332 17
imp 3044 89
all 3045
imp 3046 89
= 332 18
imp 3048 89
all 3049
imp 3050 89
imp 3051 2325
imp 3047 3052
all 3053
spec 308 17 583
spec 3054 1 3055
spec 3043 5 3056
mp 304 3057 583
subst 2321 8 13 1623 583
mp 3033 3058 3059
intro 3060
intro 3061
gen 3062
gen 3063
gen 3064
mp 314 3029 3065
intro 3066
= 357 387
imp 3068 89
all 3069
= 332 117
imp 3071 89
all 3072
imp 3073 89
+ 1763 1
= 3075 132
imp 3076 89
all 3077
imp 3078 89
= 17 0
= 1 117
refl 17
law 3082
subst 3081 17 0 583 3083
spec 92 132 583
subst 2367 0 17 3084 3085
intro 3086
= 118 0
imp 3088 89
all 3089
imp 3090 89
spec 290 17 583
+ 0 132
= 2222 3093
imp 3094 89
all 3095
imp 3096 89
+ 0 5
= 2731 3098
imp 3099 89
all 3100
imp 3101 89
= 133 0
imp 3103 89
all 3104
imp 3105 89
imp 3102 3106
= 1776 18
imp 3108 89
all 3109
imp 3110 89
= 1152 17
imp 3112 89
all 3113
imp 3114 89
imp 3111 3115
all 3116
spec 171 17 583
spec 3117 0 3118
spec 3107 117 3119
= 3075 3093
imp 3121 89
all 3122
imp 3123 89
= 2222 1763
imp 3125 89
all 3126
imp 3127 89
+ 328 132
= 2236 3129
imp 3130 89
all 3131
imp 3132 89
+ 3129 1
= 3134 5
imp 3135 89
all 3136
imp 3137 89
imp 3138 2248
imp 3133 3139
+ 0 117
spec 2263 387 2264
spec 3140 3141 3142
= 331 387
= 2221 1
imp 3145 2248
spec 115 331 583
spec 3146 387 3147
= 1 1763
refl 387
law 3150
subst 3149 387 331 1769 3151
mp 3144 3148 3152
mp 3128 3143 3153
= 133 3093
imp 3155 89
all 3156
imp 3157 89
= 3134 328
imp 3159 89
all 3160
imp 3161 89
imp 2278 3138
imp 3162 3163
+ 469 328
+ 3165 1
= 3166 17
imp 3167 89
all 3168
imp 3169 89
= 3166 5
imp 3171 89
all 3172
imp 3173 89
imp 113 3174
imp 3170 3175
all 3176
spec 130 387 583
spec 3177 117 3178
spec 3164 3141 3179
mp 3079 3180 583
= 117 3141
= 132 1
imp 3183 2278
spec 115 117 583
spec 3184 3141 3185
= 1 3093
spec 3 117 583
refl 3141
law 3189
subst 3187 3141 117 3188 3190
mp 3182 3186 3191
mp 3158 3181 3192
mp 3124 3154 3193
mp 3097 3120 3194
mp 3091 3092 3195
mp 3080 3087 3196
intro 3197
+ 329 1
= 3199 132
imp 3200 89
all 3201
imp 3202 89
= 3075 329
imp 3204 89
all 3205
imp 3206 89
= 3134 2686
imp 3208 89
all 3209
imp 3210 89
+ 2686 1
= 3212 5
imp 3213 89
all 3214
imp 3215 89
imp 3216 3138
imp 3211 3217
spec 3177 357 3178
spec 3218 117 3219
= 387 357
= 1763 1
imp 3222 3138
spec 115 387 583
spec 3223 357 3224
= 1 329
refl 357
law 3227
subst 3226 357 387 583 3228
mp 3221 3225 3229
mp 3207 3220 3230
+ 2848 1
= 3232 132
imp 3233 89
all 3234
imp 3235 89
= 3199 2848
imp 3237 89
all 3238
imp 3239 89
= 3212 516
imp 3241 89
all 3242
imp 3243 89
+ 516 1
= 3245 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 3216
imp 3244 3250
+ 550 1
= 3252 17
imp 3253 89
all 3254
imp 3255 89
= 3252 5
imp 3257 89
all 3258
imp 3259 89
imp 113 3260
imp 3256 3261
all 3262
spec 130 357 583
spec 3263 355 3264
spec 3251 117 3265
= 1050 469
imp 3267 89
all 3268
imp 3269 89
= 3212 520
imp 3271 89
all 3272
imp 3273 89
imp 113 3274
imp 3270 3275
+ 465 1
= 3277 465
imp 3278 89
all 3279
imp 3280 89
+ 998 1
= 3282 553
imp 3283 89
all 3284
imp 3285 89
imp 113 3286
imp 3281 3287
all 3288
+ 468 1
= 3290 117
imp 3291 89
all 3292
imp 3293 89
+ 678 1
= 3295 153
imp 3296 89
all 3297
imp 3298 89
imp 113 3299
imp 3294 3300
all 3301
all 3302
spec 162 132 583
spec 3303 132 3304
spec 3289 1 3305
spec 3276 5 3306
spec 97 132 583
mp 2289 3307 3308
mp 209 3309 2181
mp 3240 3266 3310
= 355 117
= 2848 1
imp 3313 3249
spec 115 355 583
spec 3314 117 3315
mp 3312 3316 583
mp 3236 3311 3317
mp 3203 3231 3318
mp 3079 3198 3319
mp 3074 583 3320
intro 3321
= 1679 132
imp 3323 89
all 3324
imp 3325 89
spec 3324 1 583
= 1847 1763
+ 1 520
= 3329 1766
= 520 132
imp 3330 3331
+ 1 998
= 3333 13
= 998 5
imp 3334 3335
all 3336
spec 46 332 583
spec 3337 117 3338
spec 3332 132 3339
= 2342 1
+ 2848 332
+ 516 520
= 3343 1
* 328 25
* 469 140
= 3346 1
= 3346 1679
refl 3345
law 3349
subst 3348 25 5 583 3350
subst 3347 329 1763 583 3351
= 1 3346
* 469 118
+ 516 1679
= 3354 3355
* 465 8
+ 553 972
= 3357 3358
all 3359
spec 74 328 583
spec 3360 17 3361
spec 3356 1 3362
subst 3353 3345 3342 3363 3350
subst 3344 3345 1763 3352 3364
= 2342 3329
= 1 516
refl 2848
law 3368
subst 3367 2848 132 583 3369
refl 1847
law 3371
subst 3366 132 2848 3370 3372
subst 3341 3342 1763 3365 3373
mp 3328 3340 3374
mp 3071 3327 3375
intro 3376
mp 3326 583 3377
intro 3378
gen 3379
mp 112 583 3380
intro 3381
dne 3382
mp 3074 583 3383
intro 3384
mp 205 3322 3385
intro 3386
dne 3387
mp 3074 583 3388
intro 3389
gen 3390
mp 3070 583 3391
intro 3392
dne 3393
mp 3037 583 3394
intro 3395
gen 3396
mp 295 583 3397
intro 3398
dne 3399
intro 3400
intro 3401
gen 3402
gen 3403
gen 3404
mp 309 3067 3405
intro 3406
spec 219 1 583
spec 218 0 3408
mp 289 3409 583
spec 102 1 583
mp 102 3410 3411
intro 3412
gen 3413
mp 291 3407 3414
intro 3415
+ 153 1
= 3417 17
imp 3418 89
all 3419
imp 3420 89
= 118 153
imp 3422 89
all 3423
imp 3424 89
= 133 151
imp 3426 89
all 3427
imp 3428 89
= 152 5
imp 3430 89
all 3431
imp 3432 89
imp 3433 2009
imp 3429 3434
imp 113 2278
imp 3115 3436
all 3437
spec 130 17 583
spec 3438 70 3439
spec 3435 5 3440
= 133 355
imp 3442 89
all 3443
imp 3444 89
imp 270 3445
spec 276 17 583
spec 3446 1 3447
= 0 1
imp 3449 89
imp 3450 270
imp 102 3451
spec 215 0 583
spec 3452 1 3453
mp 102 3454 3411
refl 0
law 3456
subst 196 0 1 583 3457
mp 196 583 3458
intro 3459
mp 3450 3455 3460
mp 270 3448 3461
mp 3425 3441 3462
imp 2622 3433
spec 115 70 583
spec 3464 5 3465
mp 278 3466 583
mp 3421 3463 3467
intro 3468
= 5 0
= 153 292
subst 3471 1 0 583 2640
subst 2622 2616 0 2645 3472
subst 487 70 0 3473 2641
mp 3470 583 3474
intro 3475
mp 197 3469 3476
mp 122 583 3477
intro 3478
gen 3479
mp 280 583 3480
intro 3481
dne 3482
intro 3483
intro 3484
gen 3485
gen 3486
mp 285 3416 3487
intro 3488
* 17 51
+ 3490 1
= 3491 69
imp 3492 89
all 3493
imp 3494 89
= 25 3490
imp 3496 89
all 3497
imp 3498 89
* 117 51
= 118 3500
imp 3501 89
all 3502
imp 3503 89
+ 3500 1
= 3505 5
imp 3506 89
all 3507
imp 3508 89
imp 3509 126
imp 3504 3510
* 5 51
spec 2214 3512 2215
spec 3511 59 3513
= 5 3512
spec 2183 3512 2184
= 1 3490
spec 53 5 583
refl 3512
law 3519
subst 3517 3512 5 3518 3520
mp 3515 3516 3521
mp 3499 3514 3522
= 25 17
imp 3524 89
all 3525
imp 3526 89
= 3505 153
imp 3528 89
all 3529
imp 3530 89
imp 270 3531
imp 2270 3532
= 152 355
imp 3534 89
all 3535
imp 3536 89
imp 113 3537
imp 2274 3538
all 3539
= 1152 117
imp 3541 89
all 3542
imp 3543 89
= 3232 153
imp 3545 89
all 3546
imp 3547 89
imp 113 3548
imp 3544 3549
all 3550
all 3551
spec 162 5 583
spec 3552 5 3553
spec 3540 51 3554
spec 3533 1 3555
spec 97 5 583
mp 3527 3556 3557
mp 270 3558 583
mp 3495 3523 3559
intro 3560
gen 3561
gen 3562
mp 277 3489 3563
intro 3564
+ 243 1
= 3566 5
imp 3567 89
all 3568
imp 3569 89
= 8 243
imp 3571 89
all 3572
imp 3573 89
spec 218 243 3408
spec 222 1 583
spec 221 243 3576
mp 248 3577 583
mp 3574 3575 3578
= 242 1
imp 3580 89
+ 242 1
= 3582 5
imp 3583 89
all 3584
imp 3585 89
imp 3581 3570
imp 3586 3587
spec 215 242 583
spec 3588 1 3589
= 241 1
imp 3591 89
+ 241 1
= 3593 5
imp 3594 89
all 3595
imp 3596 89
imp 3592 3586
imp 3597 3598
spec 215 241 583
spec 3599 1 3600
= 226 1
imp 3602 89
+ 226 1
= 3604 5
imp 3605 89
all 3606
imp 3607 89
imp 3603 3597
imp 3608 3609
spec 215 226 583
spec 3610 1 3611
= 225 1
imp 3613 89
+ 225 1
= 3615 5
imp 3616 89
all 3617
imp 3618 89
imp 3614 3608
imp 3619 3620
spec 215 225 583
spec 3621 1 3622
= 224 1
imp 3624 89
+ 224 1
= 3626 5
imp 3627 89
all 3628
imp 3629 89
imp 3625 3619
imp 3630 3631
spec 215 224 583
spec 3632 1 3633
= 51 1
imp 3635 89
imp 3636 3630
imp 270 3637
spec 215 51 583
spec 3638 1 3639
mp 270 3640 3461
refl 51
law 3642
subst 231 51 1 583 3643
mp 231 583 3644
intro 3645
mp 3636 3641 3646
mp 3630 3634 3647
refl 224
law 3649
subst 233 224 1 583 3650
mp 233 583 3651
intro 3652
mp 3625 3648 3653
mp 3619 3623 3654
refl 225
law 3656
subst 235 225 1 583 3657
mp 235 583 3658
intro 3659
mp 3614 3655 3660
mp 3608 3612 3661
refl 226
law 3663
subst 250 226 1 583 3664
mp 250 583 3665
intro 3666
mp 3603 3662 3667
mp 3597 3601 3668
refl 241
law 3670
subst 252 241 1 583 3671
mp 252 583 3672
intro 3673
mp 3592 3669 3674
mp 3586 3590 3675
refl 242
law 3677
subst 254 242 1 583 3678
mp 254 583 3679
intro 3680
mp 3581 3676 3681
mp 3570 3579 3682
intro 3683
intro 3684
intro 3685
intro 3686
intro 3687
intro 3688
intro 3689
intro 3690
gen 3691
mp 265 3565 3692
intro 3693
= 8 225
imp 3695 89
all 3696
imp 3697 89
spec 218 225 3408
spec 221 225 3576
mp 230 3700 583
mp 3698 3699 3701
mp 3619 3702 3654
intro 3703
intro 3704
intro 3705
intro 3706
gen 3707
mp 240 3694 3708
intro 3709
+ 17 51
+ 3711 1
+ 5 51
= 3712 3713
imp 3714 89
all 3715
imp 3716 89
= 2731 18
imp 3718 89
all 3719
imp 3720 89
imp 3721 2211
all 3722
spec 171 5 583
spec 3723 1 3724
spec 169 51 3725
= 174 3713
imp 3727 89
all 3728
imp 3729 89
= 3712 173
imp 3731 89
all 3732
imp 3733 89
+ 117 51
+ 3735 1
= 3736 445
imp 3737 89
all 3738
imp 3739 89
= 3736 5
imp 3741 89
all 3742
imp 3743 89
imp 2013 3744
imp 3740 3745
+ 1 51
+ 1151 1
= 3748 17
imp 3749 89
all 3750
imp 3751 89
= 3748 5
imp 3753 89
all 3754
imp 3755 89
imp 113 3756
imp 3752 3757
all 3758
spec 130 3713 583
spec 3759 6 3760
spec 3746 3747 3761
= 3713 6
= 3711 1
imp 3764 3744
spec 115 3713 583
spec 3765 6 3766
= 1 173
= 173 1
spec 1621 51 1622
= 1 3711
s 2535
s 1912
= 3773 198
refl 3772
law 3775
subst 3774 2535 5 2538 3776
addS 5 0
law 3778
subst 3764 3772 6 3777 3779
refl 3713
law 3781
subst 3771 3713 6 3780 3782
subst 3769 3713 1489 3770 3783
refl 6
law 3785
subst 3768 6 1489 3784 3786
subst 3764 1489 6 3787 3770
mp 3763 3767 3788
mp 3734 3762 3789
= 7 3713
imp 3791 89
all 3792
imp 3793 89
= 446 173
imp 3795 89
all 3796
imp 3797 89
imp 191 2013
imp 3798 3799
spec 2026 198 2027
spec 3800 3747 3801
mp 178 3802 583
= 198 3747
= 6 1
imp 3805 191
spec 115 198 583
spec 3806 3747 3807
= 1 3713
spec 15 1 583
spec 14 51 3810
refl 3747
law 3812
subst 3809 3747 266 3811 3813
= 3713 1
+ 1 0
s 3816
= 3772 198
add0 1
law 3819
refl 3817
law 3821
subst 3818 3816 1 3820 3822
addS 1 0
law 3824
subst 3815 3817 198 3823 3825
subst 3809 3747 198 3826 3813
subst 3805 3747 266 3811 3827
subst 3805 266 3747 3814 3828
mp 3804 3808 3829
mp 3794 3803 3830
mp 3730 3790 3831
mp 3717 3726 3832
intro 3833
gen 3834
gen 3835
mp 223 3710 3836
intro 3837
spec 2026 1 2027
spec 2096 5 3839
imp 487 89
imp 3841 2013
imp 126 3842
spec 215 5 583
spec 3843 1 3844
mp 113 3845 583
mp 192 3846 583
mp 191 3840 3847
mp 209 3848 583
mp 2121 2122 3849
intro 3850
dne 3851
intro 3852
intro 3853
gen 3854
gen 3855
mp 220 3838 3856
intro 3857
spec 203 1 583
mp 197 3859 583
= 614 117
imp 3861 89
all 3862
imp 3863 89
spec 3862 1 583
+ 519 5
= 3866 1
= 1 138
refl 140
law 3869
subst 3868 140 17 583 3870
subst 3081 17 140 3871 3083
= 3866 133
= 1 17
refl 5
law 3875
subst 3874 5 198 583 3876
+ 51 888
+ 117 198
+ 132 6
= 1 3880
= 3880 1
+ 117 266
+ 132 1489
= 3884 1
+ 51 118
+ 51 2279
= 3887 266
spec 1767 1 1768
refl 3886
law 3890
subst 3888 118 888 3889 3891
+ 132 266
+ 51 133
= 3893 3894
spec 1758 51 1759
spec 3895 1 3896
subst 3885 3886 3878 3892 3897
= 3880 133
refl 3879
law 3900
subst 3899 198 266 3828 3901
subst 3882 3883 3878 3898 3902
subst 3881 3879 3878 3903 3901
+ 51 117
+ 3905 1
+ 1127 5
= 3907 1
+ 1127 1
= 3909 3894
+ 1489 1
+ 51 8
= 3911 3912
all 3913
spec 23 51 583
spec 3914 117 3915
spec 3910 1 3916
subst 3908 3886 3878 3892 3917
= 3866 13
= 519 1
spec 1767 51 1768
= 1 1151
= 1151 1
s 2412
= 1161 198
add0 117
law 3926
refl 3924
law 3928
subst 3925 2412 117 3927 3929
addS 117 0
law 3931
subst 3923 3924 445 3930 3932
refl 3735
law 3934
subst 3922 3735 445 3933 3935
subst 3920 3735 3905 3921 3936
refl 446
law 3938
subst 3919 445 3905 3937 3939
subst 3867 3906 3878 3918 3940
subst 3867 3878 3879 3904 3941
subst 3873 198 5 3877 3942
subst 3867 140 17 3872 3943
mp 2091 3865 3944
intro 3945
mp 3864 583 3946
intro 3947
gen 3948
mp 201 3860 3949
intro 3950
dne 3951
mp 2094 583 3952
intro 3953
= 117 118
subst 3955 0 1 2415 2421
subst 623 25 5 583 3956
mp 37 583 3957
intro 3958
dne 3959
mp 2094 583 3960
intro 3961
mp 197 3954 3962
intro 3963
dne 3964
mp 2094 583 3965
intro 3966
gen 3967
mp 112 583 3968
intro 3969
dne 3970
intro 3971
intro 3972
gen 3973
gen 3974
mp 216 3858 3975
intro 3976
imp 191 89
= 8 173
imp 3979 89
all 3980
imp 3981 89
imp 3978 3982
all 3983
imp 211 3984
all 3985
imp 102 89
imp 3987 289
all 3988
ind 211
mp 102 583 3411
intro 3991
dne 3992
intro 3993
gen 3994
mp 3989 3990 3995
= 25 445
imp 3997 89
all 3998
imp 3999 89
= 8 519
imp 4001 89
all 4002
imp 4003 89
spec 180 1 583
spec 179 17 4005
imp 2009 89
= 8 132
imp 4008 89
all 4009
imp 4010 89
imp 4007 4011
spec 4012 1 583
= 614 6
imp 4014 89
all 4015
imp 4016 89
imp 2009 4017
spec 180 17 583
spec 4018 1 4019
mp 126 4020 583
subst 2023 198 5 3877 4021
mp 2094 583 4022
intro 4023
mp 2157 4013 4024
mp 1963 4006 4025
subst 4004 198 5 3877 4026
mp 4000 583 4027
intro 4028
gen 4029
mp 201 3860 4030
intro 4031
dne 4032
mp 3982 583 4033
intro 4034
= 8 445
imp 4036 89
all 4037
imp 4038 89
spec 102 6 583
subst 4039 0 1 2415 4040
mp 3982 583 4041
intro 4042
mp 197 4035 4043
intro 4044
dne 4045
intro 4046
gen 4047
intro 4048
gen 4049
mp 3986 3996 4050
mp 212 3977 4051
intro 4052
= 198 0
imp 4054 89
= 6 198
imp 4056 89
all 4057
imp 4058 89
imp 4055 4059
imp 203 4060
all 4061
= 0 0
imp 4063 89
= 0 198
imp 4065 89
all 4066
imp 4067 89
imp 4064 4068
ind 203
mp 4063 583 3457
intro 4071
dne 4072
intro 4073
mp 4069 4070 4074
= 198 198
spec 4057 1 583
refl 198
law 4078
mp 4076 4077 4079
intro 4080
intro 4081
intro 4082
gen 4083
mp 4062 4075 4084
mp 204 4053 4085
intro 4086
mp 191 3840 583
spec 115 1 583
spec 114 5 4089
subst 3874 5 1 583 3876
mp 2174 4090 4091
mp 209 4088 4092
mp 2121 2122 4093
intro 4094
intro 4095
gen 4096
gen 4097
mp 195 4087 4098
intro 4099
nz 1
law 4101
+ 5 198
= 4103 2535
+ 1 6
= 4105 3816
= 6 0
imp 4106 4107
+ 1 173
= 4109 13
= 173 5
imp 4110 4111
all 4112
spec 46 198 583
spec 4113 0 4114
spec 4108 5 4115
+ 17 6
= 4117 1
+ 173 5
= 4119 1
subst 4120 5 2535 2541 583
+ 51 13
= 1 4119
+ 51 17
+ 4124 5
= 4125 1
+ 51 18
= 4127 266
refl 3912
law 4129
subst 4128 8 13 1623 4130
+ 4124 1
+ 51 25
= 4132 4133
spec 3914 5 3915
spec 4134 1 4135
subst 4126 3912 4122 4131 4136
= 4119 13
refl 7
law 4139
subst 4138 6 1489 3784 4140
subst 4120 3911 4122 4137 4141
subst 4123 7 4122 4142 4140
+ 5 266
+ 17 1489
= 4145 1
+ 17 266
= 4147 4133
spec 1614 51 1615
spec 4148 1 4149
subst 4146 3912 4122 4131 4150
= 4117 25
refl 4103
law 4153
subst 4152 198 266 3828 4154
subst 4118 4144 4122 4151 4155
subst 4118 4122 7 4143 4156
subst 4118 7 2535 4121 4157
mp 4104 4116 4158
mp 4054 4102 4159
mp 89 583 4160
intro 4161
gen 4162
mp 184 583 4163
intro 4164
dne 4165
intro 4166
gen 4167
mp 187 4100 4168
intro 4169
spec 3796 1 583
+ 445 5
= 4172 198
subst 3874 5 25 2393 3876
= 4172 1
+ 51 42
s 25
s 140
= 1 4178
= 4178 1
+ 42 51
+ 421 51
= 4182 1
+ 1 4124
= 4144 3912
spec 34 1 583
spec 33 51 4186
spec 4185 17 4187
+ 1 3711
+ 5 3735
= 4190 8
spec 2032 51 2033
refl 4189
law 4193
subst 4191 3711 4124 4192 4194
= 2123 1612
spec 23 1 583
spec 22 17 4197
spec 4196 51 4198
subst 4183 4189 4184 4195 4199
subst 4183 4184 4176 4188 4200
s 42
= 1 4182
+ 42 0
s 4204
+ 421 0
s 4206
= 4207 198
add0 42
law 4209
refl 4205
law 4211
subst 4208 4204 42 4210 4212
addS 42 0
law 4214
subst 4183 4205 4202 4213 4215
refl 4181
law 4217
subst 4203 4181 4202 4216 4218
= 4178 198
refl 4177
law 4221
subst 4220 25 42 2034 4222
subst 4180 4202 4181 4219 4223
subst 4180 4181 4176 4201 4224
subst 4179 4177 4176 4225 4222
+ 3905 5
= 4227 1
+ 51 140
= 4229 266
refl 4133
law 4231
subst 4230 25 42 2034 4232
= 3906 3886
spec 3914 17 3915
spec 4234 1 4235
subst 4228 4133 4176 4233 4236
= 4172 13
= 445 1
= 1 3735
= 3735 1
= 3924 198
refl 3773
law 4243
subst 4242 1912 17 1914 4244
addS 17 0
law 4246
subst 4241 3773 173 4245 4247
refl 3711
law 4249
subst 4240 3711 173 4248 4250
subst 4239 3711 4124 4192 4251
refl 174
law 4253
subst 4238 173 4124 4252 4254
subst 4175 4132 4176 4237 4255
subst 4175 4176 4177 4226 4256
subst 4173 25 5 4174 4257
mp 175 4171 4258
intro 4259
mp 3798 583 4260
intro 4261
gen 4262
mp 112 583 4263
intro 4264
dne 4265
intro 4266
gen 4267
gen 4268
mp 181 4170 4269
intro 4270
spec 135 1 583
+ 118 5
= 4273 18
= 2731 118
= 2279 117
imp 4275 4276
= 2291 8
= 2290 5
imp 4278 4279
all 4280
spec 40 118 583
spec 4281 17 4282
spec 4277 5 4283
+ 2279 17
= 4285 1
+ 1 421
+ 138 5
= 1 4288
= 4288 1
+ 327 5
= 4291 1
+ 5 888
spec 32 117 1616
+ 17 2279
= 4295 25
refl 1612
law 4297
subst 4296 118 888 3889 4298
+ 17 133
= 2132 4300
spec 1431 117 1432
spec 4301 1 4302
subst 4292 1612 4293 4299 4303
subst 4292 4293 4287 4294 4304
= 4288 13
spec 1767 5 1768
refl 164
law 4308
subst 4306 140 421 4307 4309
subst 4290 2123 4287 4305 4310
subst 4289 164 4287 4311 4309
+ 888 5
+ 1976 17
= 4314 1
+ 1 140
+ 5 138
= 4317 8
refl 4316
law 4319
subst 4318 140 421 4307 4320
+ 1976 1
= 4322 2715
spec 22 117 4197
spec 4323 5 4324
subst 4315 4316 4287 4321 4325
= 4285 42
refl 4273
law 4328
subst 4327 118 888 3889 4329
subst 4286 4313 4287 4326 4330
subst 4286 4287 164 4312 4331
subst 4286 164 18 583 4332
mp 4274 4284 4333
mp 119 4272 4334
intro 4335
mp 137 583 4336
intro 4337
gen 4338
mp 167 583 4339
intro 4340
dne 4341
intro 4342
gen 4343
gen 4344
gen 4345
mp 172 4271 4346
intro 4347
* 328 117
+ 4349 1
= 4350 151
imp 4351 89
all 4352
imp 4353 89
* 469 132
+ 4355 1
= 4356 4349
imp 4357 89
all 4358
imp 4359 89
* 5 117
+ 4361 357
+ 4349 4362
= 4363 151
spec 4358 4362 583
* 17 132
+ 4366 64
+ 4355 4367
= 4368 1924
= 1 328
= 1 1006
refl 980
law 4372
subst 4371 980 132 583 4373
refl 132
law 4375
subst 4370 132 980 4374 4376
* 1006 5
+ 4366 4378
+ 4355 4379
* 1006 1
= 4380 4381
= 1 2279
refl 118
law 4384
subst 4383 118 17 583 4385
subst 3081 17 118 4386 3083
= 4380 1
* 117 328
+ 4361 4389
+ 1711 4390
+ 64 4391
* 980 118
* 1006 2279
= 1 4394
= 4394 1
* 1012 888
* 1014 1976
= 4398 1
+ 64 4361
+ 1711 4389
+ 4400 4401
* 5 17
+ 4403 4366
+ 1002 664
+ 4404 4405
= 4406 1
+ 4361 4401
+ 64 4408
+ 4366 4405
+ 4403 4410
+ 4403 1
= 4411 4412
+ 4366 1097
+ 4366 1
+ 1002 4415
= 4414 4416
+ 4389 8
+ 4389 1
+ 5 4419
= 4418 4420
all 4421
spec 34 4361 583
spec 4422 1711 4423
spec 4417 4389 4424
refl 4409
law 4426
subst 4413 4408 4391 4425 4427
+ 4404 1
+ 4403 4415
= 4429 4430
* 17 117
+ 4432 5
+ 4433 1
+ 4432 8
= 4434 4435
all 4436
spec 23 64 583
spec 4437 4361 4438
spec 4431 4401 4439
subst 4407 4409 4392 4428 4440
* 5 888
* 328 888
+ 4442 4443
* 17 1976
* 469 1976
+ 4445 4446
= 4447 1
+ 4400 4443
+ 4404 4446
= 4450 4429
= 4446 1
+ 332 4349
+ 520 4355
= 4454 1
+ 1711 4349
+ 1002 4355
= 4457 1097
spec 2741 117 2742
refl 4456
law 4460
subst 4458 4349 4389 4459 4461
+ 1 4355
= 4454 4463
refl 4453
law 4465
subst 4464 332 1711 2743 4466
subst 4455 4456 4401 4462 4467
* 469 8
+ 520 1679
= 4469 4470
spec 3360 1 3361
spec 4471 117 4472
subst 4452 4453 4401 4468 4473
refl 4449
law 4475
subst 4451 4443 4401 4474 4476
+ 1 4446
= 4447 4478
= 4445 1
+ 59 4361
+ 69 4366
+ 1 4366
= 4482 4483
= 70 1656
spec 66 5 583
spec 4485 1 4486
refl 4481
law 4488
subst 4484 59 64 4487 4489
* 117 8
+ 153 292
= 4491 4492
all 4493
spec 74 5 583
spec 4494 1 4495
spec 72 117 4496
subst 4480 4481 4400 4490 4497
refl 4444
law 4499
subst 4479 4442 4400 4498 4500
subst 4448 4449 4402 4477 4501
* 1014 1
+ 70 1679
= 4503 4504
* 140 1
+ 292 59
= 4506 4507
all 4508
spec 80 5 583
spec 4509 328 4510
spec 4505 888 4511
subst 4399 4444 4402 4502 4512
subst 4399 4402 4392 4441 4513
* 1012 118
* 1014 2279
= 4516 4503
refl 4515
law 4518
subst 4517 118 888 3889 4519
* 1 2279
= 4394 4521
refl 4393
law 4523
subst 4522 980 1012 1054 4524
subst 4396 4515 4397 4520 4525
subst 4396 4397 4392 4514 4526
subst 4395 4393 4392 4527 4524
+ 1711 4361
+ 64 4529
+ 4389 4530
+ 1002 4366
+ 4403 4532
+ 664 4533
= 4534 1
+ 4389 4529
+ 64 4536
+ 664 4532
+ 4403 4538
= 4539 4412
= 4538 1
+ 4389 4361
+ 1711 4542
+ 664 4366
+ 1002 4544
= 4545 1097
+ 664 1
+ 1 664
= 4547 4548
spec 15 4389 583
spec 4549 4361 4550
refl 4543
law 4552
subst 4546 4542 4390 4551 4553
+ 664 1097
+ 1002 4547
= 4555 4556
all 1560
spec 34 4389 583
spec 4558 1711 4559
spec 4557 4361 4560
subst 4541 4543 4391 4554 4561
refl 4537
law 4563
subst 4540 4536 4391 4562 4564
+ 664 4412
+ 4403 4547
= 4566 4567
spec 4558 64 4559
spec 4568 4529 4569
subst 4535 4537 4392 4565 4570
* 980 1
+ 4361 4572
+ 4389 4573
+ 664 4379
= 4575 4547
= 4379 1
+ 64 1711
+ 4361 4578
+ 4403 1002
+ 4366 4580
= 4581 1
+ 4361 1711
+ 64 4583
+ 4366 1002
+ 4403 4585
= 4586 4412
= 4415 4483
spec 15 4361 583
spec 4588 1711 4589
refl 4584
law 4591
subst 4587 4583 4529 4590 4592
+ 4366 4412
= 4594 4430
spec 4422 64 4423
spec 4595 1711 4596
subst 4582 4584 4530 4593 4597
= 4379 4415
= 4378 1
* 1012 1
* 1014 5
= 4602 1
+ 59 332
+ 69 520
= 4605 1
+ 64 332
+ 4403 520
= 4608 4412
refl 4607
law 4610
subst 4609 332 1711 2743 4611
= 4605 3329
refl 4604
law 4614
subst 4613 59 64 4487 4615
subst 4606 4607 4578 4612 4616
spec 4505 1 4511
subst 4603 4604 4578 4617 4618
= 4378 64
refl 4572
law 4621
subst 4620 980 1012 1054 4622
subst 4600 4601 4578 4619 4623
refl 4573
law 4625
subst 4599 4572 4578 4624 4626
subst 4577 4579 4530 4598 4627
refl 4574
law 4629
subst 4576 4573 4530 4628 4630
+ 1 4379
= 4380 4632
+ 4349 4573
refl 4634
law 4635
subst 4633 4349 4389 4459 4636
subst 4388 4574 4531 4631 4637
subst 4388 4531 4392 4571 4638
subst 4388 4392 4393 4528 4639
subst 4382 118 17 4387 4640
subst 4369 980 132 4377 4641
mp 4364 4365 4642
intro 4643
mp 4360 583 4644
intro 4645
gen 4646
mp 121 583 4647
intro 4648
dne 4649
mp 4354 583 4650
intro 4651
gen 4652
mp 136 583 4653
intro 4654
dne 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
mp 163 4348 4662
intro 4663
+ 328 117
+ 4665 1
= 4666 138
imp 4667 89
all 4668
imp 4669 89
+ 469 132
+ 4671 1
= 4672 4665
imp 4673 89
all 4674
imp 4675 89
+ 4665 8
= 4677 138
spec 4674 8 583
+ 4671 18
= 4680 888
= 4680 2303
= 4680 1
+ 5 2666
+ 1 4684
+ 980 118
+ 1006 2279
= 1 4687
= 4687 1
+ 1012 888
+ 1014 1976
= 4691 1
+ 1 2666
+ 5 4693
spec 32 2666 1616
+ 328 888
+ 5 4696
+ 469 1976
+ 17 4698
= 4699 25
= 4698 1
+ 1 4665
+ 5 4671
= 4703 8
spec 1052 117 1053
refl 4702
law 4706
subst 4704 4665 2666 4705 4707
+ 465 8
+ 5 3277
= 4709 4710
all 4711
spec 34 328 583
spec 4712 1 4713
spec 1197 117 4714
subst 4701 4702 4693 4708 4715
refl 4697
law 4717
subst 4700 4696 4693 4716 4718
+ 1014 1
+ 17 1050
= 4720 4721
spec 1431 328 1432
spec 4722 888 4723
subst 4692 4697 4694 4719 4724
subst 4692 4694 4685 4695 4725
+ 1012 118
+ 1014 2279
= 4728 4720
refl 4727
law 4730
subst 4729 118 888 3889 4731
+ 1 2279
= 4687 4733
refl 4686
law 4735
subst 4734 980 1012 1054 4736
subst 4689 4727 4690 4732 4737
subst 4689 4690 4685 4726 4738
subst 4688 4686 4685 4739 4736
+ 2666 13
+ 2676 2090
= 4742 1
+ 1 1012
+ 117 4744
+ 5 1014
+ 132 4746
= 4747 1
+ 117 1012
+ 1 4749
+ 132 1014
+ 5 4751
= 4752 8
+ 132 25
= 4754 4300
spec 1758 5 1759
spec 4755 328 4756
refl 4750
law 4758
subst 4753 4749 4684 4757 4759
spec 1758 1 1759
spec 2716 1012 4761
subst 4748 4750 4685 4760 4762
+ 328 13
+ 117 4764
+ 469 2090
+ 132 4766
= 4767 133
= 4766 1
+ 1 980
+ 5 1006
= 4771 8
refl 4770
law 4773
subst 4772 980 1012 1054 4774
spec 1197 5 4714
subst 4769 4770 4744 4775 4776
refl 4765
law 4778
subst 4768 4764 4744 4777 4779
+ 2676 1
+ 132 1050
= 4781 4782
spec 1778 328 1779
spec 4783 13 4784
subst 4743 4765 4745 4780 4785
subst 4743 4745 4685 4763 4786
+ 2666 8
+ 2676 18
= 4789 4781
refl 4788
law 4791
subst 4790 8 13 1623 4792
+ 1 18
= 4680 4794
refl 4677
law 4796
subst 4795 4665 2666 4705 4797
subst 4683 4788 4741 4793 4798
subst 4683 4741 4685 4787 4799
subst 4683 4685 4686 4740 4800
subst 4682 118 17 4387 4801
subst 4681 980 132 4377 4802
mp 4678 4679 4803
intro 4804
mp 4676 583 4805
intro 4806
gen 4807
mp 121 583 4808
intro 4809
dne 4810
mp 4670 583 4811
intro 4812
gen 4813
mp 136 583 4814
intro 4815
dne 4816
intro 4817
intro 4818
gen 4819
gen 4820
gen 4821
gen 4822
mp 150 4664 4823
intro 4824
= 2714 17
spec 3542 8 583
+ 328 18
= 4828 1
= 4828 13
= 1 132
= 1 2290
refl 2279
law 4833
subst 4832 2279 117 583 4834
refl 117
law 4836
subst 4831 117 2279 4835 4837
+ 1 1976
+ 2290 5
= 1 4840
= 4840 1
+ 2144 5
= 4843 1
+ 5 1766
spec 32 132 1616
+ 17 980
= 4847 25
spec 1154 1 1155
refl 2715
law 4850
subst 4848 133 1766 4849 4851
+ 17 1152
= 2145 4853
spec 1431 132 1432
spec 4854 1 4855
subst 4844 2715 4845 4852 4856
subst 4844 4845 4839 4846 4857
= 4840 13
spec 1154 5 1155
refl 2731
law 4861
subst 4859 2279 1976 4860 4862
subst 4842 4322 4839 4858 4863
subst 4841 2731 4839 4864 4862
+ 132 13
+ 328 2090
= 4867 1
+ 5 2290
= 4869 8
refl 4733
law 4871
subst 4870 2279 1976 4860 4872
spec 1198 1 1199
spec 1757 5 4874
subst 4868 4733 4839 4873 4875
= 4828 1152
refl 2714
law 4878
subst 4877 8 13 1623 4879
subst 4829 4866 4839 4876 4880
subst 4829 4839 2731 4865 4881
subst 4830 2279 117 4838 4882
subst 4829 118 17 4387 4883
mp 4826 4827 4884
intro 4885
mp 3544 583 4886
intro 4887
gen 4888
mp 121 583 4889
intro 4890
dne 4891
mp 2211 583 4892
intro 4893
gen 4894
mp 121 583 4895
intro 4896
dne 4897
intro 4898
intro 4899
gen 4900
gen 4901
gen 4902
mp 131 4825 4903
intro 4904
= 2535 1
spec 111 0 583
= 1912 1
subst 4908 5 1 583 2538
mp 4906 4907 4909
intro 4910
intro 4911
gen 4912
gen 4913
mp 116 4905 4914
intro 4915
= 3747 198
spec 105 51 583
= 1 6
subst 4919 198 266 3828 4079
subst 3815 266 198 4920 3811
mp 4917 4918 4921
intro 4922
gen 4923
mp 108 4916 4924
intro 4925
spec 100 1 583
spec 3 1 583
mp 3 4927 4928
intro 4929
gen 4930
mp 103 4926 4931
intro 4932
= 3816 1
spec 95 0 583
mp 4934 4935 3820
intro 4936
gen 4937
mp 98 4933 4938
intro 4939
* 1 0
= 4941 0
spec 90 0 583
mul0 1
law 4944
mp 4942 4943 4945
intro 4946
gen 4947
mp 93 4940 4948
intro 4949
* 69 198
* 5 198
* 17 4952
= 4951 4953
imp 84 4954
all 4955
* 59 0
* 5 4941
= 4957 4958
ind 84
* 69 0
= 4961 1
* 5 0
= 2616 70
= 1 4963
refl 4941
law 4966
subst 4965 4941 0 4945 4967
refl 4963
law 4969
subst 4964 0 4941 4968 4970
= 1 2616
mul0 5
law 4973
subst 4972 4963 0 4974 4970
subst 3449 4963 4958 4971 4975
mul0 59
law 4977
subst 4962 0 4958 4976 4978
mp 4959 4960 4979
* 117 17
* 4981 6
= 4982 1
+ 82 69
* 4981 5
+ 4985 4981
= 4986 1
+ 83 69
* 117 69
+ 4989 4981
= 4990 1
+ 59 5
* 17 4992
+ 69 17
* 117 4994
= 4995 292
* 17 6
= 1 4997
mulS 5 1
law 4999
refl 4952
law 5001
subst 4998 4952 4992 5000 5002
refl 4993
law 5004
subst 4996 4992 4952 5003 5005
= 1 4995
+ 69 1
* 117 5008
+ 4989 292
= 5009 5010
* 132 8
+ 355 357
= 5012 5013
all 5014
spec 74 17 583
spec 5015 59 5016
spec 5011 5 5017
subst 5007 4993 4988 5018 5005
subst 4991 4993 4953 5006 5019
+ 1 4981
= 4986 5021
refl 4984
law 5023
subst 5022 82 83 583 5024
subst 4987 4988 4953 5020 5025
mulS 69 1
law 5027
subst 4983 4984 4953 5026 5028
intro 5029
gen 5030
mp 4956 4980 5031
gen 5032
gen 5033
mp 87 4950 5034
intro 5035
* 387 5
= 5037 1
* 1 18
* 5 387
= 5040 1
+ 1656 64
+ 4361 4403
= 5043 1
+ 70 64
+ 153 4403
= 5046 3417
spec 66 1 583
spec 65 5 5048
refl 5045
law 5050
subst 5047 64 59 5049 5051
+ 1 4403
= 5043 5053
spec 65 17 5048
refl 5042
law 5056
subst 5054 1656 70 5055 5057
subst 5044 5045 77 5052 5058
* 5 118
+ 4361 59
= 5060 5061
spec 74 1 583
spec 73 17 5063
spec 5062 5 5064
subst 5041 5042 77 5059 5065
* 387 1
* 1 387
= 5067 5068
spec 66 18 583
spec 5069 1 5070
subst 5038 5039 77 5066 5071
gen 5072
gen 5073
gen 5074
mp 81 5036 5075
intro 5076
* 17 4103
* 17 198
+ 69 5079
= 5078 5080
imp 72 5081
all 5082
* 5 3816
+ 59 4963
= 5084 5085
ind 72
* 17 2535
= 5088 1
= 69 1
+ 59 0
+ 69 0
= 5092 5008
refl 5091
law 5094
subst 5093 0 4963 4975 5095
= 1 5092
add0 59
law 5098
subst 5097 5091 59 5099 5095
subst 5090 5091 5085 5096 5100
= 5088 70
refl 5084
law 5103
subst 5102 3816 1 3820 5104
subst 5089 59 5085 5101 5105
mp 5086 5087 5106
* 117 4117
= 5108 1
* 17 9
s 18
* 117 5111
= 5112 1
+ 68 17
* 117 18
+ 5115 117
= 5116 1
+ 71 17
+ 4981 153
+ 5119 117
= 5120 1
+ 70 17
+ 69 5122
+ 153 117
+ 4981 5124
+ 4981 1
= 5125 5126
* 117 6
= 1 5128
mulS 17 1
law 5130
refl 5079
law 5132
subst 5129 5079 5122 5131 5133
refl 5123
law 5135
subst 5127 5122 5079 5134 5136
+ 5119 1
+ 4981 3417
= 5138 5139
* 132 117
+ 5141 5
+ 5142 1
+ 5141 8
= 5143 5144
all 5145
spec 23 69 583
spec 5146 70 5147
spec 5140 17 5148
subst 5121 5123 5080 5137 5149
= 5116 888
refl 5114
law 5152
subst 5151 68 71 583 5153
subst 5117 5118 5080 5150 5154
mulS 17 8
law 5156
subst 5113 5114 5080 5155 5157
= 5108 292
addS 5 1
law 5160
refl 5078
law 5162
subst 5159 4103 9 5161 5163
subst 5109 5110 5080 5158 5164
intro 5165
gen 5166
mp 5083 5107 5167
gen 5168
gen 5169
mp 75 5077 5170
intro 5171
* 198 5
= 4952 5173
imp 65 5174
all 5175
= 4941 48
ind 65
= 4963 1
* 0 5
= 1 5180
spec 49 1 583
refl 48
law 5183
subst 5181 48 0 5182 5184
subst 5179 0 48 5185 4945
mp 5177 5178 5186
= 4997 1
= 4994 1
+ 64 5
* 6 17
= 1 5191
spec 62 1 583
spec 61 5 5193
refl 5173
law 5195
subst 5192 5173 5190 5194 5196
= 4994 42
refl 4992
law 5199
subst 5198 59 64 583 5200
subst 5189 5190 5173 5197 5201
subst 5188 4992 5173 5202 5000
intro 5203
gen 5204
mp 5176 5187 5205
gen 5206
mp 67 5172 5207
intro 5208
* 6 198
+ 4952 198
= 5210 5211
imp 61 5212
all 5213
* 198 0
+ 4941 0
= 5215 5216
ind 61
* 6 0
= 5219 1
+ 4963 0
= 1 5221
add0 4941
law 5223
refl 5216
law 5225
subst 5222 5216 4941 5224 5226
subst 3449 4941 5216 5227 4968
mul0 198
law 5229
subst 5220 0 5216 5228 5230
mp 5217 5218 5231
* 173 6
= 5233 1
+ 58 6
* 173 5
+ 5236 173
= 5237 1
+ 60 6
+ 69 5
+ 5240 173
= 5241 1
+ 60 5
s 5243
+ 5240 17
s 5245
= 5246 1
+ 4992 1
s 5248
+ 4994 5
s 5250
= 5251 1
+ 4992 198
+ 4994 6
= 5254 4105
refl 5253
law 5256
subst 5255 4992 4952 5003 5257
= 1 5254
addS 4992 1
law 5260
subst 5259 5253 5249 5261 5257
subst 5252 5253 5211 5258 5262
= 5246 198
+ 5240 1
+ 5008 5
= 5265 5266
+ 4981 5
+ 5268 1
+ 5126 5
= 5269 5270
all 5271
spec 29 59 583
spec 5272 1 5273
spec 5267 5 5274
refl 5244
law 5276
subst 5264 5243 5248 5275 5277
subst 5247 5249 5211 5263 5278
addS 60 5
law 5280
subst 5242 5244 5211 5279 5281
= 5237 4109
refl 5235
law 5284
subst 5283 58 60 583 5285
subst 5238 5239 5211 5282 5286
mulS 6 1
law 5288
subst 5234 5235 5211 5287 5289
intro 5290
gen 5291
mp 5214 5232 5292
gen 5293
mp 63 5209 5294
intro 5295
* 51 198
= 5297 198
imp 56 5298
all 5299
* 51 0
= 5301 0
ind 56
mul0 51
law 5304
mp 5302 5303 5305
* 51 6
= 5307 1
+ 55 51
+ 1445 51
= 5310 1
+ 55 0
s 5312
+ 1445 0
s 5314
= 5315 1
s 55
s 1445
= 5318 198
refl 5317
law 5320
subst 5319 55 1 583 5321
= 5315 198
add0 55
law 5324
refl 5313
law 5326
subst 5323 5312 55 5325 5327
subst 5316 5317 198 5322 5328
addS 55 0
law 5330
subst 5311 5313 198 5329 5331
mulS 51 1
law 5333
subst 5308 5309 198 5332 5334
intro 5335
gen 5336
mp 5300 5306 5337
mp 57 5296 5338
intro 5339
= 3512 1
+ 4941 1
+ 4963 5
= 5343 1
= 5343 13
refl 5342
law 5346
subst 5345 4941 0 4945 5347
subst 5344 2 1 4928 5348
mulS 1 0
law 5350
subst 5341 5342 1 5349 5351
gen 5352
mp 54 5340 5353
intro 5354
* 0 198
= 5356 0
imp 49 5357
all 5358
* 0 0
= 5360 0
ind 49
mul0 0
law 5363
mp 5361 5362 5364
* 0 6
= 5366 1
+ 48 0
+ 5180 0
= 5369 1
add0 48
law 5371
subst 5370 48 0 583 5372
mulS 0 1
law 5374
subst 5367 5368 0 5373 5375
intro 5376
gen 5377
mp 5359 5365 5378
mp 50 5355 5379
intro 5380
= 118 25
= 117 17
imp 5382 5383
= 133 8
= 132 5
imp 5385 5386
all 5387
spec 40 17 583
spec 5388 5 5389
spec 5384 1 5390
= 421 1
spec 14 5 3810
subst 5392 13 8 5393 583
subst 2400 42 8 5394 2034
mp 36 5391 5395
intro 5396
gen 5397
gen 5398
gen 5399
mp 47 5381 5400
intro 5401
+ 17 198
= 5403 4103
imp 5404 37
imp 38 5405
all 5406
= 2535 3816
imp 5408 109
ind 38
subst 4908 3816 1 3820 583
subst 487 2535 1 5411 2541
intro 5412
mp 5409 5410 5413
= 4177 9
inj 25 8
law 5416
+ 117 6
= 5418 1
subst 5419 4103 9 5161 583
= 1 5418
addS 17 1
law 5422
refl 5403
law 5424
subst 5421 5403 4177 5423 5425
subst 4180 5403 9 5420 5426
mp 5415 5417 5427
mp 36 583 5428
intro 5429
intro 5430
gen 5431
mp 5407 5414 5432
gen 5433
gen 5434
mp 41 5402 5435
intro 5436
+ 117 18
= 5438 1
+ 387 5
= 5440 1
+ 2090 1
+ 17 118
= 404 5443
spec 1431 17 1432
spec 5444 1 5445
= 5440 13
refl 19
law 5448
subst 5447 18 2090 2104 5449
subst 5441 5442 31 5446 5450
= 1 5440
+ 387 1
+ 117 25
= 5453 5454
spec 2733 5 2734
spec 5455 1 5456
subst 5452 19 20 5457 5449
subst 5439 19 31 5451 5458
gen 5459
gen 5460
gen 5461
mp 35 5437 5462
intro 5463
+ 17 13
+ 140 17
= 1 5466
spec 2733 1 2734
spec 1430 5 5468
refl 26
law 5470
subst 5467 26 5465 5469 5471
= 5438 118
refl 20
law 5474
subst 5473 8 13 1623 5475
subst 5439 5465 26 5472 5476
subst 5441 20 26 5477 5457
gen 5478
gen 5479
gen 5480
mp 30 5464 5481
intro 5482
+ 18 198
+ 17 4103
= 5484 5485
imp 21 5486
all 5487
+ 8 0
+ 5 3816
= 5489 5490
ind 21
+ 18 0
= 5493 1
= 18 25
= 1 2535
refl 3816
law 5497
subst 5496 3816 1 3820 5498
subst 5495 1 3816 5499 2543
add0 8
law 5501
subst 5494 8 5490 5500 5502
mp 5491 5492 5503
+ 387 6
= 5505 1
s 19
s 5440
= 5508 1
s 20
s 5438
= 5511 1
+ 17 9
+ 117 5111
= 5514 118
= 1 4117
subst 5516 4103 9 5161 4154
refl 5513
law 5518
subst 5515 9 4103 5517 5519
= 1 5514
addS 17 8
law 5522
subst 5521 5513 5510 5523 5519
subst 5512 5513 5485 5520 5524
= 5508 198
refl 5507
law 5527
subst 5526 19 20 583 5528
subst 5509 5510 5485 5525 5529
addS 18 1
law 5531
subst 5506 5507 5485 5530 5532
intro 5533
gen 5534
mp 5488 5504 5535
gen 5536
gen 5537
mp 24 5483 5538
intro 5539
+ 198 5
= 4103 5541
imp 14 5542
all 5543
= 3816 2
ind 14
= 1 3098
refl 2
law 5548
subst 5547 2 1 4928 5549
subst 4906 1 2 5550 3820
mp 5545 5546 5551
= 5111 1
s 13
+ 6 17
= 1 5555
spec 11 1 583
spec 10 5 5557
refl 5541
law 5559
subst 5556 5541 5554 5558 5560
= 5111 198
refl 9
law 5563
subst 5562 8 13 583 5564
subst 5553 5554 5541 5561 5565
subst 4118 9 5541 5566 5161
intro 5567
gen 5568
mp 5544 5552 5569
gen 5570
mp 16 5540 5571
intro 5572
+ 6 198
s 4103
= 5574 5575
imp 10 5576
all 5577
+ 198 0
= 5579 3817
ind 10
+ 6 0
= 5582 1
subst 4056 1 3816 5499 4079
add0 198
law 5585
subst 5583 198 3817 5584 5586
mp 5580 5581 5587
+ 173 6
= 5589 1
s 7
s 4119
= 5592 1
s 9
s 5111
= 5595 198
refl 5594
law 5597
subst 5596 9 4103 5517 5598
= 5592 198
refl 5591
law 5601
subst 5600 7 9 583 5602
subst 5593 5594 5575 5599 5603
addS 6 1
law 5605
subst 5590 5591 5575 5604 5606
intro 5607
gen 5608
mp 5578 5588 5609
gen 5610
mp 12 5573 5611
intro 5612
+ 0 198
= 5614 198
imp 3 5615
all 5616
+ 0 0
= 5618 0
ind 3
add0 0
law 5621
mp 5619 5620 5622
+ 0 6
= 5624 1
s 2
s 3098
= 5627 198
refl 5626
law 5629
subst 5628 2 1 583 5630
addS 0 1
law 5632
subst 5625 5626 198 5631 5633
intro 5634
gen 5635
mp 5617 5623 5636
mp 4 5613 5637"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n6 = n8)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((n0 = ((n1 * n2) + n3)) → (((Nat.succ n0) = ((n1 * n4) + n5)) → (((Nat.succ n3) = ((n1 * n6) + n7)) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n5 = n7)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n1 = (n2 * n5)) → ((n0 = ((n1 * n3) + n4)) → ((n0 = ((n2 * n6) + n7)) → ((n4 = ((n2 * n8) + n9)) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n2) → False)) → False) → (n7 = n9))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (n6 = n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((n0 = ((n1 * n2) + n3)) → (((Nat.succ n0) = ((n1 * n4) + n5)) → (((Nat.succ n3) = ((n1 * n6) + n7)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n5 = n7)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n1 = (n2 * n5)) → ((n0 = ((n1 * n3) + n4)) → ((n0 = ((n2 * n6) + n7)) → ((n4 = ((n2 * n8) + n9)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n2)) → (n7 = n9))))))))))))))))))) :=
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
