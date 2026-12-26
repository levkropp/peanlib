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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
= 4 4
s 29
+ 49 2
s 22
* 51 31
s 52
= 50 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 29
= 38 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
imp 48 66
imp 48 8
= 30 53
imp 69 8
all 70
imp 71 8
+ 58 4
= 38 73
imp 74 8
all 75
imp 76 8
imp 77 8
imp 72 78
imp 79 8
imp 68 80
imp 81 8
imp 67 82
imp 83 8
imp 47 84
imp 28 85
all 86
all 87
s 31
+ 89 2
s 38
* 91 4
s 92
= 90 93
imp 94 8
all 95
imp 96 8
* 2 93
+ 98 31
= 12 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
imp 106 8
imp 88 107
imp 108 8
imp 109 8
imp 21 110
imp 111 8
imp 112 8
all 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
all 121
= 2 4
imp 118 123
all 124
all 125
imp 126 8
imp 122 127
imp 128 8"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
= 169 0
imp 232 89
all 233
imp 234 89
* 168 112
s 236
= 7 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 5
= 127 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
= 5 5
s 6
+ 252 1
s 168
* 254 112
s 255
= 253 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 6
= 127 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
imp 251 269
imp 251 89
= 7 256
imp 272 89
all 273
imp 274 89
+ 261 5
= 127 276
imp 277 89
all 278
imp 279 89
imp 280 89
imp 275 281
imp 282 89
imp 271 283
imp 284 89
imp 270 285
imp 286 89
imp 250 287
imp 235 288
all 289
all 290
imp 231 89
imp 291 292
imp 293 89
imp 294 89
imp 231 295
imp 296 89
imp 297 89
all 298
imp 299 89
imp 300 89
all 301
imp 302 89
= 216 6
imp 304 89
all 305
imp 306 89
all 307
= 216 17
imp 309 89
all 310
imp 311 89
= 216 5
imp 313 89
all 314
imp 315 89
= 216 69
imp 317 89
all 318
imp 319 89
imp 316 320
imp 312 321
all 322
all 323
* 112 1
= 325 17
imp 326 89
all 327
imp 328 89
= 325 69
imp 330 89
all 331
imp 332 89
imp 329 333
all 334
all 335
all 336
imp 173 108
all 338
all 339
= 25 69
imp 341 89
all 342
imp 343 89
imp 316 344
all 345
all 346
= 8 112
imp 348 89
all 349
imp 350 89
= 59 17
imp 352 89
all 353
imp 354 89
imp 351 355
imp 316 356
all 357
imp 121 89
imp 358 359
imp 360 89
imp 361 89
imp 316 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
s 112
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
* 237 1
+ 389 5
= 390 127
imp 391 89
all 392
imp 393 89
imp 394 89
imp 241 395
imp 396 89
imp 397 250
all 398
all 399
all 400
all 401
imp 250 89
all 403
imp 404 89
all 405
all 406
all 407
imp 316 197
all 409
* 5 5
* 5 411
s 412
= 58 413
imp 414 89
all 415
imp 416 89
imp 316 417
all 418
* 112 17
* 420 59
* 148 70
= 421 422
all 423
all 424
all 425
all 426
= 216 127
imp 428 89
all 429
imp 430 89
= 8 127
imp 432 89
all 433
imp 434 89
v n5
= 59 436
imp 437 89
all 438
imp 439 89
imp 435 440
imp 316 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 436
s 452
* 453 5
* 370 436
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 431 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 316 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 370 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 312 512
all 513
all 514
s 375
+ 420 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 370
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 436 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 436 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 216 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 351 569
imp 316 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 436
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 351 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 250 435
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 436
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 436
* 633 1
+ 643 17
= 644 436
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 370
imp 655 89
all 656
imp 657 89
+ 375 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 376 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 374 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 250 397
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 436 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 358 730
imp 316 731
all 732
all 733
all 734
all 735
+ 370 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 250
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 436 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
imp 755 288
all 830
all 831
imp 751 89
imp 832 833
imp 834 89
imp 835 89
imp 231 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
s 584
= 169 845
imp 846 89
all 847
imp 848 89
imp 849 288
all 850
all 851
s 633
* 853 5
s 854
= 737 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 112
= 17 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 868 89
imp 852 869
imp 870 89
imp 871 89
imp 231 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 271 880
imp 844 881
all 882
all 883
s 370
+ 885 1
= 886 855
imp 887 89
all 888
imp 889 89
+ 860 370
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 890 896
imp 897 89
imp 898 89
imp 852 899
imp 900 89
imp 901 89
imp 231 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 251 910
imp 844 911
all 912
all 913
imp 844 89
all 915
imp 916 89
all 917
= 737 218
imp 919 89
all 920
imp 921 89
+ 223 112
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 922 928
imp 929 89
imp 930 89
imp 291 931
imp 932 89
imp 933 89
imp 231 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 191
all 943
= 169 591
imp 945 89
all 946
imp 947 89
imp 948 288
all 949
all 950
* 635 5
s 952
= 737 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 231 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 17 17
imp 979 194
imp 979 89
imp 981 104
imp 982 89
imp 980 983
imp 984 89
imp 985 89
imp 978 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 880 991
all 992
all 993
= 1 5
imp 844 995
all 996
all 997
hyp
mp 918 999 999
mp 998 1000 999
intro 1001
intro 1002
= 1 6
imp 880 1004
all 1005
imp 997 1006
all 1007
ind 997
spec 943 1 999
mp 942 1010 999
intro 1011
gen 1012
mp 944 1009 1013
s 591
= 169 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 288
all 1020
all 1021
s 635
* 1023 5
s 1024
= 737 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 112
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 89
imp 1022 1039
imp 1040 89
imp 1041 89
imp 231 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
= 169 762
imp 1051 89
all 1052
imp 1053 89
imp 1054 288
all 1055
all 1056
* 845 5
s 1058
= 737 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 112
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
imp 1072 89
imp 1057 1073
imp 1074 89
imp 1075 89
imp 231 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 112 112
imp 1085 194
imp 1085 89
imp 1087 104
imp 1088 89
imp 1086 1089
imp 1090 89
imp 1091 89
imp 1084 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1050 1097
spec 993 5 999
spec 1098 1 1099
mp 880 1100 999
= 5 168
= 17 1
= 6 193
= 1 112
imp 1084 1105
spec 1106 1 999
mp 978 1107 999
refl 193
law 1109
subst 1104 1 17 1108 1110
mp 980 999 999
intro 1112
intro 1113
mp 984 999 1114
intro 1115
dne 1116
refl 17
law 1118
mp 979 1117 1119
subst 1103 193 168 1111 1120
intro 1121
mp 985 999 999
intro 1123
intro 1124
mp 987 999 1125
intro 1126
dne 1127
mp 985 1122 1128
intro 1129
mp 978 999 999
intro 1131
intro 1132
mp 987 999 1133
intro 1134
dne 1135
mp 978 1130 1136
intro 1137
mp 988 1138 999
mp 1102 999 1139
intro 1140
gen 1141
mp 990 1101 1142
intro 1143
dne 1144
intro 1145
gen 1146
intro 1147
gen 1148
mp 1008 1014 1149
mp 998 1003 1150
intro 1151
= 17 193
imp 1085 1153
imp 1087 1103
imp 1155 89
imp 1154 1156
imp 1157 89
imp 1158 89
imp 1084 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
= 169 795
imp 1165 89
all 1166
imp 1167 89
imp 1168 288
all 1169
all 1170
* 1015 5
s 1172
= 737 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 112
= 17 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1186 89
imp 1171 1187
imp 1188 89
imp 1189 89
imp 231 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
= 127 127
= 112 193
imp 1199 1200
imp 1199 89
= 112 1
imp 1202 1203
imp 1204 89
imp 1201 1205
imp 1206 89
imp 1207 89
imp 1198 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
* 635 17
s 1214
= 7 1215
imp 1216 89
all 1217
imp 1218 89
* 1 1215
+ 1220 5
= 112 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1219 1226
imp 1227 89
imp 1228 89
all 1229
= 436 243
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 241 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
all 1240
spec 407 5 999
spec 1241 1 1242
spec 405 112 1243
v n10
= 169 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 288
all 1250
all 1251
s 762
* 1253 5
s 1254
= 737 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 112
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1252 1269
imp 1270 89
imp 1271 89
imp 231 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
= 436 436
= 127 193
imp 1281 1282
imp 1281 89
= 127 1
imp 1284 1285
imp 1286 89
imp 1283 1287
imp 1288 89
imp 1289 89
imp 1280 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
spec 1293 1 999
= 127 224
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 222 1301
imp 1302 89
= 584 243
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 241 1308
imp 1309 89
= 584 262
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 260 1315
imp 1316 89
imp 251 1317
= 584 276
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 275 1323
imp 1324 89
imp 271 1325
imp 1326 89
imp 1318 1327
imp 1328 89
imp 1310 1329
imp 1054 1330
all 1331
all 1332
= 169 1059
imp 1334 89
all 1335
imp 1336 89
+ 1064 17
= 127 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 1303 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
spec 1196 17 999
* 51 17
s 1356
= 216 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 0
= 112 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
* 254 127
s 1371
= 253 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 6
= 436 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 251 1385
= 7 1372
imp 1387 89
all 1388
imp 1389 89
+ 1377 5
= 436 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 271 1398
imp 1399 89
imp 1386 1400
imp 1401 89
imp 819 1402
imp 948 1403
all 1404
all 1405
imp 1406 1229
imp 1407 89
imp 1408 89
imp 1370 1409
imp 1410 89
spec 1352 5 999
mp 1370 999 999
= 737 1253
imp 1414 89
all 1415
imp 1416 89
= 7 456
imp 1418 89
all 1419
imp 1420 89
* 1 456
+ 1422 5
= 584 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
* 885 436
s 1431
= 253 1432
imp 1433 89
all 1434
imp 1435 89
* 1 1432
+ 1437 6
= 584 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1436 1443
imp 1444 89
imp 979 1445
= 7 1432
imp 1447 89
all 1448
imp 1449 89
+ 1437 5
= 584 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 981 1458
imp 1459 89
imp 1446 1460
imp 1461 89
imp 1430 1462
imp 1417 1463
s 795
= 169 1465
imp 1466 89
all 1467
imp 1468 89
* 254 584
s 1470
= 253 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 6
= 591 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 251 1484
= 7 1471
imp 1486 89
all 1487
imp 1488 89
+ 1476 5
= 591 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 271 1497
imp 1498 89
imp 1485 1499
imp 1500 89
imp 600 1501
imp 1469 1502
all 1503
spec 1504 5 999
spec 1464 1 1505
+ 591 1
= 1507 1015
imp 1508 89
all 1509
imp 1510 89
= 737 762
imp 1512 89
all 1513
imp 1514 89
+ 762 1
= 1516 5
imp 1517 89
all 1518
imp 1519 89
= 737 5
imp 1521 89
all 1522
imp 1523 89
imp 1520 1524
imp 1515 1525
= 634 17
imp 1527 89
all 1528
imp 1529 89
= 634 5
imp 1531 89
all 1532
imp 1533 89
imp 108 1534
imp 1530 1535
all 1536
spec 125 6 999
spec 1537 584 1538
spec 1526 845 1539
mp 948 1540 999
spec 102 584 999
mp 1511 1541 1542
mp 1019 1506 1543
mp 819 1544 999
intro 1545
intro 1546
gen 1547
gen 1548
mp 1406 999 1549
mp 1228 1550 999
intro 1551
mp 1408 1413 1552
intro 1553
mp 1411 1412 1554
intro 1555
mp 1354 1355 1556
intro 1557
mp 1198 999 1558
* 1023 17
s 1560
= 253 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 6
= 112 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
= 634 1561
imp 1575 89
all 1576
imp 1577 89
+ 1566 127
= 112 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
+ 635 1
s 845
* 1588 112
s 1589
= 1587 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 436
= 127 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
= 7 1590
imp 1604 89
all 1605
imp 1606 89
+ 1595 5
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 1615 1285
imp 1603 1616
s 1015
* 1618 127
s 1619
= 169 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 17
= 436 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
= 7 1620
imp 1634 89
all 1635
imp 1636 89
+ 1625 5
= 436 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 104
imp 1633 1646
all 1647
= 169 456
imp 1649 89
all 1650
imp 1651 89
+ 1422 17
= 584 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1430 104
imp 1660 1661
all 1662
all 1663
= 591 534
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 532 1669
imp 1670 89
= 591 689
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 688 1676
imp 1677 89
imp 1678 104
imp 1671 1679
all 1680
all 1681
all 1682
spec 702 17 999
spec 1683 5 1684
spec 1664 633 1685
spec 1648 112 1686
spec 1617 193 1687
mp 1586 1688 999
imp 1199 1574
= 7 1561
imp 1691 89
all 1692
imp 1693 89
+ 1566 5
= 112 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 1202 1702
imp 1703 89
imp 1690 1704
= 1587 635
imp 1706 89
all 1707
imp 1708 89
+ 845 1
= 1710 845
imp 1711 89
all 1712
imp 1713 89
* 845 112
s 1715
= 7 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 5
= 127 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
= 253 1590
imp 1730 89
all 1731
imp 1732 89
+ 1595 6
= 127 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
imp 1281 1741
imp 1284 1615
imp 1743 89
imp 1742 1744
imp 1745 89
imp 1729 1746
imp 1714 1747
imp 1019 1403
all 1749
spec 1750 127 999
spec 1748 1 1751
spec 92 633 999
mp 1709 1752 1753
mp 1228 1754 999
mp 1690 999 999
intro 1756
intro 1757
mp 1705 1755 1758
intro 1759
dne 1760
mp 1199 1761 999
mp 1574 1689 1762
intro 1763
mp 1201 999 1764
spec 1617 1 1687
mp 1586 1766 999
mp 1703 999 999
intro 1768
intro 1769
mp 1705 1755 1770
intro 1771
dne 1772
mp 1202 1773 999
mp 1702 1767 1774
intro 1775
mp 1204 1765 1776
intro 1777
mp 1207 1559 1778
intro 1779
mp 1210 1296 1780
intro 1781
mp 1295 999 1782
intro 1783
gen 1784
mp 1230 1244 1785
intro 1786
dne 1787
intro 1788
mp 868 999 999
intro 1790
intro 1791
mp 870 999 1792
intro 1793
dne 1794
mp 868 1789 1795
intro 1796
mp 852 999 999
intro 1798
intro 1799
mp 870 999 1800
intro 1801
dne 1802
mp 852 1797 1803
intro 1804
mp 871 999 999
intro 1806
intro 1807
mp 873 999 1808
intro 1809
dne 1810
mp 871 1805 1811
intro 1812
mp 231 999 999
intro 1814
intro 1815
mp 873 999 1816
intro 1817
dne 1818
mp 231 1813 1819
intro 1820
mp 874 1821 999
mp 1213 999 1822
intro 1823
gen 1824
mp 876 999 1825
intro 1826
dne 1827
mp 1164 999 1828
intro 1829
gen 1830
mp 879 999 1831
intro 1832
dne 1833
intro 1834
gen 1835
gen 1836
mp 994 1152 1837
intro 1838
= 5 0
= 17 0
= 634 1357
imp 1842 89
all 1843
imp 1844 89
+ 1362 127
= 112 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
= 7 1357
imp 1854 89
all 1855
imp 1856 89
+ 1362 5
= 112 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 1865 1203
imp 1853 1866
* 51 112
s 1868
= 169 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 17
= 127 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
= 7 1869
imp 1883 89
all 1884
imp 1885 89
+ 1874 5
= 127 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 104
imp 1882 1895
all 1896
= 584 534
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 532 1902
imp 1903 89
= 584 689
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 688 1909
imp 1910 89
imp 1911 104
imp 1904 1912
all 1913
all 1914
all 1915
spec 702 5 999
spec 1916 1 1917
spec 700 0 1918
spec 1897 17 1919
spec 1867 0 1920
mp 930 1921 999
mp 231 1922 999
intro 1923
mp 930 999 999
intro 1925
intro 1926
mp 932 999 1927
intro 1928
dne 1929
mp 930 1924 1930
intro 1931
mp 291 999 999
intro 1933
intro 1934
mp 932 999 1935
intro 1936
dne 1937
mp 291 1932 1938
intro 1939
mp 933 999 999
intro 1941
intro 1942
mp 935 999 1943
intro 1944
dne 1945
mp 933 1940 1946
intro 1947
mp 935 999 1816
intro 1949
dne 1950
mp 231 1948 1951
intro 1952
mp 936 1953 999
mp 1841 999 1954
intro 1955
gen 1956
mp 938 999 1957
intro 1958
dne 1959
mp 1840 999 1960
intro 1961
gen 1962
mp 941 999 1963
intro 1964
dne 1965
intro 1966
gen 1967
mp 944 1839 1968
intro 1969
imp 880 89
all 1971
imp 1972 89
imp 917 1973
all 1974
imp 942 89
all 1976
imp 1977 89
ind 917
spec 1976 0 999
mp 303 1980 999
intro 1981
mp 1978 1979 1982
imp 1050 89
all 1984
imp 1985 89
spec 1984 1 999
imp 981 1050
imp 978 1988
spec 883 5 999
spec 1989 1 1990
mp 844 1991 999
mp 271 1992 999
mp 880 1987 1993
intro 1994
mp 1986 999 1995
intro 1996
spec 1984 193 999
= 886 1025
imp 1999 89
all 2000
imp 2001 89
+ 1030 370
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1022 2011
imp 2012 89
imp 2013 89
imp 231 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 979 2022
imp 978 2023
spec 913 5 999
spec 2024 1 2025
mp 844 2026 999
mp 251 2027 999
mp 910 1998 2028
intro 2029
mp 1986 999 2030
intro 2031
mp 271 1997 2032
intro 2033
dne 2034
mp 1986 999 2035
intro 2036
gen 2037
mp 916 999 2038
intro 2039
dne 2040
intro 2041
gen 2042
mp 1975 1983 2043
mp 918 1970 2044
intro 2045
+ 853 1
= 2047 1025
imp 2048 89
all 2049
imp 2050 89
+ 1030 633
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 1022 2060
imp 2061 89
imp 2062 89
imp 231 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 169 1253
imp 2072 89
all 2073
imp 2074 89
imp 2075 288
all 2076
all 2077
+ 1023 1
* 1588 5
s 2080
= 2079 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 635
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2078 2095
imp 2096 89
imp 2097 89
imp 231 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
= 7 453
imp 2107 89
all 2108
imp 2109 89
* 1 453
+ 2111 5
= 584 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
imp 2119 250
imp 2075 2120
all 2121
all 2122
imp 2123 89
imp 2094 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
* 1618 5
s 2132
= 737 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 112
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 600 250
imp 1469 2147
all 2148
all 2149
imp 2150 89
imp 2146 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 795 764
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 761 2164
imp 2165 89
imp 2166 250
imp 755 2167
all 2168
all 2169
imp 2170 89
imp 751 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
all 2179
all 2180
spec 787 5 999
spec 2181 1 2182
spec 785 370 2183
spec 2159 168 2184
imp 1469 288
all 2186
all 2187
+ 1588 1
= 2189 2133
imp 2190 89
all 2191
imp 2192 89
+ 2138 845
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 2201 89
imp 2188 2202
imp 2203 89
imp 2204 89
imp 231 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
s 1245
= 169 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 288
all 2219
all 2220
+ 1618 1
s 1253
* 2223 5
s 2224
= 2222 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 1015
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
imp 2221 2239
imp 2240 89
imp 2241 89
imp 231 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 1281 2094
= 1587 2081
imp 2252 89
all 2253
imp 2254 89
+ 2086 436
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 1284 2263
imp 2264 89
imp 2251 2265
imp 2266 89
= 112 224
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 222 2272
imp 2273 89
= 436 262
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 260 2279
imp 2280 89
imp 251 2281
= 436 276
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 275 2287
imp 2288 89
imp 271 2289
imp 2290 89
imp 2282 2291
imp 2292 89
imp 1237 2293
imp 1469 2294
all 2295
all 2296
= 112 2194
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2193 2302
imp 2303 89
imp 2304 89
imp 2297 2305
imp 2306 89
imp 2307 89
imp 2274 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
spec 2248 5 999
spec 2311 1 999
= 216 1869
imp 2316 89
all 2317
imp 2318 89
+ 1874 0
= 127 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
= 216 845
imp 2328 89
all 2329
imp 2330 89
= 216 1015
imp 2332 89
all 2333
imp 2334 89
* 51 127
s 2336
= 7 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 5
= 436 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2350 1865
imp 2335 2351
spec 2122 0 999
spec 2352 0 2353
spec 307 436 999
mp 2331 2354 2355
mp 2327 2356 999
mp 231 999 2357
= 5 591
imp 2359 89
* 254 436
s 2361
= 253 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 6
= 584 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
+ 254 1
= 2376 1253
imp 2377 89
all 2378
imp 2379 89
= 886 1465
imp 2381 89
all 2382
imp 2383 89
* 885 584
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 5
= 591 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
* 885 127
s 2400
= 7 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 5
= 436 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2399 2414
imp 2384 2415
imp 771 2119
imp 2218 2417
all 2418
spec 2419 6 999
spec 2416 193 2420
= 886 6
imp 2422 89
all 2423
imp 2424 89
imp 1524 2425
spec 175 6 999
spec 2426 591 2427
mp 1054 2428 999
mp 2380 2421 2429
imp 251 2375
= 7 2362
imp 2432 89
all 2433
imp 2434 89
+ 2367 5
= 584 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 271 2443
imp 2444 89
imp 2431 2445
= 737 795
imp 2447 89
all 2448
imp 2449 89
* 370 584
s 2451
= 7 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 5
= 591 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
= 253 2386
imp 2466 89
all 2467
imp 2468 89
+ 2391 6
= 591 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 979 2477
imp 981 2399
imp 2479 89
imp 2478 2480
imp 2481 89
imp 2465 2482
imp 2450 2483
* 254 591
s 2485
= 253 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 6
= 762 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 251 2499
= 7 2486
imp 2501 89
all 2502
imp 2503 89
+ 2491 5
= 762 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 271 2512
imp 2513 89
imp 2500 2514
imp 2515 89
imp 771 2516
imp 1249 2517
all 2518
spec 2519 5 999
spec 2484 1 2520
mp 1054 2521 999
all 2419
v n11
s 2524
= 169 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 805
all 2530
all 2531
= 737 1465
imp 2533 89
all 2534
imp 2535 89
imp 696 2465
imp 2536 2537
imp 2532 2538
v n12
s 2540
= 169 2541
imp 2542 89
all 2543
imp 2544 89
* 168 795
s 2546
= 7 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 5
= 1245 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 771
imp 2545 2561
all 2562
all 2563
imp 2119 771
imp 2218 2565
imp 2564 2566
all 2567
* 168 1245
s 2569
= 7 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 5
= 2524 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
imp 2583 804
imp 583 2584
all 2585
all 2586
imp 600 804
imp 812 2588
imp 2587 2589
all 2590
all 2591
* 168 2524
s 2593
= 7 2594
imp 2595 89
all 2596
imp 2597 89
* 1 2594
+ 2599 5
= 2540 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2598 2605
imp 2606 89
= 1245 593
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 590 2612
imp 2613 89
imp 2607 2614
imp 583 2615
all 2616
all 2617
= 762 715
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 713 2623
imp 2624 89
imp 2625 2560
imp 812 2626
imp 2618 2627
all 2628
all 2629
all 2630
* 168 2540
s 2632
= 7 2633
imp 2634 89
all 2635
imp 2636 89
v n13
* 1 2633
+ 2639 5
= 2638 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 600
imp 583 2648
all 2649
all 2650
imp 819 2583
imp 812 2652
imp 2651 2653
all 2654
all 2655
all 2656
all 2657
v n14
= 2659 797
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 794 2664
imp 2665 89
imp 2666 600
imp 583 2667
all 2668
all 2669
= 2540 593
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 590 2675
imp 2676 89
imp 819 2677
imp 812 2678
imp 2670 2679
all 2680
all 2681
all 2682
all 2683
all 2684
spec 828 436 999
spec 2685 127 2686
spec 2658 112 2687
spec 2631 17 2688
spec 2592 1015 2689
spec 2568 5 2690
spec 2539 1 2691
mp 2523 2692 999
mp 2075 2693 999
mp 250 2694 999
mp 2119 2522 2695
mp 2431 999 999
intro 2697
intro 2698
mp 2446 2696 2699
intro 2700
dne 2701
mp 251 2702 999
mp 2375 2430 2703
intro 2704
mp 270 999 2705
spec 2416 1 2420
mp 2380 2707 2429
mp 2444 999 999
intro 2709
intro 2710
mp 2446 2696 2711
intro 2712
dne 2713
mp 271 2714 999
mp 2443 2708 2715
intro 2716
mp 284 2706 2717
intro 2718
intro 2719
= 25 762
imp 2721 89
all 2722
imp 2723 89
imp 1103 89
imp 2725 1524
imp 121 2726
spec 210 5 999
spec 2727 591 2728
= 737 6
imp 2730 89
all 2731
imp 2732 89
imp 2733 121
spec 339 5 999
spec 2734 591 2735
mp 2075 2736 999
mp 2724 2729 2737
mp 2360 2738 999
mp 1054 2720 2739
mp 287 999 2740
intro 2741
= 1 1
* 252 127
s 2744
= 2376 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 168
= 436 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2743 2758
imp 2743 89
= 169 2745
imp 2761 89
all 2762
imp 2763 89
+ 2750 17
= 436 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2760 2772
imp 2773 89
imp 2759 2774
imp 2775 89
= 1 17
refl 5
law 2778
subst 2777 5 591 999 2779
= 762 762
s 1465
* 2782 127
s 2783
= 253 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 6
= 436 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2781 2797
imp 2781 89
= 7 2784
imp 2800 89
all 2801
imp 2802 89
+ 2789 5
= 436 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2799 2811
imp 2812 89
imp 2798 2813
imp 2814 89
* 1253 112
s 2816
= 7 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 5
= 127 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
+ 1015 1
= 2831 2817
imp 2832 89
all 2833
imp 2834 89
+ 2822 591
= 127 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
+ 1253 1
* 1465 127
s 2845
= 2844 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 762
= 436 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
= 7 2846
imp 2860 89
all 2861
imp 2862 89
+ 2851 5
= 436 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
= 591 1
imp 2871 2872
imp 2859 2873
* 2214 436
s 2875
= 169 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 17
= 584 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 7 2876
imp 2890 89
all 2891
imp 2892 89
+ 2881 5
= 584 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 104
imp 2889 2902
all 2903
= 169 2452
imp 2905 89
all 2906
imp 2907 89
+ 2457 17
= 591 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 2465 104
imp 2916 2917
all 2918
all 2919
= 762 534
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 532 2925
imp 2926 89
= 762 689
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 688 2932
imp 2933 89
imp 2934 104
imp 2927 2935
all 2936
all 2937
all 2938
spec 702 112 999
spec 2939 17 2940
spec 2920 591 2941
spec 2904 584 2942
spec 2874 1 2943
* 1253 436
s 2945
= 2831 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 591
= 584 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
= 2844 1253
imp 2960 89
all 2961
imp 2962 89
+ 1465 1
= 2964 1465
imp 2965 89
all 2966
imp 2967 89
* 1465 584
s 2969
= 7 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 5
= 591 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 2871
imp 2968 2984
spec 2419 591 999
spec 2985 584 2986
spec 92 1015 999
mp 2963 2987 2988
mp 2959 2989 999
mp 2843 2944 2990
= 169 497
imp 2992 89
all 2993
imp 2994 89
* 1 497
+ 2996 17
= 436 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
subst 3004 5 591 999 999
mp 2830 2991 3005
subst 2815 584 1 3006 999
subst 2776 591 5 2780 3007
mp 287 999 3008
intro 3009
mp 2360 2742 3010
intro 3011
dne 3012
intro 3013
intro 3014
gen 3015
gen 3016
mp 2078 999 3017
mp 2094 3018 999
intro 3019
mp 2097 2358 3020
intro 3021
mp 2100 2315 3022
intro 3023
mp 2313 2314 3024
intro 3025
intro 3026
intro 999
mp 2251 999 3028
mp 1281 999 999
intro 3030
dne 3031
intro 3032
mp 2264 3029 3033
intro 3034
mp 2267 3027 3035
intro 3036
mp 2123 999 999
intro 3038
intro 3039
mp 2125 999 3040
intro 3041
dne 3042
mp 2123 3037 3043
intro 3044
mp 2094 999 999
intro 3046
intro 3047
mp 2125 999 3048
intro 3049
dne 3050
mp 2094 3045 3051
intro 3052
mp 2126 3053 999
mp 2250 999 3054
intro 3055
gen 3056
mp 2128 999 3057
intro 3058
dne 3059
mp 2213 999 3060
intro 3061
gen 3062
mp 2131 2185 3063
intro 3064
dne 3065
intro 3066
mp 751 999 999
intro 3068
intro 3069
mp 834 999 3070
intro 3071
dne 3072
mp 751 3067 3073
intro 3074
mp 832 999 999
intro 3076
intro 3077
mp 834 999 3078
intro 3079
dne 3080
mp 832 3075 3081
intro 3082
mp 835 999 999
intro 3084
intro 3085
mp 837 999 3086
intro 3087
dne 3088
mp 835 3083 3089
intro 3090
mp 837 999 1816
intro 3092
dne 3093
mp 231 3091 3094
intro 3095
mp 838 3096 999
mp 2106 999 3097
intro 3098
gen 3099
mp 840 999 3100
intro 3101
dne 3102
mp 2071 999 3103
intro 3104
gen 3105
mp 843 999 3106
intro 3107
dne 3108
intro 3109
intro 3110
gen 3111
gen 3112
mp 914 2046 3113
intro 3114
= 634 1025
imp 3116 89
all 3117
imp 3118 89
+ 1030 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 1022 3128
imp 3129 89
imp 3130 89
imp 231 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 2263 89
imp 2078 3140
imp 3141 89
imp 3142 89
imp 231 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 2263 2124
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
spec 2159 17 2184
= 1710 2133
imp 3160 89
all 3161
imp 3162 89
+ 2138 584
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 2188 3172
imp 3173 89
imp 3174 89
imp 231 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
= 2831 2225
imp 3184 89
all 3185
imp 3186 89
+ 2230 591
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 89
imp 2221 3196
imp 3197 89
imp 3198 89
imp 231 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 112 3164
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3163 3212
imp 3213 89
imp 3214 89
imp 2297 3215
imp 3216 89
imp 3217 89
imp 2274 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
spec 3205 5 999
spec 3221 1 999
mp 2263 3018 999
intro 3226
mp 3142 2358 3227
intro 3228
mp 3145 3225 3229
intro 3230
mp 3223 3224 3231
intro 3232
intro 3233
mp 2251 999 3033
mp 2264 3235 3028
intro 3236
mp 2267 3234 3237
intro 3238
mp 3152 999 3040
intro 3240
dne 3241
mp 2123 3239 3242
intro 3243
mp 2263 999 999
intro 3245
intro 3246
mp 3152 999 3247
intro 3248
dne 3249
mp 2263 3244 3250
intro 3251
mp 3153 3252 999
mp 3207 999 3253
intro 3254
gen 3255
mp 3155 999 3256
intro 3257
dne 3258
mp 3183 999 3259
intro 3260
gen 3261
mp 3158 3159 3262
intro 3263
dne 3264
intro 3265
mp 751 3266 3073
intro 3267
mp 832 3268 3081
intro 3269
mp 835 3270 3089
intro 3271
mp 231 3272 3094
intro 3273
mp 838 3274 999
mp 3151 999 3275
intro 3276
gen 3277
mp 840 999 3278
intro 3279
dne 3280
mp 3139 999 3281
intro 3282
gen 3283
mp 843 999 3284
intro 3285
dne 3286
intro 3287
intro 3288
gen 3289
gen 3290
mp 884 3115 3291
intro 3292
* 370 591
s 3294
= 7 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 5
= 762 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
all 3309
imp 804 89
all 3311
imp 3312 89
= 1245 243
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 241 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
all 3323
spec 407 584 999
spec 3324 436 3325
spec 3313 5 3326
= 169 3295
imp 3328 89
all 3329
imp 3330 89
+ 3300 17
= 762 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
* 633 762
s 3340
= 7 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 5
= 795 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
* 633 584
s 3355
= 169 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 17
= 591 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
= 7 3356
imp 3370 89
all 3371
imp 3372 89
+ 3361 5
= 591 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3373 3379
imp 3380 89
imp 3381 104
imp 3369 3382
* 635 591
s 3384
= 169 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 17
= 762 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
= 7 3385
imp 3399 89
all 3400
imp 3401 89
+ 3390 5
= 762 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 104
imp 3398 3411
all 3412
* 370 762
s 3414
= 169 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 17
= 795 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
= 7 3415
imp 3429 89
all 3430
imp 3431 89
+ 3420 5
= 795 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
imp 3440 104
imp 3428 3441
all 3442
all 3443
= 1245 534
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 532 3449
imp 3450 89
= 1245 689
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 688 3456
imp 3457 89
imp 3458 104
imp 3451 3459
all 3460
all 3461
all 3462
spec 702 436 999
spec 3463 127 3464
spec 3444 17 3465
spec 3413 1 3466
spec 3383 5 3467
= 737 127
imp 3469 89
all 3470
imp 3471 89
= 634 436
imp 3473 89
all 3474
imp 3475 89
imp 3354 3381
imp 3476 3477
imp 755 2561
all 3479
spec 3480 17 999
spec 3478 1 3481
mp 3472 3482 999
mp 3308 3483 999
mp 1430 3468 3484
mp 1660 3485 999
subst 3354 1 5 3486 999
mp 3339 999 3487
intro 3488
gen 3489
mp 3310 3327 3490
intro 3491
dne 3492
intro 3493
intro 3494
intro 3495
gen 3496
gen 3497
gen 3498
gen 3499
gen 3500
gen 3501
gen 3502
mp 829 3293 3503
intro 3504
imp 435 355
imp 316 3506
all 3507
+ 436 17
+ 3509 1
= 3510 5
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 89
imp 316 3518
imp 3519 89
imp 3520 89
all 3521
+ 584 112
+ 3523 1
= 3524 5
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 358 3529
imp 3530 89
imp 3531 89
imp 316 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
spec 368 113 999
spec 3537 5 3538
= 634 953
imp 3540 89
all 3541
imp 3542 89
+ 958 127
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3543 3549
imp 3550 89
imp 804 250
imp 948 3552
all 3553
all 3554
imp 3555 89
imp 3551 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 771 722
imp 755 3565
all 3566
all 3567
imp 3568 89
all 3569
+ 436 1
= 3571 5
imp 3572 89
all 3573
imp 3574 89
= 8 436
imp 3576 89
all 3577
imp 3578 89
imp 3579 355
imp 316 3580
all 3581
+ 584 1
= 3583 5
imp 3584 89
all 3585
imp 3586 89
imp 804 722
imp 948 3588
all 3589
all 3590
imp 3591 89
all 3592
imp 3593 89
imp 3587 3594
imp 3582 3595
imp 316 3596
= 1507 5
imp 3598 89
all 3599
imp 3600 89
imp 2560 722
imp 583 3602
all 3603
all 3604
imp 3605 89
all 3606
imp 3607 89
imp 3601 3608
imp 358 3609
imp 316 3610
all 3611
= 2524 593
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 590 3617
imp 3618 89
imp 3619 722
imp 583 3620
all 3621
all 3622
imp 3623 89
all 3624
imp 3625 89
imp 1520 3626
imp 358 3627
imp 316 3628
all 3629
all 3630
spec 735 127 999
spec 3631 112 3632
spec 3612 17 3633
spec 3597 1 3634
mp 316 3635 999
mp 3508 3636 999
= 3571 3509
imp 3638 89
all 3639
imp 3640 89
= 3583 3523
imp 3642 89
all 3643
imp 3644 89
imp 3528 3587
imp 3645 3646
= 1507 17
imp 3648 89
all 3649
imp 3650 89
imp 108 3601
imp 3651 3652
all 3653
+ 127 5
spec 125 127 999
spec 3654 3655 3656
spec 3647 1 3657
= 3655 3655
spec 3639 5 999
refl 3655
law 3661
mp 3659 3660 3662
intro 3663
mp 3641 3658 3664
mp 3514 3665 999
mp 3575 3637 3666
= 1587 1059
imp 3668 89
all 3669
imp 3670 89
+ 1064 436
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 2560 250
imp 1054 3680
all 3681
all 3682
imp 3683 89
imp 3679 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
* 635 112
s 3693
= 634 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 127
= 5 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 127 2112
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 2110 3712
imp 3713 89
= 112 2112
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 2110 3719
imp 3720 89
imp 3714 3721
imp 948 3722
all 3723
all 3724
imp 3725 89
imp 3707 3726
imp 3727 89
imp 3728 89
all 3729
imp 3579 488
imp 316 3731
all 3732
= 8 584
imp 3734 89
all 3735
imp 3736 89
imp 3737 569
imp 316 3738
all 3739
* 845 127
s 3741
= 169 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 17
= 5 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
= 436 593
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 590 3760
imp 3761 89
imp 3762 607
imp 1054 3763
all 3764
all 3765
imp 3766 89
imp 3755 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 351 3772
imp 3740 3773
imp 565 3774
imp 351 440
imp 316 3776
all 3777
= 5 1653
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 1652 3783
imp 3784 89
= 584 764
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 761 3790
imp 3791 89
= 112 764
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 761 3797
imp 3798 89
imp 3792 3799
imp 583 3800
all 3801
all 3802
imp 3803 89
imp 3785 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 435 3809
imp 3778 3810
imp 431 3811
all 3812
spec 623 1 999
spec 622 5 3814
spec 3813 112 3815
spec 3775 17 3816
mp 312 3817 999
mp 3733 3818 999
= 3524 17
imp 3820 89
all 3821
imp 3822 89
= 113 3523
imp 3824 89
all 3825
imp 3826 89
+ 591 127
= 128 3828
imp 3829 89
all 3830
imp 3831 89
+ 3828 1
= 3833 5
imp 3834 89
all 3835
imp 3836 89
imp 3837 707
imp 3832 3838
= 3571 17
imp 3840 89
all 3841
imp 3842 89
imp 108 3575
imp 3843 3844
all 3845
spec 125 17 999
spec 3846 3509 3847
spec 3839 5 3848
+ 17 436
= 3850 3509
spec 3825 436 999
+ 1 112
= 113 3853
spec 15 17 999
spec 3854 436 3855
mp 3851 3852 3856
intro 3857
mp 3827 3849 3858
mp 3823 3859 999
mp 117 3819 3860
= 1710 1173
imp 3862 89
all 3863
imp 3864 89
+ 1178 584
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 2583 250
imp 1168 3874
all 3875
all 3876
imp 3877 89
imp 3873 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
spec 3884 1 999
imp 804 3721
imp 948 3888
all 3889
all 3890
imp 3891 89
imp 3707 3892
imp 3893 89
spec 3687 17 999
mp 3707 999 999
= 436 2458
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 2456 3901
imp 3902 89
= 127 2458
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 2456 3908
imp 3909 89
imp 3903 3910
imp 1515 3911
= 436 764
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 761 3917
imp 3918 89
imp 3792 3919
imp 1168 3920
all 3921
spec 3922 5 999
spec 3912 1 3923
mp 948 3924 999
* 370 795
s 3926
= 7 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 5
= 1245 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3940 3903
imp 1515 3941
imp 2583 3792
imp 1168 3943
all 3944
spec 3945 5 999
spec 3942 1 3946
mp 948 3947 999
mp 804 3948 999
mp 3714 3925 3949
intro 3950
intro 3951
gen 3952
gen 3953
mp 3891 3896 3954
intro 3955
mp 3894 3895 3956
intro 3957
mp 3689 3887 3958
intro 3959
intro 3960
mp 3725 999 999
intro 3962
intro 3963
mp 3727 999 3964
intro 3965
dne 3966
mp 3725 3961 3967
intro 3968
intro 3896
intro 3970
mp 3727 999 3971
intro 3972
dne 3973
mp 3707 3969 3974
intro 3975
mp 3728 3976 999
mp 3886 999 3977
intro 3978
gen 3979
mp 3730 3861 3980
intro 3981
dne 3982
mp 3692 999 3983
intro 3984
gen 3985
mp 3570 3667 3986
intro 3987
dne 3988
intro 3989
mp 3514 999 999
intro 3991
intro 3992
mp 3516 999 3993
intro 3994
dne 3995
mp 3514 3990 3996
intro 3997
mp 3508 999 999
intro 3999
intro 4000
mp 3516 999 4001
intro 4002
dne 4003
mp 3508 3998 4004
intro 4005
mp 3517 999 999
intro 4007
intro 4008
mp 3519 999 4009
intro 4010
dne 4011
mp 3517 4006 4012
intro 4013
mp 316 999 999
intro 4015
intro 4016
mp 3519 999 4017
intro 4018
dne 4019
mp 316 4014 4020
intro 4021
mp 3520 4022 999
mp 3564 999 4023
intro 4024
gen 4025
mp 3522 3539 4026
intro 4027
dne 4028
gen 4029
gen 4030
gen 4031
gen 4032
mp 788 3505 4033
intro 4034
= 169 127
imp 4036 89
all 4037
imp 4038 89
imp 771 3721
imp 4039 4040
all 4041
all 4042
imp 4043 89
all 4044
imp 4045 89
imp 351 4046
all 4047
= 25 17
imp 4049 89
all 4050
imp 4051 89
spec 4047 5 999
spec 92 5 999
mp 4052 4053 4054
intro 4055
= 169 633
imp 4057 89
all 4058
imp 4059 89
imp 4060 4040
all 4061
all 4062
imp 4063 89
all 4064
imp 4065 89
imp 495 4066
imp 4047 4067
all 4068
= 2 17
imp 4070 89
all 4071
imp 4072 89
imp 235 723
all 4074
all 4075
imp 4076 89
all 4077
imp 4078 89
imp 4073 4079
ind 4047
= 0 243
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 241 4086
imp 4087 89
imp 2119 4088
imp 235 4089
all 4090
all 4091
spec 4077 0 999
= 169 17
imp 4094 89
all 4095
imp 4096 89
spec 181 5 999
= 737 0
imp 4099 89
all 4100
imp 4101 89
imp 97 1524
imp 4102 4103
spec 1537 0 1538
spec 4104 5 4105
mp 235 4106 999
spec 97 5 999
mp 4073 4107 4108
mp 4097 4098 4109
intro 4110
dne 4111
intro 4112
intro 4113
gen 4114
gen 4115
mp 4092 4093 4116
intro 4117
intro 4118
mp 4080 4081 4119
mp 351 999 999
= 169 635
imp 4122 89
all 4123
imp 4124 89
imp 804 607
imp 4125 4126
all 4127
all 4128
imp 4129 89
all 4130
imp 4131 89
imp 2465 89
all 4133
imp 771 89
all 4135
imp 4136 89
= 795 243
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 241 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
all 4147
spec 407 436 999
spec 4148 127 4149
spec 4137 5 4150
imp 2560 3799
imp 849 4152
all 4153
all 4154
imp 4155 89
all 4156
imp 4157 89
* 633 436
s 4159
= 169 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 17
= 5 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
imp 3919 3799
imp 755 4174
all 4175
all 4176
imp 4177 89
imp 4173 4178
imp 4179 89
imp 4180 89
all 4181
= 216 436
imp 4183 89
all 4184
imp 4185 89
= 59 584
imp 4187 89
all 4188
imp 4189 89
imp 3579 4190
imp 316 4191
all 4192
* 635 584
s 4194
= 169 4195
imp 4196 89
all 4197
imp 4198 89
* 1 4195
+ 4200 17
= 5 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4199 4206
imp 4207 89
= 584 797
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 794 4213
imp 4214 89
= 112 797
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 794 4220
imp 4221 89
imp 4215 4222
imp 948 4223
all 4224
all 4225
imp 4226 89
imp 4208 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 3579 4232
imp 4193 4233
imp 4186 4234
= 216 584
imp 4236 89
all 4237
imp 4238 89
= 59 591
imp 4240 89
all 4241
imp 4242 89
imp 351 4243
imp 316 4244
all 4245
= 5 3332
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 3331 4251
imp 4252 89
= 591 2553
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 2551 4258
imp 4259 89
= 112 2553
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 2551 4265
imp 4266 89
imp 4260 4267
imp 583 4268
all 4269
all 4270
imp 4271 89
imp 4253 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 3737 4277
imp 4246 4278
imp 4239 4279
all 4280
= 762 593
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 590 4286
imp 4287 89
imp 4288 607
imp 583 4289
all 4290
all 4291
imp 4292 89
imp 579 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 351 4298
imp 572 4299
imp 565 4300
all 4301
all 4302
spec 623 5 999
spec 4303 112 4304
spec 4281 17 4305
spec 4235 1 4306
mp 431 4307 999
= 8 591
imp 4309 89
all 4310
imp 4311 89
imp 4312 4190
imp 316 4313
spec 4314 1 999
mp 316 4315 999
= 128 584
imp 4317 89
all 4318
imp 4319 89
= 25 436
imp 4321 89
all 4322
imp 4323 89
imp 3575 108
imp 4324 4325
spec 125 1 999
spec 124 112 4327
spec 4326 436 4328
mp 435 4329 999
mp 4320 4330 999
mp 3737 4316 4331
intro 4332
intro 4333
gen 4334
mp 443 4308 4335
= 1507 127
imp 4337 89
all 4338
imp 4339 89
imp 1520 108
imp 2724 4341
spec 124 584 4327
spec 4342 112 4343
* 633 591
s 4345
= 7 4346
imp 4347 89
all 4348
imp 4349 89
* 1 4346
+ 4351 5
= 762 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
= 8 762
imp 4360 89
all 4361
imp 4362 89
imp 4359 4363
= 8 795
imp 4365 89
all 4366
imp 4367 89
imp 804 4368
all 4369
= 8 1245
imp 4371 89
all 4372
imp 4373 89
imp 3320 4374
all 4375
all 4376
spec 628 584 999
spec 4377 436 4378
spec 4370 17 4379
spec 4364 1 4380
mp 2465 4381 999
mp 4312 4344 4382
mp 4340 4383 999
mp 435 4336 4384
imp 2583 4222
imp 1019 4386
all 4387
all 4388
imp 4389 89
all 4390
imp 4391 89
spec 4390 1 999
= 5 436
imp 4394 89
= 737 591
imp 4396 89
all 4397
imp 4398 89
= 584 3433
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 3432 4404
imp 4405 89
= 127 3433
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 3432 4411
imp 4412 89
imp 4406 4413
imp 4399 4414
= 436 2553
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 2551 4420
imp 4421 89
imp 4260 4422
imp 1054 4423
all 4424
spec 4425 5 999
spec 4415 1 4426
mp 755 4427 999
* 370 1245
s 4429
= 7 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 5
= 2524 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 4406
imp 4399 4444
imp 2607 4260
imp 1054 4446
all 4447
spec 4448 5 999
spec 4445 1 4449
mp 755 4450 999
mp 2560 4451 999
mp 3919 4428 4452
intro 4453
= 25 584
imp 4455 89
all 4456
imp 4457 89
spec 2727 436 2728
spec 2734 436 2735
mp 849 4460 999
mp 4458 4459 4461
mp 4395 4462 999
mp 755 4454 4463
mp 3799 999 4464
intro 4465
* 6 762
s 4467
= 169 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 17
= 127 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
subst 2777 5 436 999 2779
* 845 795
s 4483
= 7 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 5
= 1245 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
* 1015 762
s 4498
= 7 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 5
= 127 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
= 634 4484
imp 4513 89
all 4514
imp 4515 89
+ 4489 127
= 1245 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
* 1015 1245
s 4525
= 1587 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 436
= 2524 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
= 7 4526
imp 4540 89
all 4541
imp 4542 89
+ 4531 5
= 2524 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 1285
imp 4539 4552
* 1253 2524
s 4554
= 169 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 17
= 2540 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
= 7 4555
imp 4569 89
all 4570
imp 4571 89
+ 4560 5
= 2540 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 104
imp 4568 4581
all 4582
* 370 2540
s 4584
= 169 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 17
= 2638 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
= 7 4585
imp 4599 89
all 4600
imp 4601 89
+ 4590 5
= 2638 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 4610 104
imp 4598 4611
all 4612
all 4613
= 2659 534
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 532 4619
imp 4620 89
= 2659 689
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 688 4626
imp 4627 89
imp 4628 104
imp 4621 4629
all 4630
all 4631
all 4632
spec 702 795 999
spec 4633 762 4634
spec 4614 436 4635
spec 4583 112 4636
spec 4553 1 4637
mp 4524 4638 999
mp 4497 4639 999
subst 4512 112 1 4640 999
intro 4641
* 6 1245
s 4643
= 169 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 17
= 2524 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
= 1 584
refl 436
law 4659
subst 4658 436 5 4482 4660
subst 4657 5 436 4661 999
mp 4497 4642 4662
subst 4481 436 5 4482 4663
mp 3799 999 4664
intro 4665
mp 4395 4466 4666
intro 4667
dne 4668
intro 4669
intro 4670
gen 4671
gen 4672
mp 4155 4393 4673
intro 4674
intro 4675
mp 4177 999 999
intro 4677
intro 4678
mp 4179 999 4679
intro 4680
dne 4681
mp 4177 4676 4682
intro 4683
mp 4173 999 999
intro 4685
intro 4686
mp 4179 999 4687
intro 4688
dne 4689
mp 4173 4684 4690
intro 4691
mp 4180 4692 999
mp 4392 999 4693
intro 4694
gen 4695
mp 4182 4385 4696
intro 4697
dne 4698
mp 4158 999 4699
intro 4700
gen 4701
mp 4134 4151 4702
intro 4703
dne 4704
mp 4132 999 4705
intro 4706
gen 4707
mp 4045 4121 4708
intro 4709
dne 4710
intro 4711
= 25 168
imp 4713 89
all 4714
imp 4715 89
imp 186 108
imp 4716 4717
spec 124 193 4327
spec 4718 17 4719
spec 102 1 999
mp 102 4720 4721
mp 495 4722 999
mp 351 4712 4723
intro 4724
intro 4725
gen 4726
mp 4069 4120 4727
mp 4048 4056 4728
intro 4729
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 736 4035 4736
intro 4737
+ 542 5
= 4739 436
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 688 4744
imp 4745 89
+ 542 17
= 4747 436
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 532 4752
imp 4753 89
= 737 4160
imp 4755 89
all 4756
imp 4757 89
* 4160 1
+ 4759 112
= 4760 584
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 7 4160
imp 4768 89
all 4769
imp 4770 89
+ 4759 5
= 4772 584
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 1103
imp 4767 4780
* 4195 1
+ 4782 17
= 4783 591
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4199 4788
imp 4789 89
= 7 4195
imp 4791 89
all 4792
imp 4793 89
+ 4782 5
= 4795 591
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
imp 4802 104
imp 4790 4803
all 4804
= 659 762
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 658 4810
imp 4811 89
= 376 762
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 374 4817
imp 4818 89
imp 4819 104
imp 4812 4820
all 4821
all 4822
spec 678 127 999
spec 4823 236 4824
spec 4805 5 4825
spec 4781 1 4826
+ 4165 5
= 584 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4771 4833
imp 4834 89
imp 4835 4779
* 586 1
+ 4837 5
= 4838 591
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 590 4843
imp 4844 89
imp 600 4845
all 4846
= 762 243
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 241 4852
imp 4853 89
= 390 762
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 241 4859
imp 4860 89
imp 4854 4861
all 4862
all 4863
spec 683 127 999
spec 4864 112 4865
spec 4847 17 4866
spec 4836 5 4867
mp 541 4868 999
mp 4754 4827 4869
spec 4836 1 4867
mp 696 4871 999
mp 4746 4870 4872
intro 4873
intro 4874
gen 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 703 4738 4880
intro 4881
mp 241 999 999
intro 4883
intro 4884
mp 249 999 4885
intro 4886
dne 4887
mp 241 999 4888
mp 247 999 999
intro 4890
intro 4891
mp 249 999 4892
intro 4893
dne 4894
spec 4749 1 999
* 500 5
+ 4897 17
= 4898 1
= 1 436
refl 127
law 4901
subst 4900 127 243 999 4902
= 4898 42
= 542 533
spec 66 237 999
spec 4905 1 4906
refl 390
law 4908
subst 4904 389 242 4907 4909
subst 4899 243 127 4903 4910
mp 391 4896 4911
intro 4912
mp 4751 999 4913
intro 4914
gen 4915
mp 246 4895 4916
intro 4917
dne 4918
mp 394 4889 4919
intro 4920
intro 4921
gen 4922
gen 4923
gen 4924
gen 4925
mp 684 4882 4926
intro 4927
imp 645 89
all 4929
= 112 17
+ 640 17
= 641 4932
+ 1 127
= 4934 3853
= 127 112
imp 4935 4936
+ 1 436
= 4938 13
= 436 5
imp 4939 4940
all 4941
spec 46 112 999
spec 4942 17 4943
spec 4937 640 4944
+ 1214 127
= 4946 1
= 584 1
* 635 1
+ 4949 112
+ 1214 112
= 4950 4951
imp 351 1103
imp 121 4953
spec 214 5 999
spec 4954 1 4955
= 737 635
imp 4957 89
all 4958
imp 4959 89
= 634 845
imp 4961 89
all 4962
imp 4963 89
+ 952 112
= 4965 584
+ 4949 127
= 4967 584
imp 4968 204
imp 4966 4969
imp 4964 4970
= 1587 1015
imp 4972 89
all 4973
imp 4974 89
+ 1058 127
= 4976 591
* 845 1
+ 4978 436
= 4979 591
imp 4980 204
imp 4977 4981
imp 4975 4982
all 4983
= 1710 1253
imp 4985 89
all 4986
imp 4987 89
+ 1172 436
= 4989 762
* 1015 1
+ 4991 17
= 4992 762
imp 4993 204
imp 4990 4994
imp 4988 4995
all 4996
all 4997
= 634 1465
imp 4999 89
all 5000
imp 5001 89
+ 1254 112
= 5003 795
* 1253 1
+ 5005 17
= 5006 795
imp 5007 204
imp 5004 5008
imp 5002 5009
all 5010
all 5011
all 5012
= 641 1245
= 644 1245
imp 5015 204
imp 5014 5016
imp 639 5017
all 5018
all 5019
all 5020
all 5021
spec 653 436 999
spec 5022 127 5023
spec 5013 17 5024
spec 4998 112 5025
spec 4984 1 5026
spec 4971 5 5027
mp 4960 5028 999
mp 645 5029 999
mp 642 5030 999
mp 108 4956 5031
= 1587 845
imp 5033 89
all 5034
imp 5035 89
= 4946 584
= 4950 584
imp 5038 351
imp 5037 5039
imp 5036 5040
= 1710 1015
imp 5042 89
all 5043
imp 5044 89
+ 1058 436
= 5046 591
+ 4978 127
= 5048 591
imp 5049 204
imp 5047 5050
imp 5045 5051
all 5052
= 2831 1253
imp 5054 89
all 5055
imp 5056 89
+ 1172 584
= 5058 762
imp 5059 4994
imp 5057 5060
all 5061
all 5062
spec 5013 112 5024
spec 5063 17 5064
spec 5053 5 5065
spec 5041 1 5066
mp 639 5067 999
mp 642 5068 999
mp 645 5069 999
mp 204 5032 5070
subst 2777 5 1 5071 2779
refl 1
law 5073
subst 995 1 5 5072 5074
refl 4932
law 5076
subst 4952 5 1 5075 5077
= 1 4965
refl 644
law 5080
subst 5079 644 436 999 5081
subst 4948 644 4932 5078 5082
subst 4947 436 4932 5083 999
mp 4933 4945 5084
mp 4931 999 5085
intro 5086
gen 5087
mp 4930 999 5088
intro 5089
dne 5090
mp 37 999 5091
intro 5092
gen 5093
mp 662 999 5094
intro 5095
dne 5096
intro 5097
mp 670 999 999
intro 5099
intro 5100
mp 672 999 5101
intro 5102
dne 5103
mp 670 5098 5104
intro 5105
mp 374 999 999
intro 5107
intro 5108
mp 672 999 5109
intro 5110
dne 5111
mp 374 5106 5112
intro 5113
mp 673 5114 999
intro 5115
mp 663 999 999
intro 5117
intro 5118
mp 665 999 5119
intro 5120
dne 5121
mp 663 5116 5122
intro 5123
mp 658 999 999
intro 5125
intro 5126
mp 665 999 5127
intro 5128
dne 5129
mp 658 5124 5130
intro 5131
mp 666 5132 999
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
gen 5138
mp 679 4928 5139
intro 5140
s 4946
+ 5142 1
= 5143 4946
imp 5144 89
all 5145
imp 5146 89
spec 181 641 999
+ 4965 1
= 5149 4946
imp 5150 89
all 5151
imp 5152 89
= 5143 4965
imp 5154 89
all 5155
imp 5156 89
+ 1715 436
s 5158
+ 5159 1
* 845 17
+ 5161 127
= 5160 5162
imp 5163 89
all 5164
imp 5165 89
+ 5162 1
= 5167 5
imp 5168 89
all 5169
imp 5170 89
= 5160 5
imp 5172 89
all 5173
imp 5174 89
imp 5171 5175
imp 5166 5176
* 1015 127
+ 5178 584
s 5179
+ 5180 1
= 5181 17
imp 5182 89
all 5183
imp 5184 89
= 5181 5
imp 5186 89
all 5187
imp 5188 89
imp 108 5189
imp 5185 5190
all 5191
s 641
spec 125 5193 999
spec 5192 644 5194
spec 5177 641 5195
+ 1214 635
+ 5197 1
= 5198 4965
imp 5199 89
all 5200
imp 5201 89
= 5143 5197
imp 5203 89
all 5204
imp 5205 89
+ 1715 845
= 5160 5207
imp 5208 89
all 5209
imp 5210 89
+ 5207 1
= 5212 5
imp 5213 89
all 5214
imp 5215 89
imp 5216 5175
imp 5211 5217
+ 640 633
spec 5192 5219 5194
spec 5218 644 5220
+ 1214 633
+ 5222 1
= 5223 5197
imp 5224 89
all 5225
imp 5226 89
= 5143 5222
imp 5228 89
all 5229
imp 5230 89
+ 1715 635
= 5160 5232
imp 5233 89
all 5234
imp 5235 89
+ 5232 1
= 5237 5
imp 5238 89
all 5239
imp 5240 89
imp 5241 5175
imp 5236 5242
+ 640 370
spec 5192 5244 5194
spec 5243 5219 5245
= 5193 5244
= 5142 1
imp 5248 5175
spec 110 5193 999
spec 5249 5244 5250
= 1 5222
addS 640 112
law 5253
refl 5244
law 5255
subst 5252 5244 5193 5254 5256
mp 5247 5251 5257
mp 5231 5246 5258
+ 1214 1
= 5260 1214
imp 5261 89
all 5262
imp 5263 89
+ 1715 1
= 5265 1715
imp 5266 89
all 5267
imp 5268 89
= 1587 5
imp 5270 89
all 5271
imp 5272 89
+ 1715 5
= 5237 5274
imp 5275 89
all 5276
imp 5277 89
imp 5273 5278
imp 5269 5279
+ 5178 1
= 5281 5178
imp 5282 89
all 5283
imp 5284 89
+ 5178 17
+ 5286 1
+ 5178 5
= 5287 5288
imp 5289 89
all 5290
imp 5291 89
imp 108 5292
imp 5285 5293
all 5294
+ 2945 1
= 5296 112
imp 5297 89
all 5298
imp 5299 89
+ 2945 17
+ 5301 1
= 5302 135
imp 5303 89
all 5304
imp 5305 89
imp 108 5306
imp 5300 5307
all 5308
all 5309
spec 144 640 999
spec 5310 640 5311
spec 5295 370 5312
spec 5280 633 5313
spec 92 640 999
mp 5264 5314 5315
mp 639 5316 999
mp 5227 5259 5317
mp 5206 5221 5318
+ 952 1
= 5320 4965
imp 5321 89
all 5322
imp 5323 89
= 5198 952
imp 5325 89
all 5326
imp 5327 89
= 5212 5161
imp 5329 89
all 5330
imp 5331 89
+ 5161 1
= 5333 5
imp 5334 89
all 5335
imp 5336 89
imp 5337 5216
imp 5332 5338
+ 5178 1015
+ 5340 1
= 5341 17
imp 5342 89
all 5343
imp 5344 89
= 5341 5
imp 5346 89
all 5347
imp 5348 89
imp 108 5349
imp 5345 5350
all 5351
spec 125 5219 999
spec 5352 643 5353
spec 5339 644 5354
* 635 168
+ 5356 1
= 5357 952
imp 5358 89
all 5359
imp 5360 89
= 5198 5356
imp 5362 89
all 5363
imp 5364 89
* 845 370
= 5212 5366
imp 5367 89
all 5368
imp 5369 89
+ 5366 1
= 5371 5
imp 5372 89
all 5373
imp 5374 89
imp 5375 5216
imp 5370 5376
* 633 6
spec 5352 5378 5353
spec 5377 643 5379
= 5219 5378
= 5197 1
imp 5382 5216
spec 110 5219 999
spec 5383 5378 5384
= 1 5356
mulS 633 5
law 5387
refl 5378
law 5389
subst 5386 5378 5219 5388 5390
mp 5381 5385 5391
mp 5365 5380 5392
= 5371 1058
imp 5394 89
all 5395
imp 5396 89
imp 1524 5397
imp 1714 5398
= 2831 1015
imp 5400 89
all 5401
imp 5402 89
* 1015 17
+ 5404 1
= 5405 1172
imp 5406 89
all 5407
imp 5408 89
imp 108 5409
imp 5403 5410
all 5411
= 2844 112
imp 5413 89
all 5414
imp 5415 89
* 1253 17
+ 5417 1
= 5418 148
imp 5419 89
all 5420
imp 5421 89
imp 108 5422
imp 5416 5423
all 5424
all 5425
spec 157 633 999
spec 5426 633 5427
spec 5412 6 5428
spec 5399 1 5429
mp 1709 5430 1753
mp 186 5431 999
mp 5361 5393 5432
mp 5328 5355 5433
= 644 644
spec 5322 17 999
mp 5435 5436 5081
intro 5437
mp 5324 5434 5438
mp 5202 5319 5439
mp 5157 5196 5440
= 644 641
= 4965 1
imp 5443 5171
spec 110 644 999
spec 5444 641 5445
= 1 4946
refl 641
law 5448
subst 5447 641 436 999 5449
subst 5443 436 641 5450 999
mp 5442 5446 5451
mp 5153 5441 5452
mp 5147 5148 5453
intro 5454
imp 204 89
spec 631 1 999
spec 630 5 5457
mp 5456 5458 999
mp 186 5455 5459
intro 5460
dne 5461
intro 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
gen 5469
gen 5470
mp 654 5141 5471
intro 5472
imp 995 89
spec 210 1 999
spec 209 5 5475
imp 359 351
spec 206 5 999
spec 5477 1 5478
mp 200 5479 999
mp 204 5476 5480
imp 1103 121
spec 110 5 999
spec 5482 1 5483
subst 995 1 5 999 5074
mp 104 5484 5485
mp 108 999 5486
intro 5487
mp 5474 5481 5488
intro 5489
gen 5490
gen 5491
mp 632 5473 5492
intro 5493
+ 5 242
= 5495 127
spec 4322 242 999
* 5 500
+ 17 5498
= 5499 1
= 25 42
spec 15 5 999
spec 5501 242 5502
subst 5500 243 127 4903 5503
mp 5496 5497 5504
intro 5505
mp 4324 999 5506
intro 5507
gen 5508
mp 246 4895 5509
intro 5510
dne 5511
intro 5512
gen 5513
gen 5514
gen 5515
gen 5516
mp 629 5494 5517
intro 5518
= 7 127
imp 5520 89
all 5521
imp 5522 89
* 6 436
s 5524
* 5525 1
* 4160 17
s 5527
= 5526 5528
imp 5529 89
all 5530
imp 5531 89
imp 5523 5532
all 5533
imp 5534 89
all 5535
imp 204 440
imp 316 5537
all 5538
* 6 584
s 5540
* 5541 1
* 2452 17
s 5543
= 5542 5544
imp 5545 89
all 5546
imp 5547 89
imp 495 5548
all 5549
imp 5550 89
all 5551
imp 5552 89
imp 5539 5553
imp 431 5554
spec 514 17 999
spec 5555 5 5556
mp 565 5557 999
mp 572 5558 999
+ 4165 112
= 5 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 4758 5565
imp 5566 89
imp 771 3799
imp 755 5568
all 5569
all 5570
imp 5571 89
imp 5567 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
s 4897
* 499 436
+ 5579 17
* 5578 5580
+ 436 5581
= 5582 534
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 532 5587
imp 5588 89
* 4195 112
s 5590
* 4194 591
+ 5592 127
* 5591 5593
+ 591 5594
= 5595 593
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 590 5600
imp 5601 89
imp 600 5602
imp 583 5603
all 5604
all 5605
imp 5606 89
imp 5589 5607
imp 5608 89
s 389
* 236 127
+ 5611 5
* 5610 5612
+ 127 5613
spec 5575 5614 999
= 25 499
imp 5616 89
all 5617
imp 5618 89
imp 121 2733
spec 175 5 999
spec 5620 236 5621
= 128 499
imp 5623 89
all 5624
imp 5625 89
= 25 127
imp 5627 89
all 5628
imp 5629 89
= 113 436
imp 5631 89
all 5632
imp 5633 89
imp 3575 121
imp 5634 5635
= 128 17
imp 5637 89
all 5638
imp 5639 89
imp 108 707
imp 5640 5641
all 5642
spec 125 5 999
spec 5643 112 5644
spec 5636 236 5645
mp 5630 5646 999
+ 2336 1
= 5648 499
imp 5649 89
all 5650
imp 5651 89
= 128 2336
imp 5653 89
all 5654
imp 5655 89
* 51 436
= 3571 5657
imp 5658 89
all 5659
imp 5660 89
+ 5657 1
= 5662 5
imp 5663 89
all 5664
imp 5665 89
imp 5666 3575
imp 5661 5667
= 3583 17
imp 5669 89
all 5670
imp 5671 89
imp 108 3587
imp 5672 5673
all 5674
spec 125 112 999
spec 5675 1868 5676
spec 5668 236 5677
= 112 1868
imp 1285 3575
spec 110 112 999
spec 5680 1868 5681
= 1 2336
spec 56 112 999
refl 1868
law 5685
subst 5683 1868 112 5684 5686
mp 5679 5682 5687
mp 5656 5678 5688
= 128 127
imp 5690 89
all 5691
imp 5692 89
= 216 370
imp 5694 89
all 5695
imp 5696 89
= 216 633
imp 5698 89
all 5699
imp 5700 89
= 5662 640
imp 5702 89
all 5703
imp 5704 89
imp 3575 5705
imp 5701 5706
= 216 635
imp 5708 89
all 5709
imp 5710 89
+ 1356 1
= 5712 952
imp 5713 89
all 5714
imp 5715 89
imp 108 5716
imp 5711 5717
all 5718
= 5712 148
imp 5720 89
all 5721
imp 5722 89
imp 108 5723
imp 565 5724
all 5725
all 5726
spec 157 51 999
spec 5727 168 5728
spec 5719 112 5729
spec 5707 112 5730
spec 307 17 999
mp 5697 5731 5732
spec 92 112 999
mp 5693 5733 5734
mp 5652 5689 5735
mp 5626 5647 5736
mp 5619 5622 5737
mp 532 999 5738
* 1 5612
+ 5740 127
* 5741 237
+ 5742 5
= 5614 5743
spec 5584 5741 999
s 542
* 5746 5580
+ 436 5747
* 1 5580
+ 5749 436
* 5750 500
+ 5751 17
= 5748 5752
s 4759
* 4159 584
+ 5755 5
* 5754 5756
+ 584 5757
* 1 5756
+ 5759 584
* 5760 4160
+ 5761 5
= 5758 5762
all 5763
s 4782
* 4194 17
+ 5766 5
* 5765 5767
+ 17 5768
* 1 5767
+ 5770 17
* 5771 4195
+ 5772 5
= 5769 5773
all 5774
all 5775
spec 527 236 999
spec 5776 127 5777
spec 5764 5 5778
spec 5753 1 5779
mp 5744 5745 5780
intro 5781
mp 5586 5739 5782
intro 5783
mp 5589 999 5784
= 4837 5594
imp 5786 89
all 5787
imp 5788 89
* 3295 1
= 5790 5
imp 5791 89
all 5792
imp 5793 89
+ 762 5
= 5795 3332
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 3331 5800
imp 5801 89
imp 5794 5802
imp 3339 5803
+ 5755 112
* 5528 5805
= 169 3341
imp 5807 89
all 5808
imp 5809 89
+ 3346 17
= 795 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
* 3341 1
= 5819 5
imp 5820 89
all 5821
imp 5822 89
+ 795 5
= 5824 5811
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5810 5829
imp 5830 89
imp 5823 5831
imp 5818 5832
all 5833
= 169 3927
imp 5835 89
all 5836
imp 5837 89
+ 3932 17
= 1245 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
* 3927 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
+ 1245 5
= 5852 5839
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5838 5857
imp 5858 89
imp 5851 5859
imp 5846 5860
all 5861
all 5862
= 2524 534
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 532 5868
imp 5869 89
+ 2524 5
= 5871 534
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 532 5876
imp 5877 89
imp 546 5878
imp 5870 5879
all 5880
all 5881
all 5882
spec 560 584 999
spec 5883 436 5884
spec 5863 5 5885
spec 5834 1 5886
spec 5804 5806 5887
mp 600 5888 999
= 4837 5591
imp 5890 89
all 5891
imp 5892 89
* 845 591
s 5894
* 5895 127
s 5896
= 5790 5897
imp 5898 89
all 5899
imp 5900 89
* 5897 5
= 5790 5902
imp 5903 89
all 5904
imp 5905 89
imp 5901 5906
= 5819 17
imp 5908 89
all 5909
imp 5910 89
= 5819 69
imp 5912 89
all 5913
imp 5914 89
imp 5911 5915
all 5916
spec 336 5525 999
spec 5917 5528 5918
spec 5907 5805 5919
= 7 584
imp 5921 89
all 5922
imp 5923 89
* 6 591
s 5925
* 5926 1
= 5927 5897
imp 5928 89
all 5929
imp 5930 89
imp 5924 5931
spec 5932 5 999
mp 583 5933 999
mp 5893 5920 5934
mp 5789 5889 5935
intro 5936
intro 5937
gen 5938
gen 5939
mp 5606 5785 5940
intro 5941
mp 5609 5615 5942
intro 5943
mp 5577 999 5944
intro 5945
gen 5946
mp 5536 5559 5947
intro 5948
dne 5949
intro 5950
intro 5951
intro 5952
gen 5953
gen 5954
gen 5955
gen 5956
mp 624 5519 5957
intro 5958
mp 532 999 999
intro 5960
intro 5961
mp 540 999 5962
intro 5963
dne 5964
mp 532 999 5965
mp 538 999 999
intro 5967
intro 5968
mp 540 999 5969
intro 5970
dne 5971
+ 584 17
= 5973 5560
imp 5974 89
all 5975
imp 5976 89
= 4759 17
imp 5978 89
all 5979
+ 591 112
+ 4200 127
= 5981 5982
imp 5983 89
all 5984
imp 5985 89
* 8 4160
+ 5987 112
= 5973 5988
spec 5984 8 999
* 18 4195
+ 5991 127
= 3853 5992
* 5 4160
+ 5994 112
= 1 591
refl 584
law 5997
subst 5996 584 5995 999 5998
* 17 4195
+ 6000 127
+ 6001 1
= 6002 5992
* 4195 5
= 1 6004
refl 4759
law 6006
subst 6005 4759 17 999 6007
subst 1105 17 4759 6008 1119
+ 6001 6004
= 6010 1
* 127 436
* 1 6012
* 1 436
* 5 6012
* 5 436
+ 6016 112
+ 6015 6017
+ 5 6018
+ 6014 6019
+ 6013 6020
+ 1 6021
= 1 5992
= 5992 1
+ 6015 6016
+ 5 6025
+ 6014 6026
+ 6013 6027
+ 1 6028
+ 6029 112
* 436 584
* 5 6031
* 5 584
* 17 6031
* 17 584
+ 6034 6035
+ 17 6036
+ 6033 6037
+ 6032 6038
+ 5 6039
+ 6040 127
= 6041 1
+ 6028 112
+ 1 6043
+ 6039 127
+ 5 6045
= 6046 8
= 6045 1
+ 6027 112
+ 6013 6049
+ 6038 127
+ 6032 6051
+ 6032 1
= 6052 6053
= 6051 1
+ 6026 112
+ 6014 6056
+ 6037 127
+ 6033 6058
+ 6033 1
= 6059 6060
= 6058 1
+ 6025 112
+ 5 6063
+ 6036 127
+ 17 6065
= 6066 25
+ 6036 1
+ 6035 1
+ 6034 6069
= 6068 6070
* 584 591
* 112 6072
+ 6073 5
+ 6074 1
+ 6073 8
= 6075 6076
all 6077
spec 23 6015 999
spec 6078 6016 6079
spec 6071 112 6080
refl 6064
law 6082
subst 6067 6063 6018 6081 6083
+ 6037 1
+ 17 6068
= 6085 6086
+ 112 8
= 159 6088
all 6089
spec 23 5 999
spec 6090 6025 6091
spec 6087 112 6092
subst 6062 6064 6019 6084 6093
refl 6057
law 6095
subst 6061 6056 6019 6094 6096
+ 6038 1
+ 6033 6085
= 6098 6099
* 17 591
+ 6101 5
+ 6102 1
+ 6101 8
= 6103 6104
all 6105
spec 23 6014 999
spec 6106 6026 6107
spec 6100 112 6108
subst 6055 6057 6020 6097 6109
refl 6050
law 6111
subst 6054 6049 6020 6110 6112
+ 6039 1
+ 6032 6098
= 6114 6115
* 17 6072
+ 6117 5
+ 6118 1
+ 6117 8
= 6119 6120
all 6121
spec 23 6013 999
spec 6122 6027 6123
spec 6116 112 6124
subst 6048 6050 6021 6113 6125
refl 6044
law 6127
subst 6047 6043 6021 6126 6128
+ 6040 1
+ 5 6114
= 6130 6131
spec 23 1 999
spec 22 6028 6133
spec 6132 112 6134
subst 6042 6044 6022 6129 6135
= 5992 4934
= 5991 1
+ 6012 436
+ 51 6139
* 13 6140
+ 5 17
+ 6031 584
+ 51 6143
* 6142 6144
= 6145 1
+ 6013 6014
+ 1 6147
+ 6148 6026
+ 6032 6033
+ 5 6150
+ 6151 6037
= 6152 1
+ 6147 6026
+ 1 6154
+ 6150 6037
+ 5 6156
= 6157 8
+ 6150 1
+ 6032 6060
= 6159 6160
spec 6122 6014 6123
spec 6161 6026 6162
refl 6155
law 6164
subst 6158 6154 6028 6163 6165
+ 6151 1
+ 5 6159
= 6167 6168
spec 22 6147 6133
spec 6169 6026 6170
subst 6153 6155 6029 6166 6171
* 1 6140
* 5 6140
+ 6173 6174
* 5 6144
* 17 6144
+ 6176 6177
= 6178 1
+ 6148 6174
+ 6151 6177
= 6181 6167
= 6177 1
* 5 51
* 5 6139
+ 6184 6185
* 17 51
* 17 6143
+ 6187 6188
= 6189 1
+ 5 6185
+ 17 6188
= 6192 25
+ 6031 1
* 17 6194
+ 6034 70
= 6195 6196
* 112 8
+ 148 325
= 6198 6199
all 6200
spec 74 5 999
spec 6201 6012 6202
spec 6197 436 6203
refl 6191
law 6205
subst 6193 6185 6025 6204 6206
+ 1 6188
= 6189 6208
spec 53 5 999
refl 6186
law 6211
subst 6209 6184 5 6210 6212
subst 6190 6191 6026 6207 6213
* 17 216
+ 6187 70
= 6215 6216
spec 6201 51 6202
spec 6217 6139 6218
subst 6183 6186 6026 6214 6219
refl 6180
law 6221
subst 6182 6174 6026 6220 6222
+ 1 6177
= 6178 6224
= 6176 1
* 1 6139
+ 52 6227
* 5 6143
+ 6184 6229
= 6230 1
+ 1 6227
+ 5 6229
= 6233 8
* 5 6194
+ 6032 59
= 6235 6236
spec 74 1 999
spec 73 6012 6238
spec 6237 436 6239
refl 6232
law 6241
subst 6234 6227 6147 6240 6242
+ 1 6229
= 6230 6244
spec 53 1 999
refl 6228
law 6247
subst 6245 52 1 6246 6248
subst 6231 6232 6148 6243 6249
* 5 216
+ 6184 59
= 6251 6252
spec 73 51 6238
spec 6253 6139 6254
subst 6226 6228 6148 6250 6255
refl 6175
law 6257
subst 6225 6173 6148 6256 6258
subst 6179 6180 6149 6223 6259
* 6142 1
+ 59 70
= 6261 6262
spec 80 1 999
spec 79 5 6264
spec 6263 6140 6265
subst 6146 6175 6149 6260 6266
subst 6146 6149 6029 6172 6267
* 13 4160
* 6142 4195
= 6270 6261
= 4195 1
+ 6139 51
+ 6143 51
= 6274 1
+ 51 436
+ 6012 6276
+ 6031 216
+ 51 6194
= 6278 6279
+ 6072 8
+ 6072 1
+ 5 6282
= 6281 6283
all 6284
spec 34 6012 999
spec 6285 51 6286
spec 6280 436 6287
+ 436 51
+ 6012 6289
+ 584 51
+ 6031 6291
= 6292 6194
+ 1 584
= 3583 6294
spec 15 436 999
spec 6295 51 6296
refl 6290
law 6298
subst 6293 6289 6276 6297 6299
+ 6143 1
+ 6031 3583
= 6301 6302
+ 6072 5
+ 6304 1
= 6305 6281
all 6306
spec 23 6012 999
spec 6307 436 6308
spec 6303 51 6309
subst 6275 6290 6277 6300 6310
subst 6275 6277 6140 6288 6311
s 6139
= 1 6274
+ 6139 0
s 6315
+ 6143 0
s 6317
= 6318 193
add0 6139
law 6320
refl 6316
law 6322
subst 6319 6315 6139 6321 6323
addS 6139 0
law 6325
subst 6275 6316 6313 6324 6326
refl 6273
law 6328
subst 6314 6273 6313 6327 6329
= 4195 193
= 4194 1
+ 51 127
* 6333 436
* 6276 584
= 6335 1
+ 436 6012
spec 6295 6012 6296
+ 5657 6012
* 51 584
+ 6340 6031
+ 1 6031
= 6341 6342
spec 56 436 999
refl 6339
law 6345
subst 6343 5657 436 6344 6346
* 6276 1
* 436 1
+ 55 6349
= 6348 6350
+ 51 5
* 6352 1
+ 55 59
= 6353 6354
all 6355
spec 80 51 999
spec 6356 127 6357
spec 6351 436 6358
subst 6336 6339 6337 6347 6359
subst 6336 6337 6139 6338 6360
* 1 584
= 4194 6362
= 635 1
+ 127 51
= 3571 4938
spec 15 127 999
spec 6366 51 6367
= 1 6289
= 6289 1
+ 127 0
s 6371
+ 436 0
s 6373
= 6374 193
add0 127
law 6376
refl 6372
law 6378
subst 6375 6371 127 6377 6379
addS 127 0
law 6381
subst 6370 6372 633 6380 6382
refl 6365
law 6384
subst 6369 6365 633 6383 6385
subst 6364 6365 6333 6368 6386
refl 4159
law 6388
subst 6363 633 6333 6387 6389
subst 6332 6334 6139 6361 6390
refl 4160
law 6392
subst 6331 4159 6139 6391 6393
subst 6272 6313 6273 6330 6394
subst 6272 6273 6140 6312 6395
refl 6269
law 6397
subst 6271 4160 6140 6396 6398
= 5991 4200
spec 5501 1 5502
refl 5987
law 6402
subst 6400 8 13 6401 6403
subst 6138 6269 6141 6399 6404
subst 6138 6141 6029 6268 6405
refl 5988
law 6407
subst 6137 5987 6029 6406 6408
subst 6024 6030 6022 6136 6409
subst 6023 5988 6022 6410 6408
+ 6019 6148
+ 6035 127
+ 6034 6413
+ 17 6414
+ 6415 6151
= 6416 1
+ 6014 6018
+ 6013 6418
+ 1 6419
+ 5 6420
+ 6033 6414
+ 6032 6422
+ 5 6423
+ 17 6424
= 6425 1
+ 5 6419
+ 1 6427
+ 17 6423
+ 5 6429
= 6430 8
= 6429 1
+ 5 6418
+ 6013 6433
+ 17 6422
+ 6032 6435
= 6436 6053
+ 17 6060
+ 6033 25
= 6438 6439
+ 5 113
= 6088 6441
all 6442
spec 34 5 999
spec 6443 6014 6444
spec 6440 6018 6445
refl 6434
law 6447
subst 6437 6433 6020 6446 6448
+ 17 6053
+ 6032 25
= 6450 6451
spec 6443 6013 6444
spec 6452 6418 6453
subst 6432 6434 6021 6449 6454
refl 6428
law 6456
subst 6431 6427 6021 6455 6457
spec 6443 1 6444
spec 32 6419 6459
subst 6426 6428 6022 6458 6460
+ 6018 6148
+ 5 6462
+ 6414 6151
+ 17 6464
= 6465 25
= 6464 1
+ 6014 6017
+ 6013 6468
+ 1 6469
+ 6015 6470
+ 6033 6413
+ 6032 6472
+ 5 6473
+ 6034 6474
= 6475 1
+ 6015 6469
+ 1 6477
+ 6034 6473
+ 5 6479
= 6480 8
= 6479 1
+ 6015 6468
+ 6013 6483
+ 6034 6472
+ 6032 6485
= 6486 6053
+ 6034 6060
+ 6034 1
+ 6033 6489
= 6488 6490
+ 6073 1
+ 5 6492
= 6076 6493
all 6494
spec 34 6015 999
spec 6495 6014 6496
spec 6491 6017 6497
refl 6484
law 6499
subst 6487 6483 6418 6498 6500
+ 6034 6053
+ 6032 6489
= 6502 6503
spec 6495 6013 6496
spec 6504 6468 6505
subst 6482 6484 6419 6501 6506
refl 6478
law 6508
subst 6481 6477 6419 6507 6509
+ 6034 8
+ 5 6489
= 6511 6512
spec 6495 1 6496
spec 6513 6469 6514
subst 6476 6478 6420 6510 6515
+ 6017 6148
+ 6015 6517
+ 6413 6151
+ 6034 6519
= 6520 6489
= 6519 1
+ 6014 112
+ 6013 6523
+ 1 6524
+ 6016 6525
+ 6033 127
+ 6032 6527
+ 5 6528
+ 6035 6529
= 6530 1
+ 6016 6524
+ 1 6532
+ 6035 6528
+ 5 6534
= 6535 8
= 6534 1
+ 6016 6523
+ 6013 6538
+ 6035 6527
+ 6032 6540
= 6541 6053
+ 6035 6060
+ 6033 6069
= 6543 6544
* 112 591
+ 6546 8
+ 6546 1
+ 5 6548
= 6547 6549
all 6550
spec 34 6016 999
spec 6551 6014 6552
spec 6545 112 6553
refl 6539
law 6555
subst 6542 6538 6468 6554 6556
+ 6035 6053
+ 6032 6069
= 6558 6559
spec 6551 6013 6552
spec 6560 6523 6561
subst 6537 6539 6469 6557 6562
refl 6533
law 6564
subst 6536 6532 6469 6563 6565
+ 6035 8
+ 5 6069
= 6567 6568
spec 6551 1 6552
spec 6569 6524 6570
subst 6531 6533 6470 6566 6571
+ 112 6148
+ 6016 6573
+ 127 6151
+ 6035 6575
= 6576 6069
= 6575 1
+ 112 6147
+ 1 6579
+ 127 6150
+ 5 6581
= 6582 8
= 6581 1
+ 112 6014
+ 6013 6585
+ 127 6033
+ 6032 6587
= 6588 6053
= 128 4934
spec 15 112 999
spec 6590 6014 6591
refl 6586
law 6593
subst 6589 6585 6523 6592 6594
+ 127 6053
+ 6032 128
= 6596 6597
+ 436 8
+ 5 3571
= 6599 6600
all 6601
spec 34 112 999
spec 6602 6013 6603
spec 6598 6014 6604
subst 6584 6586 6524 6595 6605
refl 6580
law 6607
subst 6583 6579 6524 6606 6608
+ 127 8
+ 5 128
= 6610 6611
spec 6602 1 6603
spec 6612 6147 6613
subst 6578 6580 6525 6609 6614
refl 6574
law 6616
subst 6577 6573 6525 6615 6617
+ 6413 1
+ 6035 128
= 6619 6620
+ 6546 5
+ 6622 1
= 6623 6547
all 6624
spec 23 6016 999
spec 6625 112 6626
spec 6621 6148 6627
subst 6522 6574 6526 6618 6628
subst 6522 6526 6470 6572 6629
refl 6518
law 6631
subst 6521 6517 6470 6630 6632
+ 6414 1
+ 6034 6619
= 6634 6635
spec 6078 6017 6079
spec 6636 6148 6637
subst 6467 6518 6471 6633 6638
subst 6467 6471 6420 6516 6639
refl 6463
law 6641
subst 6466 6462 6420 6640 6642
+ 6415 1
+ 17 6634
= 6644 6645
spec 6090 6018 6091
spec 6646 6148 6647
subst 6417 6463 6421 6643 6648
subst 6417 6421 6022 6461 6649
+ 6019 4759
+ 6415 6004
= 6652 6644
= 6004 1
* 6140 1
* 6144 5
= 6656 1
* 6139 1
+ 55 6658
* 6143 5
+ 217 6660
= 6661 1
+ 1 6658
+ 5 6660
= 6664 8
= 6660 1
* 6012 1
+ 6667 6349
* 6031 5
* 584 5
+ 6669 6670
= 6671 1
+ 6013 6349
+ 6032 6670
= 6674 6053
* 584 1
= 6676 6362
spec 66 436 999
spec 6677 1 6678
refl 6673
law 6680
subst 6675 6349 6014 6679 6681
+ 1 6670
= 6671 6683
= 6669 1
* 127 6014
* 436 6033
= 6687 1
* 1 127
* 6689 436
* 6016 1
* 5 6349
= 6691 6692
spec 86 1 999
spec 85 127 6694
spec 6693 436 6695
* 127 1
* 6697 436
* 436 5
* 6699 584
= 6700 6362
= 6349 6014
spec 66 127 999
spec 6702 1 6703
refl 6698
law 6705
subst 6701 6697 6689 6704 6706
= 1 6700
* 6699 1
* 436 59
= 6709 6710
* 6670 1
* 584 59
= 6712 6713
all 6714
spec 86 127 999
spec 6715 1 6716
spec 6711 436 6717
subst 6708 6698 6686 6718 6706
subst 6688 6698 6690 6707 6719
subst 6688 6690 6013 6696 6720
* 127 6349
* 436 6670
= 6723 6349
refl 6722
law 6725
subst 6724 6349 6014 6679 6726
* 6031 1
* 436 6676
= 6728 6729
spec 6715 436 6716
spec 6730 1 6731
subst 6685 6722 6686 6727 6732
subst 6685 6686 6013 6721 6733
refl 6668
law 6735
subst 6684 6667 6013 6734 6736
subst 6672 6673 6147 6682 6737
* 6143 1
+ 6728 6676
= 6739 6740
* 6304 1
* 6072 1
+ 6743 59
= 6742 6744
all 6745
spec 80 6012 999
spec 6746 436 6747
spec 6741 1 6748
subst 6666 6668 6147 6738 6749
refl 6663
law 6751
subst 6665 6658 6147 6750 6752
+ 1 6660
= 6661 6754
spec 56 1 999
refl 6659
law 6757
subst 6755 55 1 6756 6758
subst 6662 6663 6148 6753 6759
* 6144 1
+ 55 6739
= 6761 6762
spec 6356 6139 6357
spec 6763 1 6764
subst 6657 6659 6148 6760 6765
= 6004 64
subst 6767 4160 6140 6396 6007
subst 6654 6655 6148 6766 6768
refl 6651
law 6770
subst 6653 4759 6148 6769 6771
+ 1 6004
= 6010 6773
= 6001 1
= 6001 4934
= 6000 1
= 6000 70
refl 5994
law 6779
subst 6778 4160 6140 6396 6780
subst 6777 6174 6026 6220 6781
refl 5995
law 6783
subst 6776 5994 6026 6782 6784
subst 6775 6056 6019 6094 6785
+ 5995 4759
refl 6787
law 6788
subst 6774 5995 6019 6786 6789
subst 6011 6651 6412 6772 6790
subst 6011 6412 6022 6650 6791
subst 6011 6022 5988 6411 6792
subst 6003 4759 17 6009 6793
subst 5993 5995 584 5999 6794
mp 5989 5990 6795
intro 6796
mp 5986 999 6797
intro 6798
gen 6799
mp 5980 999 6800
intro 6801
dne 6802
mp 5977 999 6803
intro 6804
gen 6805
mp 537 5972 6806
intro 6807
dne 6808
mp 551 5966 6809
intro 6810
intro 6811
intro 6812
gen 6813
gen 6814
gen 6815
gen 6816
gen 6817
mp 561 5959 6818
intro 6819
* 127 112
+ 6821 17
* 738 6822
+ 112 6823
= 6824 1
* 5 112
* 1 6826
* 17 112
* 1 6828
* 112 112
* 17 6830
* 1 6831
+ 17 6828
+ 5 6833
+ 6832 6834
+ 6829 6835
+ 6827 6836
+ 64 6837
* 5 6822
+ 6839 112
* 6840 633
+ 6841 17
= 1 6842
= 6842 1
+ 6832 6833
+ 6829 6845
+ 6827 6846
+ 64 6847
+ 6848 5
* 5 17
* 17 127
* 5 6851
* 112 127
* 5 6853
* 127 127
* 112 6855
* 5 6856
+ 112 6853
+ 6857 6858
+ 6854 6859
+ 6852 6860
+ 6850 6861
+ 6862 17
= 6863 1
+ 6847 5
+ 64 6865
+ 6861 17
+ 6850 6867
+ 6850 1
= 6868 6869
= 6867 1
+ 6846 5
+ 6827 6872
+ 6860 17
+ 6852 6874
+ 6852 1
= 6875 6876
= 6874 1
+ 6845 5
+ 6829 6879
+ 6859 17
+ 6854 6881
+ 6854 1
= 6882 6883
= 6881 1
+ 6833 5
+ 6832 6886
+ 6858 17
+ 6857 6888
+ 6857 1
= 6889 6890
= 6888 1
+ 5 6828
+ 17 6893
+ 112 25
+ 17 113
= 6895 6896
all 6612
spec 34 17 999
spec 6898 5 6899
spec 6897 6828 6900
+ 6828 5
+ 17 6902
+ 6853 17
+ 112 6904
= 6905 113
+ 6853 1
+ 1 6853
= 6907 6908
spec 15 6828 999
spec 6909 5 6910
refl 6903
law 6912
subst 6906 6902 6893 6911 6913
+ 6858 1
+ 112 6907
= 6915 6916
+ 3655 1
= 6918 6610
all 6919
spec 23 17 999
spec 6920 6828 6921
spec 6917 5 6922
subst 6892 6903 6894 6914 6923
subst 6892 6894 6834 6901 6924
refl 6887
law 6926
subst 6891 6886 6834 6925 6927
+ 6859 1
+ 6857 6915
= 6929 6930
* 436 436
* 127 6932
* 17 6933
+ 6934 5
+ 6935 1
+ 6934 8
= 6936 6937
all 6938
spec 23 6832 999
spec 6939 6833 6940
spec 6931 5 6941
subst 6885 6887 6835 6928 6942
refl 6880
law 6944
subst 6884 6879 6835 6943 6945
+ 6860 1
+ 6854 6929
= 6947 6948
* 17 6012
+ 6950 5
+ 6951 1
+ 6950 8
= 6952 6953
all 6954
spec 23 6829 999
spec 6955 6845 6956
spec 6949 5 6957
subst 6878 6880 6836 6946 6958
refl 6873
law 6960
subst 6877 6872 6836 6959 6961
+ 6861 1
+ 6852 6947
= 6963 6964
* 112 436
* 17 6966
+ 6967 5
+ 6968 1
+ 6967 8
= 6969 6970
all 6971
spec 23 6827 999
spec 6972 6846 6973
spec 6965 5 6974
subst 6871 6873 6837 6962 6975
refl 6866
law 6977
subst 6870 6865 6837 6976 6978
+ 6862 1
+ 6850 6963
= 6980 6981
+ 6902 1
+ 6828 8
= 6983 6984
all 6985
spec 23 64 999
spec 6986 6847 6987
spec 6982 5 6988
subst 6864 6866 6838 6979 6989
= 6842 42
= 6841 1
+ 6829 17
+ 64 6993
+ 51 112
* 6994 6995
+ 6854 112
+ 6850 6997
* 6998 6333
= 6999 1
+ 64 6827
+ 7001 6846
+ 6850 6852
+ 7003 1
+ 6850 6876
= 7004 7005
spec 6986 6827 6987
spec 7006 6846 7007
* 64 6995
* 6993 6995
+ 7009 7010
* 6850 6333
* 6997 6333
+ 7012 7013
= 7014 1
+ 7001 7010
+ 7003 7013
= 7017 7004
= 7013 1
+ 6829 6832
+ 7020 6833
+ 6854 6857
+ 7022 1
+ 6854 6890
= 7023 7024
spec 6955 6832 6956
spec 7025 6833 7026
* 6829 6995
* 17 6995
+ 7028 7029
* 6854 6333
* 112 6333
+ 7031 7032
= 7033 1
+ 7020 7029
+ 7022 7032
= 7036 7023
= 7032 1
+ 6187 6828
* 112 51
+ 7040 6853
= 7041 6908
spec 53 17 999
refl 7039
law 7044
subst 7042 6187 17 7043 7045
* 112 216
+ 7040 325
= 7047 7048
* 127 8
* 127 5
+ 7051 6697
= 7050 7052
all 7053
spec 74 17 999
spec 7054 51 7055
spec 7049 112 7056
subst 7038 7039 6833 7046 7057
refl 7035
law 7059
subst 7037 7029 6833 7058 7060
+ 1 7032
= 7033 7062
= 7031 1
* 6829 51
* 6829 112
+ 7065 7066
* 6854 51
* 6854 127
+ 7068 7069
= 7070 1
+ 6829 7066
+ 6854 7069
= 7073 6883
= 7069 1
* 6828 112
* 1 7076
* 6853 127
* 5 7078
= 7079 59
* 6853 1
* 112 6697
= 7081 7082
* 7051 1
* 127 59
= 7084 7085
all 7086
spec 86 17 999
spec 7087 112 7088
spec 7083 112 7089
refl 7077
law 7091
subst 7080 7076 6831 7090 7092
* 6854 1
* 5 7081
= 7094 7095
spec 85 6828 6694
spec 7096 112 7097
subst 7075 7077 6832 7093 7098
refl 7072
law 7100
subst 7074 7066 6832 7099 7101
+ 1 7069
= 7070 7103
spec 53 6829 999
refl 7067
law 7106
subst 7104 7065 6829 7105 7107
subst 7071 7072 7020 7102 7108
* 6854 216
+ 7068 7094
= 7110 7111
* 6950 8
* 6950 5
* 6950 1
+ 7114 7115
= 7113 7116
all 7117
spec 74 6829 999
spec 7118 51 7119
spec 7112 112 7120
subst 7064 7067 7020 7109 7121
refl 7030
law 7123
subst 7063 7028 7020 7122 7124
subst 7034 7035 7021 7061 7125
* 6997 1
+ 7094 325
= 7127 7128
* 6951 1
+ 7115 59
= 7130 7131
all 7132
spec 80 6829 999
spec 7133 17 7134
spec 7129 6995 7135
subst 7019 7030 7021 7126 7136
subst 7019 7021 6846 7027 7137
refl 7016
law 7139
subst 7018 7010 6846 7138 7140
+ 1 7013
= 7014 7142
= 7012 1
* 64 51
* 64 112
+ 7145 7146
* 6850 51
* 6850 127
+ 7148 7149
= 7150 1
+ 64 7146
+ 6850 7149
= 7153 6869
* 6850 1
* 5 70
= 7155 7156
spec 85 5 6694
spec 7157 112 7158
refl 7152
law 7160
subst 7154 7146 6827 7159 7161
+ 1 7149
= 7150 7163
spec 53 64 999
refl 7147
law 7166
subst 7164 7145 64 7165 7167
subst 7151 7152 7001 7162 7168
* 6850 216
+ 7148 7155
= 7170 7171
* 6828 8
* 6828 5
* 6828 1
+ 7174 7175
= 7173 7176
all 7177
spec 74 64 999
spec 7178 51 7179
spec 7172 112 7180
subst 7144 7147 7001 7169 7181
refl 7011
law 7183
subst 7143 7009 7001 7182 7184
subst 7015 7016 7002 7141 7185
* 6998 1
+ 7155 7127
= 7187 7188
* 6902 1
+ 7175 59
= 7190 7191
all 7192
spec 80 64 999
spec 7193 6993 7194
spec 7189 6995 7195
subst 7000 7011 7002 7186 7196
subst 7000 7002 6848 7008 7197
* 6994 370
* 6998 633
= 7200 7187
= 633 1
+ 112 51
spec 6590 51 6591
= 1 6365
= 6365 1
+ 112 0
s 7207
= 6372 193
add0 112
law 7210
refl 7208
law 7212
subst 7209 7207 112 7211 7213
addS 112 0
law 7215
subst 7206 7208 370 7214 7216
refl 7203
law 7218
subst 7205 7203 370 7217 7219
subst 7202 7203 6995 7204 7220
refl 7199
law 7222
subst 7201 370 6995 7221 7223
* 1 633
= 6841 7225
= 6840 1
+ 64 6829
+ 7228 17
+ 6850 6854
+ 7230 1
+ 6850 6883
= 7231 7232
spec 6986 6829 6987
spec 7233 17 7234
= 6840 3853
= 6839 1
* 1 6893
* 5 25
+ 6850 59
= 7239 7240
spec 73 5 6238
spec 7241 6828 7242
= 6839 59
= 6822 1
= 6822 42
= 6697 6689
spec 66 112 999
spec 7247 17 7248
refl 517
law 7250
subst 7246 420 6828 7249 7251
subst 7245 6902 6893 6911 7252
refl 520
law 7254
subst 7244 517 6893 7253 7255
subst 7237 7238 7228 7243 7256
refl 521
law 7258
subst 7236 520 7228 7257 7259
subst 7227 7229 6994 7235 7260
refl 522
law 7262
subst 7226 521 6994 7261 7263
subst 6992 7199 6996 7224 7264
subst 6992 6996 6848 7198 7265
refl 523
law 7267
subst 6991 522 6848 7266 7268
subst 6844 6849 6838 6990 7269
subst 6843 523 6838 7270 7268
+ 6832 6893
+ 6829 7272
+ 6827 7273
+ 64 7274
+ 17 7275
+ 17 6853
+ 6857 7277
+ 6854 7278
+ 6852 7279
+ 6850 7280
+ 112 7281
= 7282 1
+ 17 7274
+ 64 7284
+ 112 7280
+ 6850 7286
= 7287 6869
= 7286 1
+ 17 7273
+ 6827 7290
+ 112 7279
+ 6852 7292
= 7293 6876
= 7292 1
+ 17 7272
+ 6829 7296
+ 112 7278
+ 6854 7298
= 7299 6883
= 7298 1
+ 6832 6894
+ 112 7277
+ 6857 7303
= 7304 6890
refl 7302
law 7306
subst 7305 6894 6834 6901 7307
+ 112 6890
+ 6857 113
= 7309 7310
spec 6898 6832 6899
spec 7311 6893 7312
subst 7301 7302 6835 7308 7313
refl 7297
law 7315
subst 7300 7296 6835 7314 7316
+ 112 6883
+ 6854 113
= 7318 7319
spec 6898 6829 6899
spec 7320 7272 7321
subst 7295 7297 6836 7317 7322
refl 7291
law 7324
subst 7294 7290 6836 7323 7325
+ 112 6876
+ 6852 113
= 7327 7328
spec 6898 6827 6899
spec 7329 7273 7330
subst 7289 7291 6837 7326 7331
refl 7285
law 7333
subst 7288 7284 6837 7332 7334
+ 112 6869
+ 6850 113
= 7336 7337
spec 6898 64 6899
spec 7338 7274 7339
subst 7283 7285 6838 7335 7340
= 6824 113
= 6823 1
* 1 112
+ 1 7344
+ 51 7345
* 7346 6893
* 5 127
+ 5 7348
+ 51 7349
* 7350 7277
= 7351 1
+ 6827 7020
+ 64 7353
+ 6893 7354
+ 6852 7022
+ 6850 7356
+ 7277 7357
= 7358 1
+ 6832 6828
+ 6829 7360
+ 6827 7361
+ 64 7362
+ 5 7363
+ 6857 6853
+ 6854 7365
+ 6852 7366
+ 6850 7367
+ 17 7368
= 7369 1
+ 5 7362
+ 64 7371
+ 17 7367
+ 6850 7373
= 7374 6869
= 7373 1
+ 5 7361
+ 6827 7377
+ 17 7366
+ 6852 7379
= 7380 6876
= 7379 1
+ 5 7360
+ 6829 7383
+ 17 7365
+ 6854 7385
= 7386 6883
+ 17 6890
+ 6857 25
= 7388 7389
spec 6443 6832 6444
spec 7390 6828 7391
refl 7384
law 7393
subst 7387 7383 7272 7392 7394
+ 17 6883
+ 6854 25
= 7396 7397
spec 6443 6829 6444
spec 7398 7360 7399
subst 7382 7384 7273 7395 7400
refl 7378
law 7402
subst 7381 7377 7273 7401 7403
+ 17 6876
+ 6852 25
= 7405 7406
spec 6443 6827 6444
spec 7407 7361 7408
subst 7376 7378 7274 7404 7409
refl 7372
law 7411
subst 7375 7371 7274 7410 7412
+ 17 6869
+ 6850 25
= 7414 7415
spec 6443 64 6444
spec 7416 7362 7417
subst 7370 7372 7275 7413 7418
+ 6828 7354
+ 5 7420
+ 6853 7357
+ 17 7422
= 7423 25
= 7422 1
+ 6828 7353
+ 64 7426
+ 6853 7356
+ 6850 7428
= 7429 6869
= 7428 1
+ 6828 7020
+ 6827 7432
+ 6853 7022
+ 6852 7434
= 7435 6876
= 7434 1
+ 6828 6832
+ 6829 7438
+ 6853 6857
+ 6854 7440
= 7441 6883
spec 6909 6832 6910
refl 7439
law 7444
subst 7442 7438 7360 7443 7445
+ 6853 6883
+ 6854 6907
= 7447 7448
+ 6012 8
+ 6012 1
+ 5 7451
= 7450 7452
all 7453
spec 34 6828 999
spec 7454 6829 7455
spec 7449 6832 7456
subst 7437 7439 7361 7446 7457
refl 7433
law 7459
subst 7436 7432 7361 7458 7460
+ 6853 6876
+ 6852 6907
= 7462 7463
spec 7454 6827 7455
spec 7464 7020 7465
subst 7431 7433 7362 7461 7466
refl 7427
law 7468
subst 7430 7426 7362 7467 7469
+ 6853 6869
+ 6850 6907
= 7471 7472
spec 7454 64 7455
spec 7473 7353 7474
subst 7425 7427 7363 7470 7475
refl 7421
law 7477
subst 7424 7420 7363 7476 7478
+ 7277 1
+ 17 6907
= 7480 7481
spec 6090 6828 6091
spec 7482 7354 7483
subst 7359 7421 7364 7479 7484
subst 7359 7364 7275 7419 7485
* 51 6893
* 7345 6893
+ 7487 7488
* 51 7277
* 7349 7277
+ 7490 7491
= 7492 1
+ 6893 7488
+ 7277 7491
= 7495 7480
= 7491 1
+ 6827 6832
+ 7228 7498
+ 6852 6857
+ 7230 7500
= 7501 1
+ 6829 7498
+ 64 7503
+ 6854 7500
+ 6850 7505
= 7506 6869
+ 6854 6876
+ 6852 6883
= 7508 7509
+ 6950 1
+ 5 7511
= 6953 7512
all 7513
spec 34 6829 999
spec 7514 6827 7515
spec 7510 6832 7516
refl 7504
law 7518
subst 7507 7503 7353 7517 7519
spec 7233 7498 7234
subst 7502 7504 7354 7520 7521
* 7344 6893
+ 7238 7523
* 5 7277
* 7348 7277
+ 7525 7526
= 7527 1
+ 7228 7523
+ 7230 7526
= 7530 7231
= 7526 1
* 7344 5
* 7344 6828
+ 7533 7534
* 7348 17
* 7348 6853
+ 7536 7537
= 7538 1
+ 6827 7534
+ 6852 7537
= 7541 6876
= 7537 1
* 112 6828
* 1 7544
* 127 6853
* 5 7546
= 7547 59
= 7546 1
* 420 112
* 6821 127
= 7551 6689
refl 7550
law 7553
subst 7552 420 6828 7249 7554
= 1 7551
* 6821 1
* 127 325
= 7557 7558
all 6711
spec 86 112 999
spec 7560 17 7561
spec 7559 112 7562
subst 7556 7550 7544 7563 7554
subst 7549 7550 7076 7555 7564
subst 7549 7076 6831 7090 7565
refl 7545
law 7567
subst 7548 7544 6831 7566 7568
* 7348 1
* 5 6697
= 7570 7571
spec 85 112 6694
spec 7572 6828 7573
subst 7543 7545 6832 7569 7574
refl 7540
law 7576
subst 7542 7534 6832 7575 7577
+ 1 7537
= 7538 7579
= 7536 1
* 1 148
* 5 146
= 7583 59
spec 7247 5 7248
refl 7582
law 7586
subst 7584 148 6826 7585 7587
spec 7572 5 7573
subst 7581 7582 6827 7588 7589
refl 7535
law 7591
subst 7580 7533 6827 7590 7592
subst 7539 7540 7498 7578 7593
* 7348 25
+ 7536 7570
= 7595 7596
* 17 436
* 7598 8
* 7598 5
* 7598 1
+ 7600 7601
= 7599 7602
all 7603
spec 74 7344 999
spec 7604 5 7605
spec 7597 6828 7606
subst 7532 7535 7498 7594 7607
refl 7529
law 7609
subst 7531 7523 7498 7608 7610
+ 1 7526
= 7527 7612
refl 7524
law 7614
subst 7613 7238 7228 7243 7615
subst 7528 7529 7499 7611 7616
* 7349 1
+ 59 7570
= 7618 7619
spec 79 7344 6264
spec 7620 6893 7621
subst 7497 7524 7499 7617 7622
subst 7497 7499 7354 7522 7623
refl 7494
law 7625
subst 7496 7488 7354 7624 7626
+ 1 7491
= 7492 7628
= 7490 1
* 51 6828
+ 217 7631
* 51 6853
+ 1356 7633
= 7634 1
+ 5 7631
+ 17 7633
= 7637 25
spec 56 6828 999
refl 7636
law 7640
subst 7638 7631 6828 7639 7641
+ 1 7633
= 7634 7643
spec 56 5 999
refl 7632
law 7646
subst 7644 217 5 7645 7647
subst 7635 7636 6893 7642 7648
* 51 25
+ 1356 55
= 7650 7651
* 51 8
+ 217 55
= 7653 7654
all 7655
spec 74 51 999
spec 7656 5 7657
spec 7652 6828 7658
subst 7630 7632 6893 7649 7659
refl 7489
law 7661
subst 7629 7487 6893 7660 7662
subst 7493 7494 7355 7627 7663
* 7350 1
+ 55 7618
= 7665 7666
spec 6356 7345 6357
spec 7667 6893 7668
subst 7352 7489 7355 7664 7669
subst 7352 7355 7275 7486 7670
* 7346 517
* 7350 6822
= 7673 7665
refl 7672
law 7675
subst 7674 517 6893 7253 7676
* 1 6822
= 6823 7678
= 738 1
+ 7345 51
+ 7349 51
= 7682 1
+ 51 7344
+ 1 7684
+ 5 216
+ 51 8
= 7686 7687
spec 34 1 999
spec 33 51 7689
spec 7688 7344 7690
+ 7344 51
+ 1 7692
+ 7348 51
+ 5 7694
= 7695 8
+ 7348 1
+ 1 7348
= 7697 7698
spec 15 7344 999
spec 7699 51 7700
refl 7693
law 7702
subst 7696 7692 7684 7701 7703
+ 7349 1
+ 5 7697
= 7705 7706
spec 22 7344 6133
spec 7707 51 7708
subst 7683 7693 7685 7704 7709
subst 7683 7685 7346 7691 7710
s 7345
= 1 7682
+ 7345 0
s 7714
+ 7349 0
s 7716
= 7717 193
add0 7345
law 7719
refl 7715
law 7721
subst 7718 7714 7345 7720 7722
addS 7345 0
law 7724
subst 7683 7715 7712 7723 7725
refl 7681
law 7727
subst 7713 7681 7712 7726 7728
= 738 193
= 640 1
* 6995 1
* 6333 5
= 7733 1
+ 55 325
+ 217 7051
= 7736 1
+ 1 325
+ 5 7051
= 7739 8
spec 7247 1 7248
refl 7738
law 7742
subst 7740 325 7344 7741 7743
+ 1 7051
= 7736 7745
refl 7735
law 7747
subst 7746 55 1 6756 7748
subst 7737 7738 7345 7744 7749
* 6333 1
+ 55 6697
= 7751 7752
spec 6356 112 6357
spec 7753 1 7754
subst 7734 7735 7345 7750 7755
= 640 64
refl 375
law 7758
subst 7757 370 6995 7221 7759
subst 7731 7732 7345 7756 7760
refl 516
law 7762
subst 7730 375 7345 7761 7763
subst 7680 7712 7681 7729 7764
subst 7680 7681 7346 7711 7765
refl 518
law 7767
subst 7679 516 7346 7766 7768
subst 7343 7672 7347 7677 7769
subst 7343 7347 7275 7671 7770
refl 519
law 7772
subst 7342 518 7275 7771 7773
subst 6825 7276 6838 7341 7774
subst 6825 6838 523 7271 7775
gen 7776
gen 7777
gen 7778
gen 7779
mp 528 6820 7780
intro 7781
imp 495 5532
all 7783
imp 7784 89
all 7785
imp 7786 89
imp 204 7787
all 7788
spec 7788 1 999
spec 92 1 999
mp 92 7790 7791
intro 7792
imp 374 5532
all 7794
imp 7795 89
all 7796
imp 7797 89
imp 451 7798
imp 7788 7799
all 7800
= 7 0
imp 7802 89
all 7803
imp 7804 89
imp 7805 506
all 7806
imp 7807 89
all 7808
imp 7809 89
imp 97 7810
ind 7788
* 6 112
s 7813
* 7814 1
* 237 0
s 7816
= 7815 7817
imp 7818 89
all 7819
imp 7820 89
imp 7805 7821
all 7822
spec 7808 0 999
spec 181 1 999
imp 97 186
imp 235 7826
= 737 17
imp 7828 89
all 7829
imp 7830 89
imp 108 1524
imp 7831 7832
all 7833
spec 125 193 999
spec 7834 0 7835
spec 7827 1 7836
mp 7805 7837 999
spec 97 1 999
mp 97 7838 7839
mp 180 7825 7840
intro 7841
dne 7842
intro 7843
gen 7844
mp 7823 7824 7845
intro 7846
intro 7847
mp 7811 7812 7848
spec 4718 5 4719
mp 102 7850 4721
mp 451 7851 999
mp 204 999 7852
= 7 633
imp 7854 89
all 7855
imp 7856 89
* 4195 17
s 7858
= 5542 7859
imp 7860 89
all 7861
imp 7862 89
imp 7857 7863
all 7864
imp 7865 89
all 7866
imp 7867 89
* 456 5
= 7869 5754
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
= 113 112
imp 7876 89
all 7877
imp 7878 89
* 586 5
= 7880 5765
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 5523 7887
imp 5693 7888
imp 4193 7889
imp 4186 7890
imp 3737 4243
imp 316 7892
all 7893
* 757 5
s 5790
= 7895 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 451 7903
imp 4324 7904
imp 7894 7905
imp 4239 7906
all 7907
= 216 591
imp 7909 89
all 7910
imp 7911 89
= 59 762
imp 7913 89
all 7914
imp 7915 89
imp 435 7916
imp 316 7917
all 7918
* 790 5
* 3415 1
s 7921
= 7920 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 451 7929
imp 447 7930
imp 7919 7931
imp 7912 7932
all 7933
all 7934
spec 472 112 999
spec 7935 17 7936
spec 7908 17 7937
spec 7891 5 7938
mp 431 7939 999
mp 443 7940 999
spec 92 17 999
mp 7879 7941 7942
mp 812 7943 999
= 7 635
imp 7945 89
all 7946
imp 7947 89
* 5895 17
s 7949
= 5927 7950
imp 7951 89
all 7952
imp 7953 89
imp 7948 7954
all 7955
imp 7956 89
all 7957
imp 7958 89
= 7 845
imp 7960 89
all 7961
imp 7962 89
* 4468 1
* 4499 17
s 7965
= 7964 7966
imp 7967 89
all 7968
imp 7969 89
imp 7963 7970
all 7971
imp 7972 89
all 7973
imp 7974 89
* 127 7950
+ 7976 17
* 5895 7977
s 7978
= 5927 7979
imp 7980 89
all 7981
imp 7982 89
imp 7948 7983
all 7984
* 17 5754
+ 7986 1
spec 7973 7987 999
* 790 1
= 7989 5
imp 7990 89
all 7991
imp 7992 89
s 6004
* 5591 7994
* 112 7994
+ 7996 5
* 4195 7997
s 7998
= 1 7979
* 5895 1
s 8001
* 127 8002
+ 8003 1
* 5895 8004
s 8005
* 5897 8002
= 8006 8007
* 4499 1
s 8009
* 5 8010
+ 8011 1
* 4499 8012
s 8013
* 4499 5
s 8015
* 8016 8010
= 8014 8017
all 8018
spec 483 4195 999
spec 8019 112 8020
spec 8008 5 8021
refl 7999
law 8023
subst 8000 7999 7995 8022 8024
= 1 127
imp 8026 89
* 5897 7950
= 5927 8028
imp 8029 89
all 8030
imp 8031 89
* 4499 436
s 8033
= 7989 8034
imp 8035 89
all 8036
imp 8037 89
* 8034 5
= 7989 8039
imp 8040 89
all 8041
imp 8042 89
imp 8038 8043
= 5847 17
imp 8045 89
all 8046
imp 8047 89
= 5847 69
imp 8049 89
all 8050
imp 8051 89
imp 8048 8052
all 8053
* 193 584
s 8055
spec 336 8056 999
spec 8054 5591 8057
spec 8044 7994 8058
= 7 436
imp 8060 89
all 8061
imp 8062 89
= 7964 8034
imp 8064 89
all 8065
imp 8066 89
imp 5924 8067
spec 8068 1 999
spec 209 127 5475
spec 339 1 999
spec 338 127 8071
mp 7948 8072 999
mp 3579 8070 8073
mp 8027 8074 999
mp 8063 8069 8075
mp 5931 8059 8076
mp 8032 999 8077
intro 8078
* 4499 112
s 8080
* 8034 8081
= 7964 8082
imp 8083 89
all 8084
imp 8085 89
subst 995 1 127 999 5074
* 845 762
s 8088
* 8089 1
= 8090 5
imp 8091 89
all 8092
imp 8093 89
* 7994 5591
= 1 8028
* 5897 1
* 1 5897
= 8097 8098
spec 66 5591 999
spec 8099 7994 8100
refl 7995
law 8102
subst 8096 7995 8095 8101 8103
* 3385 1
= 8105 7950
imp 8106 89
all 8107
imp 8108 89
= 8090 8081
imp 8110 89
all 8111
imp 8112 89
* 8081 5
= 8090 8114
imp 8115 89
all 8116
imp 8117 89
imp 8113 8118
* 1015 795
s 8120
* 8121 1
= 8122 17
imp 8123 89
all 8124
imp 8125 89
= 8122 69
imp 8127 89
all 8128
imp 8129 89
imp 8126 8130
all 8131
spec 336 3356 999
spec 8132 7994 8133
spec 8119 5591 8134
* 3356 17
= 8136 7994
spec 8107 17 999
mp 8137 8138 999
intro 8139
mp 8109 8135 8140
subst 8094 8095 7995 8104 8141
subst 8086 127 1 8087 8142
mp 8032 999 8143
intro 8144
mp 8027 8079 8145
intro 8146
dne 8147
subst 7993 7995 7999 8025 8148
intro 8149
gen 8150
mp 7985 7988 8151
intro 8152
mp 7975 999 8153
intro 8154
gen 8155
mp 7872 999 8156
intro 8157
dne 8158
mp 7959 999 8159
intro 8160
gen 8161
mp 7875 7944 8162
intro 8163
dne 8164
mp 7868 999 8165
intro 8166
gen 8167
mp 7786 7853 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
mp 7801 7849 8174
mp 7789 7793 8175
intro 8176
intro 8177
gen 8178
gen 8179
mp 515 7782 8180
intro 8181
s 148
* 17 8183
+ 8184 5
* 112 8185
s 8186
= 8187 1
* 17 17
* 5 8189
* 1 8190
* 1 17
+ 8192 6850
+ 8191 8193
+ 51 8194
s 420
* 8196 8183
= 1 8197
= 8197 1
+ 51 6850
+ 51 8192
* 8200 8201
+ 51 6828
+ 51 6826
* 8203 8204
= 8205 1
+ 8191 6850
+ 8201 8207
* 5 6831
+ 8209 6828
+ 8204 8210
= 8211 1
+ 8192 8207
+ 51 8213
+ 6826 8210
+ 51 8215
= 8216 216
+ 8209 1
+ 6826 8218
+ 6826 1
+ 8209 8220
= 8219 8221
+ 6851 8
+ 6851 1
+ 5 8224
= 8223 8225
all 8226
spec 34 8192 999
spec 8227 8191 8228
spec 8222 6850 8229
refl 8214
law 8231
subst 8217 8213 8194 8230 8232
+ 8204 1
+ 51 8220
= 8234 8235
+ 6352 1
= 8237 7687
all 8238
spec 23 51 999
spec 8239 8192 8240
spec 8236 8207 8241
subst 8212 8214 8195 8233 8242
* 51 8201
* 6850 8201
+ 8244 8245
* 51 8204
* 6828 8204
+ 8247 8248
= 8249 1
+ 8201 8245
+ 8204 8248
= 8252 8234
= 8248 1
+ 6850 8191
+ 6828 1
+ 1 6828
= 8256 8257
spec 15 6850 999
spec 8258 8191 8259
* 6850 8192
+ 7148 8261
* 6828 51
* 6828 6826
+ 8263 8264
= 8265 1
+ 6850 8261
+ 6828 8264
= 8268 8256
= 8264 1
* 1 8189
* 5 8271
* 5 6830
* 17 8273
= 8274 1
* 64 8189
spec 7157 8189 7158
* 59 8189
* 69 6830
* 1 6830
= 8279 8280
= 70 8192
spec 66 5 999
spec 8282 1 8283
refl 8278
law 8285
subst 8281 59 64 8284 8286
= 1 8279
* 148 1
* 112 59
= 8289 8290
all 8291
spec 86 5 999
spec 8292 1 8293
spec 84 8189 8294
subst 8288 8278 8272 8295 8286
subst 8275 8278 8276 8287 8296
subst 8275 8276 8191 8277 8297
* 17 8192
* 5 8299
* 112 6826
* 17 8301
= 8302 70
= 8301 1
* 8192 17
* 6826 1
* 5 325
= 8306 8307
spec 85 17 6694
spec 8308 17 8309
* 70 17
* 148 112
= 8312 7344
= 325 7344
spec 66 17 999
spec 8314 1 8315
refl 8311
law 8317
subst 8313 70 8192 8316 8318
= 1 8312
spec 7087 1 7088
spec 8291 17 8321
subst 8320 8311 8299 8322 8318
subst 8304 8311 8305 8319 8323
subst 8304 8305 8271 8310 8324
refl 8300
law 8326
subst 8303 8299 8271 8325 8327
* 17 325
= 7175 8329
spec 8292 17 8293
spec 8330 8192 8331
subst 8270 8300 8272 8328 8332
subst 8270 8272 8191 8298 8333
refl 8267
law 8335
subst 8269 8261 8191 8334 8336
+ 1 8264
= 8265 8338
spec 53 6850 999
refl 8262
law 8341
subst 8339 7148 6850 8340 8342
subst 8266 8267 8255 8337 8343
* 6828 216
+ 8263 7175
= 8345 8346
* 6853 8
* 6853 5
+ 8349 7081
= 8348 8350
all 8351
spec 74 6850 999
spec 8352 51 8353
spec 8347 8192 8354
subst 8254 8262 8255 8344 8355
subst 8254 8255 8207 8260 8356
refl 8251
law 8358
subst 8253 8245 8207 8357 8359
+ 1 8248
= 8249 8361
= 8247 1
* 51 51
* 51 8192
+ 8364 8365
* 51 6826
+ 8364 8367
= 8368 1
+ 51 8365
+ 51 8367
= 8371 216
spec 56 8192 999
refl 8370
law 8374
subst 8372 8365 8192 8373 8375
+ 1 8367
= 8368 8377
spec 56 51 999
refl 8366
law 8380
subst 8378 8364 51 8379 8381
subst 8369 8370 8201 8376 8382
* 51 216
+ 8364 55
= 8384 8385
spec 7656 51 7657
spec 8386 8192 8387
subst 8363 8366 8201 8383 8388
refl 8246
law 8390
subst 8362 8244 8201 8389 8391
subst 8250 8251 8208 8360 8392
* 8203 1
+ 55 7175
= 8394 8395
spec 6356 6850 6357
spec 8396 8201 8397
subst 8206 8246 8208 8393 8398
subst 8206 8208 8195 8243 8399
* 8200 474
* 8203 8183
= 8402 8394
= 8183 1
+ 8192 51
+ 1 6826
= 8220 8406
spec 15 8192 999
spec 8407 51 8408
s 8192
+ 6826 51
= 1 8411
= 8411 1
+ 8192 0
s 8414
+ 6826 0
s 8416
= 8417 193
add0 8192
law 8419
refl 8415
law 8421
subst 8418 8414 8192 8420 8422
addS 8192 0
law 8424
subst 8413 8415 8410 8423 8425
refl 8405
law 8427
subst 8412 8405 8410 8426 8428
= 8183 193
refl 474
law 8431
subst 8430 70 8192 8316 8432
subst 8404 8410 8405 8429 8433
subst 8404 8405 8201 8409 8434
refl 8401
law 8436
subst 8403 474 8201 8435 8437
* 1 8183
= 8197 8439
= 8196 1
+ 6850 51
spec 8258 51 8259
s 6850
+ 6828 51
= 1 8445
= 8445 1
+ 6850 0
s 8448
+ 6828 0
s 8450
= 8451 193
add0 6850
law 8453
refl 8449
law 8455
subst 8452 8448 6850 8454 8456
addS 6850 0
law 8458
subst 8447 8449 8444 8457 8459
refl 8442
law 8461
subst 8446 8442 8444 8460 8462
= 8196 193
spec 8314 5 8315
refl 479
law 8466
subst 8464 69 6850 8465 8467
subst 8441 8444 8442 8463 8468
subst 8441 8442 8200 8443 8469
refl 480
law 8471
subst 8440 479 8200 8470 8472
subst 8199 8401 8202 8438 8473
subst 8199 8202 8195 8400 8474
subst 8198 480 8195 8475 8472
+ 8194 51
+ 6826 6828
+ 8209 8478
+ 8479 51
= 8480 1
+ 51 8193
+ 8191 8482
+ 8209 216
+ 51 8218
= 8484 8485
* 17 6856
+ 8487 8
+ 8487 1
+ 5 8489
= 8488 8490
all 8491
spec 34 8191 999
spec 8492 51 8493
spec 8486 8193 8494
+ 8193 51
+ 8191 8496
+ 8478 51
+ 8209 8498
= 8499 8218
= 8498 1
+ 8192 8200
+ 6826 216
= 8503 8235
spec 8227 51 8228
spec 8504 6850 8505
+ 8192 8442
+ 6826 8445
= 8508 8220
refl 8507
law 8510
subst 8509 8442 8200 8443 8511
+ 8478 1
+ 6826 8256
= 8513 8514
+ 6851 5
+ 8516 1
= 8517 8223
all 8518
spec 23 8192 999
spec 8519 6850 8520
spec 8515 51 8521
subst 8501 8507 8502 8512 8522
subst 8501 8502 8482 8506 8523
refl 8497
law 8525
subst 8500 8496 8482 8524 8526
+ 8479 1
+ 8209 8513
= 8528 8529
+ 8487 5
+ 8531 1
= 8532 8488
all 8533
spec 23 8191 999
spec 8534 8193 8535
spec 8530 51 8536
subst 8481 8497 8483 8527 8537
subst 8481 8483 8195 8495 8538
s 8194
= 1 8480
+ 8194 0
s 8542
+ 8479 0
s 8544
= 8545 193
add0 8194
law 8547
refl 8543
law 8549
subst 8546 8542 8194 8548 8550
addS 8194 0
law 8552
subst 8481 8543 8540 8551 8553
refl 8477
law 8555
subst 8541 8477 8540 8554 8556
= 8187 193
= 8186 1
* 1 6850
+ 8560 5
+ 1 8561
* 17 8562
* 5 6828
+ 8564 17
+ 5 8565
* 112 8566
= 8567 1
* 17 8561
+ 70 8569
* 112 8565
+ 148 8571
= 8572 1
+ 8192 8569
+ 6826 8571
= 8575 8220
= 8571 1
* 17 8560
+ 8578 69
* 112 8564
+ 8580 420
= 8581 1
+ 8191 69
+ 8209 420
= 8584 8218
refl 8583
law 8586
subst 8585 69 6850 8465 8587
+ 1 420
= 8581 8589
= 8580 1
* 17 6850
* 1 8592
* 5 7544
= 8594 59
= 7544 1
* 6850 17
spec 8330 17 8331
* 69 17
= 7550 7344
refl 8599
law 8601
subst 8600 69 6850 8465 8602
= 1 7550
* 420 1
* 112 70
= 8605 8606
spec 7087 5 7088
spec 8607 17 8608
subst 8604 8599 8592 8609 8602
subst 8596 8599 8597 8603 8610
subst 8596 8597 8190 8598 8611
refl 8593
law 8613
subst 8595 8592 8190 8612 8614
* 8192 6850
spec 8308 6850 8309
* 70 6850
* 148 6828
= 8619 6829
refl 8618
law 8621
subst 8620 70 8192 8316 8622
= 1 8619
spec 8291 6850 8321
subst 8624 8618 8578 8625 8622
subst 8591 8618 8616 8623 8626
subst 8591 8616 8593 8617 8627
subst 8591 8593 8191 8615 8628
refl 8579
law 8630
subst 8590 8578 8191 8629 8631
subst 8582 8583 8207 8588 8632
+ 8564 1
* 112 8634
+ 8580 325
= 8635 8636
spec 7054 8560 7055
spec 8637 5 8638
subst 8577 8579 8207 8633 8639
refl 8574
law 8641
subst 8576 8569 8207 8640 8642
+ 1 8571
= 8572 8644
refl 8570
law 8646
subst 8645 70 8192 8316 8647
subst 8573 8574 8213 8643 8648
spec 7054 1 7055
spec 6200 8561 8650
subst 8568 8570 8213 8649 8651
subst 8568 8213 8194 8230 8652
= 8186 325
= 8185 1
+ 8561 1
+ 8565 5
= 8657 1
+ 8560 13
+ 8564 8
+ 5 8634
= 8660 8661
* 17 6853
+ 8663 8
+ 8663 1
+ 5 8665
= 8664 8666
all 8667
spec 34 8560 999
spec 8668 1 8669
spec 8662 5 8670
+ 8560 8
+ 8564 18
= 8673 8634
refl 8672
law 8675
subst 8674 8 13 6401 8676
+ 8565 1
+ 8564 25
= 8678 8679
+ 8663 5
+ 8681 1
= 8682 8664
all 8683
spec 23 8560 999
spec 8684 5 8685
spec 8680 1 8686
subst 8658 8672 8659 8677 8687
subst 8658 8659 8562 8671 8688
= 8185 13
= 8184 1
* 5 8201
* 17 8204
= 8693 1
+ 5 8560
spec 5501 8560 5502
* 5 8192
+ 6184 8697
* 17 6826
+ 6187 8699
= 8700 1
+ 5 8697
+ 17 8699
= 8703 25
= 8699 1
* 64 17
spec 7157 17 7158
* 59 17
* 69 112
= 8709 7344
refl 8708
law 8711
subst 8710 59 64 8284 8712
= 1 8709
spec 84 17 8294
subst 8714 8708 8697 8715 8712
subst 8705 8708 8706 8713 8716
subst 8705 8706 8560 8707 8717
refl 8702
law 8719
subst 8704 8697 8560 8718 8720
+ 1 8699
= 8700 8722
refl 8698
law 8724
subst 8723 6184 5 6210 8725
subst 8701 8702 8695 8721 8726
spec 6217 8192 6218
subst 8694 8698 8695 8727 8728
subst 8694 8695 8561 8696 8729
= 8184 70
refl 475
law 8732
subst 8731 474 8201 8435 8733
subst 8691 8692 8561 8730 8734
refl 476
law 8736
subst 8690 475 8561 8735 8737
subst 8655 8656 8562 8689 8738
refl 477
law 8740
subst 8654 476 8562 8739 8741
subst 8559 8563 8194 8653 8742
refl 478
law 8744
subst 8558 477 8194 8743 8745
subst 8188 8540 8477 8557 8746
subst 8188 8477 8195 8539 8747
subst 8188 8195 480 8476 8748
gen 8749
gen 8750
gen 8751
mp 484 8182 8752
intro 8753
* 2452 5
* 3356 1
s 8756
= 8755 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
= 58 436
imp 8765 89
all 8766
spec 4192 193 999
spec 307 1 999
mp 307 8768 8769
= 113 127
imp 8771 89
all 8772
imp 8773 89
imp 707 186
imp 4039 8775
spec 7834 17 7835
spec 8776 112 8777
+ 193 5
= 8779 17
spec 493 5 999
+ 6 17
= 8782 1
+ 51 13
+ 168 5
= 1 8785
= 8785 1
+ 51 17
+ 8788 5
= 8789 1
+ 51 18
= 8791 216
refl 7687
law 8793
subst 8792 8 13 6401 8794
+ 8788 1
+ 51 25
= 8796 8797
spec 8239 5 8240
spec 8798 1 8799
subst 8790 7687 8784 8795 8800
= 8785 13
= 168 1
+ 5 51
spec 5501 51 5502
+ 17 51
= 1 8806
= 8806 1
+ 5 0
s 8809
+ 17 0
s 8811
= 8812 193
add0 5
law 8814
refl 8810
law 8816
subst 8813 8809 5 8815 8817
addS 5 0
law 8819
subst 8808 8810 6 8818 8820
refl 8804
law 8822
subst 8807 8804 6 8821 8823
subst 8803 8804 6352 8805 8824
refl 7
law 8826
subst 8802 6 6352 8825 8827
subst 8787 8237 8784 8801 8828
subst 8786 7 8784 8829 8827
+ 216 5
spec 8239 1 8240
spec 8238 5 8832
= 8782 42
= 6 1
+ 1 51
spec 15 1 999
spec 14 51 8837
= 1 8804
= 8804 1
+ 1 0
s 8841
= 8810 193
add0 1
law 8844
refl 8842
law 8846
subst 8843 8841 1 8845 8847
addS 1 0
law 8849
subst 8840 8842 193 8848 8850
refl 8836
law 8852
subst 8839 8836 193 8851 8853
subst 8835 8836 216 8838 8854
refl 8779
law 8856
subst 8834 193 216 8855 8857
subst 8783 8831 8784 8833 8858
subst 8783 8784 7 8830 8859
subst 8783 7 17 999 8860
mp 8780 8781 8861
intro 8862
mp 495 8778 8863
mp 8774 8864 999
mp 5523 8770 8865
* 4346 5
s 8105
= 8867 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
* 2452 1
* 2451 2451
* 2451 8877
s 8878
= 8876 8879
imp 8880 89
all 8881
= 216 2451
imp 8883 89
all 8884
imp 8885 89
spec 418 452 999
= 216 640
imp 8888 89
all 8889
imp 8890 89
imp 316 8891
imp 5701 8892
spec 323 168 999
spec 8893 436 8894
mp 5697 8895 5732
mp 4239 8896 999
mp 8886 8887 8897
* 635 762
s 8899
* 8900 5
s 8090
= 8901 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
* 633 17
* 633 4345
* 8910 8911
+ 8912 5
* 4346 8913
= 8914 8868
imp 8915 89
all 8916
imp 8917 89
* 370 5
* 370 2451
* 8919 8920
+ 8921 1
spec 8907 8922 999
* 2452 8922
* 3356 8921
s 8925
= 8924 8926
spec 8916 8921 999
= 8914 1
* 2452 8921
+ 8930 8876
* 4346 8912
+ 8932 8867
= 8933 1
+ 8930 8879
* 4345 4345
* 4345 8936
s 8937
+ 8932 8938
= 8939 1
* 585 8921
s 8941
+ 8930 8942
* 3294 8912
s 8944
+ 8932 8945
= 8946 1
+ 2452 585
* 8948 8921
s 8949
+ 4346 3294
* 8951 8912
s 8952
* 1 8912
s 8954
= 8953 8955
= 1 3385
= 3385 1
+ 370 168
* 8959 584
s 8960
+ 633 370
* 8962 591
s 8963
= 8964 1
+ 2451 585
s 8966
= 1 8951
+ 4346 1
+ 4345 1
s 8970
= 8969 8971
spec 11 2451 999
spec 8972 585 8973
refl 8948
law 8975
subst 8968 8948 8967 8974 8976
= 8964 193
* 8962 1
+ 643 375
= 8979 8980
+ 635 5
* 8982 1
+ 4949 59
= 8983 8984
all 8985
spec 80 370 999
spec 8986 168 8987
spec 8981 584 8988
refl 8961
law 8990
subst 8978 8960 8966 8989 8991
subst 8965 8967 8948 8977 8992
* 1 591
s 8994
= 3385 8995
+ 370 17
s 8997
= 1 8962
addS 370 17
law 9000
refl 8959
law 9002
subst 8999 8959 8998 9001 9003
= 635 193
+ 633 112
= 1 9006
refl 8997
law 9008
subst 9007 8997 127 999 9009
refl 633
law 9011
subst 9005 127 8997 9010 9012
subst 6364 8998 8959 9004 9013
refl 3356
law 9015
subst 8996 633 8959 9014 9016
subst 8958 8961 8948 8993 9017
subst 8957 3356 8948 9018 9016
refl 8950
law 9020
subst 8956 8948 3356 9019 9021
+ 8930 8941
s 9023
+ 8932 8944
s 9025
= 9026 193
= 1 8952
* 8951 1
* 4346 1
* 3294 1
+ 9030 9031
= 9029 9032
+ 8900 5
* 9034 1
* 8900 1
+ 9036 59
= 9035 9037
all 9038
spec 80 2452 999
spec 9039 585 9040
spec 9033 8921 9041
refl 8949
law 9043
subst 9028 8949 9023 9042 9044
refl 9024
law 9046
subst 9027 9023 8949 9045 9047
addS 8930 8941
law 9049
subst 8947 9024 8950 9048 9050
subst 8947 8950 8926 9022 9051
+ 8932 193
= 8939 9053
= 1 8944
= 8944 1
* 168 8919
* 584 8920
* 9057 9058
* 591 8911
* 1 9060
= 9061 8937
* 370 8910
= 1 9063
= 9063 1
* 168 5
* 370 9066
* 370 17
* 633 9068
= 9069 643
refl 9067
law 9071
subst 9070 9066 584 999 9072
+ 8564 6826
+ 6850 9074
+ 5 9075
= 1 9069
= 9069 1
+ 5 6850
* 6995 9079
* 6333 6833
= 9081 1
+ 9079 9074
+ 6833 1
+ 17 8256
= 9084 9085
spec 6090 6850 6091
spec 9086 9074 9087
* 51 9079
* 112 9079
+ 9089 9090
* 51 6833
* 127 6833
+ 9092 9093
= 9094 1
+ 9079 9090
+ 6833 9093
= 9097 9084
= 9093 1
+ 6826 8564
+ 1 6851
= 8224 9101
spec 15 6826 999
spec 9102 8564 9103
* 112 6850
+ 148 9105
* 127 6828
+ 146 9107
= 9108 1
+ 6826 9105
+ 6851 9107
= 9111 8224
= 9107 1
* 5 420
* 17 6821
= 9115 70
refl 9114
law 9117
subst 9116 420 6828 7249 9118
* 6826 17
* 6851 1
* 17 6697
= 9121 9122
spec 8292 112 8293
spec 9123 17 9124
* 148 17
* 146 112
= 9127 7344
refl 9126
law 9129
subst 9128 148 6826 7585 9130
= 1 9127
* 146 1
* 127 70
= 9133 9134
spec 7560 5 7561
spec 9135 17 9136
subst 9132 9126 9105 9137 9130
subst 9113 9126 9120 9131 9138
subst 9113 9120 9114 9125 9139
subst 9113 9114 8564 9119 9140
refl 9110
law 9142
subst 9112 9105 8564 9141 9143
+ 1 9107
= 9108 9145
refl 9106
law 9147
subst 9146 148 6826 7585 9148
subst 9109 9110 9100 9144 9149
* 127 25
+ 146 6697
= 9151 9152
* 436 8
+ 6699 6349
= 9154 9155
all 9156
spec 74 112 999
spec 9157 5 9158
spec 9153 6850 9159
subst 9099 9106 9100 9150 9160
subst 9099 9100 9074 9104 9161
refl 9096
law 9163
subst 9098 9090 9074 9162 9164
+ 1 9093
= 9094 9166
= 9092 1
* 51 6850
+ 217 9169
+ 1356 7631
= 9171 1
+ 5 9169
+ 17 7631
= 9174 25
spec 56 6850 999
refl 9173
law 9177
subst 9175 9169 6850 9176 9178
+ 1 7631
= 9171 9180
refl 9170
law 9182
subst 9181 217 5 7645 9183
subst 9172 9173 9079 9179 9184
spec 7652 6850 7658
subst 9168 9170 9079 9185 9186
refl 9091
law 9188
subst 9167 9089 9079 9187 9189
subst 9095 9096 9083 9165 9190
spec 7753 9079 7754
subst 9082 9091 9083 9191 9192
subst 9082 9083 9076 9088 9193
* 6995 9066
* 6333 9068
= 9196 7751
= 9068 1
* 8788 5
* 6995 17
= 9200 1
+ 217 69
+ 1356 420
= 9203 1
+ 5 69
+ 17 420
= 9206 25
refl 9205
law 9208
subst 9207 69 6850 8465 9209
= 9203 8589
refl 9202
law 9212
subst 9211 217 5 7645 9213
subst 9204 9205 9079 9210 9214
= 7732 7735
spec 6356 17 6357
spec 9216 5 9217
subst 9201 9202 9079 9215 9218
= 9068 8192
= 370 1
spec 3854 51 3855
= 1 7203
= 7203 1
= 7208 193
add0 17
law 9226
refl 8812
law 9228
subst 9225 8811 17 9227 9229
addS 17 0
law 9231
subst 9224 8812 168 9230 9232
refl 8806
law 9234
subst 9223 8806 168 9233 9235
subst 9221 8806 8788 9222 9236
refl 9066
law 9238
subst 9220 168 8788 9237 9239
subst 9198 9199 9079 9219 9240
refl 9195
law 9242
subst 9197 9066 9079 9241 9243
* 1 9068
= 9069 9245
subst 9246 370 6995 7221 9072
subst 9078 9195 9080 9244 9247
subst 9078 9080 9076 9194 9248
subst 9077 9067 9076 9249 9072
+ 5 6826
* 8788 9251
+ 17 6851
* 6995 9253
= 9254 1
+ 6850 8564
+ 9251 9256
+ 6828 8663
+ 9253 9258
= 9259 1
+ 6826 9256
+ 5 9261
+ 6851 9258
+ 17 9263
= 9264 25
= 9263 1
+ 6850 9100
+ 6851 8663
+ 6828 9268
= 9269 8256
refl 9267
law 9271
subst 9270 9100 9074 9104 9272
+ 6851 8256
+ 6828 8224
= 9274 9275
+ 6966 8
+ 6966 1
+ 5 9278
= 9277 9279
all 9280
spec 34 6826 999
spec 9281 6850 9282
spec 9276 8564 9283
subst 9266 9267 9075 9273 9284
refl 9262
law 9286
subst 9265 9261 9075 9285 9287
+ 9253 1
+ 17 8224
= 9289 9290
spec 6090 6826 6091
spec 9291 9256 9292
subst 9260 9262 9076 9288 9293
* 51 9251
* 17 9251
+ 9295 9296
* 51 9253
* 112 9253
+ 9298 9299
= 9300 1
+ 9251 9296
+ 9253 9299
= 9303 9289
= 9299 1
+ 69 8699
* 112 6851
+ 420 9307
= 9308 1
+ 6850 8699
+ 6828 9307
= 9311 8256
= 9307 1
* 6850 112
spec 8330 112 8331
* 420 127
= 9316 6689
refl 8709
law 9318
subst 9317 69 6850 8465 9319
= 1 9316
spec 8607 112 8608
subst 9321 8709 8699 9322 9319
subst 9313 8709 9314 9320 9323
subst 9313 9314 8564 9315 9324
refl 9310
law 9326
subst 9312 8699 8564 9325 9327
+ 1 9307
= 9308 9329
refl 9306
law 9331
subst 9330 69 6850 8465 9332
subst 9309 9310 9256 9328 9333
* 112 25
+ 420 325
= 9335 9336
spec 7054 5 7055
spec 9337 6826 9338
subst 9305 9306 9256 9334 9339
refl 9302
law 9341
subst 9304 9296 9256 9340 9342
+ 1 9299
= 9300 9344
= 9298 1
+ 217 8367
* 51 6851
+ 1356 9348
= 9349 1
+ 5 8367
+ 17 9348
= 9352 25
spec 56 6826 999
refl 9351
law 9355
subst 9353 8367 6826 9354 9356
+ 1 9348
= 9349 9358
refl 9347
law 9360
subst 9359 217 5 7645 9361
subst 9350 9351 9251 9357 9362
spec 7652 6826 7658
subst 9346 9347 9251 9363 9364
refl 9297
law 9366
subst 9345 9295 9251 9365 9367
subst 9301 9302 9257 9343 9368
spec 9216 9251 9217
subst 9255 9297 9257 9369 9370
subst 9255 9257 9076 9294 9371
* 8788 8919
* 6995 8910
= 9374 7732
= 8910 1
* 6995 5
* 6333 17
= 9378 1
+ 217 148
+ 1356 146
= 9381 1
+ 5 148
+ 17 146
= 9384 25
refl 9383
law 9386
subst 9385 148 6826 7585 9387
+ 1 146
= 9381 9389
refl 9380
law 9391
subst 9390 217 5 7645 9392
subst 9382 9383 9251 9388 9393
spec 7753 5 7754
subst 9379 9380 9251 9394 9395
= 8910 8192
refl 8919
law 9398
subst 9397 370 6995 7221 9399
subst 9376 9377 9251 9396 9400
refl 9373
law 9402
subst 9375 8919 9251 9401 9403
* 1 8910
= 9063 9405
refl 9057
law 9407
subst 9406 168 8788 9237 9408
subst 9065 9373 9252 9404 9409
subst 9065 9252 9076 9372 9410
subst 9065 9076 9067 9250 9411
subst 9065 9067 2451 9073 9412
subst 9064 9057 2451 9413 9408
* 4345 1
= 9415 8937
= 1 9060
= 9060 1
* 584 370
* 9419 2451
* 591 633
* 9421 4345
* 1 4345
= 9422 9423
* 591 1
= 9425 8994
spec 66 584 999
spec 9426 370 9427
refl 9420
law 9429
subst 9424 9419 2451 9428 9430
= 1 9422
* 9421 1
* 591 643
= 9433 9434
* 762 5
* 9436 1
* 762 59
= 9437 9438
all 9439
spec 86 584 999
spec 9440 370 9441
spec 9435 2451 9442
subst 9432 9420 9058 9443 9430
subst 9418 9420 8877 9431 9444
refl 9058
law 9446
subst 9417 9058 8877 9445 9447
refl 8878
law 9449
subst 9416 8877 9058 9448 9450
subst 9062 2451 9057 9414 9451
* 8910 1
* 3294 9453
* 9063 9425
= 9454 9455
* 3340 59
* 762 1
* 640 9458
= 9457 9459
all 9460
* 1214 59
* 952 70
= 9462 9463
all 9464
all 9465
spec 426 168 999
spec 9466 584 9467
spec 9461 8919 9468
spec 9456 8920 9469
subst 9056 9059 8878 9452 9470
refl 8941
law 9472
subst 9055 8941 8878 9471 9473
refl 8935
law 9475
subst 9054 8878 8941 9474 9476
subst 8940 8943 8926 9052 9477
+ 8932 1
= 8933 9479
refl 8931
law 9481
subst 9480 8876 8879 999 9482
subst 8934 8935 8926 9478 9483
+ 8912 1
* 4346 9485
+ 8932 9030
= 9486 9487
* 8900 8
+ 8901 9036
= 9489 9490
all 9491
spec 74 2452 999
spec 9492 8921 9493
spec 9488 1 9494
subst 8929 8931 8926 9484 9495
mp 8927 8928 9496
intro 9497
mp 8918 8923 9498
intro 9499
mp 8909 999 9500
intro 9501
gen 9502
mp 8882 8898 9503
intro 9504
dne 9505
mp 8875 999 9506
intro 9507
gen 9508
mp 8767 8866 9509
intro 9510
dne 9511
mp 8764 999 9512
intro 9513
gen 9514
mp 450 999 9515
intro 9516
dne 9517
intro 9518
intro 9519
intro 9520
intro 9521
gen 9522
gen 9523
gen 9524
gen 9525
mp 473 8754 9526
intro 9527
* 6821 69
= 9529 1
* 112 83
* 112 69
* 127 9532
= 9533 1
* 112 7156
* 146 148
= 1 9536
spec 9135 70 9136
refl 422
law 9539
subst 9537 422 9535 9538 9540
= 9533 6697
= 9532 1
* 17 148
= 1 9544
= 9544 1
= 9544 70
refl 7156
law 9548
subst 9547 70 8192 8316 9549
subst 9546 8697 8560 8718 9550
subst 9545 7156 8560 9551 9549
* 17 64
= 9105 1
* 1 69
= 9114 59
refl 9555
law 9557
subst 9556 69 6850 8465 9558
* 8192 5
spec 8308 5 8309
* 70 5
= 9126 8192
refl 9562
law 9564
subst 9563 70 8192 8316 9565
= 1 9126
spec 8291 5 8321
subst 9567 9562 9553 9568 9565
subst 9554 9562 9560 9566 9569
subst 9554 9560 9555 9561 9570
subst 9554 9555 8560 9559 9571
= 9532 325
refl 83
law 9574
subst 9573 59 64 8284 9575
subst 9543 9553 8560 9572 9576
subst 9543 8560 7156 9552 9577
refl 9531
law 9579
subst 9542 83 7156 9578 9580
subst 9534 9535 422 9541 9581
spec 7559 59 7562
subst 9530 9531 422 9582 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 427 9528 9588
intro 9589
spec 409 1 999
mp 316 9591 999
* 168 1
* 17 8189
s 9594
= 9593 9595
imp 9596 89
all 9597
imp 9598 89
s 59
* 6 9600
= 9601 413
spec 9597 9600 999
s 64
* 193 9604
* 1 1
* 1 9606
s 9607
= 9605 9608
subst 2777 5 193 999 2779
* 6 5
s 9611
* 252 9612
= 9613 1
+ 9606 9607
+ 9606 9615
+ 9606 9616
+ 1 9617
+ 1 9618
+ 1 9619
+ 51 9620
+ 51 9621
* 193 193
* 193 9623
s 9624
* 6 6
* 6 9626
s 9627
= 1 9628
= 9628 1
+ 9621 51
+ 411 412
+ 411 9632
+ 411 9633
+ 5 9634
+ 5 9635
+ 5 9636
+ 51 9637
+ 9638 51
= 9639 1
+ 9620 51
+ 51 9641
+ 9637 51
+ 51 9643
= 9644 216
= 9643 1
+ 51 9619
+ 1 9647
spec 7688 9619 7690
+ 9619 51
+ 1 9650
+ 9636 51
+ 5 9652
= 9653 8
= 9652 1
+ 51 9618
+ 1 9656
spec 7688 9618 7690
+ 9618 51
+ 1 9659
+ 9635 51
+ 5 9661
= 9662 8
= 9661 1
+ 51 9617
+ 1 9665
spec 7688 9617 7690
+ 9617 51
+ 1 9668
+ 9634 51
+ 5 9670
= 9671 8
= 9670 1
+ 51 9616
+ 9606 9674
+ 411 216
+ 411 1
+ 51 9677
= 9676 9678
+ 8189 8
+ 8189 1
+ 5 9681
= 9680 9682
all 9683
spec 34 9606 999
spec 9684 51 9685
spec 9679 9616 9686
+ 9616 51
+ 9606 9688
+ 9633 51
+ 411 9690
= 9691 9677
= 9690 1
+ 51 9615
+ 9606 9694
spec 9679 9615 9686
+ 9615 51
+ 9606 9697
+ 9632 51
+ 411 9699
= 9700 9677
= 9699 1
+ 51 9607
+ 9606 9703
spec 9679 9607 9686
+ 9607 51
+ 9606 9706
+ 412 51
+ 411 9708
= 9709 9677
+ 412 1
+ 1 412
= 9711 9712
spec 15 9607 999
spec 9713 51 9714
refl 9707
law 9716
subst 9710 9706 9703 9715 9717
+ 9632 1
+ 411 9711
= 9719 9720
+ 8189 5
+ 9722 1
= 9723 9680
all 9724
spec 23 9606 999
spec 9725 9607 9726
spec 9721 51 9727
subst 9702 9707 9704 9718 9728
subst 9702 9704 9694 9705 9729
refl 9698
law 9731
subst 9701 9697 9694 9730 9732
+ 9633 1
+ 411 9719
= 9734 9735
spec 9725 9615 9726
spec 9736 51 9737
subst 9693 9698 9695 9733 9738
subst 9693 9695 9674 9696 9739
refl 9689
law 9741
subst 9692 9688 9674 9740 9742
+ 9634 1
+ 411 9734
= 9744 9745
spec 9725 9616 9726
spec 9746 51 9747
subst 9673 9689 9675 9743 9748
subst 9673 9675 9665 9687 9749
refl 9669
law 9751
subst 9672 9668 9665 9750 9752
+ 9635 1
+ 5 9744
= 9754 9755
spec 22 9617 6133
spec 9756 51 9757
subst 9664 9669 9666 9753 9758
subst 9664 9666 9656 9667 9759
refl 9660
law 9761
subst 9663 9659 9656 9760 9762
+ 9636 1
+ 5 9754
= 9764 9765
spec 22 9618 6133
spec 9766 51 9767
subst 9655 9660 9657 9763 9768
subst 9655 9657 9647 9658 9769
refl 9651
law 9771
subst 9654 9650 9647 9770 9772
+ 9637 1
+ 5 9764
= 9774 9775
spec 22 9619 6133
spec 9776 51 9777
subst 9646 9651 9648 9773 9778
subst 9646 9648 9621 9649 9779
refl 9642
law 9781
subst 9645 9641 9621 9780 9782
+ 9638 1
+ 51 9774
= 9784 9785
spec 8239 9620 8240
spec 9786 51 9787
subst 9640 9642 9622 9783 9788
s 9621
= 1 9639
+ 9621 0
s 9792
+ 9638 0
s 9794
= 9795 193
add0 9621
law 9797
refl 9793
law 9799
subst 9796 9792 9621 9798 9800
addS 9621 0
law 9802
subst 9640 9793 9790 9801 9803
refl 9631
law 9805
subst 9791 9631 9790 9804 9806
= 9628 193
= 9627 1
+ 1 9606
+ 1 9810
+ 51 9811
* 216 9812
+ 5 411
+ 5 9814
+ 51 9815
* 6352 9816
= 9817 1
+ 1 9616
+ 9812 9819
+ 5 9633
+ 9816 9821
= 9822 1
+ 9811 9819
+ 51 9824
+ 9815 9821
+ 51 9826
= 9827 216
= 9826 1
+ 9810 9819
+ 1 9830
+ 9814 9821
+ 5 9832
= 9833 8
= 9832 1
+ 9606 9819
+ 1 9836
+ 411 9821
+ 5 9838
= 9839 8
+ 411 8
+ 5 9677
= 9841 9842
spec 9684 1 9685
spec 9843 9616 9844
refl 9837
law 9846
subst 9840 9836 9618 9845 9847
+ 9814 1
= 9849 9842
spec 22 9606 6133
spec 9850 9819 9851
subst 9835 9837 9619 9848 9852
refl 9831
law 9854
subst 9834 9830 9619 9853 9855
+ 9815 1
+ 5 9849
= 9857 9858
spec 22 9810 6133
spec 9859 9819 9860
subst 9829 9831 9620 9856 9861
refl 9825
law 9863
subst 9828 9824 9620 9862 9864
+ 9816 1
+ 51 9857
= 9866 9867
spec 8239 9811 8240
spec 9868 9819 9869
subst 9823 9825 9621 9865 9870
* 51 9812
* 1 9812
+ 9872 9873
* 51 9816
* 5 9816
+ 9875 9876
= 9877 1
+ 9812 9873
+ 9816 9876
= 9880 9866
= 9876 1
* 1 9811
+ 52 9883
* 5 9815
+ 6184 9885
= 9886 1
+ 1 9883
+ 5 9885
= 9889 8
= 9885 1
* 1 9810
+ 9606 9892
* 5 9814
+ 411 9894
= 9895 9677
* 5 8
+ 411 59
= 9897 9898
spec 73 1 6238
spec 9899 9606 9900
refl 9893
law 9902
subst 9896 9892 9615 9901 9903
spec 9899 9810 9900
subst 9891 9893 9616 9904 9905
refl 9888
law 9907
subst 9890 9883 9616 9906 9908
+ 1 9885
= 9886 9910
refl 9884
law 9912
subst 9911 52 1 6246 9913
subst 9887 9888 9819 9909 9914
spec 6253 9811 6254
subst 9882 9884 9819 9915 9916
refl 9879
law 9918
subst 9881 9873 9819 9917 9919
+ 1 9876
= 9877 9921
= 9875 1
* 51 9811
+ 8364 9924
* 51 9815
+ 8364 9926
= 9927 1
+ 51 9924
+ 51 9926
= 9930 216
= 9926 1
* 51 9810
+ 55 9933
* 51 9814
+ 217 9935
= 9936 1
+ 1 9933
+ 5 9935
= 9939 8
= 9935 1
* 51 9606
+ 55 9942
* 51 411
+ 217 9944
= 9945 1
+ 1 9942
+ 5 9944
= 9948 8
spec 56 9606 999
refl 9947
law 9951
subst 9949 9942 9606 9950 9952
+ 1 9944
= 9945 9954
refl 9943
law 9956
subst 9955 55 1 6756 9957
subst 9946 9947 9810 9953 9958
spec 7656 1 7657
spec 7655 9606 9960
subst 9941 9943 9810 9959 9961
refl 9938
law 9963
subst 9940 9933 9810 9962 9964
+ 1 9935
= 9936 9966
refl 9934
law 9968
subst 9967 55 1 6756 9969
subst 9937 9938 9811 9965 9970
spec 7655 9810 9960
subst 9932 9934 9811 9971 9972
refl 9929
law 9974
subst 9931 9924 9811 9973 9975
+ 1 9926
= 9927 9977
refl 9925
law 9979
subst 9978 8364 51 8379 9980
subst 9928 9929 9812 9976 9981
spec 8386 9811 8387
subst 9923 9925 9812 9982 9983
refl 9874
law 9985
subst 9922 9872 9812 9984 9986
subst 9878 9879 9820 9920 9987
spec 6356 1 6357
spec 6355 9812 9989
subst 9818 9874 9820 9988 9990
subst 9818 9820 9621 9871 9991
* 216 9623
* 6352 9626
= 9994 6353
= 9626 1
* 216 216
* 6352 6352
= 9998 1
+ 216 9810
spec 8238 9810 8832
* 1 216
+ 8384 10002
* 51 6352
* 5 6352
+ 10004 10005
= 10006 1
+ 216 10002
+ 6352 10005
= 10009 8237
= 10005 1
+ 52 9606
+ 6184 411
+ 1 411
= 10013 10014
refl 10012
law 10016
subst 10015 52 1 6246 10017
spec 6253 1 6254
subst 10011 10012 9810 10018 10019
refl 10008
law 10021
subst 10010 10002 9810 10020 10022
+ 1 10005
= 10006 10024
= 10004 1
+ 8364 217
= 10027 1
+ 51 55
+ 51 217
= 10030 216
refl 10029
law 10032
subst 10031 55 1 6756 10033
+ 1 217
= 10027 10035
refl 8385
law 10037
subst 10036 8364 51 8379 10038
subst 10028 10029 216 10034 10039
spec 8386 1 8387
subst 10026 8385 216 10040 10041
refl 10003
law 10043
subst 10025 8384 216 10042 10044
subst 10007 10008 10000 10023 10045
spec 6355 216 9989
subst 9999 10003 10000 10046 10047
subst 9999 10000 9812 10001 10048
* 216 193
* 6352 6
= 10051 6353
refl 10050
law 10053
subst 10052 193 216 8855 10054
* 1 6
= 9626 10056
refl 9623
law 10058
subst 10057 193 216 8855 10059
subst 9996 10050 9997 10055 10060
subst 9996 9997 9812 10049 10061
refl 9993
law 10063
subst 9995 9623 9812 10062 10064
* 1 9626
= 9627 10066
refl 9624
law 10068
subst 10067 193 216 8855 10069
subst 9809 9993 9813 10065 10070
subst 9809 9813 9621 9992 10071
refl 9625
law 10073
subst 9808 9624 9621 10072 10074
subst 9630 9790 9631 9807 10075
subst 9630 9631 9622 9789 10076
subst 9629 9625 9622 10077 10074
+ 51 216
+ 51 9810
* 10079 10080
+ 51 6352
+ 51 9814
* 10082 10083
= 10084 1
+ 1 9819
+ 51 10086
+ 10080 10087
+ 5 9821
+ 51 10089
+ 10083 10090
= 10091 1
+ 9810 10087
+ 51 10093
+ 9814 10090
+ 51 10095
= 10096 216
= 10095 1
+ 9606 10087
+ 1 10099
+ 411 10090
+ 5 10101
= 10102 8
= 10101 1
+ 9606 10086
+ 51 10105
+ 411 10089
+ 51 10107
= 10108 216
= 10107 1
spec 9843 9819 9844
subst 10110 9837 9619 9848 10111
refl 10106
law 10113
subst 10109 10105 9619 10112 10114
spec 9679 10086 9686
subst 10104 10106 9647 10115 10116
refl 10100
law 10118
subst 10103 10099 9647 10117 10119
spec 9850 10087 9851
subst 10098 10100 9648 10120 10121
subst 10098 9648 9621 9649 10122
refl 10094
law 10124
subst 10097 10093 9621 10123 10125
+ 10083 1
+ 51 9849
= 10127 10128
spec 8239 9810 8240
spec 10129 10087 10130
subst 10092 10094 9622 10126 10131
* 51 10080
* 216 10080
+ 10133 10134
* 51 10083
* 6352 10083
+ 10136 10137
= 10138 1
+ 10080 10134
+ 10083 10137
= 10141 10127
= 10137 1
+ 1 9615
+ 10080 10144
+ 5 9632
+ 10083 10146
= 10147 1
+ 9810 10144
+ 51 10149
+ 9814 10146
+ 51 10151
= 10152 216
= 10151 1
+ 9606 10144
+ 1 10155
+ 411 10146
+ 5 10157
= 10158 8
spec 9843 9615 9844
refl 10156
law 10161
subst 10159 10155 9819 10160 10162
spec 9850 10144 9851
subst 10154 10156 10086 10163 10164
refl 10150
law 10166
subst 10153 10149 10086 10165 10167
spec 10129 10144 10130
subst 10148 10150 10087 10168 10169
* 1 10080
+ 10133 10171
* 5 10083
+ 10136 10173
= 10174 1
+ 10080 10171
+ 10083 10173
= 10177 10127
= 10173 1
+ 52 9892
+ 6184 9894
= 10181 1
+ 1 9892
+ 5 9894
= 10184 8
refl 10183
law 10186
subst 10185 9892 9615 9901 10187
+ 1 9894
= 10181 10189
refl 10180
law 10191
subst 10190 52 1 6246 10192
subst 10182 10183 10144 10188 10193
spec 6253 9810 6254
subst 10179 10180 10144 10194 10195
refl 10176
law 10197
subst 10178 10171 10144 10196 10198
+ 1 10173
= 10174 10200
= 10136 1
+ 8364 9933
+ 8364 9935
= 10204 1
+ 51 9933
+ 51 9935
= 10207 216
refl 10206
law 10209
subst 10208 9933 9810 9962 10210
= 10204 9966
refl 10203
law 10213
subst 10212 8364 51 8379 10214
subst 10205 10206 10080 10211 10215
spec 8386 9810 8387
subst 10202 10203 10080 10216 10217
refl 10172
law 10219
subst 10201 10133 10080 10218 10220
subst 10175 10176 10145 10199 10221
spec 6355 10080 9989
subst 10143 10172 10145 10222 10223
subst 10143 10145 10087 10170 10224
refl 10140
law 10226
subst 10142 10134 10087 10225 10227
+ 1 10137
= 10138 10229
refl 10135
law 10231
subst 10230 10133 10080 10218 10232
subst 10139 10140 10088 10228 10233
* 10082 1
+ 55 6353
= 10235 10236
spec 6356 216 6357
spec 10237 10080 10238
subst 10085 10135 10088 10234 10239
subst 10085 10088 9622 10132 10240
* 193 1
s 10242
* 10079 10243
* 10082 9612
= 10245 10235
= 9612 1
+ 9810 51
+ 9814 51
= 10249 1
+ 51 9606
+ 1 10251
spec 7688 9606 7690
+ 9606 51
+ 1 10254
+ 411 51
+ 5 10256
= 10257 8
= 9677 10014
spec 15 9606 999
spec 10259 51 10260
refl 10255
law 10262
subst 10258 10254 10251 10261 10263
spec 9850 51 9851
subst 10250 10255 10252 10264 10265
subst 10250 10252 10080 10253 10266
s 9810
= 1 10249
+ 9810 0
s 10270
+ 9814 0
s 10272
= 10273 193
add0 9810
law 10275
refl 10271
law 10277
subst 10274 10270 9810 10276 10278
addS 9810 0
law 10280
subst 10250 10271 10268 10279 10281
refl 10248
law 10283
subst 10269 10248 10268 10282 10284
= 9612 193
= 9611 1
* 216 1
* 6352 5
= 10289 1
+ 55 9606
+ 217 411
= 10292 10014
refl 10291
law 10294
subst 10293 55 1 6756 10295
spec 6355 1 9989
subst 10290 10291 9810 10296 10297
= 9611 64
refl 10242
law 10300
subst 10299 193 216 8855 10301
subst 10287 10288 9810 10298 10302
refl 10243
law 10304
subst 10286 10242 9810 10303 10305
subst 10247 10268 10248 10285 10306
subst 10247 10248 10080 10267 10307
refl 10244
law 10309
subst 10246 10243 10080 10308 10310
* 1 9612
= 9613 10312
s 193
= 252 1
+ 216 51
+ 6352 51
= 10317 1
+ 51 8836
+ 51 8804
= 10320 216
refl 10319
law 10322
subst 10321 8836 216 8838 10323
spec 8238 51 8832
subst 10318 10319 10079 10324 10325
s 216
= 1 10317
+ 216 0
s 10329
+ 6352 0
s 10331
= 10332 193
add0 216
law 10334
refl 10330
law 10336
subst 10333 10329 216 10335 10337
addS 216 0
law 10339
subst 10318 10330 10327 10338 10340
refl 10316
law 10342
subst 10328 10316 10327 10341 10343
= 252 193
refl 10314
law 10346
subst 10345 193 216 8855 10347
subst 10315 10327 10316 10344 10348
subst 10315 10316 10079 10326 10349
* 10314 10243
refl 10351
law 10352
subst 10313 10314 10079 10350 10353
subst 9614 10244 10081 10311 10354
subst 9614 10081 9622 10241 10355
subst 9614 9622 9625 10078 10356
subst 9609 193 5 9610 10357
mp 9602 9603 10358
intro 10359
mp 9599 999 10360
intro 10361
gen 10362
mp 196 9592 10363
intro 10364
dne 10365
intro 10366
gen 10367
mp 419 9590 10368
intro 10369
spec 198 1 999
= 0 1
imp 10372 89
imp 316 10373
spec 189 0 999
spec 10374 1 10375
mp 316 10376 999
subst 995 1 0 999 5074
mp 10372 10377 10378
intro 10379
mp 192 10371 10380
intro 10381
gen 10382
mp 410 10370 10383
intro 10384
imp 397 89
all 10386
= 4739 17
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 688 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
* 193 5
spec 387 10398 999
spec 10397 17 10399
imp 696 89
all 10401
imp 10402 89
spec 10401 1 999
imp 4746 696
* 453 1
+ 10406 5
= 10407 584
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 2110 10412
imp 10413 89
imp 10414 2119
all 10415
= 390 591
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 241 10421
imp 10422 89
= 591 243
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 241 10428
imp 10429 89
imp 10423 10430
all 10431
all 10432
spec 401 112 999
spec 10433 17 10434
spec 10416 5 10435
spec 10405 1 10436
mp 397 10437 999
mp 250 10404 10438
intro 10439
mp 10403 999 10440
intro 10441
gen 10442
mp 10387 10400 10443
intro 10444
dne 10445
gen 10446
gen 10447
gen 10448
mp 408 10385 10449
intro 10450
mp 396 999 4885
intro 10452
dne 10453
mp 241 999 10454
mp 394 999 999
intro 10456
intro 10457
mp 396 999 10458
intro 10459
dne 10460
spec 536 1 999
= 436 1
= 1 4898
subst 10464 390 127 999 4909
subst 10463 390 243 4910 10465
mp 244 10462 10466
intro 10467
mp 538 999 10468
intro 10469
gen 10470
mp 393 10461 10471
intro 10472
dne 10473
mp 247 10455 10474
intro 10475
intro 10476
gen 10477
gen 10478
gen 10479
gen 10480
mp 402 10451 10481
intro 10482
= 376 168
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 374 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 386 10493
all 10494
= 7 168
imp 10496 89
all 10497
imp 10498 89
+ 9593 5
= 10500 0
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10499 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
ind 386
+ 58 0
= 10512 0
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 307 10517
imp 10518 89
spec 10508 0 999
mp 307 999 8769
* 193 0
+ 10522 0
= 10523 0
spec 10514 0 999
* 6 0
+ 10526 0
= 10527 1
mul0 193
law 10529
add0 10522
law 10531
subst 10528 10522 0 10530 10532
mp 10524 10525 10533
intro 10534
mp 10516 10521 10535
intro 10536
mp 10519 10520 10537
intro 10538
mp 10510 10511 10539
+ 643 5
= 10541 370
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 7857 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
mp 380 999 999
intro 10552
intro 10553
mp 382 999 10554
intro 10555
dne 10556
+ 4949 5
= 10558 633
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 7948 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
= 6 370
imp 10569 89
= 2376 633
imp 10571 89
all 10572
imp 10573 89
+ 643 168
= 10575 370
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10574 10580
imp 10581 89
spec 10566 6 999
imp 8803 89
= 886 5
imp 10585 89
all 10586
imp 10587 89
imp 10584 10588
imp 1524 10589
spec 210 6 999
spec 10590 370 10591
mp 4060 10592 999
mp 10570 10593 999
mp 10574 999 10594
+ 375 6
= 10596 168
spec 10577 1 999
+ 640 168
= 10599 1
s 376
s 4932
= 10602 193
refl 10601
law 10604
subst 10603 376 17 999 10605
addS 375 5
law 10607
subst 10600 10601 168 10606 10608
mp 10597 10598 10609
intro 10610
mp 10579 10595 10611
intro 10612
mp 10582 10583 10613
intro 10614
mp 10568 999 10615
intro 10616
+ 643 0
= 10618 370
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 5701 10623
imp 10624 89
spec 10566 0 999
spec 307 112 999
mp 5701 999 10627
* 370 193
+ 10629 0
= 10630 168
spec 10620 193 999
+ 5378 0
= 10633 1
+ 375 370
= 5219 1
+ 64 1
+ 64 168
= 10637 10638
= 1 633
= 1 168
refl 6
law 10642
subst 10641 6 370 999 10643
refl 370
law 10645
subst 10640 370 6 10644 10646
+ 58 6
refl 10648
law 10649
subst 10639 6 370 10647 10650
subst 10636 10596 168 10609 10651
mulS 370 1
law 10653
add0 10629
law 10655
subst 10634 10629 10635 10654 10656
subst 10634 10635 168 10652 10657
mp 10631 10632 10658
intro 10659
mp 10622 10628 10660
intro 10661
mp 10625 10626 10662
intro 10663
mp 10568 999 10664
intro 10665
mp 10570 10617 10666
intro 10667
dne 10668
mp 10568 999 10669
intro 10670
gen 10671
mp 379 10557 10672
intro 10673
dne 10674
intro 10675
mp 382 999 5109
intro 10677
dne 10678
mp 374 10676 10679
mp 10551 999 10680
intro 10681
gen 10682
mp 385 999 10683
intro 10684
dne 10685
intro 10686
gen 10687
mp 10495 10540 10688
gen 10689
mp 388 10483 10690
intro 10691
= 8 370
imp 10693 89
all 10694
imp 10695 89
imp 10696 355
imp 316 10697
all 10698
imp 10699 359
imp 10700 89
imp 10701 89
imp 316 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 367 10707
all 10708
= 8 0
imp 10710 89
all 10711
imp 10712 89
imp 10713 355
imp 316 10714
all 10715
imp 10716 200
imp 10717 89
imp 10718 89
imp 316 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
ind 367
= 59 168
imp 10726 89
all 10727
imp 10728 89
imp 10713 10729
imp 316 10730
all 10731
imp 102 89
imp 10732 10733
imp 10734 89
imp 10735 89
imp 307 10736
imp 10737 89
spec 10722 193 999
= 216 0
imp 10740 89
all 10741
imp 10742 89
spec 181 0 999
imp 108 316
imp 312 10745
all 10746
spec 125 51 999
spec 10747 1 10748
spec 10746 0 10749
mp 316 10750 999
mp 10713 10751 999
mp 10743 10744 10752
intro 10753
dne 10754
intro 10755
intro 10756
gen 10757
mp 10732 999 10758
mp 102 10759 4721
intro 10760
mp 10735 10521 10761
intro 10762
mp 10738 10739 10763
intro 10764
mp 10724 10725 10765
= 8 633
imp 10767 89
all 10768
imp 10769 89
imp 10770 355
imp 316 10771
all 10772
imp 707 89
imp 10773 10774
imp 10775 89
imp 10776 89
imp 316 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
* 5 168
= 216 10783
imp 10784 89
all 10785
imp 10786 89
* 17 370
= 59 10788
imp 10789 89
all 10790
imp 10791 89
imp 10696 10792
imp 316 10793
all 10794
= 113 10783
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10795 10800
imp 10801 89
imp 10802 89
imp 10787 10803
imp 10804 89
spec 10780 10056 999
= 216 168
imp 10807 89
all 10808
imp 10809 89
spec 323 1 999
spec 322 6 10811
mp 316 10812 999
spec 307 5 999
mp 10810 10813 10814
mp 10787 999 10815
imp 10641 89
= 70 112
imp 10818 89
all 10819
imp 10820 89
= 70 148
imp 10822 89
all 10823
imp 10824 89
imp 10821 10825
spec 336 1 999
spec 335 5 10827
spec 10826 168 10828
imp 435 488
imp 316 10830
spec 10831 1 999
mp 316 10832 999
spec 338 17 8071
spec 209 168 5475
mp 10696 10835 999
mp 10817 10836 999
mp 374 10834 10837
mp 351 10833 10838
mp 355 10829 10839
mp 10792 999 10840
intro 10841
= 64 10783
spec 10790 5 999
= 8192 10788
subst 995 1 168 999 5074
* 1 370
= 375 10847
spec 66 168 999
spec 10848 5 10849
subst 10845 168 1 10846 10850
mp 10843 10844 10851
intro 10852
mp 10792 999 10853
intro 10854
mp 10817 10842 10855
intro 10856
dne 10857
intro 10858
intro 10859
gen 10860
mp 10795 999 10861
= 8 10783
imp 10863 89
all 10864
imp 10865 89
spec 3846 1 3847
spec 5642 10056 10867
mp 121 10868 999
spec 346 1 999
spec 345 6 10870
mp 10810 10871 10814
mp 10866 10869 10872
mp 10799 10862 10873
intro 10874
mp 10802 10816 10875
intro 10876
mp 10805 10806 10877
intro 10878
intro 10879
mp 121 999 999
intro 10881
intro 10882
mp 360 999 10883
intro 10884
dne 10885
mp 121 10880 10886
intro 10887
mp 358 999 999
intro 10889
intro 10890
mp 360 999 10891
intro 10892
dne 10893
mp 358 10888 10894
intro 10895
mp 361 999 999
intro 10897
intro 10898
mp 363 999 10899
intro 10900
dne 10901
mp 361 10896 10902
intro 10903
mp 363 999 4017
intro 10905
dne 10906
mp 316 10904 10907
intro 10908
mp 364 10909 999
mp 10782 999 10910
intro 10911
gen 10912
mp 366 999 10913
intro 10914
dne 10915
intro 10916
gen 10917
mp 10709 10766 10918
gen 10919
mp 369 10692 10920
intro 10921
+ 6187 1
= 10923 69
imp 10924 89
all 10925
imp 10926 89
= 25 6187
imp 10928 89
all 10929
imp 10930 89
= 113 7040
imp 10932 89
all 10933
imp 10934 89
+ 7040 1
= 10936 5
imp 10937 89
all 10938
imp 10939 89
imp 10940 121
imp 10935 10941
spec 5643 6184 5644
spec 10942 59 10943
= 5 6184
spec 5482 6184 5483
= 1 6187
refl 6184
law 10948
subst 10947 6184 5 6210 10949
mp 10945 10946 10950
mp 10931 10944 10951
= 10936 148
imp 10953 89
all 10954
imp 10955 89
imp 316 10956
imp 7879 10957
= 147 7051
imp 10959 89
all 10960
imp 10961 89
imp 108 10962
imp 5693 10963
all 10964
= 3571 112
imp 10966 89
all 10967
imp 10968 89
* 436 17
+ 10970 1
= 10971 148
imp 10972 89
all 10973
imp 10974 89
imp 108 10975
imp 10969 10976
all 10977
all 10978
spec 157 5 999
spec 10979 5 10980
spec 10965 51 10981
spec 10958 1 10982
mp 4052 10983 4054
mp 316 10984 999
mp 10927 10952 10985
intro 10986
gen 10987
gen 10988
mp 347 10922 10989
intro 10990
+ 8806 1
= 10992 8804
imp 10993 89
all 10994
imp 10995 89
= 6918 18
imp 10997 89
all 10998
imp 10999 89
imp 11000 5640
all 11001
spec 166 5 999
spec 11002 1 11003
spec 164 51 11004
= 169 8804
imp 11006 89
all 11007
imp 11008 89
= 10992 168
imp 11010 89
all 11011
imp 11012 89
+ 7203 1
= 11014 370
imp 11015 89
all 11016
imp 11017 89
= 11014 5
imp 11019 89
all 11020
imp 11021 89
imp 1524 11022
imp 11018 11023
+ 6365 1
= 11025 17
imp 11026 89
all 11027
imp 11028 89
= 11025 5
imp 11030 89
all 11031
imp 11032 89
imp 108 11033
imp 11029 11034
all 11035
spec 125 8804 999
spec 11036 6 11037
spec 11024 8836 11038
= 8804 6
imp 8808 11022
spec 110 8804 999
spec 11041 6 11042
subst 10641 6 6352 8825 10643
subst 8808 6352 6 11044 8805
mp 11040 11043 11045
mp 11013 11039 11046
= 7 8804
imp 11048 89
all 11049
imp 11050 89
= 737 168
imp 11052 89
all 11053
imp 11054 89
imp 186 1524
imp 11055 11056
spec 1537 193 1538
spec 11057 8836 11058
mp 173 11059 999
= 193 8836
imp 8835 186
spec 110 193 999
spec 11062 8836 11063
subst 8839 8836 216 8838 8853
subst 8835 216 8836 11065 8855
mp 11061 11064 11066
mp 11051 11060 11067
mp 11009 11047 11068
mp 10996 11005 11069
intro 11070
gen 11071
gen 11072
mp 340 10991 11073
intro 11074
= 6697 420
imp 11076 89
all 11077
imp 11078 89
* 112 64
= 11080 69
spec 11077 64 999
* 127 6850
= 11083 1
* 325 5
* 7051 17
= 11086 8192
refl 11085
law 11088
subst 11087 325 17 999 11089
= 1 11086
spec 7560 1 7561
spec 7086 5 11092
subst 11091 11085 11080 11093 11089
subst 11084 11085 69 11090 11094
mp 11081 11082 11095
intro 11096
mp 11079 999 11097
intro 11098
gen 11099
mp 328 999 11100
intro 11101
dne 11102
intro 11103
gen 11104
gen 11105
gen 11106
mp 337 11075 11107
intro 11108
+ 8364 1
= 11110 69
imp 11111 89
all 11112
imp 11113 89
= 216 8364
imp 11115 89
all 11116
imp 11117 89
= 11110 5
imp 11119 89
all 11120
imp 11121 89
imp 11122 316
imp 11118 11123
spec 10747 8364 10748
spec 11124 59 11125
= 51 8364
= 51 1
imp 11128 316
spec 110 51 999
spec 11129 8364 11130
= 1 8364
refl 8364
law 11133
subst 11132 8364 51 8379 11134
mp 11127 11131 11135
mp 11118 11126 11136
= 11110 148
imp 11138 89
all 11139
imp 11140 89
imp 316 11141
imp 565 11142
= 5712 7051
imp 11144 89
all 11145
imp 11146 89
imp 108 11147
imp 431 11148
all 11149
spec 5727 5 5728
spec 11150 51 11151
spec 11143 1 11152
mp 312 11153 999
mp 316 11154 999
mp 11114 11137 11155
intro 11156
intro 11157
gen 11158
gen 11159
mp 324 11109 11160
intro 11161
imp 97 307
spec 175 0 999
spec 11163 1 11164
mp 97 11165 7839
gen 11166
mp 308 11162 11167
intro 11168
= 0 224
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 222 11174
imp 11175 89
= 0 262
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 260 11181
imp 11182 89
imp 251 11183
= 0 276
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 275 11189
imp 11190 89
imp 271 11191
imp 11192 89
imp 11184 11193
imp 11194 89
imp 4088 11195
imp 235 11196
all 11197
all 11198
imp 11176 89
imp 11199 11200
imp 11201 89
imp 11202 89
imp 11176 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
spec 301 0 999
* 51 0
s 11210
= 216 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 0
= 0 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
* 168 0
s 11225
= 7 11226
imp 11227 89
all 11228
imp 11229 89
* 1 11226
+ 11231 5
= 0 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11230 11237
imp 11238 89
* 254 0
s 11240
= 253 11241
imp 11242 89
all 11243
imp 11244 89
* 1 11241
+ 11246 6
= 0 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11245 11252
imp 11253 89
imp 251 11254
= 7 11241
imp 11256 89
all 11257
imp 11258 89
+ 11246 5
= 0 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 11259 11265
imp 11266 89
imp 271 11267
imp 11268 89
imp 11255 11269
imp 11270 89
imp 11239 11271
imp 235 11272
all 11273
all 11274
imp 11224 89
imp 11275 11276
imp 11277 89
imp 11278 89
imp 11224 11279
imp 11280 89
spec 11206 0 999
+ 51 0
= 11283 11211
spec 11213 0 999
= 11283 1
= 1 11211
= 11211 193
mul0 51
law 11289
refl 11211
law 11291
subst 11288 11210 0 11290 11292
subst 11287 11211 51 11293 11292
add0 51
law 11295
subst 11286 51 11211 11294 11296
mp 11284 11285 11297
intro 11298
mp 11215 999 11299
* 0 11211
+ 11301 0
= 0 11302
spec 11219 0 999
= 1 11302
= 11302 1
+ 0 0
add0 0
law 11308
= 11302 8841
= 11301 1
* 0 51
spec 49 51 999
= 11301 48
refl 11301
law 11315
subst 11314 11211 51 11293 11316
subst 11311 11312 0 11313 11317
refl 11302
law 11319
subst 11310 11301 0 11318 11320
subst 11306 11307 0 11309 11321
subst 11305 11302 0 11322 11320
mp 11303 11304 11323
intro 11324
mp 11221 11300 11325
intro 11326
mp 11224 999 11327
mp 11275 999 4116
mp 11224 11329 11327
intro 11330
mp 11278 11328 11331
intro 11332
mp 11281 11282 11333
intro 11334
mp 11208 11209 11335
intro 11336
mp 303 11169 11337
intro 11338
spec 1537 1 1538
spec 7833 5 11340
spec 2727 1 2728
mp 108 11342 999
mp 187 11343 999
mp 186 11341 11344
mp 204 11345 999
mp 4097 4098 11346
intro 11347
dne 11348
intro 11349
intro 11350
gen 11351
gen 11352
mp 215 11339 11353
intro 11354
mp 192 10371 999
= 634 112
imp 11357 89
all 11358
imp 11359 89
spec 11358 1 999
+ 633 5
= 11362 1
= 1 133
refl 135
law 11365
subst 11364 135 17 999 11366
subst 1105 17 135 11367 1119
= 11362 128
+ 51 3853
+ 112 193
+ 127 6
= 1 11372
= 11372 1
+ 112 216
+ 127 6352
= 11376 1
+ 51 113
+ 51 3655
= 11379 216
spec 6590 1 6591
refl 11378
law 11382
subst 11380 113 3853 11381 11383
+ 127 216
+ 51 128
= 11385 11386
spec 6602 51 6603
spec 11387 1 11388
subst 11377 11378 11370 11384 11389
= 11372 128
refl 11371
law 11392
subst 11391 193 216 8855 11393
subst 11374 11375 11370 11390 11394
subst 11373 11371 11370 11395 11393
+ 6995 1
+ 6333 5
= 11398 1
+ 6333 1
= 11400 11386
spec 8239 112 8240
spec 11401 1 11402
subst 11399 11378 11370 11384 11403
= 11362 13
refl 737
law 11406
subst 11405 370 6995 7221 11407
subst 11363 11397 11370 11404 11408
subst 11363 11370 11371 11396 11409
subst 11369 193 5 9610 11410
subst 11363 135 17 11368 11411
mp 7828 11361 11412
intro 11413
mp 11360 999 11414
intro 11415
gen 11416
mp 196 11356 11417
intro 11418
dne 11419
mp 7831 999 11420
intro 11421
= 112 113
= 1 7207
refl 8811
law 11425
subst 11424 8811 17 9227 11426
subst 11423 0 1 10378 11427
subst 1203 25 5 999 11428
mp 37 999 11429
intro 11430
dne 11431
mp 7831 999 11432
intro 11433
mp 192 11422 11434
intro 11435
dne 11436
mp 7831 999 11437
intro 11438
gen 11439
mp 107 999 11440
intro 11441
dne 11442
intro 11443
intro 11444
gen 11445
gen 11446
mp 211 11355 11447
intro 11448
imp 186 89
= 8 168
imp 11451 89
all 11452
imp 11453 89
imp 11450 11454
all 11455
imp 206 11456
all 11457
imp 97 89
imp 11459 10713
all 11460
ind 206
mp 97 999 7839
intro 11463
dne 11464
intro 11465
gen 11466
mp 11461 11462 11467
= 25 370
imp 11469 89
all 11470
imp 11471 89
spec 175 1 999
spec 174 17 11473
imp 10774 435
spec 11475 1 999
= 634 6
imp 11477 89
all 11478
imp 11479 89
imp 707 11480
spec 175 17 999
spec 11481 1 11482
mp 121 11483 999
subst 1534 193 5 9610 11484
mp 7831 999 11485
intro 11486
mp 359 11476 11487
mp 351 11474 11488
subst 10770 193 5 9610 11489
mp 11472 999 11490
intro 11491
gen 11492
mp 196 11356 11493
intro 11494
dne 11495
mp 11454 999 11496
intro 11497
spec 97 6 999
subst 10696 0 1 10378 11499
mp 11454 999 11500
intro 11501
mp 192 11498 11502
intro 11503
dne 11504
intro 11505
gen 11506
intro 11507
gen 11508
mp 11458 11468 11509
mp 207 11449 11510
intro 11511
= 193 0
imp 11513 89
imp 1104 89
all 11515
imp 11516 89
imp 11514 11517
imp 198 11518
all 11519
= 0 0
imp 11521 89
= 0 193
imp 11523 89
all 11524
imp 11525 89
imp 11522 11526
ind 198
refl 0
law 11529
mp 11521 999 11530
intro 11531
dne 11532
intro 11533
mp 11527 11528 11534
= 193 193
spec 11515 1 999
mp 11536 11537 1110
intro 11538
intro 11539
intro 11540
gen 11541
mp 11520 11535 11542
mp 199 11512 11543
intro 11544
mp 186 11341 999
spec 110 1 999
spec 109 5 11547
subst 2777 5 1 999 2779
mp 995 11548 11549
mp 204 11546 11550
mp 4097 4098 11551
intro 11552
intro 11553
gen 11554
gen 11555
mp 190 11545 11556
intro 11557
nz 1
law 11559
+ 5 193
= 11561 8809
+ 1 6
= 11563 8841
= 6 0
imp 11564 11565
+ 1 168
= 11567 13
= 168 5
imp 11568 11569
all 11570
spec 46 193 999
spec 11571 0 11572
spec 11566 5 11573
+ 17 6
= 11575 1
= 1 8811
refl 8809
law 11578
subst 11577 8809 5 8815 11579
subst 8787 5 8809 11580 999
+ 17 6352
= 11582 1
+ 17 216
= 11584 8797
spec 6443 51 6444
spec 11585 1 11586
subst 11583 7687 8784 8795 11587
= 11575 25
refl 11561
law 11590
subst 11589 193 216 8855 11591
subst 11576 7686 8784 11588 11592
subst 11576 8784 7 8830 11593
subst 11576 7 8809 11581 11594
mp 11562 11574 11595
mp 11513 11560 11596
mp 89 999 11597
intro 11598
gen 11599
mp 179 999 11600
intro 11601
dne 11602
intro 11603
gen 11604
mp 182 11558 11605
intro 11606
spec 11053 1 999
+ 370 5
= 11609 193
= 1 135
refl 25
law 11612
subst 11611 25 5 999 11613
subst 2777 5 25 11614 2779
= 11609 1
+ 51 42
s 25
s 135
= 1 11619
= 11619 1
+ 42 51
+ 5 112
+ 11623 51
= 11624 1
+ 1 8788
spec 7688 17 7690
+ 1 8806
+ 5 7203
= 11629 8
refl 11628
law 11631
subst 11630 8806 8788 9222 11632
+ 11623 1
= 11634 6441
spec 22 17 6133
spec 11635 51 11636
subst 11625 11628 11626 11633 11637
subst 11625 11626 11617 11627 11638
s 42
= 1 11624
+ 42 0
s 11642
+ 11623 0
s 11644
= 11645 193
add0 42
law 11647
refl 11643
law 11649
subst 11646 11642 42 11648 11650
addS 42 0
law 11652
subst 11625 11643 11640 11651 11653
refl 11622
law 11655
subst 11641 11622 11640 11654 11656
= 11619 193
spec 3854 1 3855
refl 11618
law 11660
subst 11658 25 42 11659 11661
subst 11621 11640 11622 11657 11662
subst 11621 11622 11617 11639 11663
subst 11620 11618 11617 11664 11661
+ 6995 5
= 11666 1
+ 51 135
= 11668 216
refl 8797
law 11670
subst 11669 25 42 11659 11671
= 11397 11378
spec 8239 17 8240
spec 11673 1 11674
subst 11667 8797 11617 11672 11675
= 11609 13
refl 169
law 11678
subst 11677 168 8788 9237 11679
subst 11616 8796 11617 11676 11680
subst 11616 11617 11618 11665 11681
subst 11610 25 5 11615 11682
mp 170 11608 11683
intro 11684
mp 11055 999 11685
intro 11686
gen 11687
mp 107 999 11688
intro 11689
dne 11690
intro 11691
gen 11692
gen 11693
mp 176 11607 11694
intro 11695
spec 130 1 999
+ 113 5
= 11698 18
= 6918 113
= 3655 112
imp 11700 11701
= 3510 8
= 3509 5
imp 11703 11704
all 11705
spec 40 113 999
spec 11706 17 11707
spec 11702 5 11708
+ 3655 17
= 11710 1
+ 1 11623
+ 133 5
= 1 11713
= 11713 1
+ 17 127
+ 11716 5
= 11717 1
+ 5 3853
spec 32 112 6459
+ 17 3655
= 11721 25
refl 6441
law 11723
subst 11722 113 3853 11381 11724
+ 11716 1
+ 17 128
= 11726 11727
spec 6090 112 6091
spec 11728 1 11729
subst 11718 6441 11719 11725 11730
subst 11718 11719 11712 11720 11731
= 11713 13
spec 6590 5 6591
refl 159
law 11735
subst 11733 135 11623 11734 11736
subst 11715 11634 11712 11732 11737
subst 11714 159 11712 11738 11736
+ 3853 5
+ 5 127
+ 11741 17
= 11742 1
+ 1 135
+ 5 133
= 11745 8
refl 11744
law 11747
subst 11746 135 11623 11734 11748
+ 11741 1
= 11750 6611
spec 22 112 6133
spec 11751 5 11752
subst 11743 11744 11712 11749 11753
= 11710 42
refl 11698
law 11756
subst 11755 113 3853 11381 11757
subst 11711 11740 11712 11754 11758
subst 11711 11712 159 11739 11759
subst 11711 159 18 999 11760
mp 11699 11709 11761
mp 114 11697 11762
intro 11763
mp 132 999 11764
intro 11765
gen 11766
mp 162 999 11767
intro 11768
dne 11769
intro 11770
gen 11771
gen 11772
gen 11773
mp 167 11696 11774
intro 11775
* 436 112
+ 11777 1
= 11778 146
imp 11779 89
all 11780
imp 11781 89
* 584 127
+ 11783 1
= 11784 11777
imp 11785 89
all 11786
imp 11787 89
+ 6826 6697
+ 11777 11789
= 11790 146
spec 11786 11789 999
+ 6851 64
+ 11783 11793
= 11794 7344
= 1 5973
refl 547
law 11797
subst 11796 547 127 999 11798
subst 4900 127 547 11799 4902
* 5973 5
+ 6851 11801
+ 11783 11802
* 5973 1
= 11803 11804
= 1 3655
refl 113
law 11807
subst 11806 113 17 999 11808
subst 1105 17 113 11809 1119
= 11803 1
+ 6826 6966
+ 6014 11812
+ 64 11813
* 547 113
* 5973 3655
= 1 11816
= 11816 1
+ 5 436
* 11819 3853
+ 17 584
* 11821 11741
= 11822 1
+ 64 6826
+ 6014 6966
+ 11824 11825
+ 6850 6851
* 127 584
+ 6033 11828
+ 11827 11829
= 11830 1
+ 6826 11825
+ 64 11832
+ 6851 11829
+ 6850 11834
= 11835 6869
+ 6851 6060
+ 6033 8224
= 11837 11838
spec 9281 6014 9282
spec 11839 6966 11840
refl 11833
law 11842
subst 11836 11832 11813 11841 11843
+ 11827 1
+ 6850 8224
= 11845 11846
spec 6986 6826 6987
spec 11847 11825 11848
subst 11831 11833 11814 11844 11849
* 5 3853
* 436 3853
+ 11851 11852
* 17 11741
* 584 11741
+ 11854 11855
= 11856 1
+ 11824 11852
+ 11827 11855
= 11859 11845
= 11855 1
+ 6349 11777
+ 6670 11783
= 11863 1
+ 6014 11777
+ 6033 11783
= 11866 6060
spec 6677 112 6678
refl 11865
law 11869
subst 11867 11777 6966 11868 11870
+ 1 11783
= 11863 11872
refl 11862
law 11874
subst 11873 6349 6014 6679 11875
subst 11864 11865 11825 11871 11876
* 584 8
+ 6670 6676
= 11878 11879
* 591 8
* 591 5
+ 11882 9425
= 11881 11883
all 11884
spec 74 436 999
spec 11885 1 11886
spec 11880 112 11887
subst 11861 11862 11825 11877 11888
refl 11858
law 11890
subst 11860 11852 11825 11889 11891
+ 1 11855
= 11856 11893
= 11854 1
+ 59 6826
+ 69 6851
= 11897 9101
refl 11896
law 11899
subst 11898 59 64 8284 11900
spec 6201 1 6202
spec 72 112 11902
subst 11895 11896 11824 11901 11903
refl 11853
law 11905
subst 11894 11851 11824 11904 11906
subst 11857 11858 11826 11892 11907
* 11821 1
+ 70 6676
= 11909 11910
* 135 1
+ 325 59
= 11912 11913
all 11914
spec 80 5 999
spec 11915 436 11916
spec 11911 3853 11917
subst 11823 11853 11826 11908 11918
subst 11823 11826 11814 11850 11919
* 11819 113
* 11821 3655
= 11922 11909
refl 11921
law 11924
subst 11923 113 3853 11381 11925
* 1 3655
= 11816 11927
spec 6295 5 6296
refl 11815
law 11930
subst 11928 547 11819 11929 11931
subst 11818 11921 11820 11926 11932
subst 11818 11820 11814 11920 11933
subst 11817 11815 11814 11934 11931
+ 6014 6826
+ 64 11936
+ 6966 11937
+ 6033 6851
+ 6850 11939
+ 11828 11940
= 11941 1
+ 6966 11936
+ 64 11943
+ 11828 11939
+ 6850 11945
= 11946 6869
= 11945 1
+ 6966 6826
+ 6014 11949
+ 11828 6851
+ 6033 11951
= 11952 6060
+ 11828 1
+ 1 11828
= 11954 11955
spec 15 6966 999
spec 11956 6826 11957
refl 11950
law 11959
subst 11953 11949 11812 11958 11960
+ 11828 6060
+ 6033 11954
= 11962 11963
* 436 591
+ 11965 8
+ 11965 1
+ 5 11967
= 11966 11968
all 11969
spec 34 6966 999
spec 11970 6014 11971
spec 11964 6826 11972
subst 11948 11950 11813 11961 11973
refl 11944
law 11975
subst 11947 11943 11813 11974 11976
+ 11828 6869
+ 6850 11954
= 11978 11979
spec 11970 64 11971
spec 11980 11936 11981
subst 11942 11944 11814 11977 11982
* 547 1
+ 6826 11984
+ 6966 11985
+ 11828 11802
= 11987 11954
= 11802 1
+ 64 6014
+ 6826 11990
+ 6850 6033
+ 6851 11992
= 11993 1
+ 6826 6014
+ 64 11995
+ 6851 6033
+ 6850 11997
= 11998 6869
spec 9102 6014 9103
refl 11996
law 12001
subst 11999 11995 11936 12000 12002
+ 6851 6869
= 12004 11846
spec 9281 64 9282
spec 12005 6014 12006
subst 11994 11996 11937 12003 12007
= 11802 8224
= 11801 1
* 11819 1
* 11821 5
= 12012 1
+ 59 6349
+ 69 6670
= 12015 1
+ 64 6349
+ 6850 6670
= 12018 6869
refl 12017
law 12020
subst 12019 6349 6014 6679 12021
= 12015 6683
refl 12014
law 12024
subst 12023 59 64 8284 12025
subst 12016 12017 11990 12022 12026
spec 11911 1 11917
subst 12013 12014 11990 12027 12028
= 11801 64
refl 11984
law 12031
subst 12030 547 11819 11929 12032
subst 12010 12011 11990 12029 12033
refl 11985
law 12035
subst 12009 11984 11990 12034 12036
subst 11989 11991 11937 12008 12037
refl 11986
law 12039
subst 11988 11985 11937 12038 12040
+ 1 11802
= 11803 12042
+ 11777 11985
refl 12044
law 12045
subst 12043 11777 6966 11868 12046
subst 11811 11986 11938 12041 12047
subst 11811 11938 11814 11983 12048
subst 11811 11814 11815 11935 12049
subst 11805 113 17 11810 12050
subst 11795 547 127 11800 12051
mp 11791 11792 12052
intro 12053
mp 11788 999 12054
intro 12055
gen 12056
mp 116 999 12057
intro 12058
dne 12059
mp 11782 999 12060
intro 12061
gen 12062
mp 131 999 12063
intro 12064
dne 12065
intro 12066
intro 12067
gen 12068
gen 12069
gen 12070
gen 12071
mp 158 11776 12072
intro 12073
+ 436 112
+ 12075 1
= 12076 133
imp 12077 89
all 12078
imp 12079 89
+ 584 127
+ 12081 1
= 12082 12075
imp 12083 89
all 12084
imp 12085 89
+ 12075 8
= 12087 133
spec 12084 8 999
+ 12081 18
= 12090 3853
+ 5973 1
= 12090 12092
= 12090 1
+ 112 436
+ 5 12095
+ 1 12096
+ 547 113
+ 5973 3655
= 1 12099
= 12099 1
+ 11819 3853
+ 11821 11741
= 12103 1
+ 1 12095
+ 5 12105
spec 32 12095 6459
+ 436 3853
+ 5 12108
+ 584 11741
+ 17 12110
= 12111 25
= 12110 1
+ 1 12075
+ 5 12081
= 12115 8
spec 6295 112 6296
refl 12114
law 12118
subst 12116 12075 12095 12117 12119
+ 584 8
+ 5 3583
= 12121 12122
+ 591 8
+ 5 1507
= 12124 12125
all 12126
spec 34 436 999
spec 12127 1 12128
spec 12123 112 12129
subst 12113 12114 12105 12120 12130
refl 12109
law 12132
subst 12112 12108 12105 12131 12133
+ 11821 1
+ 17 3583
= 12135 12136
spec 6090 436 6091
spec 12137 3853 12138
subst 12104 12109 12106 12134 12139
subst 12104 12106 12097 12107 12140
+ 11819 113
+ 11821 3655
= 12143 12135
refl 12142
law 12145
subst 12144 113 3853 11381 12146
+ 1 3655
= 12099 12148
refl 12098
law 12150
subst 12149 547 11819 11929 12151
subst 12101 12142 12102 12147 12152
subst 12101 12102 12097 12141 12153
subst 12100 12098 12097 12154 12151
+ 12095 13
+ 127 584
+ 12157 6142
= 12158 1
+ 1 11819
+ 112 12160
+ 5 11821
+ 127 12162
= 12163 1
+ 112 11819
+ 1 12165
+ 127 11821
+ 5 12167
= 12168 8
+ 127 25
= 12170 11727
spec 6602 5 6603
spec 12171 436 12172
refl 12166
law 12174
subst 12169 12165 12096 12173 12175
spec 6612 11819 6613
subst 12164 12166 12097 12176 12177
+ 436 13
+ 112 12179
+ 584 6142
+ 127 12181
= 12182 128
= 12181 1
+ 1 547
+ 5 5973
= 12186 8
refl 12185
law 12188
subst 12187 547 11819 11929 12189
spec 12123 5 12129
subst 12184 12185 12160 12190 12191
refl 12180
law 12193
subst 12183 12179 12160 12192 12194
+ 12157 1
+ 127 3583
= 12196 12197
+ 547 1
= 12199 6599
all 12200
spec 23 112 999
spec 12201 436 12202
spec 12198 13 12203
subst 12159 12180 12161 12195 12204
subst 12159 12161 12097 12178 12205
+ 12095 8
+ 12157 18
= 12208 12196
refl 12207
law 12210
subst 12209 8 13 6401 12211
+ 1 18
= 12090 12213
refl 12087
law 12215
subst 12214 12075 12095 12117 12216
subst 12094 12207 12156 12212 12217
subst 12094 12156 12097 12206 12218
subst 12094 12097 12098 12155 12219
subst 12093 113 17 11810 12220
subst 12091 547 127 11800 12221
mp 12088 12089 12222
intro 12223
mp 12086 999 12224
intro 12225
gen 12226
mp 116 999 12227
intro 12228
dne 12229
mp 12080 999 12230
intro 12231
gen 12232
mp 131 999 12233
intro 12234
dne 12235
intro 12236
intro 12237
gen 12238
gen 12239
gen 12240
gen 12241
mp 145 12074 12242
intro 12243
= 6610 17
spec 10967 8 999
+ 436 18
= 12247 1
= 12247 13
= 1 3509
subst 12250 3655 112 999 3662
refl 112
law 12252
subst 8026 112 3655 12251 12253
+ 1 11741
+ 3509 5
= 1 12256
= 12256 1
+ 3850 5
= 12259 1
+ 5 4934
spec 32 127 6459
+ 17 547
= 12263 25
spec 6366 1 6367
refl 6611
law 12266
subst 12264 128 4934 12265 12267
+ 3850 1
+ 17 3571
= 12269 12270
spec 6090 127 6091
spec 12271 1 12272
subst 12260 6611 12261 12268 12273
subst 12260 12261 12255 12262 12274
= 12256 13
spec 6366 5 6367
refl 6918
law 12278
subst 12276 3655 11741 12277 12279
subst 12258 11750 12255 12275 12280
subst 12257 6918 12255 12281 12279
+ 127 13
+ 436 6142
= 12284 1
+ 5 3509
= 12286 8
refl 12148
law 12288
subst 12287 3655 11741 12277 12289
all 12123
spec 34 127 999
spec 12291 1 12292
spec 6601 5 12293
subst 12285 12148 12255 12290 12294
= 12247 3571
refl 6610
law 12297
subst 12296 8 13 6401 12298
subst 12248 12283 12255 12295 12299
subst 12248 12255 6918 12282 12300
subst 12249 3655 112 12254 12301
subst 12248 113 17 11810 12302
mp 12245 12246 12303
intro 12304
mp 10969 999 12305
intro 12306
gen 12307
mp 116 999 12308
intro 12309
dne 12310
mp 5640 999 12311
intro 12312
gen 12313
mp 116 999 12314
intro 12315
dne 12316
intro 12317
intro 12318
gen 12319
gen 12320
gen 12321
mp 126 12244 12322
intro 12323
= 8809 1
spec 106 0 999
= 8811 1
subst 12327 5 1 999 8815
mp 12325 12326 12328
intro 12329
intro 12330
gen 12331
gen 12332
mp 111 12324 12333
intro 12334
= 8836 193
spec 100 51 999
subst 1004 193 216 8855 1110
subst 8840 216 193 12338 8838
mp 12336 12337 12339
intro 12340
gen 12341
mp 103 12335 12342
intro 12343
spec 95 1 999
spec 3 1 999
mp 3 12345 12346
intro 12347
gen 12348
mp 98 12344 12349
intro 12350
= 8841 1
spec 90 0 999
mp 12352 12353 8845
intro 12354
gen 12355
mp 93 12351 12356
intro 12357
* 69 193
* 5 193
* 17 12360
= 12359 12361
imp 84 12362
all 12363
* 59 0
* 1 0
* 5 12366
= 12365 12367
ind 84
* 69 0
= 12370 1
* 5 0
* 17 0
= 12373 70
= 1 12372
mul0 1
law 12376
refl 12366
law 12378
subst 12375 12366 0 12377 12379
refl 12372
law 12381
subst 12374 0 12366 12380 12382
= 1 12373
mul0 5
law 12385
subst 12384 12372 0 12386 12382
subst 10372 12372 12367 12383 12387
mul0 59
law 12389
subst 12371 0 12367 12388 12390
mp 12368 12369 12391
* 420 6
= 12393 1
+ 82 69
* 420 5
+ 12396 420
= 12397 1
+ 83 69
+ 9532 420
= 12400 1
+ 59 5
* 17 12402
+ 69 17
* 112 12404
= 12405 325
* 17 6
= 1 12407
mulS 5 1
law 12409
refl 12360
law 12411
subst 12408 12360 12402 12410 12412
refl 12403
law 12414
subst 12406 12402 12360 12413 12415
= 1 12405
+ 69 1
* 112 12418
+ 9532 325
= 12419 12420
spec 7054 59 7055
spec 12421 5 12422
subst 12417 12403 12399 12423 12415
subst 12401 12403 12361 12416 12424
= 12397 8589
refl 12395
law 12427
subst 12426 82 83 999 12428
subst 12398 12399 12361 12425 12429
mulS 69 1
law 12431
subst 12394 12395 12361 12430 12432
intro 12433
gen 12434
mp 12364 12392 12435
gen 12436
gen 12437
mp 87 12358 12438
intro 12439
+ 112 17
* 12441 5
= 12442 1
* 1 18
* 5 12441
= 12445 1
+ 8192 64
+ 6826 6850
= 12448 1
+ 70 64
+ 148 6850
+ 148 1
= 12451 12452
spec 66 1 999
spec 65 5 12454
refl 12450
law 12456
subst 12453 64 59 12455 12457
+ 1 6850
= 12448 12459
spec 65 17 12454
refl 12447
law 12462
subst 12460 8192 70 12461 12463
subst 12449 12450 77 12458 12464
* 5 113
+ 6826 59
= 12466 12467
spec 73 17 6238
spec 12468 5 12469
subst 12446 12447 77 12465 12470
* 12441 1
* 1 12441
= 12472 12473
spec 66 18 999
spec 12474 1 12475
subst 12443 12444 77 12471 12476
gen 12477
gen 12478
gen 12479
mp 81 12440 12480
intro 12481
* 17 11561
* 17 193
+ 69 12484
= 12483 12485
imp 72 12486
all 12487
* 5 8841
+ 59 12372
= 12489 12490
ind 72
* 17 8809
= 12493 1
= 69 1
+ 59 0
+ 69 0
= 12497 12418
refl 12496
law 12499
subst 12498 0 12372 12387 12500
= 1 12497
add0 59
law 12503
subst 12502 12496 59 12504 12500
subst 12495 12496 12490 12501 12505
= 12493 70
refl 12489
law 12508
subst 12507 8841 1 8845 12509
subst 12494 59 12490 12506 12510
mp 12491 12492 12511
* 112 11575
= 12513 1
* 17 9
s 18
* 112 12516
= 12517 1
+ 68 17
* 112 18
+ 12520 112
= 12521 1
+ 71 17
+ 420 148
+ 12524 112
= 12525 1
+ 70 17
+ 69 12527
+ 148 112
+ 420 12529
+ 420 1
= 12530 12531
* 112 6
= 1 12533
mulS 17 1
law 12535
refl 12484
law 12537
subst 12534 12484 12527 12536 12538
refl 12528
law 12540
subst 12532 12527 12484 12539 12541
+ 12524 1
+ 420 12452
= 12543 12544
+ 6821 5
+ 12546 1
+ 6821 8
= 12547 12548
all 12549
spec 23 69 999
spec 12550 70 12551
spec 12545 17 12552
subst 12526 12528 12485 12542 12553
= 12521 3853
refl 12519
law 12556
subst 12555 68 71 999 12557
subst 12522 12523 12485 12554 12558
mulS 17 8
law 12560
subst 12518 12519 12485 12559 12561
= 12513 325
addS 5 1
law 12564
refl 12483
law 12566
subst 12563 11561 9 12565 12567
subst 12514 12515 12485 12562 12568
intro 12569
gen 12570
mp 12488 12512 12571
gen 12572
gen 12573
mp 75 12482 12574
intro 12575
= 12360 10398
imp 65 12577
all 12578
= 12366 48
ind 65
= 12372 1
* 0 5
= 1 12583
spec 49 1 999
refl 48
law 12586
subst 12584 48 0 12585 12587
subst 12582 0 48 12588 12377
mp 12580 12581 12589
= 12407 1
= 12404 1
+ 64 5
* 6 17
= 1 12594
spec 62 1 999
spec 61 5 12596
refl 10398
law 12598
subst 12595 10398 12593 12597 12599
= 12404 42
refl 12402
law 12602
subst 12601 59 64 999 12603
subst 12592 12593 10398 12600 12604
subst 12591 12402 10398 12605 12410
intro 12606
gen 12607
mp 12579 12590 12608
gen 12609
mp 67 12576 12610
intro 12611
* 6 193
+ 12360 193
= 12613 12614
imp 61 12615
all 12616
+ 12366 0
= 10522 12618
ind 61
= 10526 1
+ 12372 0
= 1 12622
add0 12366
law 12624
refl 12618
law 12626
subst 12623 12618 12366 12625 12627
subst 10372 12366 12618 12628 12380
subst 12621 0 12618 12629 10530
mp 12619 12620 12630
* 168 6
= 12632 1
+ 9066 168
= 12634 1
+ 60 6
+ 69 5
+ 12637 168
= 12638 1
+ 60 5
s 12640
+ 12637 17
s 12642
= 12643 1
+ 12402 1
s 12645
+ 12404 5
s 12647
= 12648 1
+ 12402 193
+ 12404 6
= 12651 11563
refl 12650
law 12653
subst 12652 12402 12360 12413 12654
= 1 12651
addS 12402 1
law 12657
subst 12656 12650 12646 12658 12654
subst 12649 12650 12614 12655 12659
= 12643 193
+ 12637 1
+ 12418 5
= 12662 12663
+ 517 1
+ 12531 5
= 12665 12666
all 12667
spec 29 59 999
spec 12668 1 12669
spec 12664 5 12670
refl 12641
law 12672
subst 12661 12640 12645 12671 12673
subst 12644 12646 12614 12660 12674
addS 60 5
law 12676
subst 12639 12641 12614 12675 12677
= 12634 11567
subst 12679 58 60 999 10650
subst 12635 12636 12614 12678 12680
mulS 6 1
law 12682
subst 12633 10648 12614 12681 12683
intro 12684
gen 12685
mp 12617 12631 12686
gen 12687
mp 63 12612 12688
intro 12689
* 51 193
= 12691 193
imp 56 12692
all 12693
= 11210 0
ind 56
mp 12695 12696 11290
* 51 6
= 12698 1
+ 55 51
+ 217 51
= 12701 1
+ 55 0
s 12703
+ 217 0
s 12705
= 12706 1
s 55
= 218 193
refl 12708
law 12710
subst 12709 55 1 999 12711
= 12706 193
add0 55
law 12714
refl 12704
law 12716
subst 12713 12703 55 12715 12717
subst 12707 12708 193 12712 12718
addS 55 0
law 12720
subst 12702 12704 193 12719 12721
mulS 51 1
law 12723
subst 12699 12700 193 12722 12724
intro 12725
gen 12726
mp 12694 12697 12727
mp 57 12690 12728
intro 12729
= 6184 1
+ 12366 1
+ 12372 5
= 12733 1
= 12733 13
refl 12732
law 12736
subst 12735 12366 0 12377 12737
subst 12734 2 1 12346 12738
mulS 1 0
law 12740
subst 12731 12732 1 12739 12741
gen 12742
mp 54 12730 12743
intro 12744
* 0 193
= 12746 0
imp 49 12747
all 12748
* 0 0
= 12750 0
ind 49
mul0 0
law 12753
mp 12751 12752 12754
* 0 6
= 12756 1
+ 48 0
+ 12583 0
= 12759 1
add0 48
law 12761
subst 12760 48 0 999 12762
mulS 0 1
law 12764
subst 12757 12758 0 12763 12765
intro 12766
gen 12767
mp 12749 12755 12768
mp 50 12745 12769
intro 12770
= 113 25
imp 12772 4931
= 128 8
= 127 5
imp 12774 12775
all 12776
spec 40 17 999
spec 12777 5 12778
spec 12773 1 12779
= 135 1
= 11623 1
spec 14 5 8837
subst 12782 13 8 12783 999
subst 12781 42 8 12784 11659
mp 36 12780 12785
intro 12786
gen 12787
gen 12788
gen 12789
mp 47 12771 12790
intro 12791
+ 17 193
= 12793 11561
imp 12794 37
imp 38 12795
all 12796
= 8809 8841
imp 12798 104
ind 38
subst 12327 8841 1 8845 999
subst 1103 8809 1 12801 11580
intro 12802
mp 12799 12800 12803
= 11618 9
inj 25 8
law 12806
+ 112 6
= 12808 1
subst 12809 11561 9 12565 999
= 1 12808
addS 17 1
law 12812
refl 12793
law 12814
subst 12811 12793 11618 12813 12815
subst 11621 12793 9 12810 12816
mp 12805 12807 12817
mp 36 999 12818
intro 12819
intro 12820
gen 12821
mp 12797 12804 12822
gen 12823
gen 12824
mp 41 12792 12825
intro 12826
+ 112 18
= 12828 1
+ 12441 5
= 12830 1
+ 6142 1
+ 17 112
+ 12833 1
= 12834 6896
spec 6090 17 6091
spec 12835 1 12836
= 12830 13
spec 3854 5 3855
refl 19
law 12840
subst 12838 18 6142 12839 12841
subst 12831 12832 31 12837 12842
= 1 12830
+ 12441 1
= 12845 6895
spec 6920 5 6921
spec 12846 1 12847
subst 12844 19 20 12848 12841
subst 12829 19 31 12843 12849
gen 12850
gen 12851
gen 12852
mp 35 12827 12853
intro 12854
+ 17 13
+ 135 17
= 1 12857
spec 6920 1 6921
spec 6089 5 12859
refl 26
law 12861
subst 12858 26 12856 12860 12862
= 12828 113
refl 20
law 12865
subst 12864 8 13 6401 12866
subst 12829 12856 26 12863 12867
subst 12831 20 26 12868 12848
gen 12869
gen 12870
gen 12871
mp 30 12855 12872
intro 12873
+ 18 193
+ 17 11561
= 12875 12876
imp 21 12877
all 12878
+ 8 0
+ 5 8841
= 12880 12881
ind 21
+ 18 0
= 12884 1
= 18 25
= 1 8809
refl 8841
law 12888
subst 12887 8841 1 8845 12889
refl 8
law 12891
subst 12886 1 8841 12890 12892
add0 8
law 12894
subst 12885 8 12881 12893 12895
mp 12882 12883 12896
+ 12441 6
= 12898 1
s 19
s 12830
= 12901 1
s 20
s 12828
= 12904 1
+ 17 9
+ 112 12516
= 12907 113
= 1 11575
subst 12909 11561 9 12565 11591
refl 12906
law 12911
subst 12908 9 11561 12910 12912
= 1 12907
addS 17 8
law 12915
subst 12914 12906 12903 12916 12912
subst 12905 12906 12876 12913 12917
= 12901 193
refl 12900
law 12920
subst 12919 19 20 999 12921
subst 12902 12903 12876 12918 12922
addS 18 1
law 12924
subst 12899 12900 12876 12923 12925
intro 12926
gen 12927
mp 12879 12897 12928
gen 12929
gen 12930
mp 24 12874 12931
intro 12932
= 11561 8779
imp 14 12934
all 12935
= 8841 2
ind 14
+ 0 5
= 1 12939
refl 2
law 12941
subst 12940 2 1 12346 12942
subst 12325 1 2 12943 8845
mp 12937 12938 12944
= 12516 1
s 13
= 1 8782
spec 11 1 999
spec 10 5 12949
subst 12948 8779 12947 12950 8857
= 12516 193
refl 9
law 12953
subst 12952 8 13 999 12954
subst 12946 12947 8779 12951 12955
subst 11576 9 8779 12956 12565
intro 12957
gen 12958
mp 12936 12945 12959
gen 12960
mp 16 12933 12961
intro 12962
+ 6 193
s 11561
= 12964 12965
imp 10 12966
all 12967
+ 193 0
= 12969 8842
ind 10
+ 6 0
= 12972 1
subst 1104 1 8841 12890 1110
add0 193
law 12975
subst 12973 193 8842 12974 12976
mp 12970 12971 12977
+ 168 6
= 12979 1
s 7
s 8785
= 12982 1
s 9
s 12516
= 12985 193
refl 12984
law 12987
subst 12986 9 11561 12910 12988
= 12982 193
refl 12981
law 12991
subst 12990 7 9 999 12992
subst 12983 12984 12965 12989 12993
addS 6 1
law 12995
subst 12980 12981 12965 12994 12996
intro 12997
gen 12998
mp 12968 12978 12999
gen 13000
mp 12 12963 13001
intro 13002
+ 0 193
= 13004 193
imp 3 13005
all 13006
= 11307 0
ind 3
mp 13008 13009 11309
+ 0 6
= 13011 1
s 2
s 12939
= 13014 193
refl 13013
law 13016
subst 13015 2 1 999 13017
addS 0 1
law 13019
subst 13012 13013 193 13018 13020
intro 13021
gen 13022
mp 13007 13010 13023
mp 4 13003 13024"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((n4 = n4) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((n4 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((n4 = n4) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((n4 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((n4 = n4) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((n4 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((n4 = n4) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((n4 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = n0))))) :=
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
