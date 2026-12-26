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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 5 0
= 3 0
imp 108 109
+ 1 3
= 111 13
imp 112 9
all 113
imp 114 9
= 31 32
imp 116 9
all 117
imp 118 9
* 13 5
+ 120 3
= 121 32
imp 122 9
imp 119 123
imp 124 9
imp 125 9
all 126
imp 127 9
imp 115 128
imp 129 9
imp 110 130
imp 131 9
imp 132 9
all 133
imp 134 9
all 135
all 136
v n5
= 111 138
imp 139 9
all 140
imp 141 9
v n11
= 24 143
imp 144 9
all 145
imp 146 9
v n9
* 5 148
s 149
+ 150 3
= 151 55
imp 152 9
all 153
imp 154 9
+ 60 149
= 39 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 155 161
imp 162 9
imp 48 163
imp 147 164
all 165
all 166
s 25
+ 168 3
s 148
* 170 5
s 171
= 169 172
imp 173 9
all 174
imp 175 9
* 3 172
+ 177 25
= 13 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 167 186
imp 187 9
imp 188 9
imp 22 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
= 32 0
= 13 0
imp 198 199
= 111 39
imp 201 9
all 202
imp 203 9
= 31 138
imp 205 9
all 206
imp 207 9
* 39 32
+ 209 3
= 210 25
imp 211 9
imp 208 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 204 217
imp 218 9
imp 200 219
imp 220 9
= 168 0
imp 222 108
s 49
= 111 224
imp 225 9
all 226
imp 227 9
v n8
s 229
= 31 230
imp 231 9
all 232
imp 233 9
* 224 13
+ 235 3
* 49 138
+ 32 237
= 236 238
imp 239 9
imp 234 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 228 245
imp 246 9
imp 223 247
imp 248 9
s 143
= 24 250
imp 251 9
all 252
imp 253 9
* 5 168
s 255
+ 256 3
= 257 55
imp 258 9
all 259
imp 260 9
+ 60 255
= 39 262
imp 263 9
all 264
imp 265 9
imp 266 9
imp 261 267
imp 268 9
imp 48 269
imp 254 270
all 271
all 272
s 170
* 274 5
s 275
= 74 276
imp 277 9
all 278
imp 279 9
* 3 276
+ 281 32
= 13 282
imp 283 9
all 284
imp 285 9
imp 286 9
imp 280 287
imp 288 9
imp 289 9
imp 273 290
imp 291 9
imp 292 9
imp 22 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
= 169 5
imp 302 9
all 303
imp 304 9
imp 301 305
imp 249 306
imp 221 307
imp 197 308
imp 142 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
= 24 224
imp 318 9
all 319
imp 320 9
imp 321 164
all 322
all 323
+ 75 3
s 138
s 326
* 327 5
s 328
= 325 329
imp 330 9
all 331
imp 332 9
* 3 329
+ 334 39
= 13 335
imp 336 9
all 337
imp 338 9
imp 339 9
imp 333 340
imp 341 9
imp 342 9
imp 324 343
imp 344 9
imp 345 9
imp 22 346
imp 347 9
imp 348 9
all 349
imp 350 9
imp 351 9
all 352
imp 353 9
= 24 49
imp 355 9
all 356
imp 357 9
* 5 229
s 359
+ 360 3
= 361 55
imp 362 9
all 363
imp 364 9
+ 60 359
= 39 366
imp 367 9
all 368
imp 369 9
imp 370 9
imp 365 371
imp 372 9
imp 48 373
imp 358 374
all 375
all 376
* 326 5
s 378
= 74 379
imp 380 9
all 381
imp 382 9
* 3 379
+ 384 32
= 13 385
imp 386 9
all 387
imp 388 9
imp 389 9
imp 383 390
imp 391 9
imp 392 9
imp 377 393
imp 394 9
imp 395 9
imp 22 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
* 73 138
* 405 5
+ 406 3
* 32 39
* 408 5
+ 13 409
= 407 410
imp 411 9
all 412
imp 413 9
imp 404 414
imp 354 415
all 416
all 417
all 418
all 419
all 420
= 24 170
imp 422 9
all 423
imp 424 9
imp 425 69
all 426
all 427
s 224
* 429 5
s 430
= 325 431
imp 432 9
all 433
imp 434 9
* 3 431
+ 436 39
= 13 437
imp 438 9
all 439
imp 440 9
imp 441 9
imp 435 442
imp 443 9
imp 444 9
imp 428 445
imp 446 9
imp 447 9
imp 22 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 453 9
all 454
imp 455 9
* 5 224
s 457
+ 458 3
= 459 55
imp 460 9
all 461
imp 462 9
+ 60 457
= 39 464
imp 465 9
all 466
imp 467 9
imp 468 9
imp 463 469
imp 470 9
imp 48 471
imp 425 472
all 473
all 474
= 74 431
imp 476 9
all 477
imp 478 9
+ 436 32
= 13 480
imp 481 9
all 482
imp 483 9
imp 484 9
imp 479 485
imp 486 9
imp 487 9
imp 475 488
imp 489 9
imp 490 9
imp 22 491
imp 492 9
imp 493 9
all 494
imp 495 9
imp 496 9
all 497
imp 498 9
+ 13 3
= 500 39
imp 501 9
all 502
imp 503 9
= 325 5
imp 505 9
all 506
imp 507 9
imp 508 9
imp 504 509
imp 510 9
imp 511 9
imp 499 512
imp 513 9
imp 514 9
imp 456 515
imp 516 9
imp 517 9
all 518
imp 519 9
imp 520 9
all 521
imp 522 9
imp 523 9
all 524
imp 525 9
all 526
all 527
+ 326 3
= 529 39
imp 530 9
all 531
imp 532 9
imp 321 374
all 534
all 535
= 74 329
imp 537 9
all 538
imp 539 9
+ 334 32
= 13 541
imp 542 9
all 543
imp 544 9
imp 545 9
imp 540 546
imp 547 9
imp 548 9
imp 536 549
imp 550 9
imp 551 9
imp 22 552
imp 553 9
imp 554 9
all 555
imp 556 9
imp 557 9
all 558
imp 559 9
= 24 5
imp 561 9
all 562
imp 563 9
imp 560 564
imp 354 565
imp 533 566
all 567
all 568
all 569
all 570
all 571
imp 572 9
imp 528 573
imp 574 9
imp 575 9
imp 421 576
imp 577 9
imp 578 9
imp 317 579
imp 580 9
imp 581 9
imp 137 582
imp 583 9
imp 584 9
imp 107 585
imp 586 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 127
imp 911 89
all 912
imp 913 89
+ 406 1
= 915 127
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 550 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 191
imp 298 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 722 859
imp 942 89
all 943
imp 944 89
+ 864 112
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 853 954
imp 955 89
imp 956 89
imp 232 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 576
imp 966 89
all 967
imp 968 89
* 5 747
s 970
+ 971 1
= 972 258
imp 973 89
all 974
imp 975 89
+ 263 970
= 127 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 251 984
imp 969 985
all 986
all 987
* 620 5
s 989
= 722 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 112
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
imp 1003 89
imp 988 1004
imp 1005 89
imp 1006 89
imp 232 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
* 1 112
= 5 1016
imp 1017 89
imp 1015 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 965 1023
all 1024
all 1025
all 1026
* 5 0
s 1028
+ 1029 1
= 1030 258
imp 1031 89
all 1032
imp 1033 89
+ 263 1028
= 127 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 251 1042
imp 850 1043
all 1044
all 1045
imp 1046 954
imp 1047 89
imp 1048 89
imp 232 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 191
all 1058
all 1059
* 5 51
s 1061
+ 1062 1
= 1063 258
imp 1064 89
all 1065
imp 1066 89
+ 263 1061
= 127 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
imp 251 1075
imp 568 1076
all 1077
all 1078
* 356 5
s 1080
= 217 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 51
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1094 89
imp 1079 1095
imp 1096 89
imp 1097 89
imp 232 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
all 1106
* 5 569
s 1108
+ 1109 1
= 1110 258
imp 1111 89
all 1112
imp 1113 89
+ 263 1108
= 127 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 251 1122
imp 236 1123
all 1124
all 1125
= 722 219
imp 1127 89
all 1128
imp 1129 89
+ 224 112
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 1126 1139
imp 1140 89
imp 1141 89
imp 232 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 51
imp 1150 1151
all 1152
all 1153
* 5 780
s 1155
+ 1156 1
= 1157 258
imp 1158 89
all 1159
imp 1160 89
+ 263 1155
= 127 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 251 1169
imp 969 1170
all 1171
all 1172
= 619 990
imp 1174 89
all 1175
imp 1176 89
+ 995 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 89
imp 1173 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1015 108
imp 1197 1198
all 1199
all 1200
all 1201
imp 108 1202
all 1203
all 1204
= 619 112
imp 1206 89
all 1207
imp 1208 89
s 146
+ 1210 1
= 1211 148
imp 1212 89
all 1213
imp 1214 89
imp 108 1215
imp 298 1216
imp 1209 1217
all 1218
all 1219
all 1220
all 1221
imp 845 302
all 1223
all 1224
imp 302 1225
all 1226
+ 620 1
= 1228 127
imp 1229 89
all 1230
imp 1231 89
s 576
= 169 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 1170
all 1238
all 1239
s 620
* 1241 5
s 1242
= 619 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 127
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 89
imp 1240 1257
imp 1258 89
imp 1259 89
imp 232 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1237 985
all 1269
all 1270
= 722 1243
imp 1272 89
all 1273
imp 1274 89
+ 1248 112
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1275 1281
imp 1282 89
imp 1283 89
imp 1271 1284
imp 1285 89
imp 1286 89
imp 232 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 186
imp 1268 1296
imp 1232 1297
all 1298
all 1299
all 1300
all 1301
all 1302
s 780
= 169 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 830
all 1309
all 1310
s 1233
* 1312 5
s 1313
= 619 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 127
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
imp 1327 89
imp 1311 1328
imp 1329 89
imp 1330 89
imp 232 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
* 5 1233
s 1340
+ 1341 1
= 1342 258
imp 1343 89
all 1344
imp 1345 89
+ 263 1340
= 127 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 251 1354
imp 1308 1355
all 1356
all 1357
= 722 1314
imp 1359 89
all 1360
imp 1361 89
+ 1319 112
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1358 1371
imp 1372 89
imp 1373 89
imp 232 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
= 25 127
imp 1383 89
all 1384
imp 1385 89
= 619 5
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1386 1391
imp 1392 89
imp 1393 89
imp 1382 1394
imp 1395 89
imp 1396 89
imp 1339 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
all 1408
all 1409
= 1 112
imp 908 1411
+ 311 5
= 1413 127
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 480 1418
imp 1419 89
imp 550 1420
imp 1421 89
imp 1412 1422
imp 1423 89
imp 898 1424
all 1425
all 1426
all 1427
all 1428
= 1 17
imp 909 1430
+ 70 5
= 1432 112
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 436 1437
imp 1438 89
imp 298 1439
imp 1440 89
imp 1431 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
all 1446
all 1447
= 722 252
imp 1449 89
all 1450
imp 1451 89
* 127 112
+ 1453 17
= 1454 252
imp 1455 89
imp 1452 1456
imp 1457 89
= 7 252
imp 1459 89
all 1460
imp 1461 89
* 127 5
+ 1463 1
= 1464 252
imp 1465 89
imp 1462 1466
imp 1467 89
= 112 5
= 17 1
imp 1470 89
imp 1469 1471
imp 1472 89
imp 1468 1473
imp 1458 1474
all 1475
all 1476
all 1477
all 1478
all 1479
all 1480
imp 1424 898
imp 926 1482
imp 550 1483
all 1484
all 1485
all 1486
all 1487
imp 1424 895
imp 926 1489
all 1490
all 1491
all 1492
all 1493
all 896
imp 1495 89
imp 936 1496
all 1497
all 1498
all 1499
s 133
+ 1501 1
= 1502 135
imp 1503 89
all 1504
imp 1505 89
imp 108 1506
imp 1209 1507
all 1508
all 1509
all 1510
all 1511
* 17 6
= 722 1513
imp 1514 89
all 1515
imp 1516 89
imp 936 1517
imp 298 1518
all 1519
all 1520
all 1521
+ 148 1
= 1523 127
imp 1524 89
all 1525
imp 1526 89
imp 204 1527
imp 1527 204
imp 1529 89
imp 1528 1530
imp 1531 89
imp 926 1532
imp 550 1533
all 1534
all 1535
all 1536
all 1537
imp 988 1186
imp 1539 89
imp 1540 89
imp 232 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1015 104
imp 1549 1550
all 1551
all 1552
all 1553
all 1554
= 169 51
imp 1556 89
all 1557
imp 1558 89
imp 1559 272
all 1560
all 1561
* 216 5
s 1563
= 722 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 112
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1562 1578
imp 1579 89
imp 1580 89
imp 232 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
all 1589
* 216 17
* 1591 5
+ 1592 1
* 17 17
+ 1594 397
= 1593 1595
imp 1596 89
all 1597
imp 1598 89
all 1599
all 1600
* 440 5
+ 1602 1
* 112 127
* 1604 5
+ 17 1605
= 1603 1606
imp 1607 89
all 1608
imp 1609 89
imp 1015 1610
imp 1268 1611
all 1612
all 1613
all 1614
all 1615
all 1616
= 289 252
imp 1618 89
all 1619
imp 1620 89
v n11
= 169 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 1170
all 1627
all 1628
+ 846 1
* 1304 5
s 1631
= 1630 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 569
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1629 1646
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 112 0
imp 1658 908
+ 1453 1
= 1660 569
imp 1661 89
imp 1462 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 417 1667
imp 1668 89
imp 1659 1669
imp 1670 89
= 846 0
imp 1672 909
= 289 1233
imp 1674 89
all 1675
imp 1676 89
s 747
= 7 1678
imp 1679 89
all 1680
imp 1681 89
* 1233 17
+ 1683 1
* 576 252
+ 112 1685
= 1684 1686
imp 1687 89
imp 1682 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1677 1693
imp 1694 89
imp 1673 1695
imp 1696 89
s 1622
= 169 1698
imp 1699 89
all 1700
imp 1701 89
* 5 846
s 1703
+ 1704 1
= 1705 258
imp 1706 89
all 1707
imp 1708 89
+ 263 1703
= 127 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 251 1717
imp 1702 1718
all 1719
all 1720
s 1304
* 1722 5
s 1723
= 722 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 112
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 232 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 1630 5
imp 1750 89
all 1751
imp 1752 89
imp 1749 1753
imp 1697 1754
imp 1671 1755
imp 1657 1756
imp 1621 1757
all 1758
all 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1303 89
imp 1410 1766
imp 1767 89
imp 1768 89
imp 1617 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
imp 1774 89
imp 941 1775
imp 1776 89
hyp
mp 893 1778 1778
mp 941 1778 1778
mp 1765 1778 1778
mp 1617 1778 1778
mp 1410 1778 1778
mp 1303 1783 1778
intro 1784
mp 1768 1782 1785
intro 1786
mp 1771 1781 1787
intro 1788
mp 1774 1780 1789
intro 1790
mp 1777 1779 1791
intro 1792
intro 1793
v n14
s 1795
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 830
all 1801
all 1802
v n12
s 1804
s 1805
* 1806 5
s 1807
= 619 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 127
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1803 1822
imp 1823 89
imp 1824 89
imp 232 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1800 1355
all 1834
all 1835
= 722 1808
imp 1837 89
all 1838
imp 1839 89
+ 1813 112
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 89
imp 1836 1849
imp 1850 89
imp 1851 89
imp 232 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 25 780
imp 1861 89
all 1862
imp 1863 89
+ 1304 1
= 1865 5
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1871 89
imp 1872 89
imp 1860 1873
imp 1874 89
imp 1875 89
imp 1833 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
v n15
s 1887
= 169 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 830
all 1893
all 1894
v n13
s 1896
s 1897
* 1898 5
s 1899
= 619 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 127
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1895 1914
imp 1915 89
imp 1916 89
imp 232 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1892 1355
all 1926
all 1927
= 722 1900
imp 1929 89
all 1930
imp 1931 89
+ 1905 112
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 1940 89
imp 1928 1941
imp 1942 89
imp 1943 89
imp 232 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 1394
imp 1953 89
imp 1954 89
imp 1925 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
spec 1409 569 1778
spec 1966 252 1967
+ 1233 1
= 1969 17
imp 1970 89
all 1971
imp 1972 89
+ 1678 1
= 1974 112
imp 1975 89
all 1976
imp 1977 89
= 1865 127
imp 1979 89
all 1980
imp 1981 89
v n10
s 1983
+ 1984 1
= 1985 17
imp 1986 89
all 1987
imp 1988 89
= 1985 5
imp 1990 89
all 1991
imp 1992 89
imp 108 1993
imp 1989 1994
+ 1698 1
= 1996 17
imp 1997 89
all 1998
imp 1999 89
= 1996 5
imp 2001 89
all 2002
imp 2003 89
imp 108 2004
imp 2000 2005
all 2006
spec 125 1678 1778
spec 2007 1 2008
spec 1995 112 2009
mp 1869 2010 1778
* 5 1304
s 2012
+ 2013 1
= 2014 258
imp 2015 89
all 2016
imp 2017 89
+ 263 2012
= 127 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 251 2026
imp 1800 2027
all 2028
all 2029
= 1630 1808
imp 2031 89
all 2032
imp 2033 89
+ 1813 569
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 2030 2043
imp 2044 89
imp 2045 89
imp 232 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
* 5 1678
s 2055
+ 2056 1
= 2057 258
imp 2058 89
all 2059
imp 2060 89
+ 263 2055
= 127 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 251 2069
imp 1892 2070
all 2071
all 2072
imp 2073 1914
imp 2074 89
imp 2075 89
imp 232 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
* 5 1984
s 2085
+ 2086 1
= 2087 258
imp 2088 89
all 2089
imp 2090 89
+ 263 2085
= 127 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 251 2099
imp 1892 2100
all 2101
all 2102
imp 2103 1941
imp 2104 89
imp 2105 89
imp 232 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 108
imp 2084 2115
v n16
s 2117
= 169 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 2027
all 2123
all 2124
s 1796
* 2126 5
s 2127
= 619 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 127
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 2125 2142
imp 2143 89
imp 2144 89
imp 232 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
* 5 1698
s 2154
+ 2155 1
= 2156 258
imp 2157 89
all 2158
imp 2159 89
+ 263 2154
= 127 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 251 2168
imp 2122 2169
all 2170
all 2171
= 722 2128
imp 2173 89
all 2174
imp 2175 89
+ 2133 112
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
imp 2184 89
imp 2172 2185
imp 2186 89
imp 2187 89
imp 232 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 108
imp 2153 2197
all 2198
imp 969 2100
all 2200
all 2201
imp 2202 1186
imp 2203 89
imp 2204 89
imp 232 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
* 5 1805
s 2214
+ 2215 1
= 2216 258
imp 2217 89
all 2218
imp 2219 89
+ 263 2214
= 127 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 251 2228
imp 969 2229
all 2230
all 2231
imp 2232 1004
imp 2233 89
imp 2234 89
imp 232 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 108
imp 2213 2244
all 2245
all 2246
= 722 620
imp 2248 89
all 2249
imp 2250 89
imp 969 2169
all 2252
all 2253
imp 2254 1186
imp 2255 89
imp 2256 89
imp 232 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 1198
all 2266
all 2267
all 2268
imp 1390 2269
spec 1204 168 1778
spec 2270 618 2271
= 113 252
imp 2273 89
all 2274
imp 2275 89
= 619 6
imp 2277 89
all 2278
imp 2279 89
imp 692 2280
spec 175 17 1778
spec 2281 127 2282
* 1984 112
+ 2284 1
* 1983 747
+ 569 2286
= 2285 2287
imp 2288 89
all 2289
imp 2290 89
imp 2276 2291
imp 2291 2276
imp 2293 89
imp 2292 2294
= 1304 0
= 127 0
imp 2296 2297
= 289 1984
imp 2299 89
all 2300
imp 2301 89
= 7 1698
imp 2303 89
all 2304
imp 2305 89
* 1984 252
+ 2307 1
= 2308 2287
imp 2309 89
imp 2306 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2302 2315
imp 2316 89
imp 2298 2317
imp 2318 89
= 289 1698
imp 2320 89
all 2321
imp 2322 89
= 1984 0
= 252 0
imp 2324 2325
= 7 1805
imp 2327 89
all 2328
imp 2329 89
* 1698 569
+ 2331 1
* 1622 780
+ 576 2333
= 2332 2334
imp 2335 89
imp 2330 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2323 2341
imp 2342 89
imp 2326 2343
imp 2344 89
= 8 569
imp 2346 89
all 2347
imp 2348 89
* 1698 5
+ 2350 1
= 2351 2334
imp 2352 89
all 2353
imp 2354 89
imp 2349 2355
imp 2355 2349
imp 2357 89
imp 2356 2358
imp 2359 89
imp 2345 2360
imp 2323 2361
= 289 1805
imp 2363 89
all 2364
imp 2365 89
= 1698 0
imp 2367 909
= 7 1897
imp 2369 89
all 2370
imp 2371 89
* 1805 17
+ 2373 1
* 1804 1983
+ 747 2375
= 2374 2376
imp 2377 89
imp 2372 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2366 2383
imp 2384 89
imp 2368 2385
imp 2386 89
* 1805 5
+ 2388 1
= 2389 2376
imp 2390 89
all 2391
imp 2392 89
imp 204 2393
imp 2393 204
imp 2395 89
imp 2394 2396
imp 2397 89
imp 2387 2398
imp 2366 2399
all 2400
* 1896 1622
+ 780 2402
= 915 2403
imp 2404 89
imp 914 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 550 2410
imp 2411 89
imp 910 2412
imp 2413 89
= 1523 2403
imp 2415 89
all 2416
imp 2417 89
imp 204 2418
imp 2418 204
imp 2420 89
imp 2419 2421
imp 2422 89
imp 2414 2423
imp 550 2424
all 2425
all 2426
* 780 576
+ 252 2428
spec 1537 2429 1778
spec 2427 1304 2430
spec 2401 127 2431
spec 2362 17 2432
spec 293 780 1778
mp 2302 2433 2434
mp 2319 2435 1778
mp 2293 1778 1778
intro 2437
intro 2438
mp 2295 2436 2439
intro 2440
dne 2441
s 2287
+ 2443 1
= 2444 2284
imp 2445 89
all 2446
imp 2447 89
* 2286 576
+ 780 2449
s 2450
+ 2451 1
= 2452 2450
imp 2453 89
all 2454
imp 2455 89
* 2428 569
+ 747 2457
spec 181 2458 1778
* 2284 576
+ 2460 1
= 2461 2450
imp 2462 89
all 2463
imp 2464 89
= 2452 2460
imp 2466 89
all 2467
imp 2468 89
* 2333 747
+ 1983 2470
s 2471
+ 2472 1
* 1698 127
* 2474 747
= 2473 2475
imp 2476 89
all 2477
imp 2478 89
+ 2475 1
= 2480 5
imp 2481 89
all 2482
imp 2483 89
= 2473 5
imp 2485 89
all 2486
imp 2487 89
imp 2484 2488
imp 2479 2489
* 2375 780
+ 1622 2491
s 2492
+ 2493 1
= 2494 17
imp 2495 89
all 2496
imp 2497 89
= 2494 5
imp 2499 89
all 2500
imp 2501 89
imp 108 2502
imp 2498 2503
all 2504
* 1304 17
* 2506 569
s 2458
spec 125 2508 1778
spec 2505 2507 2509
spec 2490 2458 2510
* 576 2443
+ 2512 1
= 2513 2460
imp 2514 89
all 2515
imp 2516 89
= 2452 2512
imp 2518 89
all 2519
imp 2520 89
s 2334
* 747 2522
= 2473 2523
imp 2524 89
all 2525
imp 2526 89
+ 2523 1
= 2528 5
imp 2529 89
all 2530
imp 2531 89
imp 2532 2488
imp 2527 2533
s 2429
* 569 2535
spec 2505 2536 2509
spec 2534 2507 2537
= 2452 2451
imp 2539 89
all 2540
imp 2541 89
= 2473 2472
imp 2543 89
all 2544
imp 2545 89
imp 2488 2488
imp 2546 2547
spec 2505 2508 2509
spec 2548 2536 2549
= 2508 2508
= 2451 1
imp 2552 2488
spec 110 2508 1778
spec 2553 2508 2554
refl 2508
law 2556
mp 2551 2555 2557
mp 2542 2550 2558
* 576 846
+ 2560 2449
+ 2561 1
= 2562 2512
imp 2563 89
all 2564
imp 2565 89
= 2452 2561
imp 2567 89
all 2568
imp 2569 89
* 747 1233
+ 2571 2470
= 2473 2572
imp 2573 89
all 2574
imp 2575 89
+ 2572 1
= 2577 5
imp 2578 89
all 2579
imp 2580 89
imp 2581 2488
imp 2576 2582
* 569 620
+ 2584 2457
spec 2505 2585 2509
spec 2583 2536 2586
+ 2449 1
= 2588 2449
imp 2589 89
all 2590
imp 2591 89
= 1865 2560
imp 2593 89
all 2594
imp 2595 89
= 1985 2571
imp 2597 89
all 2598
imp 2599 89
+ 2470 1
= 2601 5
imp 2602 89
all 2603
imp 2604 89
+ 2571 5
= 2473 2606
imp 2607 89
all 2608
imp 2609 89
imp 2605 2610
imp 2600 2611
* 780 1678
= 1996 2613
imp 2614 89
all 2615
imp 2616 89
+ 1622 17
s 2618
+ 2619 1
+ 2613 5
= 2620 2621
imp 2622 89
all 2623
imp 2624 89
imp 108 2625
imp 2617 2626
all 2627
+ 1805 1
= 2629 112
imp 2630 89
all 2631
imp 2632 89
+ 1804 17
s 2634
+ 2635 1
= 2636 135
imp 2637 89
all 2638
imp 2639 89
imp 108 2640
imp 2633 2641
all 2642
all 2643
spec 1511 747 1778
spec 2644 2584 2645
spec 2628 2457 2646
spec 2612 2457 2647
= 569 0
imp 2649 2325
= 289 576
imp 2651 89
all 2652
imp 2653 89
= 7 747
imp 2655 89
all 2656
imp 2657 89
* 576 569
+ 2659 1
= 2660 780
imp 2661 89
imp 2658 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2654 2667
imp 2668 89
imp 2650 2669
imp 2670 89
= 289 747
imp 2672 89
all 2673
imp 2674 89
= 576 0
imp 2676 191
= 7 780
imp 2678 89
all 2679
imp 2680 89
* 747 5
+ 2682 1
= 2683 1983
imp 2684 89
imp 2681 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2675 2690
imp 2691 89
imp 2677 2692
imp 2693 89
* 747 6
= 1985 2695
imp 2696 89
all 2697
imp 2698 89
imp 2694 2699
imp 2675 2700
= 894 1622
imp 2702 89
imp 480 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 298 2708
imp 2709 89
imp 932 2710
imp 2711 89
= 1996 1513
imp 2713 89
all 2714
imp 2715 89
imp 2712 2716
imp 298 2717
all 2718
spec 1521 747 1778
spec 2719 569 2720
spec 2701 252 2721
= 169 1795
imp 2723 89
all 2724
imp 2725 89
* 5 1804
s 2727
+ 2728 1
= 2729 258
imp 2730 89
all 2731
imp 2732 89
+ 263 2727
= 127 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 251 2741
imp 2726 2742
all 2743
all 2744
s 2388
= 1865 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 780
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2745 2760
imp 2761 89
imp 2762 89
imp 232 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
= 169 1887
imp 2772 89
all 2773
imp 2774 89
* 5 1896
s 2776
+ 2777 1
= 2778 258
imp 2779 89
all 2780
imp 2781 89
+ 263 2776
= 127 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 251 2790
imp 2775 2791
all 2792
all 2793
* 1897 5
s 2795
= 722 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 112
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2794 2810
imp 2811 89
imp 2812 89
imp 232 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 302
* 5 1795
s 2823
+ 2824 1
= 2825 258
imp 2826 89
all 2827
imp 2828 89
+ 263 2823
= 127 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 251 2837
imp 740 2838
all 2839
all 2840
imp 2841 834
imp 2842 89
imp 2843 89
imp 232 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 302
all 2853
spec 1226 576 1778
mp 2675 2855 1778
spec 2854 780 2856
spec 2822 569 2857
mp 2771 2858 1778
mp 2654 2722 2859
mp 2671 2860 1778
mp 2596 2648 2861
spec 92 2457 1778
mp 2592 2862 2863
mp 2570 2587 2864
= 2585 2536
= 2561 1
imp 2867 2581
spec 110 2585 1778
spec 2868 2536 2869
* 252 569
* 576 780
* 569 2872
+ 569 2873
+ 2871 2874
= 1 2512
= 2512 1
+ 252 2872
+ 51 2878
* 569 2879
* 747 1983
+ 569 2881
+ 51 2882
* 576 2883
= 2884 1
+ 2871 2873
+ 569 2886
* 569 576
+ 2888 1
+ 576 2889
+ 576 1
+ 2888 2891
= 2890 2892
+ 747 8
+ 747 1
+ 5 2895
= 2894 2896
all 2897
spec 34 569 1778
spec 2898 2871 2899
spec 2893 2873 2900
* 569 51
* 569 2878
+ 2902 2903
* 576 51
* 576 2882
+ 2905 2906
= 2907 1
+ 569 2903
+ 576 2906
= 2910 2891
= 2906 1
* 569 252
+ 2913 2873
* 576 2881
+ 2659 2915
+ 1 2915
= 2916 2917
* 576 1
* 1 576
= 2919 2920
spec 66 569 1778
spec 2921 252 2922
refl 2914
law 2924
subst 2918 2913 2871 2923 2925
+ 569 1
* 576 2927
+ 2659 2919
= 2928 2929
* 747 8
* 747 1
+ 2682 2932
= 2931 2933
all 2934
spec 74 569 1778
spec 2935 252 2936
spec 2930 2872 2937
subst 2912 2914 2886 2926 2938
refl 2909
law 2940
subst 2911 2903 2886 2939 2941
+ 1 2906
= 2907 2943
spec 53 569 1778
refl 2904
law 2946
subst 2944 2902 569 2945 2947
subst 2908 2909 2887 2942 2948
* 576 289
+ 2905 2919
= 2950 2951
spec 2935 51 2936
spec 2952 2878 2953
subst 2885 2904 2887 2949 2954
subst 2885 2887 2875 2901 2955
= 2512 2919
= 2443 1
+ 2878 51
+ 2882 51
= 2960 1
+ 51 2872
+ 252 2962
+ 569 289
+ 51 2927
= 2964 2965
+ 576 8
+ 5 2891
= 2967 2968
all 2969
spec 34 252 1778
spec 2970 51 2971
spec 2966 2872 2972
+ 2872 51
+ 252 2974
+ 2881 51
+ 569 2976
= 2977 2927
+ 2881 1
+ 1 2881
= 2979 2980
spec 15 2872 1778
spec 2981 51 2982
refl 2975
law 2984
subst 2978 2974 2962 2983 2985
+ 2882 1
+ 569 2979
= 2987 2988
+ 576 5
+ 2990 1
= 2991 2967
all 2992
spec 23 252 1778
spec 2993 2872 2994
spec 2989 51 2995
subst 2961 2975 2963 2986 2996
subst 2961 2963 2879 2973 2997
s 2878
= 1 2960
+ 2878 0
s 3001
+ 2882 0
s 3003
= 3004 193
add0 2878
law 3006
refl 3002
law 3008
subst 3005 3001 2878 3007 3009
addS 2878 0
law 3011
subst 2961 3002 2999 3010 3012
refl 2959
law 3014
subst 3000 2959 2999 3013 3015
= 2443 193
= 2287 2927
* 1983 1
* 1 1983
= 3019 3020
spec 66 780 1778
spec 3021 576 3022
refl 2429
law 3024
subst 3018 2428 2872 3023 3025
refl 2535
law 3027
subst 3017 2429 2878 3026 3028
subst 2958 2999 2959 3016 3029
subst 2958 2959 2879 2998 3030
refl 2536
law 3032
subst 2957 2535 2879 3031 3033
subst 2877 2880 2875 2956 3034
subst 2876 2536 2875 3035 3033
+ 2871 569
+ 3037 2873
+ 2888 576
+ 3039 1
= 3040 2892
* 576 747
+ 3042 5
+ 3043 1
+ 3042 8
= 3044 3045
all 3046
spec 23 2871 1778
spec 3047 569 3048
spec 3041 2873 3049
+ 3037 2457
+ 3039 2449
= 3052 3040
= 2449 1
* 2872 569
* 2881 576
= 3056 1
* 569 780
* 576 3058
* 576 1983
* 747 3060
= 3061 1
* 2888 780
* 3042 1
* 576 2932
= 3064 3065
* 2682 1
* 747 59
= 3067 3068
all 3069
spec 86 569 1778
spec 3070 576 3071
spec 3066 780 3072
* 2659 780
* 747 576
* 3075 1983
= 3076 3020
* 1 747
= 2932 3078
spec 66 576 1778
spec 3079 569 3080
refl 3074
law 3082
subst 3077 2659 2888 3081 3083
= 1 3076
* 3075 1
* 747 2919
= 3086 3087
* 780 5
* 3089 1
* 780 59
= 3090 3091
all 3092
spec 86 576 1778
spec 3093 569 3094
spec 3088 780 3095
subst 3085 3074 3059 3096 3083
subst 3062 3074 3063 3084 3097
subst 3062 3063 2873 3073 3098
* 780 569
* 576 3100
* 1983 576
* 747 3102
= 3103 2932
spec 3021 569 3022
refl 3101
law 3106
subst 3104 3100 3058 3105 3107
* 2881 1
* 747 3019
= 3109 3110
spec 3093 780 3094
spec 3111 569 3112
subst 3057 3101 3059 3108 3113
subst 3057 3059 2873 3099 3114
= 2449 2920
refl 2457
law 3117
subst 3116 2428 2872 3023 3118
subst 3054 3055 2873 3115 3119
refl 3051
law 3121
subst 3053 2457 2873 3120 3122
+ 1 2449
= 2561 3124
= 2560 1
+ 51 252
* 569 3127
+ 51 569
* 576 3129
= 3130 1
+ 569 2871
+ 1 576
= 2891 3133
spec 15 569 1778
spec 3134 2871 3135
+ 2902 2913
+ 2905 2659
= 3138 1
+ 569 2913
+ 576 2659
= 3141 2891
refl 3140
law 3143
subst 3142 2913 2871 2923 3144
+ 1 2659
= 3138 3146
refl 3137
law 3148
subst 3147 2902 569 2945 3149
subst 3139 3140 3132 3145 3150
spec 2952 252 2953
subst 3131 3137 3132 3151 3152
subst 3131 3132 3037 3136 3153
= 2560 2919
= 846 1
+ 252 51
+ 1 569
= 2927 3158
spec 15 252 1778
spec 3159 51 3160
+ 569 51
= 1 3162
= 3162 1
+ 252 0
s 3165
+ 569 0
s 3167
= 3168 193
add0 252
law 3170
refl 3166
law 3172
subst 3169 3165 252 3171 3173
addS 252 0
law 3175
subst 3164 3166 620 3174 3176
refl 3157
law 3178
subst 3163 3157 620 3177 3179
subst 3156 3157 3127 3161 3180
refl 2584
law 3182
subst 3155 620 3127 3181 3183
subst 3126 3128 3037 3154 3184
refl 2585
law 3186
subst 3125 2584 3037 3185 3187
subst 2867 3051 3038 3123 3188
subst 2867 3038 2875 3050 3189
subst 2867 2875 2536 3036 3190
mp 2866 2870 3191
mp 2566 2865 3192
mp 2521 2559 3193
mp 2521 2538 3194
= 2513 2512
imp 3196 89
all 3197
imp 3198 89
= 2528 2523
imp 3200 89
all 3201
imp 3202 89
imp 2532 2532
imp 3203 3204
s 2376
* 780 3206
+ 3207 1
= 3208 17
imp 3209 89
all 3210
imp 3211 89
= 3208 5
imp 3213 89
all 3214
imp 3215 89
imp 108 3216
imp 3212 3217
all 3218
spec 125 2536 1778
spec 3219 2536 3220
spec 3205 2507 3221
= 2536 2536
imp 2877 2532
spec 110 2536 1778
spec 3224 2536 3225
mp 3223 3226 3033
mp 3199 3222 3227
* 576 2284
+ 3229 1
= 3230 2460
imp 3231 89
all 3232
imp 3233 89
= 2513 3229
imp 3235 89
all 3236
imp 3237 89
* 747 2474
= 2528 3239
imp 3240 89
all 3241
imp 3242 89
+ 3239 1
= 3244 5
imp 3245 89
all 3246
imp 3247 89
imp 3248 2532
imp 3243 3249
* 569 2506
spec 3219 3251 3220
spec 3250 2507 3252
= 2891 576
imp 3254 89
all 3255
imp 3256 89
= 2895 747
imp 3258 89
all 3259
imp 3260 89
+ 2522 1
= 3262 5
imp 3263 89
all 3264
imp 3265 89
= 2528 2682
imp 3267 89
all 3268
imp 3269 89
imp 3266 3270
imp 3261 3271
+ 780 1
= 3273 780
imp 3274 89
all 3275
imp 3276 89
* 780 17
+ 3278 1
= 3279 3089
imp 3280 89
all 3281
imp 3282 89
imp 108 3283
imp 3277 3284
all 3285
+ 1983 1
= 3287 112
imp 3288 89
all 3289
imp 3290 89
* 1983 17
+ 3292 1
= 3293 148
imp 3294 89
all 3295
imp 3296 89
imp 108 3297
imp 3291 3298
all 3299
all 3300
spec 157 569 1778
spec 3301 569 3302
spec 3286 2535 3303
spec 3272 2506 3304
spec 92 569 1778
mp 3257 3305 3306
mp 2448 3307 1778
mp 3238 3253 3308
= 3251 2507
= 3229 1
imp 3311 3248
spec 110 3251 1778
spec 3312 2507 3313
* 17 569
* 17 3058
+ 3315 3316
= 1 2460
= 2460 1
* 17 780
+ 17 3320
* 3321 569
* 112 1983
+ 112 3323
* 3324 576
= 3325 1
* 3320 569
+ 3315 3327
* 112 576
* 3323 576
+ 3329 3330
+ 3329 1
= 3331 3332
= 3330 1
* 17 3100
* 112 3102
= 3336 311
refl 3335
law 3338
subst 3337 3100 3058 3105 3339
* 3323 1
* 112 3019
= 3341 3342
* 1463 1
* 127 59
= 3344 3345
all 3346
spec 86 17 1778
spec 3347 780 3348
spec 3343 569 3349
subst 3334 3335 3316 3340 3350
refl 3328
law 3352
subst 3333 3327 3316 3351 3353
* 3324 1
+ 311 3341
= 3355 3356
+ 127 5
* 3358 1
* 127 1
+ 3360 59
= 3359 3361
all 3362
spec 80 17 1778
spec 3363 3320 3364
spec 3357 569 3365
subst 3326 3328 3317 3354 3366
= 2460 2920
= 2284 1
+ 51 780
* 3370 17
+ 51 1983
* 3372 112
= 3373 1
* 51 17
+ 3375 3278
* 51 112
* 1983 112
+ 3377 3378
= 3379 1
+ 17 3278
+ 112 3378
= 3382 113
spec 3021 17 3022
refl 3381
law 3385
subst 3383 3278 3320 3384 3386
+ 1 3378
= 3379 3388
spec 56 17 1778
refl 3376
law 3391
subst 3389 3375 17 3390 3392
subst 3380 3381 3321 3387 3393
* 3372 1
+ 55 3019
= 3395 3396
+ 51 5
* 3398 1
+ 55 59
= 3399 3400
all 3401
spec 80 51 1778
spec 3402 780 3403
spec 3397 17 3404
subst 3374 3376 3321 3394 3405
= 2284 1016
= 1984 1
+ 780 51
+ 1 1983
= 3287 3410
spec 15 780 1778
spec 3411 51 3412
+ 1983 51
= 1 3414
= 3414 1
+ 780 0
s 3417
+ 1983 0
s 3419
= 3420 193
add0 780
law 3422
refl 3418
law 3424
subst 3421 3417 780 3423 3425
addS 780 0
law 3427
subst 3416 3418 1304 3426 3428
refl 3409
law 3430
subst 3415 3409 1304 3429 3431
subst 3408 3409 3370 3413 3432
refl 2506
law 3434
subst 3407 1304 3370 3433 3435
subst 3369 3371 3321 3406 3436
refl 2507
law 3438
subst 3368 2506 3321 3437 3439
subst 3319 3322 3317 3367 3440
subst 3318 2507 3317 3441 3439
* 569 3321
* 576 3324
= 3444 1
* 569 17
* 569 3320
+ 3446 3447
* 576 112
* 576 3323
+ 3449 3450
= 3451 1
+ 3315 3447
+ 3329 3450
= 3454 3332
= 3450 1
* 3315 780
* 3329 1
* 112 2919
= 3458 3459
spec 3347 569 3348
spec 3460 780 3461
* 3446 780
* 3449 1983
= 3464 3020
spec 2921 17 2922
refl 3463
law 3467
subst 3465 3446 3315 3466 3468
= 1 3464
* 3449 1
* 576 311
= 3471 3472
spec 3070 17 3071
spec 3473 780 3474
subst 3470 3463 3447 3475 3468
subst 3456 3463 3457 3469 3476
subst 3456 3457 3316 3462 3477
refl 3453
law 3479
subst 3455 3447 3316 3478 3480
+ 1 3450
= 3451 3482
refl 3448
law 3484
subst 3483 3446 3315 3466 3485
subst 3452 3453 3317 3481 3486
* 576 113
+ 3449 2919
= 3488 3489
spec 2935 17 2936
spec 3490 3320 3491
subst 3445 3448 3317 3487 3492
= 3229 2919
refl 3251
law 3495
subst 3494 2506 3321 3437 3496
subst 3311 3443 3317 3493 3497
subst 3311 3317 2507 3442 3498
mp 3310 3314 3499
mp 3234 3309 3500
mp 2517 3228 3501
mp 2517 3195 3502
mp 2469 2511 3503
+ 17 2449
+ 3505 1
= 3506 2450
imp 3507 89
all 3508
imp 3509 89
= 2461 3505
imp 3511 89
all 3512
imp 3513 89
+ 112 2470
= 2480 3515
imp 3516 89
all 3517
imp 3518 89
+ 3515 1
= 3520 5
imp 3521 89
all 3522
imp 3523 89
imp 3524 2484
imp 3519 3525
* 1805 252
* 3527 780
+ 3528 1
= 3529 17
imp 3530 89
all 3531
imp 3532 89
= 3529 5
imp 3534 89
all 3535
imp 3536 89
imp 108 3537
imp 3533 3538
all 3539
+ 5 2457
spec 125 2507 1778
spec 3540 3541 3542
spec 3526 2458 3543
imp 1892 985
all 3545
all 3546
= 1228 1900
imp 3548 89
all 3549
imp 3550 89
+ 1905 252
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
imp 3559 89
imp 3547 3560
imp 3561 89
imp 3562 89
imp 232 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
* 2474 5
+ 3572 1
* 2333 5
+ 112 3574
= 3573 3575
imp 3576 89
all 3577
imp 3578 89
imp 2821 3579
imp 3571 3580
imp 2122 1170
all 3582
all 3583
imp 3584 2142
imp 3585 89
imp 3586 89
imp 232 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 169 2117
imp 3596 89
all 3597
imp 3598 89
imp 3599 2838
all 3600
all 3601
* 1796 5
s 3603
= 722 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 112
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3602 3618
imp 3619 89
imp 3620 89
imp 232 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
* 3527 5
+ 3630 1
* 2375 5
+ 17 3632
= 3631 3633
imp 3634 89
all 3635
imp 3636 89
imp 3629 3637
imp 3595 3638
all 3639
* 5 1983
s 3641
+ 3642 1
= 3643 258
imp 3644 89
all 3645
imp 3646 89
+ 263 3641
= 127 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
imp 251 3655
imp 1237 3656
all 3657
all 3658
imp 3659 1257
imp 3660 89
imp 3661 89
imp 232 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
* 5 1887
s 3671
+ 3672 1
= 3673 258
imp 3674 89
all 3675
imp 3676 89
+ 263 3671
= 127 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 251 3685
imp 969 3686
all 3687
all 3688
imp 3689 1004
imp 3690 89
imp 3691 89
imp 232 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
* 356 569
* 3701 5
+ 3702 1
* 112 1622
* 3704 5
+ 17 3705
= 3703 3706
imp 3707 89
all 3708
imp 3709 89
imp 3700 3710
imp 3670 3711
all 3712
all 3713
* 5 1622
s 3715
+ 3716 1
= 3717 258
imp 3718 89
all 3719
imp 3720 89
+ 263 3715
= 127 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 251 3729
imp 1237 3730
all 3731
all 3732
imp 3733 1257
imp 3734 89
imp 3735 89
imp 232 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
* 356 576
* 3745 5
+ 3746 1
= 3747 1606
imp 3748 89
all 3749
imp 3750 89
imp 1015 3751
imp 3744 3752
all 3753
all 3754
all 3755
spec 1616 17 1778
spec 3756 576 3757
spec 3714 780 3758
spec 3640 5 3759
spec 3581 569 3760
mp 1833 3761 1778
mp 2771 3762 1778
mp 3514 3544 3763
= 113 1983
imp 3765 89
all 3766
imp 3767 89
+ 1983 5
= 3520 3769
imp 3770 89
all 3771
imp 3772 89
imp 2605 3773
imp 3768 3774
= 128 1622
imp 3776 89
all 3777
imp 3778 89
+ 1622 5
= 134 3780
imp 3781 89
all 3782
imp 3783 89
imp 108 3784
imp 3779 3785
all 3786
+ 252 1
= 3788 112
imp 3789 89
all 3790
imp 3791 89
+ 252 17
+ 3793 1
= 3794 135
imp 3795 89
all 3796
imp 3797 89
imp 108 3798
imp 3792 3799
all 3800
all 3801
spec 144 5 1778
spec 3802 747 3803
spec 3787 2457 3804
spec 3775 2457 3805
mp 1864 3806 1778
mp 2592 3807 2863
mp 3510 3764 3808
mp 2465 3504 3809
mp 2456 2459 3810
intro 3811
dne 3812
intro 3813
imp 2291 89
+ 2474 1
= 3816 5
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
= 7 2474
imp 3822 89
all 3823
imp 3824 89
imp 3821 3825
spec 616 2506 1778
spec 3826 2429 3827
mp 3815 3828 1778
mp 2448 3814 3829
intro 3830
dne 3831
mp 2291 2442 3832
mp 2276 2283 3833
mp 2251 2272 3834
spec 2247 1304 3835
spec 2199 1 3836
spec 2116 112 3837
mp 1860 3838 1778
mp 2054 3839 1778
mp 421 2011 3840
intro 3841
mp 1869 1778 1778
intro 3843
intro 3844
mp 1871 1778 3845
intro 3846
dne 3847
mp 1869 3842 3848
intro 3849
mp 1864 1778 1778
intro 3851
intro 3852
mp 1871 1778 3853
intro 3854
dne 3855
mp 1864 3850 3856
intro 3857
mp 1872 1778 1778
intro 3859
intro 3860
mp 1874 1778 3861
intro 3862
dne 3863
mp 1872 3858 3864
intro 3865
mp 1860 1778 1778
intro 3867
intro 3868
mp 1874 1778 3869
intro 3870
dne 3871
mp 1860 3866 3872
intro 3873
mp 1875 1778 1778
intro 3875
intro 3876
mp 1877 1778 3877
intro 3878
dne 3879
mp 1875 3874 3880
intro 3881
mp 1833 1778 1778
intro 3883
intro 3884
mp 1877 1778 3885
intro 3886
dne 3887
mp 1833 3882 3888
intro 3889
mp 1878 3890 1778
mp 1982 1778 3891
intro 3892
gen 3893
mp 1880 1778 3894
intro 3895
dne 3896
mp 1978 1778 3897
intro 3898
gen 3899
mp 1883 1778 3900
intro 3901
dne 3902
mp 1973 1778 3903
intro 3904
gen 3905
mp 1886 1968 3906
intro 3907
dne 3908
intro 3909
intro 3910
intro 3911
intro 3912
intro 3913
gen 3914
gen 3915
gen 3916
gen 3917
gen 3918
gen 3919
gen 3920
mp 1765 1794 3921
intro 3922
= 169 1312
imp 3924 89
all 3925
imp 3926 89
imp 3927 1170
all 3928
all 3929
s 1241
* 3931 5
s 3932
= 619 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 127
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
imp 3930 3947
imp 3948 89
imp 3949 89
imp 232 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
s 356
* 3959 252
* 3960 5
+ 3961 1
* 484 5
+ 17 3963
= 3962 3964
imp 3965 89
all 3966
imp 3967 89
imp 1295 3968
imp 3958 3969
all 3970
all 3971
imp 1614 3972
all 3973
imp 1559 985
all 3975
all 3976
= 619 1564
imp 3978 89
all 3979
imp 3980 89
+ 1569 127
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
imp 3989 89
imp 3977 3990
imp 3991 89
imp 3992 89
imp 232 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 236 830
all 4002
all 4003
imp 4004 1139
imp 4005 89
imp 4006 89
imp 232 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
* 51 127
* 4016 5
+ 4017 1
* 0 112
* 4019 5
+ 17 4020
= 4018 4021
imp 4022 89
all 4023
imp 4024 89
imp 4015 4025
imp 4001 4026
all 4027
all 4028
ind 1614
* 51 252
* 4031 17
+ 4032 1
* 0 127
* 4034 17
+ 5 4035
= 4033 4036
imp 4037 89
all 4038
imp 4039 89
= 1630 1564
imp 4041 89
all 4042
imp 4043 89
+ 1569 569
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 3977 4053
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 1559 1170
all 4065
all 4066
= 1228 1564
imp 4068 89
all 4069
imp 4070 89
+ 1569 252
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 4067 4080
imp 4081 89
imp 4082 89
imp 232 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4067 1578
imp 4092 89
imp 4093 89
imp 232 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 1470
imp 4091 4103
imp 1559 3656
all 4105
all 4106
imp 4107 3990
imp 4108 89
imp 4109 89
imp 232 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4107 1578
imp 4119 89
imp 4120 89
imp 232 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 104
imp 4118 4130
all 4131
imp 969 3730
all 4133
all 4134
imp 4135 1186
imp 4136 89
imp 4137 89
imp 232 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4135 1004
imp 4147 89
imp 4148 89
imp 232 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 104
imp 4146 4158
all 4159
all 4160
spec 1554 112 1778
spec 4161 51 4162
spec 4132 5 4163
spec 4104 112 4164
mp 4001 4165 1778
spec 1589 112 1778
mp 4064 4166 4167
refl 5
law 4169
subst 1430 5 112 4168 4170
* 4031 5
+ 4172 1
* 4034 5
+ 252 4174
= 4173 4175
imp 4176 89
all 4177
imp 4178 89
= 1 5
imp 236 985
all 4181
all 4182
imp 4183 1139
imp 4184 89
imp 4185 89
imp 232 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 1151
spec 1153 17 1778
spec 4195 1 4196
mp 4015 4197 1778
refl 1
law 4199
subst 4180 1 51 4198 4200
* 3377 51
* 0 17
* 4203 51
+ 112 4204
= 4202 4205
* 4016 51
= 4207 1
* 4031 51
+ 4209 1
= 4210 5
imp 4211 89
all 4212
imp 4213 89
imp 4208 4214
spec 110 4202 1778
spec 4215 4205 4216
* 4019 51
+ 127 4218
= 1 4219
= 4219 1
+ 112 0
add0 112
law 4223
= 4219 128
= 4218 1
* 0 51
spec 49 51 1778
= 4218 52
spec 49 17 1778
refl 4204
law 4231
subst 4229 4203 0 4230 4232
subst 4226 4227 0 4228 4233
refl 4205
law 4235
subst 4225 4204 0 4234 4236
subst 4221 4222 112 4224 4237
subst 4220 4205 112 4238 4236
* 112 51
spec 53 112 1778
= 4207 52
spec 56 112 1778
refl 4202
law 4244
subst 4242 3377 112 4243 4245
subst 4208 4240 112 4241 4246
subst 4208 112 4205 4239 4247
mp 4206 4217 4248
subst 4179 51 1 4201 4249
subst 4040 112 5 4171 4250
intro 4251
intro 4252
gen 4253
gen 4254
mp 4029 4030 4255
= 169 1678
imp 4257 89
all 4258
imp 4259 89
imp 4260 3656
all 4261
all 4262
s 846
* 4264 5
s 4265
= 722 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 112
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
imp 4279 89
imp 4263 4280
imp 4281 89
imp 4282 89
imp 232 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
* 1 252
= 17 4292
imp 4293 89
imp 4291 4294
imp 4295 89
imp 4296 89
all 4297
s 1678
= 169 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 3656
all 4304
all 4305
s 4264
* 4307 5
s 4308
= 722 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 112
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
imp 4322 89
imp 4306 4323
imp 4324 89
imp 4325 89
imp 232 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 1308 3730
all 4335
all 4336
imp 4337 1371
imp 4338 89
imp 4339 89
imp 232 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
* 1 569
= 5 4349
imp 4350 89
imp 4348 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4334 4356
imp 850 3730
all 4358
all 4359
imp 4360 954
imp 4361 89
imp 4362 89
imp 232 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 969 2742
all 4372
all 4373
imp 4374 1004
imp 4375 89
imp 4376 89
imp 232 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
= 5 2920
imp 4386 89
imp 4385 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4371 4392
all 4393
spec 1026 127 1778
spec 4394 168 4395
spec 4357 5 4396
mp 3958 4397 1778
* 857 569
* 4399 17
+ 4400 1
* 618 252
* 4402 17
+ 112 4403
= 4401 4404
imp 4405 89
all 4406
imp 4407 89
= 169 780
imp 4409 89
all 4410
imp 4411 89
imp 4412 3656
all 4413
all 4414
* 1233 5
s 4416
= 722 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 112
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4430 89
imp 4415 4431
imp 4432 89
imp 4433 89
imp 232 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 4294
imp 4443 89
imp 4444 89
all 4445
imp 4260 1170
all 4447
all 4448
= 619 4266
imp 4450 89
all 4451
imp 4452 89
+ 4271 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
imp 4461 89
imp 4449 4462
imp 4463 89
imp 4464 89
imp 232 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 1308 3656
all 4474
all 4475
imp 4476 1371
imp 4477 89
imp 4478 89
imp 232 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
= 169 1983
imp 4488 89
all 4489
imp 4490 89
imp 4491 3730
all 4492
all 4493
* 1678 5
s 4495
= 722 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 112
= 17 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
imp 4509 89
imp 4494 4510
imp 4511 89
imp 4512 89
imp 232 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 4351
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4487 4526
spec 4394 112 4395
spec 4527 5 4528
mp 4473 4529 1778
* 1241 576
* 4531 112
+ 4532 1
* 620 569
* 4534 112
+ 127 4535
= 4533 4536
imp 4537 89
all 4538
imp 4539 89
* 4264 747
* 4541 127
+ 4542 1
* 846 576
* 4544 127
+ 5 4545
= 4543 4546
imp 4547 89
all 4548
imp 4549 89
= 1 127
refl 112
law 4552
subst 4551 112 1108 1778 4553
* 4541 5
+ 4555 1
* 112 747
* 4544 5
+ 4557 4558
= 4556 4559
imp 4560 89
all 4561
imp 4562 89
refl 17
law 4564
subst 1411 17 4292 1778 4565
* 4531 1108
* 620 576
* 4568 576
* 4569 5
* 2871 576
* 4571 5
+ 4570 4572
+ 4567 4573
+ 4574 1
* 17 576
* 4534 1108
+ 4576 4577
+ 4578 4573
= 4575 4579
imp 4580 89
all 4581
imp 4582 89
* 4541 4576
+ 4584 5
+ 4585 1
* 4544 4576
+ 4557 4587
+ 4588 5
= 4586 4589
imp 4590 89
all 4591
imp 4592 89
+ 4584 1
= 4594 4588
imp 4595 89
all 4596
imp 4597 89
imp 4593 4598
* 618 569
* 4600 569
* 4601 1
* 127 252
* 4603 569
* 4604 1
+ 4602 4605
* 1312 780
* 4607 4557
+ 4608 5
+ 4609 1
= 4610 18
imp 4611 89
all 4612
imp 4613 89
+ 4608 1
= 4615 17
imp 4616 89
all 4617
imp 4618 89
imp 4614 4619
all 4620
* 4402 4292
+ 1108 4622
* 4399 4292
spec 166 4624 1778
spec 4621 4623 4625
spec 4599 4606 4626
* 4568 5
* 4628 576
* 216 576
* 4630 569
* 4631 989
+ 4629 4632
+ 4633 1
= 4634 4579
imp 4635 89
all 4636
imp 4637 89
= 4575 4633
imp 4639 89
all 4640
imp 4641 89
* 846 747
* 4643 747
* 4644 17
* 2888 747
* 4646 17
+ 4645 4647
+ 4584 4648
+ 4649 1
* 4643 17
* 4651 747
* 216 747
* 4653 576
* 846 17
* 4654 4655
+ 4652 4656
= 4650 4657
imp 4658 89
all 4659
imp 4660 89
+ 4657 1
= 4662 5
imp 4663 89
all 4664
imp 4665 89
= 4650 5
imp 4667 89
all 4668
imp 4669 89
imp 4666 4670
imp 4661 4671
+ 4623 4606
* 1233 780
* 4674 780
* 4675 112
* 3042 780
* 4677 112
+ 4676 4678
+ 4608 4679
+ 4680 1
= 4681 17
imp 4682 89
all 4683
imp 4684 89
= 4681 5
imp 4686 89
all 4687
imp 4688 89
imp 108 4689
imp 4685 4690
all 4691
* 4600 1
* 4693 569
* 216 569
* 4695 252
* 4696 628
+ 4694 4697
+ 4624 4606
spec 125 4699 1778
spec 4692 4698 4700
spec 4672 4673 4701
= 4699 4698
= 4574 1
imp 4704 4670
spec 110 4699 1778
spec 4705 4698 4706
* 127 2871
* 1 4708
* 569 569
* 127 4710
* 1 4711
* 1 2871
* 1 4710
+ 4713 4714
+ 4713 4715
+ 4712 4716
+ 4709 4717
+ 4709 4718
= 1 4633
= 4633 1
+ 4712 4714
+ 4713 4713
+ 4709 4723
+ 4709 4724
+ 4722 4725
* 576 576
* 252 4727
* 5 4728
* 5 4727
+ 4729 4730
* 252 2888
* 5 4732
* 5 2888
+ 4734 4734
+ 4733 4735
+ 4733 4736
+ 4731 4737
= 4738 1
+ 4709 4716
+ 4709 4740
+ 4712 4741
+ 4734 4730
+ 4734 4743
+ 4733 4744
+ 4733 4745
+ 4729 4746
= 4747 1
+ 4712 4740
+ 4709 4749
+ 4729 4745
+ 4733 4751
+ 4733 1
= 4752 4753
+ 4729 4753
+ 4729 1
+ 4733 4756
= 4755 4757
* 747 747
* 569 4759
* 17 4760
+ 4761 8
+ 4761 1
+ 5 4763
= 4762 4764
all 4765
spec 34 4712 1778
spec 4766 4709 4767
spec 4758 4716 4768
refl 4750
law 4770
subst 4754 4749 4718 4769 4771
spec 4758 4740 4768
subst 4748 4750 4719 4772 4773
+ 4714 4725
+ 4712 4775
+ 4730 4737
+ 4729 4777
= 4778 4756
= 4777 1
+ 4714 4724
+ 4709 4781
+ 4730 4736
+ 4733 4783
= 4784 4753
= 4783 1
+ 4714 4723
+ 4709 4787
+ 4730 4735
+ 4733 4789
= 4790 4753
= 4789 1
+ 4714 4713
+ 4713 4793
+ 4730 4734
+ 4734 4795
+ 4734 1
= 4796 4797
+ 4730 1
+ 1 4730
= 4799 4800
spec 15 4714 1778
spec 4801 4713 4802
refl 4794
law 4804
subst 4798 4793 4715 4803 4805
+ 4730 4797
+ 4734 4799
= 4807 4808
* 17 4759
+ 4810 8
+ 4810 1
+ 5 4812
= 4811 4813
all 4814
spec 34 4714 1778
spec 4815 4713 4816
spec 4809 4713 4817
subst 4792 4794 4716 4806 4818
refl 4788
law 4820
subst 4791 4787 4716 4819 4821
+ 4730 4753
+ 4733 4799
= 4823 4824
spec 4815 4709 4816
spec 4825 4723 4826
subst 4786 4788 4740 4822 4827
refl 4782
law 4829
subst 4785 4781 4740 4828 4830
spec 4825 4724 4826
subst 4780 4782 4741 4831 4832
refl 4776
law 4834
subst 4779 4775 4741 4833 4835
+ 4731 1
+ 4729 4799
= 4837 4838
+ 4761 5
+ 4840 1
= 4841 4762
all 4842
spec 23 4712 1778
spec 4843 4714 4844
spec 4839 4725 4845
subst 4739 4776 4742 4836 4846
subst 4739 4742 4719 4774 4847
+ 4722 4697
+ 4731 4632
= 4850 4837
= 4632 1
+ 2871 2871
* 1 127
+ 1 4854
* 4853 4855
+ 2888 2888
+ 5 253
* 4857 4858
= 4859 1
+ 4709 4713
+ 4861 4861
+ 4733 4734
+ 4863 4863
= 4864 1
+ 4713 4861
+ 4709 4866
+ 4734 4863
+ 4733 4868
= 4869 4753
+ 4734 4753
+ 4733 4797
= 4871 4872
* 17 3042
+ 4874 8
+ 4874 1
+ 5 4876
= 4875 4877
all 4878
spec 34 4713 1778
spec 4879 4709 4880
spec 4873 4713 4881
refl 4867
law 4883
subst 4870 4866 4724 4882 4884
+ 4863 1
= 4886 4872
* 569 3042
* 17 4888
+ 4889 5
+ 4890 1
+ 4889 8
= 4891 4892
all 4893
spec 23 4709 1778
spec 4894 4713 4895
spec 4887 4861 4896
subst 4865 4867 4725 4885 4897
* 2871 4855
+ 4899 4899
* 2888 4858
+ 4901 4901
= 4902 1
+ 4861 4899
+ 4863 4901
= 4905 4886
= 4901 1
+ 4713 4709
+ 1 4734
= 4797 4909
spec 15 4713 1778
spec 4910 4709 4911
* 2871 1
* 2871 4854
+ 4913 4914
* 2888 5
* 2888 253
+ 4916 4917
= 4918 1
+ 4713 4914
+ 4734 4917
= 4921 4797
= 4917 1
* 127 569
* 1 4924
* 252 4925
* 252 576
* 5 4927
* 569 4928
= 4929 1
* 252 4924
* 1 4931
* 569 4927
* 5 4933
= 4934 59
= 4933 1
* 569 1
* 252 4937
= 4913 4938
* 569 5
* 4940 1
* 569 59
= 4941 4942
all 4943
spec 86 127 1778
spec 4944 252 4945
spec 4939 569 4946
* 252 127
* 4948 569
* 2913 576
= 4950 2920
= 4937 4349
spec 66 252 1778
spec 4952 127 4953
refl 4949
law 4955
subst 4951 4948 4603 4954 4956
= 1 4950
* 2913 1
* 252 1
* 569 4960
= 4959 4961
* 576 5
* 4963 1
* 576 59
= 4964 4965
all 4966
spec 86 252 1778
spec 4967 127 4968
spec 4962 569 4969
subst 4958 4949 4931 4970 4956
subst 4936 4949 4604 4957 4971
subst 4936 4604 4708 4947 4972
refl 4932
law 4974
subst 4935 4931 4708 4973 4975
* 4292 4924
* 1108 1
* 5 4937
= 4978 4979
spec 86 1 1778
spec 85 252 4981
spec 4980 4924 4982
* 4960 4924
* 4940 4927
* 1 4927
= 4985 4986
spec 4952 1 4953
refl 4984
law 4989
subst 4987 4960 4292 4988 4990
= 1 4985
spec 4967 1 4968
spec 4943 4924 4993
subst 4992 4984 4926 4994 4990
subst 4930 4984 4977 4991 4995
subst 4930 4977 4932 4983 4996
subst 4930 4932 4709 4976 4997
* 569 4854
* 252 4999
* 576 253
* 569 5001
= 5002 4937
= 5001 1
* 569 127
* 1 5005
* 5 1685
= 5007 59
spec 2921 127 2922
refl 5006
law 5010
subst 5008 5005 4924 5009 5011
* 4349 127
* 815 1
* 5 2919
= 5014 5015
spec 85 569 4981
spec 5016 127 5017
* 4937 127
* 4963 252
= 5020 4292
spec 2921 1 2922
refl 5019
law 5023
subst 5021 4937 4349 5022 5024
= 1 5020
spec 3070 1 3071
spec 4966 127 5027
subst 5026 5019 4999 5028 5024
subst 5004 5019 5013 5025 5029
subst 5004 5013 5006 5018 5030
subst 5004 5006 4925 5012 5031
refl 5000
law 5033
subst 5003 4999 4925 5032 5034
* 2888 1
* 569 2919
= 5036 5037
spec 4967 569 4968
spec 5038 4854 5039
subst 4923 5000 4926 5035 5040
subst 4923 4926 4709 4998 5041
refl 4920
law 5043
subst 4922 4914 4709 5042 5044
+ 1 4917
= 4918 5046
= 4916 1
* 252 4349
* 569 815
= 5050 1
* 4292 569
spec 4980 569 4982
* 4960 569
* 4940 576
= 5055 2920
refl 5054
law 5057
subst 5056 4960 4292 4988 5058
= 1 5055
spec 4943 569 4993
subst 5060 5054 5049 5061 5058
subst 5051 5054 5052 5059 5062
subst 5051 5052 4713 5053 5063
* 569 4963
= 5065 4937
refl 4938
law 5067
subst 5066 4937 4349 5022 5068
spec 5038 1 5039
subst 5048 4938 5049 5069 5070
subst 5048 5049 4713 5064 5071
refl 4915
law 5073
subst 5047 4913 4713 5072 5074
subst 4919 4920 4908 5045 5075
* 2888 8
+ 4916 5036
= 5077 5078
* 3042 8
* 3042 5
+ 5081 3064
= 5080 5082
all 5083
spec 74 2871 1778
spec 5084 1 5085
spec 5079 4854 5086
subst 4907 4915 4908 5076 5087
subst 4907 4908 4861 4912 5088
refl 4904
law 5090
subst 4906 4899 4861 5089 5091
+ 1 4901
= 4902 5093
refl 4900
law 5095
subst 5094 4899 4861 5089 5096
subst 4903 4904 4862 5092 5097
* 4857 1
+ 5036 5036
= 5099 5100
* 3043 1
+ 3064 59
= 5102 5103
all 5104
spec 80 2871 1778
spec 5105 2871 5106
spec 5101 4855 5107
subst 4860 4900 4862 5098 5108
subst 4860 4862 4725 4898 5109
* 4853 628
* 4857 989
= 5112 5099
= 989 1
+ 51 127
* 5115 1
* 3127 5
= 5117 1
+ 55 3360
* 252 5
+ 218 5120
= 5121 1
+ 1 3360
+ 5 5120
= 5124 8
= 4960 4292
spec 66 127 1778
spec 5126 1 5127
refl 5123
law 5129
subst 5125 3360 4854 5128 5130
+ 1 5120
= 5121 5132
spec 56 1 1778
refl 5119
law 5135
subst 5133 55 1 5134 5136
subst 5122 5123 4855 5131 5137
* 3127 1
+ 55 4960
= 5139 5140
spec 3402 127 3403
spec 5141 1 5142
subst 5118 5119 4855 5138 5143
= 989 64
= 620 1
+ 127 51
+ 1 252
= 3788 5148
spec 15 127 1778
spec 5149 51 5150
= 1 3157
= 3157 1
+ 127 0
s 5154
= 3166 193
add0 127
law 5157
refl 5155
law 5159
subst 5156 5154 127 5158 5160
addS 127 0
law 5162
subst 5153 5155 618 5161 5163
refl 5147
law 5165
subst 5152 5147 618 5164 5166
subst 5146 5147 5115 5151 5167
refl 628
law 5169
subst 5145 618 5115 5168 5170
subst 5114 5116 4855 5144 5171
refl 5111
law 5173
subst 5113 628 4855 5172 5174
* 1 989
= 4632 5176
= 4631 1
+ 569 569
* 5179 252
+ 576 576
* 5181 569
= 5182 1
+ 2913 2913
+ 2659 2659
= 5185 1
+ 2871 2913
+ 2888 2659
= 5188 2889
refl 5187
law 5190
subst 5189 2913 2871 2923 5191
= 5185 3146
refl 5184
law 5194
subst 5193 2913 2871 2923 5195
subst 5186 5187 4853 5192 5196
* 5181 1
+ 2919 2919
= 5198 5199
+ 747 5
* 5201 1
+ 2932 59
= 5202 5203
all 5204
spec 80 569 1778
spec 5205 569 5206
spec 5200 252 5207
subst 5183 5184 4853 5197 5208
= 4631 4349
= 4630 1
+ 51 51
* 5212 569
* 5212 576
= 5214 1
* 51 569
+ 5216 5216
* 51 576
+ 5218 5218
= 5219 1
+ 569 5216
+ 576 5218
= 5222 2891
spec 56 569 1778
refl 5221
law 5225
subst 5223 5216 569 5224 5226
+ 1 5218
= 5219 5228
refl 5217
law 5230
subst 5229 5216 569 5224 5231
subst 5220 5221 5179 5227 5232
* 5212 1
+ 55 55
= 5234 5235
spec 3402 51 3403
spec 5236 569 5237
subst 5215 5217 5179 5233 5238
= 4630 2920
= 1 5212
= 5212 1
+ 51 0
s 5243
= 5244 193
add0 51
law 5246
refl 5244
law 5248
subst 5245 5243 51 5247 5249
addS 51 0
law 5251
subst 5242 5244 216 5250 5252
refl 5212
law 5254
subst 5241 5212 216 5253 5255
refl 4695
law 5257
subst 5240 216 5212 5256 5258
subst 5211 5213 5179 5239 5259
refl 4696
law 5261
subst 5210 4695 5179 5260 5262
subst 5178 5180 4853 5209 5263
refl 4697
law 5265
subst 5177 4696 4853 5264 5266
subst 4852 5111 4856 5175 5267
subst 4852 4856 4725 5110 5268
refl 4849
law 5270
subst 4851 4697 4725 5269 5271
+ 1 4632
= 4633 5273
= 4629 1
+ 4925 4349
* 5276 569
+ 4928 815
* 5278 576
= 5279 1
* 4925 569
* 4349 569
+ 5281 5282
* 4928 576
* 815 576
+ 5284 5285
= 5286 1
+ 4712 5282
+ 4729 5285
= 5289 4756
spec 5016 569 5017
refl 5288
law 5292
subst 5290 5282 4714 5291 5293
+ 1 5285
= 5286 5295
= 5284 1
* 4924 569
* 1 5298
* 4927 576
* 5 5300
= 5301 59
* 4927 1
* 252 2919
= 5303 5304
spec 4944 569 4945
spec 5305 569 5306
refl 5299
law 5308
subst 5302 5298 4711 5307 5309
* 4928 1
* 5 5303
= 5311 5312
spec 85 4924 4981
spec 5313 569 5314
subst 5297 5299 4712 5310 5315
refl 5283
law 5317
subst 5296 5281 4712 5316 5318
subst 5287 5288 4722 5294 5319
* 5278 1
+ 5311 5014
= 5321 5322
* 569 747
* 17 5324
+ 5325 5
* 5326 1
* 5325 1
+ 5328 59
= 5327 5329
all 5330
spec 80 4925 1778
spec 5331 4349 5332
spec 5323 569 5333
subst 5280 5283 4722 5320 5334
= 4629 2920
= 4628 1
+ 4924 569
* 5338 1
+ 4927 576
* 5340 5
= 5341 1
* 4924 1
+ 5343 4937
* 4927 5
+ 5345 4963
= 5346 1
+ 4925 4937
+ 4928 4963
+ 4928 1
= 5349 5350
refl 5348
law 5352
subst 5351 4937 4349 5022 5353
+ 1 4963
= 5346 5355
= 5345 1
* 127 4349
* 252 815
= 5359 1
* 4854 569
* 253 1
* 5 4960
= 5362 5363
spec 85 127 4981
spec 5364 569 5365
* 3360 569
* 5120 576
= 5368 2920
refl 5367
law 5370
subst 5369 3360 4854 5128 5371
= 1 5368
* 5120 1
* 252 59
= 5374 5375
spec 4944 1 4945
spec 5376 569 5377
subst 5373 5367 5358 5378 5371
subst 5360 5367 5361 5372 5379
subst 5360 5361 4925 5366 5380
* 127 4937
* 252 4963
= 5383 4960
refl 5382
law 5385
subst 5384 4937 4349 5022 5386
spec 5305 1 5306
subst 5357 5382 5358 5387 5388
subst 5357 5358 4925 5381 5389
refl 5344
law 5391
subst 5356 5343 4925 5390 5392
subst 5347 5348 5276 5354 5393
* 5340 1
+ 5303 2919
= 5395 5396
+ 5324 5
* 5398 1
* 5324 1
+ 5400 59
= 5399 5401
all 5402
spec 80 4924 1778
spec 5403 569 5404
spec 5397 1 5405
subst 5342 5344 5276 5394 5406
= 4628 64
= 4568 1
* 5115 569
* 3127 576
= 5411 1
+ 569 4924
spec 3134 4924 3135
+ 5216 4924
+ 5218 4927
+ 1 4927
= 5416 5417
refl 5415
law 5419
subst 5418 5216 569 5224 5420
spec 5141 569 5142
subst 5412 5415 5413 5421 5422
subst 5412 5413 5338 5414 5423
= 4568 2920
refl 4600
law 5426
subst 5425 618 5115 5168 5427
subst 5409 5410 5338 5424 5428
refl 4693
law 5430
subst 5408 4600 5338 5429 5431
subst 5337 5339 5276 5407 5432
refl 4694
law 5434
subst 5336 4693 5276 5433 5435
subst 5275 5277 4722 5335 5436
refl 4698
law 5438
subst 5274 4694 4722 5437 5439
subst 4721 4849 4726 5272 5440
subst 4721 4726 4719 4848 5441
subst 4720 4698 4719 5442 5439
+ 4709 4722
+ 4724 5444
+ 4733 4731
+ 4736 5446
= 5447 1
+ 4723 5444
+ 4709 5449
+ 4735 5446
+ 4733 5451
= 5452 4753
= 5451 1
+ 4712 4715
+ 4709 5455
+ 4713 5456
+ 4729 4743
+ 4733 5458
+ 4734 5459
= 5460 1
+ 4713 5455
+ 4709 5462
+ 4734 5458
+ 4733 5464
= 5465 4753
+ 4734 4756
+ 4729 4797
= 5467 5468
spec 4879 4712 4880
spec 5469 4715 5470
refl 5463
law 5472
subst 5466 5462 4717 5471 5473
spec 4873 5455 4881
subst 5461 5463 4718 5474 5475
+ 4713 5444
+ 4713 5477
+ 4734 5446
+ 4734 5479
= 5480 4797
= 5479 1
+ 4713 4722
+ 4709 5483
+ 4734 4731
+ 4733 5485
= 5486 4753
spec 5469 4714 5470
refl 5484
law 5489
subst 5487 5483 5455 5488 5490
spec 4873 4722 4881
subst 5482 5484 5456 5491 5492
refl 5478
law 5494
subst 5481 5477 5456 5493 5495
+ 4735 1
+ 4734 4797
= 5497 5498
+ 4874 5
+ 5500 1
= 5501 4875
all 5502
spec 23 4713 1778
spec 5503 4713 5504
spec 5499 5444 5505
subst 5454 5478 5457 5496 5506
subst 5454 5457 4718 5476 5507
refl 5450
law 5509
subst 5453 5449 4718 5508 5510
+ 4736 1
+ 4733 5497
= 5512 5513
spec 4894 4723 4895
spec 5514 5444 5515
subst 5448 5450 4719 5511 5516
+ 4724 4606
+ 4736 4573
= 5519 5512
= 4573 1
+ 4722 4709
+ 4731 4733
= 5523 1
+ 4709 4714
+ 4712 5525
spec 4758 4714 4768
+ 4714 4709
+ 4712 5528
+ 4730 4733
+ 4729 5530
= 5531 4756
spec 4801 4709 4802
refl 5529
law 5534
subst 5532 5528 5525 5533 5535
spec 4839 4709 4845
subst 5524 5529 5526 5536 5537
subst 5524 5526 5444 5527 5538
+ 4722 4605
+ 4731 4572
= 5541 4837
= 4572 1
* 4708 1
* 4732 5
= 5545 1
* 127 4713
* 252 4734
= 5548 1
* 4854 2871
spec 5364 2871 5365
* 3360 2871
* 5120 2888
* 1 2888
= 5553 5554
refl 5552
law 5556
subst 5555 3360 4854 5128 5557
= 1 5553
spec 5376 2871 5377
subst 5559 5552 5547 5560 5557
subst 5549 5552 5550 5558 5561
subst 5549 5550 4709 5551 5562
* 127 4913
* 252 4916
= 5565 4960
refl 5564
law 5567
subst 5566 4913 4713 5072 5568
* 4732 1
* 252 5036
= 5570 5571
spec 4944 2871 4945
spec 5572 1 5573
subst 5546 5564 5547 5569 5574
subst 5546 5547 4709 5563 5575
= 4572 64
refl 4605
law 5578
subst 5577 4604 4708 4947 5579
subst 5543 5544 4709 5576 5580
refl 5540
law 5582
subst 5542 4605 4709 5581 5583
+ 1 4572
= 4573 5585
= 4570 1
+ 4711 4710
* 5588 1
+ 4728 4727
* 5590 5
= 5591 1
* 4711 1
* 4710 1
+ 5593 5594
* 4728 5
* 4727 5
+ 5596 5597
= 5598 1
+ 4712 5594
+ 4729 5597
= 5601 4756
= 5597 1
* 569 4349
* 576 815
= 5605 1
* 4937 569
* 4963 576
= 5608 2920
refl 5607
law 5610
subst 5609 4937 4349 5022 5611
= 1 5608
spec 4966 569 5027
subst 5613 5607 5604 5614 5611
subst 5606 5607 5282 5612 5615
subst 5606 5282 4714 5291 5616
* 569 4937
* 576 4963
= 5619 2919
refl 5618
law 5621
subst 5620 4937 4349 5022 5622
* 4727 1
* 576 2919
= 5624 5625
spec 3070 569 3071
spec 5626 1 5627
subst 5603 5618 5604 5623 5628
subst 5603 5604 4714 5617 5629
refl 5600
law 5631
subst 5602 5594 4714 5630 5632
+ 1 5597
= 5598 5634
= 5596 1
* 127 4714
* 252 4730
= 5638 1
* 4854 4710
spec 5364 4710 5365
* 3360 4710
* 5120 4727
* 1 4727
= 5643 5644
refl 5642
law 5646
subst 5645 3360 4854 5128 5647
= 1 5643
spec 5376 4710 5377
subst 5649 5642 5637 5650 5647
subst 5639 5642 5640 5648 5651
subst 5639 5640 4712 5641 5652
* 127 5594
* 252 5597
= 5655 4960
refl 5654
law 5657
subst 5656 5594 4714 5630 5658
* 4728 1
* 252 5624
= 5660 5661
spec 4944 4710 4945
spec 5662 1 5663
subst 5636 5654 5637 5659 5664
subst 5636 5637 4712 5653 5665
refl 5595
law 5667
subst 5635 5593 4712 5666 5668
subst 5599 5600 4722 5633 5669
* 5590 1
+ 5660 5624
= 5671 5672
+ 4760 5
* 5674 1
* 4760 1
+ 5676 59
= 5675 5677
all 5678
spec 80 4711 1778
spec 5679 4710 5680
spec 5673 1 5681
subst 5592 5595 4722 5670 5682
= 4570 64
= 4569 1
* 5338 569
* 5340 576
= 5687 1
+ 5298 4710
+ 5300 4727
+ 1 4727
= 5690 5691
refl 5689
law 5693
subst 5692 5298 4711 5307 5694
spec 5397 569 5405
subst 5688 5689 5588 5695 5696
= 4569 2920
refl 4601
law 5699
subst 5698 4600 5338 5429 5700
subst 5685 5686 5588 5697 5701
refl 4602
law 5703
subst 5684 4601 5588 5702 5704
subst 5587 5589 4722 5683 5705
refl 4606
law 5707
subst 5586 4602 4722 5706 5708
subst 5521 5540 5522 5584 5709
subst 5521 5522 5444 5539 5710
refl 5518
law 5712
subst 5520 4606 5444 5711 5713
+ 1 4573
= 4574 5715
= 4567 1
+ 4924 5179
* 5718 4292
+ 4927 5181
* 5720 1108
= 5721 1
* 4924 4292
* 5179 4292
+ 5723 5724
* 4927 1108
* 5181 1108
+ 5726 5727
= 5728 1
+ 4709 5724
+ 4733 5727
= 5731 4753
= 5727 1
* 569 4292
+ 5734 5734
* 576 1108
+ 5736 5736
= 5737 1
+ 4713 5734
+ 4734 5736
= 5740 4797
= 5736 1
* 1 2913
* 5 2659
= 5744 59
refl 5743
law 5746
subst 5745 2913 2871 2923 5747
* 4349 252
spec 5016 252 5017
* 4937 252
* 4963 569
= 5752 4349
refl 5751
law 5754
subst 5753 4937 4349 5022 5755
= 1 5752
spec 4966 252 5027
subst 5757 5751 5734 5758 5755
subst 5742 5751 5749 5756 5759
subst 5742 5749 5743 5750 5760
subst 5742 5743 4713 5748 5761
refl 5739
law 5763
subst 5741 5734 4713 5762 5764
+ 1 5736
= 5737 5766
refl 5735
law 5768
subst 5767 5734 4713 5762 5769
subst 5738 5739 4723 5765 5770
spec 5200 4292 5207
subst 5733 5735 4723 5771 5772
refl 5730
law 5774
subst 5732 5724 4723 5773 5775
+ 1 5727
= 5728 5777
= 5726 1
* 127 5734
* 252 5736
= 5781 4960
refl 5780
law 5783
subst 5782 5734 4713 5762 5784
spec 5305 4292 5306
subst 5779 5780 5547 5785 5786
subst 5779 5547 4709 5563 5787
refl 5725
law 5789
subst 5778 5723 4709 5788 5790
subst 5729 5730 4724 5776 5791
* 5720 1
+ 5303 5198
= 5793 5794
spec 5403 5179 5404
spec 5795 4292 5796
subst 5722 5725 4724 5792 5797
* 1 1108
= 4567 5799
= 4531 1
+ 51 5115
* 5802 569
+ 51 3127
* 5804 576
= 5805 1
+ 569 5338
+ 4927 1
+ 576 5808
+ 4927 2891
= 5809 5810
spec 2898 4924 2899
spec 5811 569 5812
+ 5216 5410
+ 5218 5411
= 5815 1
+ 569 5410
+ 576 5411
= 5818 2891
refl 5817
law 5820
subst 5819 5410 5338 5424 5821
+ 1 5411
= 5815 5823
refl 5814
law 5825
subst 5824 5216 569 5224 5826
subst 5816 5817 5807 5822 5827
* 5804 1
+ 55 5139
= 5829 5830
spec 3402 5115 3403
spec 5831 569 5832
subst 5806 5814 5807 5828 5833
subst 5806 5807 5718 5813 5834
= 4531 2920
= 1241 1
+ 5115 51
+ 3127 51
= 5839 1
+ 51 5147
+ 51 3157
= 5842 289
refl 5841
law 5844
subst 5843 5147 5115 5151 5845
+ 3127 1
+ 51 3788
= 5847 5848
+ 3398 1
+ 51 8
= 5850 5851
all 5852
spec 23 51 1778
spec 5853 127 5854
spec 5849 51 5855
subst 5840 5841 5802 5846 5856
s 5115
= 1 5839
+ 5115 0
s 5860
+ 3127 0
s 5862
= 5863 193
add0 5115
law 5865
refl 5861
law 5867
subst 5864 5860 5115 5866 5868
addS 5115 0
law 5870
subst 5840 5861 5858 5869 5871
refl 5838
law 5873
subst 5859 5838 5858 5872 5874
= 1241 193
refl 857
law 5877
subst 5876 618 5115 5168 5878
subst 5837 5858 5838 5875 5879
subst 5837 5838 5802 5857 5880
refl 4399
law 5882
subst 5836 857 5802 5881 5883
subst 5801 5803 5718 5835 5884
refl 4624
law 5886
subst 5800 4399 5718 5885 5887
subst 5717 5719 4724 5798 5888
refl 4699
law 5890
subst 5716 4624 4724 5889 5891
subst 4704 5518 5445 5714 5892
subst 4704 5445 4719 5517 5893
subst 4704 4719 4698 5443 5894
mp 4703 4707 5895
mp 4642 4702 5896
* 2871 5
+ 17 5898
* 5899 576
+ 4727 4710
* 5901 989
+ 5900 5902
+ 5903 1
= 5904 4579
imp 5905 89
all 5906
imp 5907 89
= 4634 5903
imp 5909 89
all 5910
imp 5911 89
* 2888 17
+ 112 5913
* 5914 747
+ 4759 4727
* 5916 4655
+ 5915 5917
= 4662 5918
imp 5919 89
all 5920
imp 5921 89
+ 5918 1
= 5923 5
imp 5924 89
all 5925
imp 5926 89
imp 5927 4666
imp 5922 5928
* 4674 112
* 5930 780
* 216 780
* 5932 747
* 1233 112
* 5933 5934
+ 5931 5935
+ 5936 1
= 5937 17
imp 5938 89
all 5939
imp 5940 89
= 5937 5
imp 5942 89
all 5943
imp 5944 89
imp 108 5945
imp 5941 5946
all 5947
* 4603 1
+ 5 5949
* 5950 569
* 252 252
+ 4710 5952
* 5953 628
+ 5951 5954
spec 125 4698 1778
spec 5948 5955 5956
spec 5929 4673 5957
+ 4632 1
= 5959 5902
imp 5960 89
all 5961
imp 5962 89
+ 4629 1
= 5964 5900
imp 5965 89
all 5966
imp 5967 89
+ 4652 1
= 5969 5915
imp 5970 89
all 5971
imp 5972 89
+ 4656 1
= 5974 5
imp 5975 89
all 5976
imp 5977 89
+ 5915 5
= 4662 5979
imp 5980 89
all 5981
imp 5982 89
imp 5978 5983
imp 5973 5984
+ 5931 1
* 3042 112
+ 127 5987
* 5988 780
= 5986 5989
imp 5990 89
all 5991
imp 5992 89
+ 5931 17
+ 5994 1
+ 5989 5
= 5995 5996
imp 5997 89
all 5998
imp 5999 89
imp 108 6000
imp 5993 6001
all 6002
* 1678 1983
* 6004 127
* 6005 1983
+ 6006 1
= 6007 112
imp 6008 89
all 6009
imp 6010 89
+ 6006 17
+ 6012 1
= 6013 135
imp 6014 89
all 6015
imp 6016 89
imp 108 6017
imp 6011 6018
all 6019
all 6020
spec 144 4694 1778
spec 6021 5951 6022
spec 6003 4697 6023
spec 5985 5954 6024
+ 4628 1
= 6026 5899
imp 6027 89
all 6028
imp 6029 89
+ 4651 1
= 6031 5914
imp 6032 89
all 6033
imp 6034 89
= 2895 5
imp 6036 89
all 6037
imp 6038 89
* 5914 5
= 5969 6040
imp 6041 89
all 6042
imp 6043 89
imp 6039 6044
imp 6035 6045
+ 5930 1
= 6047 5988
imp 6048 89
all 6049
imp 6050 89
* 5930 17
+ 6052 1
* 5988 5
= 6053 6054
imp 6055 89
all 6056
imp 6057 89
imp 108 6058
imp 6051 6059
all 6060
+ 6005 1
= 6062 112
imp 6063 89
all 6064
imp 6065 89
* 6005 17
+ 6067 1
= 6068 148
imp 6069 89
all 6070
imp 6071 89
imp 108 6072
imp 6066 6073
all 6074
all 6075
spec 157 4693 1778
spec 6076 5950 6077
spec 6061 569 6078
spec 6046 569 6079
imp 4337 1328
imp 6081 89
imp 6082 89
imp 232 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
= 169 1984
imp 6092 89
all 6093
imp 6094 89
imp 6095 2742
all 6096
all 6097
* 4299 5
s 6099
= 1228 6100
imp 6101 89
all 6102
imp 6103 89
* 1 6100
+ 6105 252
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 89
imp 6098 6114
imp 6115 89
imp 6116 89
imp 232 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
* 4643 5
+ 6126 1
+ 112 4916
= 6127 6128
imp 6129 89
all 6130
imp 6131 89
imp 4521 6132
imp 6125 6133
imp 1702 2791
all 6135
all 6136
= 619 1724
imp 6138 89
all 6139
imp 6140 89
+ 1729 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
imp 6137 6150
imp 6151 89
imp 6152 89
imp 232 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 1626 2742
all 6162
all 6163
= 722 1632
imp 6165 89
all 6166
imp 6167 89
+ 1637 112
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 6176 89
imp 6164 6177
imp 6178 89
imp 6179 89
imp 232 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
* 4674 5
+ 6189 1
+ 17 5081
= 6190 6191
imp 6192 89
all 6193
imp 6194 89
imp 6188 6195
imp 6161 6196
all 6197
spec 6198 5 1778
spec 6134 1 6199
mp 6091 6200 1778
mp 4442 6201 1778
mp 6030 6080 6202
mp 3257 6203 3306
mp 5968 6025 6204
+ 989 1
= 6206 989
imp 6207 89
all 6208
imp 6209 89
+ 4631 1
= 6211 5901
imp 6212 89
all 6213
imp 6214 89
+ 4654 1
= 6216 5916
imp 6217 89
all 6218
imp 6219 89
+ 4655 1
= 6221 5
imp 6222 89
all 6223
imp 6224 89
* 5916 5
= 5974 6226
imp 6227 89
all 6228
imp 6229 89
imp 6225 6230
imp 6220 6231
+ 5933 1
* 780 780
+ 6234 4759
= 6233 6235
imp 6236 89
all 6237
imp 6238 89
* 5933 17
+ 6240 1
* 6235 5
= 6241 6242
imp 6243 89
all 6244
imp 6245 89
imp 108 6246
imp 6239 6247
all 6248
* 216 1983
* 6250 780
+ 6251 1
= 6252 112
imp 6253 89
all 6254
imp 6255 89
* 6251 17
+ 6257 1
= 6258 148
imp 6259 89
all 6260
imp 6261 89
imp 108 6262
imp 6256 6263
all 6264
all 6265
spec 157 4696 1778
spec 6266 5953 6267
spec 6249 628 6268
spec 6232 628 6269
* 4653 5
+ 6271 1
+ 4759 397
= 6272 6273
imp 6274 89
all 6275
imp 6276 89
spec 1600 569 1778
spec 6277 252 6278
mp 6215 6270 6279
spec 92 628 1778
mp 6210 6280 6281
mp 5963 6205 6282
mp 5912 5958 6283
= 5955 4673
= 5903 1
imp 6286 5927
spec 110 5955 1778
spec 6287 4673 6288
* 127 5952
* 1 6290
* 1 5952
+ 4714 1108
+ 6292 6293
+ 4712 6294
+ 4709 6295
+ 6291 6296
= 1 4579
= 4579 1
+ 6292 1108
+ 6291 6300
+ 6301 5444
* 252 4710
* 5 6303
* 5 4710
+ 6305 4576
+ 6304 6306
+ 6307 5446
= 6308 1
+ 6300 5444
+ 6291 6310
+ 6306 5446
+ 6304 6312
+ 6304 1
= 6313 6314
= 6312 1
+ 4712 6293
+ 4709 6317
+ 6292 6318
+ 4730 4576
+ 4729 6320
+ 4733 6321
+ 6305 6322
= 6323 1
+ 6292 6317
+ 4709 6325
+ 6305 6321
+ 4733 6327
= 6328 4753
+ 6305 4756
+ 6305 1
+ 4729 6331
= 6330 6332
* 17 4727
+ 6334 8
+ 6334 1
+ 5 6336
= 6335 6337
all 6338
spec 34 6292 1778
spec 6339 4712 6340
spec 6333 6293 6341
refl 6326
law 6343
subst 6329 6325 6295 6342 6344
+ 6305 4753
+ 4733 6331
= 6346 6347
spec 6339 4709 6340
spec 6348 6317 6349
subst 6324 6326 6296 6345 6350
+ 1108 5444
+ 6292 6352
+ 4576 5446
+ 6305 6354
= 6355 6331
= 6354 1
+ 1108 4722
+ 4709 6358
+ 4576 4731
+ 4733 6360
= 6361 4753
= 6360 1
+ 1108 4714
+ 4712 6364
+ 4576 4730
+ 4729 6366
= 6367 4756
+ 4576 1
+ 1 4576
= 6369 6370
spec 15 1108 1778
spec 6371 4714 6372
refl 6365
law 6374
subst 6368 6364 6293 6373 6375
+ 4576 4756
+ 4729 6369
= 6377 6378
+ 4557 8
+ 4557 1
+ 5 6381
= 6380 6382
all 6383
spec 34 1108 1778
spec 6384 4712 6385
spec 6379 4714 6386
subst 6363 6365 6317 6376 6387
refl 6359
law 6389
subst 6362 6358 6317 6388 6390
+ 4576 4753
+ 4733 6369
= 6392 6393
spec 6384 4709 6385
spec 6394 4722 6395
subst 6357 6359 6318 6391 6396
refl 6353
law 6398
subst 6356 6352 6318 6397 6399
+ 6306 1
+ 6305 6369
= 6401 6402
+ 6334 5
+ 6404 1
= 6405 6335
all 6406
spec 23 6292 1778
spec 6407 1108 6408
spec 6403 5444 6409
subst 6316 6353 6319 6400 6410
subst 6316 6319 6296 6351 6411
refl 6311
law 6413
subst 6315 6310 6296 6412 6414
+ 6307 1
+ 6304 6401
= 6416 6417
* 569 4727
* 17 6419
+ 6420 5
+ 6421 1
+ 6420 8
= 6422 6423
all 6424
spec 23 6291 1778
spec 6425 6300 6426
spec 6418 5444 6427
subst 6309 6311 6297 6415 6428
+ 6301 4606
+ 6307 4573
= 6431 6416
refl 6430
law 6433
subst 6432 4606 5444 5711 6434
= 4579 5715
= 4578 1
+ 6291 6292
+ 1108 6438
+ 6304 6305
+ 4576 6440
= 6441 1
+ 1108 6292
+ 6291 6443
+ 4576 6305
+ 6304 6445
= 6446 6314
spec 6371 6292 6372
refl 6444
law 6449
subst 6447 6443 6300 6448 6450
+ 4576 6314
+ 6304 6369
= 6452 6453
spec 6384 6291 6385
spec 6454 6292 6455
subst 6442 6444 6301 6451 6456
= 4578 6369
= 4577 1
+ 4603 252
* 6460 4292
* 3037 1108
= 6462 1
* 4603 4292
* 252 4292
+ 6464 6465
* 2871 1108
* 569 1108
+ 6467 6468
= 6469 1
+ 6291 6465
+ 6304 6468
= 6472 6314
= 6468 1
* 4292 252
spec 4980 252 4982
* 4960 252
* 4940 569
= 6478 4349
refl 6477
law 6480
subst 6479 4960 4292 4988 6481
= 1 6478
spec 4943 252 4993
subst 6483 6477 6465 6484 6481
subst 6474 6477 6475 6482 6485
subst 6474 6475 6292 6476 6486
refl 6471
law 6488
subst 6473 6465 6292 6487 6489
+ 1 6468
= 6469 6491
= 6467 1
* 127 6292
* 252 6305
= 6495 1
* 4854 5952
spec 5364 5952 5365
* 3360 5952
* 5120 4710
= 6500 4714
refl 6499
law 6502
subst 6501 3360 4854 5128 6503
= 1 6500
spec 5376 5952 5377
subst 6505 6499 6494 6506 6503
subst 6496 6499 6497 6504 6507
subst 6496 6497 6291 6498 6508
* 127 6465
* 252 6468
= 6511 4960
refl 6510
law 6513
subst 6512 6465 6292 6487 6514
spec 4939 4292 4946
subst 6493 6510 6494 6515 6516
subst 6493 6494 6291 6509 6517
refl 6466
law 6519
subst 6492 6464 6291 6518 6520
subst 6470 6471 6438 6490 6521
* 3037 1
+ 4913 4937
= 6523 6524
+ 2888 5
* 6526 1
+ 5036 59
= 6527 6528
all 6529
spec 80 4603 1778
spec 6530 252 6531
spec 6525 4292 6532
subst 6463 6466 6438 6522 6533
= 4577 5799
= 4534 1
* 5115 252
* 3127 569
= 6538 1
+ 252 4603
spec 3159 4603 3160
+ 4031 4603
+ 5216 2871
+ 1 2871
= 6543 6544
spec 56 252 1778
refl 6542
law 6547
subst 6545 4031 252 6546 6548
spec 5141 252 5142
subst 6539 6542 6540 6549 6550
subst 6539 6540 6460 6541 6551
= 4534 4349
refl 4402
law 6554
subst 6553 618 5115 5168 6555
subst 6536 6537 6460 6552 6556
refl 4622
law 6558
subst 6535 4402 6460 6557 6559
subst 6459 6461 6438 6534 6560
refl 4623
law 6562
subst 6458 4622 6438 6561 6563
subst 6437 6439 6301 6457 6564
refl 4673
law 6566
subst 6436 4623 6301 6565 6567
subst 6299 6430 6302 6435 6568
subst 6299 6302 6297 6429 6569
subst 6298 4673 6297 6570 6567
+ 4709 1108
+ 6292 4714
+ 4712 6573
+ 6291 6574
+ 6572 6575
+ 4733 4576
+ 6305 4730
+ 4729 6578
+ 6304 6579
+ 6577 6580
= 6581 1
+ 6291 6295
+ 4709 6583
+ 4733 6314
+ 6304 4753
= 6585 6586
+ 4889 1
+ 5 6588
= 4892 6589
all 6590
spec 34 4709 1778
spec 6591 6291 6592
spec 6587 6295 6593
+ 1108 6575
+ 4709 6595
+ 4576 6580
+ 4733 6597
= 6598 4753
= 6597 1
+ 1108 6574
+ 6291 6601
+ 4576 6579
+ 6304 6603
= 6604 6314
= 6603 1
+ 1108 6573
+ 4712 6607
+ 4576 6578
+ 4729 6609
= 6610 4756
= 6609 1
+ 6292 6364
+ 6305 6366
= 6614 6331
refl 6613
law 6616
subst 6615 6364 6293 6373 6617
+ 4576 6331
= 6619 6402
spec 6384 6292 6385
spec 6620 4714 6621
subst 6612 6613 6294 6618 6622
refl 6608
law 6624
subst 6611 6607 6294 6623 6625
spec 6379 6573 6386
subst 6606 6608 6295 6626 6627
refl 6602
law 6629
subst 6605 6601 6295 6628 6630
spec 6454 6574 6455
subst 6600 6602 6583 6631 6632
refl 6596
law 6634
subst 6599 6595 6583 6633 6635
+ 6577 1
= 6637 6393
spec 4894 1108 4895
spec 6638 6575 6639
subst 6582 6596 6584 6636 6640
subst 6582 6584 6297 6594 6641
+ 6572 5954
+ 6577 5902
= 6644 6637
= 5902 1
+ 5952 4710
* 6647 4855
+ 4710 4727
* 6649 4858
= 6650 1
+ 6438 4722
+ 6440 4731
= 6653 1
+ 6292 4722
+ 6291 6655
+ 6305 4731
+ 6304 6657
= 6658 6314
spec 6333 4714 6341
refl 6656
law 6661
subst 6659 6655 6574 6660 6662
+ 6440 1
+ 6304 6331
= 6664 6665
spec 6425 6292 6426
spec 6666 4722 6667
subst 6654 6656 6575 6663 6668
* 5952 4855
* 4710 4855
+ 6670 6671
* 4710 4858
* 4727 4858
+ 6673 6674
= 6675 1
+ 6438 6671
+ 6440 6674
= 6678 6664
= 6674 1
+ 4714 4712
spec 4801 4712 4802
* 4710 4854
+ 5594 6683
* 4727 253
+ 5597 6685
= 6686 1
+ 4714 6683
+ 4730 6685
= 6689 4799
= 6685 1
* 569 4925
* 576 4928
= 6693 1
* 569 4924
* 1 6695
* 576 4927
* 5 6697
= 6698 59
= 6697 1
* 5005 569
* 1685 576
= 6702 2920
refl 6701
law 6704
subst 6703 5005 4924 5009 6705
= 1 6702
* 1685 1
* 576 4960
= 6708 6709
spec 3070 127 3071
spec 6710 569 6711
subst 6707 6701 6695 6712 6705
subst 6700 6701 5298 6706 6713
subst 6700 5298 4711 5307 6714
refl 6696
law 6716
subst 6699 6695 4711 6715 6717
* 4349 4924
spec 5016 4924 5017
* 4937 4924
* 4963 4927
= 6722 4986
refl 6721
law 6724
subst 6723 4937 4349 5022 6725
= 1 6722
spec 4966 4924 5027
subst 6727 6721 6692 6728 6725
subst 6694 6721 6719 6726 6729
subst 6694 6719 6696 6720 6730
subst 6694 6696 4712 6718 6731
* 569 4999
* 576 5001
= 6734 2919
refl 6733
law 6736
subst 6735 4999 4925 5032 6737
spec 5626 4854 5627
subst 6691 6733 6692 6738 6739
subst 6691 6692 4712 6732 6740
refl 6688
law 6742
subst 6690 6683 4712 6741 6743
+ 1 6685
= 6686 6745
refl 6684
law 6747
subst 6746 5594 4714 5630 6748
subst 6687 6688 6681 6744 6749
* 4727 8
+ 5597 5624
= 6751 6752
* 4759 8
* 4759 5
* 4759 1
+ 6755 6756
= 6754 6757
all 6758
spec 74 4710 1778
spec 6759 1 6760
spec 6753 4854 6761
subst 6680 6684 6681 6750 6762
subst 6680 6681 4722 6682 6763
refl 6677
law 6765
subst 6679 6671 4722 6764 6766
+ 1 6674
= 6675 6768
= 6673 1
+ 6292 6291
+ 1 6305
= 6331 6772
spec 15 6292 1778
spec 6773 6291 6774
* 5952 1
* 5952 4854
+ 6776 6777
* 4710 5
* 4710 253
+ 6779 6780
= 6781 1
+ 6292 6777
+ 6305 6780
= 6784 6331
= 6780 1
* 1 4603
* 252 6787
* 5 2871
* 569 6789
= 6790 1
* 252 4603
* 1 6792
* 569 2871
* 5 6794
= 6795 59
= 6794 1
* 4603 252
spec 4939 252 4946
* 4948 252
* 2913 569
= 6801 4349
refl 6800
law 6803
subst 6802 4948 4603 4954 6804
= 1 6801
spec 4962 252 4969
subst 6806 6800 6792 6807 6804
subst 6797 6800 6798 6805 6808
subst 6797 6798 6290 6799 6809
refl 6793
law 6811
subst 6796 6792 6290 6810 6812
* 4292 4603
spec 4980 4603 4982
* 4960 4603
* 4940 2871
= 6817 4713
refl 6816
law 6819
subst 6818 4960 4292 4988 6820
= 1 6817
spec 4943 4603 4993
subst 6822 6816 6788 6823 6820
subst 6791 6816 6814 6821 6824
subst 6791 6814 6793 6815 6825
subst 6791 6793 6291 6813 6826
* 252 4854
* 252 6828
* 569 253
* 569 6830
= 6831 4937
= 6830 1
* 1 4948
* 5 2913
= 6835 59
refl 6834
law 6837
subst 6836 4948 4603 4954 6838
* 4292 127
spec 4980 127 4982
* 4960 127
* 4940 252
= 6843 4292
refl 6842
law 6845
subst 6844 4960 4292 4988 6846
= 1 6843
spec 4943 127 4993
subst 6848 6842 6828 6849 6846
subst 6833 6842 6840 6847 6850
subst 6833 6840 6834 6841 6851
subst 6833 6834 6787 6839 6852
refl 6829
law 6854
subst 6832 6828 6787 6853 6855
= 5594 5618
spec 4967 252 4968
spec 6857 4854 6858
subst 6786 6829 6788 6856 6859
subst 6786 6788 6291 6827 6860
refl 6783
law 6862
subst 6785 6777 6291 6861 6863
+ 1 6780
= 6781 6865
= 6779 1
* 252 4960
* 569 4940
= 6869 4937
refl 6868
law 6871
subst 6870 4960 4292 4988 6872
spec 6857 1 6858
subst 6867 6868 6465 6873 6874
subst 6867 6465 6292 6487 6875
refl 6778
law 6877
subst 6866 6776 6292 6876 6878
subst 6782 6783 6771 6864 6879
* 4710 8
+ 6779 5594
= 6881 6882
all 6753
spec 74 5952 1778
spec 6884 1 6885
spec 6883 4854 6886
subst 6770 6778 6771 6880 6887
subst 6770 6771 6438 6775 6888
refl 6672
law 6890
subst 6769 6670 6438 6889 6891
subst 6676 6677 6652 6767 6892
* 6649 1
+ 5594 5624
= 6894 6895
+ 4727 5
* 6897 1
+ 5624 59
= 6898 6899
all 6900
spec 80 5952 1778
spec 6901 4710 6902
spec 6896 4855 6903
subst 6651 6672 6652 6893 6904
subst 6651 6652 6575 6669 6905
* 6647 628
* 6649 989
= 6908 6894
refl 6907
law 6910
subst 6909 628 4855 5172 6911
= 5902 5176
+ 4727 1
= 6914 5691
spec 15 4710 1778
spec 6915 5952 6916
refl 5954
law 6918
subst 6913 5953 6647 6917 6919
subst 6646 6907 6648 6912 6920
subst 6646 6648 6575 6906 6921
refl 6643
law 6923
subst 6645 5954 6575 6922 6924
+ 1 5902
= 5903 6926
= 5900 1
+ 6787 5
* 6929 569
+ 6789 17
* 6931 576
= 6932 1
* 6787 569
+ 6934 1108
* 6789 576
+ 6936 4576
= 6937 6370
= 6936 1
* 1 4604
* 5 4571
= 6941 59
refl 6940
law 6943
subst 6942 4604 4708 4947 6944
* 6789 1
* 5 4913
= 6946 6947
spec 85 4603 4981
spec 6948 569 6949
subst 6939 6940 4709 6945 6950
refl 6935
law 6952
subst 6938 6934 4709 6951 6953
* 6931 1
+ 6946 70
= 6955 6956
* 17 2888
+ 6958 5
* 6959 1
* 6958 1
+ 6961 59
= 6960 6962
all 6963
spec 80 6787 1778
spec 6964 5 6965
spec 6957 569 6966
subst 6933 6935 6572 6954 6967
= 5900 2920
= 5899 1
+ 5 6787
= 25 42
spec 15 5 1778
spec 6972 6787 6973
= 5899 25
= 5898 1
* 127 4292
* 252 1108
= 6978 1
* 4854 252
spec 5364 252 5365
* 3360 252
* 5120 569
= 6983 4349
refl 6982
law 6985
subst 6984 3360 4854 5128 6986
= 1 6983
spec 5376 252 5377
subst 6988 6982 6977 6989 6986
subst 6979 6982 6980 6987 6990
subst 6979 6980 6787 6981 6991
* 127 4960
* 252 4940
= 6994 4960
refl 6993
law 6996
subst 6995 4960 4292 4988 6997
spec 4939 1 4946
subst 6976 6993 6977 6998 6999
subst 6976 6977 6787 6992 7000
refl 5950
law 7002
subst 6975 5949 6787 7001 7003
subst 6970 6971 6929 6974 7004
refl 5951
law 7006
subst 6969 5950 6929 7005 7007
subst 6928 6930 6572 6968 7008
refl 5955
law 7010
subst 6927 5951 6572 7009 7011
subst 6286 6643 6576 6925 7012
subst 6286 6576 6297 6642 7013
subst 6286 6297 4673 6571 7014
mp 6285 6289 7015
mp 5908 6284 7016
mp 4638 5897 7017
mp 4583 4627 7018
subst 4563 4292 17 4566 7019
subst 4550 1108 112 4554 7020
intro 7021
mp 4293 1778 1778
intro 7023
intro 7024
mp 4443 1778 7025
intro 7026
dne 7027
mp 4293 7022 7028
intro 7029
mp 4442 1778 1778
intro 7031
intro 7032
mp 4443 1778 7033
intro 7034
dne 7035
mp 4442 7030 7036
intro 7037
mp 4444 7038 1778
mp 4540 1778 7039
intro 7040
gen 7041
mp 4446 4530 7042
intro 7043
dne 7044
intro 7045
mp 4295 1778 7025
intro 7047
dne 7048
mp 4293 7046 7049
intro 7050
mp 4291 1778 1778
intro 7052
intro 7053
mp 4295 1778 7054
intro 7055
dne 7056
mp 4291 7051 7057
intro 7058
mp 4296 7059 1778
mp 4408 1778 7060
intro 7061
gen 7062
mp 4298 4398 7063
intro 7064
dne 7065
intro 7066
intro 7067
gen 7068
gen 7069
intro 7070
gen 7071
mp 3974 4256 7072
gen 7073
gen 7074
mp 1617 3923 7075
intro 7076
* 1563 17
+ 7078 1
= 7079 1595
imp 7080 89
all 7081
imp 7082 89
= 1593 7078
imp 7084 89
all 7085
imp 7086 89
* 216 112
* 7088 17
+ 7089 1
* 1591 112
= 7090 7091
imp 7092 89
all 7093
imp 7094 89
+ 7091 1
= 7096 5
imp 7097 89
all 7098
imp 7099 89
= 7090 5
imp 7101 89
all 7102
imp 7103 89
imp 7100 7104
imp 7095 7105
* 1 1
+ 397 7107
* 216 127
* 7109 112
+ 7110 1
= 7111 17
imp 7112 89
all 7113
imp 7114 89
= 7111 5
imp 7116 89
all 7117
imp 7118 89
imp 108 7119
imp 7115 7120
all 7121
* 216 1
* 7123 5
* 1563 1
spec 125 7125 1778
spec 7122 7124 7126
spec 7106 7108 7127
= 7125 7124
= 1592 1
imp 7130 7104
spec 110 7125 1778
spec 7131 7124 7132
+ 64 64
= 1 7078
= 7078 1
+ 1 1
* 7137 5
+ 5 5
* 7139 1
+ 59 59
= 7140 7141
spec 80 1 1778
spec 79 1 7143
spec 7142 5 7144
* 1 17
= 7078 7146
= 1563 1
* 5212 5
= 7149 1
+ 218 218
= 7151 1
+ 1 55
+ 5 218
= 7154 8
refl 7153
law 7156
subst 7155 55 1 5134 7157
+ 1 218
= 7151 7159
refl 5235
law 7161
subst 7160 55 1 5134 7162
subst 7152 7153 7137 7158 7163
spec 5236 1 5237
subst 7150 5235 7137 7164 7165
= 1563 64
refl 7123
law 7168
subst 7167 216 5212 5256 7169
subst 7148 5234 7137 7166 7170
refl 7124
law 7172
subst 7147 7123 7137 7171 7173
subst 7136 7138 7134 7145 7174
subst 7135 7124 7134 7175 7173
+ 17 17
* 7177 5
= 7178 1
+ 69 69
= 7180 1
+ 64 59
* 5 17
+ 7183 69
+ 7183 1
= 7184 7185
= 70 7146
spec 66 5 1778
spec 7187 1 7188
refl 7182
law 7190
subst 7186 59 64 7189 7191
+ 1 69
= 7180 7193
refl 7141
law 7195
subst 7194 59 64 7189 7196
subst 7181 7182 7134 7192 7197
* 7177 1
+ 70 70
= 7199 7200
* 135 1
+ 311 59
= 7202 7203
all 7204
spec 80 5 1778
spec 7205 5 7206
spec 7201 1 7207
subst 7179 7141 7134 7198 7208
= 1592 64
= 1591 1
* 5212 17
= 7212 1
+ 3375 3375
= 7214 1
+ 17 3375
= 7216 25
spec 56 5 1778
refl 7154
law 7219
subst 7217 218 5 7218 7220
+ 1 3375
= 7214 7222
refl 7151
law 7224
subst 7223 218 5 7218 7225
subst 7215 7154 7139 7221 7226
spec 5236 5 5237
subst 7213 7151 7139 7227 7228
= 1591 7146
refl 1563
law 7231
subst 7230 216 5212 5256 7232
subst 7211 7149 7139 7229 7233
refl 7125
law 7235
subst 7210 1563 7139 7234 7236
subst 7130 7140 7134 7209 7237
subst 7130 7134 7124 7176 7238
mp 7129 7133 7239
mp 7087 7128 7240
+ 397 1594
+ 7242 1
= 7243 1595
imp 7244 89
all 7245
imp 7246 89
= 7079 7242
imp 7248 89
all 7249
imp 7250 89
* 112 112
+ 1594 7252
= 7096 7253
imp 7254 89
all 7255
imp 7256 89
+ 7253 1
= 7258 5
imp 7259 89
all 7260
imp 7261 89
imp 7262 7100
imp 7257 7263
* 7088 127
+ 7265 1
= 7266 17
imp 7267 89
all 7268
imp 7269 89
= 7266 5
imp 7271 89
all 7272
imp 7273 89
imp 108 7274
imp 7270 7275
all 7276
+ 7107 397
spec 125 7124 1778
spec 7277 7278 7279
spec 7264 7108 7280
* 7088 5
+ 7282 1
+ 7252 397
= 7283 7284
imp 7285 89
all 7286
imp 7287 89
* 1563 8
+ 7289 7107
* 8 8
+ 397 7291
= 7290 7292
* 1591 18
+ 7294 1
* 18 18
+ 1594 7296
= 7295 7297
imp 7298 89
spec 7299 7107 1778
+ 7294 397
= 7301 1
+ 397 397
+ 64 7303
+ 64 7304
+ 7107 7305
= 1 7297
= 7297 1
+ 64 397
+ 64 7309
+ 7107 7310
+ 397 7311
+ 7183 1594
+ 7183 7313
+ 397 7314
+ 1594 7315
= 7316 1
+ 397 7310
+ 7107 7318
+ 1594 7314
+ 397 7320
+ 397 1
= 7321 7322
= 7320 1
+ 397 7309
+ 64 7325
+ 1594 7313
+ 7183 7327
= 7328 7185
+ 1594 7185
+ 1594 1
+ 7183 7331
= 7330 7332
+ 7252 8
+ 7252 1
+ 5 7335
= 7334 7336
all 7337
spec 34 397 1778
spec 7338 64 7339
spec 7333 397 7340
refl 7326
law 7342
subst 7329 7325 7304 7341 7343
spec 7333 7309 7340
subst 7324 7326 7305 7344 7345
refl 7319
law 7347
subst 7323 7318 7305 7346 7348
+ 1594 7322
+ 397 7331
= 7350 7351
spec 7338 7107 7339
spec 7352 7310 7353
subst 7317 7319 7306 7349 7354
= 7297 7331
= 7296 1
* 13 13
+ 5 17
* 7359 7359
= 7360 1
+ 7107 64
+ 7362 7309
+ 397 7183
+ 7364 1
+ 397 7185
= 7365 7366
+ 1594 5
+ 7368 1
+ 1594 8
= 7369 7370
all 7371
spec 23 7107 1778
spec 7372 64 7373
spec 7367 7309 7374
* 1 13
* 5 13
+ 7376 7377
* 5 7359
* 17 7359
+ 7379 7380
= 7381 1
+ 7362 7377
+ 7364 7380
= 7384 7365
= 7380 1
+ 59 397
+ 69 1594
+ 1 1594
= 7388 7389
refl 7387
law 7391
subst 7390 59 64 7189 7392
* 112 8
+ 148 311
= 7394 7395
all 7396
spec 74 5 1778
spec 7397 1 7398
spec 72 5 7399
subst 7386 7387 7309 7393 7400
refl 7383
law 7402
subst 7385 7377 7309 7401 7403
+ 1 7380
= 7381 7405
* 5 8
+ 397 59
= 7407 7408
spec 74 1 1778
spec 73 1 7410
spec 7409 5 7411
refl 7378
law 7413
subst 7406 7376 7362 7412 7414
subst 7382 7383 7363 7404 7415
* 7359 1
+ 59 70
= 7417 7418
spec 79 5 7143
spec 7419 13 7420
subst 7361 7378 7363 7416 7421
subst 7361 7363 7311 7375 7422
* 13 8
* 7359 18
= 7425 7417
spec 6972 1 6973
refl 7424
law 7428
subst 7426 8 13 7427 7429
* 1 18
= 7296 7431
refl 7291
law 7433
subst 7432 8 13 7427 7434
subst 7357 7424 7358 7430 7435
subst 7357 7358 7311 7423 7436
refl 7292
law 7438
subst 7356 7291 7311 7437 7439
subst 7308 7312 7306 7355 7440
subst 7307 7292 7306 7441 7439
+ 7305 7107
+ 1594 1594
+ 7183 7444
+ 7183 7445
+ 7446 397
= 7447 1
+ 7107 7304
+ 64 7449
+ 7183 7322
= 7451 7366
* 17 112
+ 7453 8
+ 7453 1
+ 5 7455
= 7454 7456
all 7457
spec 34 64 1778
spec 7458 7107 7459
spec 7452 7304 7460
+ 7304 7107
+ 64 7462
+ 7445 397
+ 7183 7464
= 7465 7185
= 7464 1
+ 7107 7303
+ 64 7468
spec 7452 7303 7460
+ 7303 7107
+ 64 7471
+ 7444 397
+ 7183 7473
= 7474 7185
= 7473 1
+ 397 7278
spec 7352 397 7353
+ 397 7108
+ 1594 1595
= 7480 7331
= 7331 7389
spec 15 397 1778
spec 7482 7107 7483
refl 7479
law 7485
subst 7481 7108 7278 7484 7486
+ 7444 1
+ 1594 7331
= 7488 7489
+ 7252 5
+ 7491 1
= 7492 7334
all 7493
spec 23 397 1778
spec 7494 397 7495
spec 7490 7107 7496
subst 7476 7479 7477 7487 7497
subst 7476 7477 7468 7478 7498
refl 7472
law 7500
subst 7475 7471 7468 7499 7501
+ 7445 1
+ 7183 7488
= 7503 7504
+ 7453 5
+ 7506 1
= 7507 7454
all 7508
spec 23 64 1778
spec 7509 7303 7510
spec 7505 7107 7511
subst 7467 7472 7469 7502 7512
subst 7467 7469 7449 7470 7513
refl 7463
law 7515
subst 7466 7462 7449 7514 7516
+ 7446 1
+ 7183 7503
= 7518 7519
spec 7509 7304 7510
spec 7520 7107 7521
subst 7448 7463 7450 7517 7522
subst 7448 7450 7306 7461 7523
+ 1 397
= 7301 7525
= 7294 1
* 7139 13
* 7177 7359
= 7529 1
+ 7309 7309
+ 7313 7313
= 7532 1
+ 7313 1
= 7534 7332
spec 7509 397 7510
spec 7535 7309 7536
subst 7533 7326 7305 7344 7537
+ 7377 7377
+ 7380 7380
= 7540 1
+ 7309 7377
+ 7313 7380
= 7543 7534
refl 7542
law 7545
subst 7544 7377 7309 7401 7546
= 7540 7405
refl 7539
law 7549
subst 7548 7377 7309 7401 7550
subst 7541 7542 7531 7547 7551
spec 7201 13 7207
subst 7530 7539 7531 7552 7553
subst 7530 7531 7305 7538 7554
* 7139 8
* 7177 18
= 7557 7199
refl 7556
law 7559
subst 7558 8 13 7427 7560
= 7294 7431
refl 7289
law 7563
subst 7562 1563 7139 7234 7564
subst 7527 7556 7528 7561 7565
subst 7527 7528 7305 7555 7566
refl 7290
law 7568
subst 7526 7289 7305 7567 7569
subst 7302 7443 7306 7524 7570
subst 7302 7306 7292 7442 7571
mp 7293 7300 7572
intro 7573
subst 7288 8 17 1778 7574
mp 7257 1778 7575
intro 7576
gen 7577
mp 203 1778 7578
intro 7579
dne 7580
intro 7581
= 25 168
imp 7583 89
all 7584
imp 7585 89
imp 186 108
imp 7586 7587
spec 125 1 1778
spec 124 193 7589
spec 7588 5 7590
spec 102 1 1778
mp 102 7591 7592
imp 345 480
spec 616 5 1778
spec 7594 1 7595
mp 200 7596 1778
mp 436 7593 7597
mp 204 7582 7598
mp 7251 7281 7599
= 7278 7108
= 7242 1
imp 7602 7262
spec 110 7278 1778
spec 7603 7108 7604
= 1 1595
refl 7108
law 7607
subst 7606 7108 7278 7484 7608
mp 7601 7605 7609
mp 7247 7600 7610
mp 7083 7241 7611
mp 1599 1778 7612
intro 7613
+ 7252 1594
= 7090 7615
imp 7616 89
all 7617
imp 7618 89
* 7109 5
+ 7620 1
* 127 127
+ 7622 397
= 7621 7623
imp 7624 89
all 7625
imp 7626 89
* 1591 25
+ 7628 7107
* 25 25
+ 1594 7630
= 7629 7631
* 7088 135
+ 7633 1
* 135 135
+ 7252 7635
= 7634 7636
imp 7637 89
spec 7638 7107 1778
+ 7633 397
= 7640 1
+ 7146 7444
+ 7146 7642
+ 7107 7643
= 1 7636
= 7636 1
+ 7146 1594
+ 7146 7647
+ 7107 7648
+ 1594 7649
* 5 112
+ 7651 7252
+ 7651 7652
+ 397 7653
+ 7252 7654
= 7655 1
+ 1594 7648
+ 7107 7657
+ 7252 7653
+ 397 7659
= 7660 7322
= 7659 1
+ 1594 7647
+ 7146 7663
+ 7252 7652
+ 7651 7665
+ 7651 1
= 7666 7667
+ 7252 7667
+ 7651 7335
= 7669 7670
+ 7622 8
+ 7622 1
+ 5 7673
= 7672 7674
all 7675
spec 34 1594 1778
spec 7676 7146 7677
spec 7671 1594 7678
refl 7664
law 7680
subst 7668 7663 7642 7679 7681
spec 7671 7647 7678
subst 7662 7664 7643 7682 7683
refl 7658
law 7685
subst 7661 7657 7643 7684 7686
+ 7252 7322
+ 397 7335
= 7688 7689
spec 7676 7107 7677
spec 7690 7648 7691
subst 7656 7658 7644 7687 7692
= 7636 7335
= 7635 1
* 42 42
+ 5 112
* 7697 7697
= 7698 1
+ 7107 7146
+ 7700 7647
+ 397 7651
+ 7702 1
+ 397 7667
= 7703 7704
spec 7372 7146 7373
spec 7705 7647 7706
* 1 42
* 17 42
+ 7708 7709
* 5 7697
* 112 7697
+ 7711 7712
= 7713 1
+ 7700 7709
+ 7702 7712
= 7716 7703
= 7712 1
+ 70 1594
+ 148 7252
+ 1 7252
= 7720 7721
= 311 1016
spec 66 17 1778
spec 7723 1 7724
refl 7719
law 7726
subst 7722 70 7146 7725 7727
* 127 8
+ 1463 3360
= 7729 7730
all 7731
spec 74 17 1778
spec 7732 1 7733
spec 7396 17 7734
subst 7718 7719 7647 7728 7735
refl 7715
law 7737
subst 7717 7709 7647 7736 7738
+ 1 7712
= 7713 7740
spec 7409 17 7411
refl 7710
law 7743
subst 7741 7708 7700 7742 7744
subst 7714 7715 7701 7739 7745
* 7697 1
+ 59 311
= 7747 7748
spec 79 17 7143
spec 7749 42 7750
subst 7699 7710 7701 7746 7751
subst 7699 7701 7649 7707 7752
* 42 25
* 7697 135
= 7755 7747
+ 1 112
= 113 7757
spec 15 17 1778
spec 7758 1 7759
refl 7754
law 7761
subst 7756 25 42 7760 7762
* 1 135
= 7635 7764
refl 7630
law 7766
subst 7765 25 42 7760 7767
subst 7695 7754 7696 7763 7768
subst 7695 7696 7649 7753 7769
refl 7631
law 7771
subst 7694 7630 7649 7770 7772
subst 7646 7650 7644 7693 7773
subst 7645 7631 7644 7774 7772
+ 7643 7107
+ 7252 7252
+ 7651 7777
+ 7651 7778
+ 7779 397
= 7780 1
+ 7107 7642
+ 7146 7782
+ 7651 7322
= 7784 7704
* 17 127
+ 7786 8
+ 7786 1
+ 5 7788
= 7787 7789
all 7790
spec 34 7146 1778
spec 7791 7107 7792
spec 7785 7642 7793
+ 7642 7107
+ 7146 7795
+ 7778 397
+ 7651 7797
= 7798 7667
= 7797 1
+ 7107 7444
+ 7146 7801
spec 7785 7444 7793
+ 7444 7107
+ 7146 7804
+ 7777 397
+ 7651 7806
= 7807 7667
= 7806 1
+ 7107 1594
+ 1594 7810
spec 7690 1594 7691
+ 1594 7107
+ 1594 7813
+ 7252 7284
= 7815 7335
= 7335 7721
spec 15 1594 1778
spec 7817 7107 7818
refl 7814
law 7820
subst 7816 7813 7810 7819 7821
+ 7777 1
+ 7252 7335
= 7823 7824
+ 7622 5
+ 7826 1
= 7827 7672
all 7828
spec 23 1594 1778
spec 7829 1594 7830
spec 7825 7107 7831
subst 7809 7814 7811 7822 7832
subst 7809 7811 7801 7812 7833
refl 7805
law 7835
subst 7808 7804 7801 7834 7836
+ 7778 1
+ 7651 7823
= 7838 7839
+ 7786 5
+ 7841 1
= 7842 7787
all 7843
spec 23 7146 1778
spec 7844 7444 7845
spec 7840 7107 7846
subst 7800 7805 7802 7837 7847
subst 7800 7802 7782 7803 7848
refl 7796
law 7850
subst 7799 7795 7782 7849 7851
+ 7779 1
+ 7651 7838
= 7853 7854
spec 7844 7642 7845
spec 7855 7107 7856
subst 7781 7796 7783 7852 7857
subst 7781 7783 7644 7794 7858
= 7640 7525
= 7633 1
* 7177 42
+ 112 112
* 7863 7697
= 7864 1
+ 7647 7647
+ 7652 7652
= 7867 1
+ 7652 1
= 7869 7670
spec 7844 1594 7845
spec 7870 7647 7871
subst 7868 7664 7643 7682 7872
+ 7709 7709
+ 7712 7712
= 7875 1
+ 7647 7709
+ 7652 7712
= 7878 7869
refl 7877
law 7880
subst 7879 7709 7647 7736 7881
= 7875 7740
refl 7874
law 7884
subst 7883 7709 7647 7736 7885
subst 7876 7877 7866 7882 7886
* 7863 1
+ 311 311
= 7888 7889
spec 3363 17 3364
spec 7890 42 7891
subst 7865 7874 7866 7887 7892
subst 7865 7866 7643 7873 7893
* 7177 25
* 7863 135
= 7896 7888
refl 7895
law 7898
subst 7897 25 42 7760 7899
= 7633 7764
= 7088 1
* 5212 112
= 7903 1
+ 3377 3377
= 7905 1
+ 112 3377
= 7907 113
refl 7216
law 7909
subst 7908 3375 17 3390 7910
+ 1 3377
= 7905 7912
refl 7214
law 7914
subst 7913 3375 17 3390 7915
subst 7906 7216 7177 7911 7916
spec 5236 17 5237
subst 7904 7214 7177 7917 7918
= 7088 1016
refl 1591
law 7921
subst 7920 216 5212 5256 7922
subst 7902 7212 7177 7919 7923
refl 7628
law 7925
subst 7901 1591 7177 7924 7926
subst 7861 7895 7862 7900 7927
subst 7861 7862 7643 7894 7928
refl 7629
law 7930
subst 7860 7628 7643 7929 7931
subst 7641 7776 7644 7859 7932
subst 7641 7644 7631 7775 7933
mp 7632 7639 7934
intro 7935
subst 7627 25 5 1778 7936
mp 7619 1778 7937
intro 7938
gen 7939
mp 107 1778 7940
intro 7941
dne 7942
mp 1599 1778 7943
intro 7944
mp 200 7614 7945
intro 7946
dne 7947
gen 7948
gen 7949
mp 1601 7077 7950
intro 7951
imp 1559 1123
all 7953
all 7954
imp 7955 1578
imp 7956 89
imp 7957 89
imp 232 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
s 1604
+ 7967 1
= 7968 1564
imp 7969 89
all 7970
imp 7971 89
+ 1569 1604
= 17 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 89
imp 7955 7981
imp 7982 89
imp 7983 89
imp 232 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 1150 7992
spec 887 1 1778
spec 886 0 7994
spec 7993 51 7995
spec 287 1 1778
mp 287 7996 7997
subst 7966 55 1 5134 7998
gen 7999
mp 1590 7952 8000
intro 8001
imp 1271 1257
imp 8003 89
imp 8004 89
imp 232 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 1295 104
imp 8013 8014
all 8015
all 8016
imp 1553 8017
all 8018
= 619 219
imp 8020 89
all 8021
imp 8022 89
+ 224 127
= 17 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8023 8029
imp 8030 89
imp 8031 89
imp 4004 8032
imp 8033 89
imp 8034 89
imp 232 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 4015 104
imp 8043 8044
all 8045
all 8046
ind 1553
spec 4195 5 4196
mp 8043 8049 1778
subst 1470 51 1 4201 8050
intro 8051
intro 8052
gen 8053
gen 8054
mp 8047 8048 8055
= 169 747
imp 8057 89
all 8058
imp 8059 89
imp 8060 1170
all 8061
all 8062
* 846 5
s 8064
= 722 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 112
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
imp 8078 89
imp 8063 8079
imp 8080 89
imp 8081 89
imp 232 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 17 4854
imp 8091 89
imp 8090 8092
imp 8093 89
imp 8094 89
all 8095
imp 4449 4280
imp 8097 89
imp 8098 89
imp 232 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
= 5 4292
imp 8108 89
imp 4442 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8107 8114
imp 850 3656
all 8116
all 8117
imp 8118 954
imp 8119 89
imp 8120 89
imp 232 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 4157 4351
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8129 8134
all 8135
spec 1026 112 1778
spec 8136 17 8137
spec 8115 5 8138
mp 8013 8139 1778
= 112 17
= 127 1
= 3315 1
subst 1411 17 4292 7028 4565
= 3315 4349
= 619 4417
imp 8146 89
all 8147
imp 8148 89
+ 4422 127
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 89
imp 4415 8158
imp 8159 89
imp 8160 89
imp 232 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
= 1228 4496
imp 8170 89
all 8171
imp 8172 89
+ 4501 252
= 17 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8173 8179
imp 8180 89
imp 8181 89
imp 4494 8182
imp 8183 89
imp 8184 89
imp 232 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 4521 1470
imp 8193 8194
= 619 1632
imp 8196 89
all 8197
imp 8198 89
+ 1637 127
= 17 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
imp 8207 89
imp 6164 8208
imp 8209 89
imp 8210 89
imp 232 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 6188 104
imp 8219 8220
all 8221
spec 8222 5 1778
spec 8195 1 8223
= 112 253
imp 8225 89
imp 8169 8226
mp 8169 1778 1778
intro 8228
intro 8229
mp 8227 1778 8230
intro 8231
dne 8232
mp 8169 8224 8233
mp 4442 8234 7036
refl 253
law 8236
subst 8145 5 1 8235 8237
subst 8143 4292 17 8144 8238
mp 8225 1778 1778
intro 8240
intro 8241
mp 8227 1778 8242
intro 8243
dne 8244
subst 8142 253 17 8239 8245
mp 8141 1778 8246
intro 8247
gen 8248
mp 4446 4530 8249
intro 8250
dne 8251
mp 37 1778 8252
intro 8253
gen 8254
mp 8096 8140 8255
intro 8256
dne 8257
intro 8258
intro 8259
gen 8260
gen 8261
intro 8262
gen 8263
mp 8019 8056 8264
gen 8265
mp 1555 8002 8266
intro 8267
all 917
imp 8269 89
= 1523 406
imp 8271 89
all 8272
imp 8273 89
= 147 1453
imp 8275 89
all 8276
imp 8277 89
= 1660 5
imp 8279 89
all 8280
imp 8281 89
= 147 5
imp 8283 89
all 8284
imp 8285 89
imp 8282 8286
imp 8278 8287
* 252 112
+ 8289 1
= 8290 17
imp 8291 89
all 8292
imp 8293 89
= 8290 5
imp 8295 89
all 8296
imp 8297 89
imp 108 8298
imp 8294 8299
all 8300
spec 125 70 1778
spec 8301 69 8302
spec 8288 112 8303
= 113 112
imp 8305 89
all 8306
imp 8307 89
= 128 127
imp 8309 89
all 8310
imp 8311 89
= 147 1463
imp 8313 89
all 8314
imp 8315 89
imp 108 8316
imp 8312 8317
= 3788 252
imp 8319 89
all 8320
imp 8321 89
* 252 17
+ 8323 1
= 8324 5120
imp 8325 89
all 8326
imp 8327 89
imp 108 8328
imp 8322 8329
all 8330
= 2927 112
imp 8332 89
all 8333
imp 8334 89
+ 3446 1
= 8336 148
imp 8337 89
all 8338
imp 8339 89
imp 108 8340
imp 8335 8341
all 8342
all 8343
spec 157 17 1778
spec 8344 17 8345
spec 8331 1 8346
spec 8318 5 8347
spec 92 17 1778
mp 8308 8348 8349
mp 204 8350 1778
mp 8274 8304 8351
imp 1658 191
imp 1468 89
all 8354
imp 8355 89
imp 417 8356
imp 8357 89
imp 8353 8358
imp 8359 89
all 1466
imp 8361 89
imp 8360 8362
= 894 569
imp 8364 89
imp 480 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 298 8370
imp 8371 89
imp 932 8372
imp 8373 89
all 8365
imp 8375 89
imp 8374 8376
all 8377
spec 1499 112 1778
spec 8378 17 8379
spec 8363 5 8380
mp 926 8381 1778
mp 8270 8352 8382
intro 8383
mp 1528 1778 8384
= 619 127
imp 8386 89
all 8387
imp 8388 89
spec 181 112 1778
= 619 148
imp 8391 89
all 8392
imp 8393 89
= 1228 146
imp 8395 89
all 8396
imp 8397 89
= 1228 5
imp 8399 89
all 8400
imp 8401 89
imp 8286 8402
imp 8398 8403
= 1630 17
imp 8405 89
all 8406
imp 8407 89
imp 108 1753
imp 8408 8409
all 8410
spec 125 356 1778
spec 8411 70 8412
spec 8404 112 8413
* 112 168
+ 8415 1
= 8416 148
imp 8417 89
all 8418
imp 8419 89
= 619 8415
imp 8421 89
all 8422
imp 8423 89
* 127 356
= 1228 8425
imp 8426 89
all 8427
imp 8428 89
+ 8425 1
= 8430 5
imp 8431 89
all 8432
imp 8433 89
imp 8434 8402
imp 8429 8435
spec 8411 1513 8412
spec 8436 70 8437
* 127 6
= 1228 8439
imp 8440 89
all 8441
imp 8442 89
imp 8360 8443
imp 417 8444
= 1630 1513
imp 8446 89
all 8447
imp 8448 89
imp 8374 8449
imp 298 8450
all 8451
spec 1521 112 1778
spec 8452 17 8453
spec 8445 5 8454
mp 550 8455 1778
mp 926 8456 1778
mp 8424 8438 8457
= 722 5
imp 8459 89
all 8460
imp 8461 89
= 8430 1463
imp 8463 89
all 8464
imp 8465 89
imp 8462 8466
imp 8312 8467
spec 8331 6 8346
spec 8468 1 8469
mp 8308 8470 8349
imp 204 89
spec 616 1 1778
spec 615 5 8473
mp 8472 8474 1778
mp 186 8471 8475
mp 8420 8458 8476
mp 8394 8414 8477
mp 1527 8478 1778
mp 8389 8390 8479
intro 8480
dne 8481
intro 8482
mp 1529 8385 8483
intro 8484
intro 8485
intro 8486
gen 8487
gen 8488
gen 8489
gen 8490
mp 1538 8268 8491
intro 8492
mp 933 1778 1778
intro 8494
intro 8495
mp 935 1778 8496
intro 8497
dne 8498
mp 298 8499 1778
+ 5 406
s 8501
+ 8502 1
= 8503 8415
imp 8504 89
all 8505
imp 8506 89
= 619 8502
imp 8508 89
all 8509
imp 8510 89
+ 17 1453
s 8512
= 1228 8513
imp 8514 89
all 8515
imp 8516 89
+ 8513 1
= 8518 5
imp 8519 89
all 8520
imp 8521 89
imp 8522 8402
imp 8517 8523
s 7193
spec 8411 8525 8412
spec 8524 1513 8526
= 356 8525
= 618 1
imp 8529 8402
spec 110 356 1778
spec 8530 8525 8531
= 618 193
= 502 1
+ 1 7183
= 1 8501
= 8501 8
spec 7723 5 7724
refl 7193
law 8539
subst 8537 69 7183 8538 8540
subst 8536 7193 8535 8541 8540
+ 1 7453
= 7455 8543
spec 15 7183 1778
spec 8544 1 8545
= 502 13
refl 894
law 8548
subst 8547 69 7183 8538 8549
subst 8534 7185 8535 8546 8550
subst 8534 8535 7193 8542 8551
= 1 502
subst 8553 894 112 1778 8549
subst 8142 894 7193 8552 8554
refl 356
law 8556
subst 8533 112 7193 8555 8557
mp 8528 8532 8558
mp 8511 8527 8559
+ 112 406
+ 8561 1
= 8562 8415
imp 8563 89
all 8564
imp 8565 89
= 8503 8561
imp 8567 89
all 8568
imp 8569 89
+ 127 1453
= 8518 8571
imp 8572 89
all 8573
imp 8574 89
+ 8571 1
= 8576 5
imp 8577 89
all 8578
imp 8579 89
imp 8580 8522
imp 8575 8581
+ 112 4948
s 8583
+ 8584 1
= 8585 17
imp 8586 89
all 8587
imp 8588 89
= 8585 5
imp 8590 89
all 8591
imp 8592 89
imp 108 8593
imp 8589 8594
all 8595
+ 17 69
spec 125 8525 1778
spec 8596 8597 8598
spec 8582 1513 8599
= 915 406
imp 8601 89
all 8602
imp 8603 89
= 169 127
imp 8605 89
all 8606
imp 8607 89
= 8518 3358
imp 8609 89
all 8610
imp 8611 89
imp 8282 8612
imp 8608 8613
+ 112 17
s 8615
+ 8616 1
= 8617 532
imp 8618 89
all 8619
imp 8620 89
imp 108 8621
imp 1452 8622
all 8623
spec 1511 1 1778
spec 1510 17 8625
spec 8624 69 8626
spec 8614 69 8627
mp 480 8628 1778
spec 92 69 1778
mp 8604 8629 8630
mp 8570 8600 8631
= 8597 1513
= 8561 1
imp 8634 8580
spec 110 8597 1778
spec 8635 1513 8636
+ 7183 17
= 1 8415
= 8415 1
* 17 3398
+ 51 17
* 112 8642
= 8643 1
+ 17 7183
spec 7758 7183 7759
* 17 51
+ 8647 69
+ 4240 406
= 8649 1
= 8561 113
refl 8597
law 8652
subst 8651 69 7183 8538 8653
+ 1 406
= 8649 8655
spec 53 17 1778
refl 8648
law 8658
subst 8656 8647 17 8657 8659
subst 8650 8597 8645 8654 8660
* 112 289
+ 4240 311
= 8662 8663
spec 7732 51 7733
spec 8664 5 8665
subst 8644 8648 8645 8661 8666
subst 8644 8645 8638 8646 8667
= 8415 311
= 168 1
+ 5 51
spec 6972 51 6973
+ 17 51
= 1 8673
= 8673 1
+ 5 0
s 8676
+ 17 0
s 8678
= 8679 193
add0 5
law 8681
refl 8677
law 8683
subst 8680 8676 5 8682 8684
addS 5 0
law 8686
subst 8675 8677 6 8685 8687
refl 8671
law 8689
subst 8674 8671 6 8688 8690
subst 8670 8671 3398 8672 8691
refl 1513
law 8693
subst 8669 6 3398 8692 8694
subst 8640 8641 8638 8668 8695
subst 8639 1513 8638 8696 8694
subst 8634 8645 8638 8646 8654
subst 8634 8638 1513 8697 8698
mp 8633 8637 8699
mp 8566 8632 8700
mp 8507 8560 8701
intro 8702
mp 895 1778 1778
intro 8704
intro 8705
mp 897 1778 8706
intro 8707
dne 8708
mp 895 8703 8709
intro 8710
mp 480 1778 1778
intro 8712
intro 8713
mp 897 1778 8714
intro 8715
dne 8716
mp 480 8711 8717
intro 8718
mp 898 8719 1778
mp 8424 1778 8720
intro 8721
gen 8722
mp 900 8500 8723
intro 8724
dne 8725
intro 8726
intro 8727
gen 8728
gen 8729
gen 8730
mp 1522 8493 8731
intro 8732
+ 618 17
+ 8734 1
= 8735 135
imp 8736 89
all 8737
imp 8738 89
= 1502 8734
imp 8740 89
all 8741
imp 8742 89
+ 252 112
s 8744
+ 8745 1
+ 620 112
= 8746 8747
imp 8748 89
all 8749
imp 8750 89
+ 8747 1
= 8752 5
imp 8753 89
all 8754
imp 8755 89
= 8746 5
imp 8757 89
all 8758
imp 8759 89
imp 8756 8760
imp 8751 8761
+ 569 127
s 8763
+ 8764 1
= 8765 17
imp 8766 89
all 8767
imp 8768 89
= 8765 5
imp 8770 89
all 8771
imp 8772 89
imp 108 8773
imp 8769 8774
all 8775
+ 356 5
s 135
spec 125 8778 1778
spec 8776 8777 8779
spec 8762 25 8780
= 8778 8777
= 1501 1
imp 8783 8760
spec 110 8778 1778
spec 8784 8777 8785
= 1 8734
s 128
= 619 8788
spec 11 112 1778
spec 8789 5 8790
refl 8777
law 8792
subst 8787 8777 8778 8791 8793
mp 8782 8786 8794
mp 8743 8781 8795
= 8752 3358
imp 8797 89
all 8798
imp 8799 89
imp 121 8800
imp 1232 8801
= 1630 252
imp 8803 89
all 8804
imp 8805 89
+ 846 17
+ 8807 1
= 8808 532
imp 8809 89
all 8810
imp 8811 89
imp 108 8812
imp 8806 8813
all 8814
= 1969 112
imp 8816 89
all 8817
imp 8818 89
+ 1233 17
+ 8820 1
= 8821 135
imp 8822 89
all 8823
imp 8824 89
imp 108 8825
imp 8819 8826
all 8827
all 8828
spec 144 356 1778
spec 8829 17 8830
spec 8815 5 8831
spec 8802 1 8832
mp 1209 8833 1778
mp 108 8834 1778
mp 8739 8796 8835
intro 8836
intro 8837
gen 8838
gen 8839
gen 8840
gen 8841
mp 1512 8733 8842
intro 8843
imp 1424 89
all 8845
imp 909 4551
= 1432 252
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 436 8852
imp 8853 89
imp 298 8854
imp 8855 89
imp 8847 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
spec 1447 17 1778
spec 8861 5 8862
spec 917 1 1778
= 1660 252
imp 8865 89
imp 1462 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 417 8871
imp 8872 89
imp 1659 8873
imp 8874 89
imp 1658 4551
+ 3360 5
= 8877 252
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 914 8882
imp 8883 89
imp 417 8884
imp 8885 89
imp 8876 8886
imp 8887 89
imp 8888 916
imp 8875 8889
imp 2297 909
= 7 569
imp 8892 89
all 8893
imp 8894 89
= 8324 569
imp 8896 89
imp 8895 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 1621 8902
imp 8903 89
imp 8891 8904
imp 8905 89
= 1 252
imp 2297 8907
+ 4960 5
= 8909 569
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 1462 8914
imp 8915 89
imp 1621 8916
imp 8917 89
imp 8908 8918
imp 8919 89
imp 8920 1465
imp 8906 8921
all 8922
= 915 576
imp 8924 89
imp 914 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 550 8930
imp 8931 89
imp 910 8932
imp 8933 89
= 1 569
imp 908 8935
= 1413 576
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 480 8941
imp 8942 89
imp 550 8943
imp 8944 89
imp 8936 8945
imp 8946 89
imp 8947 8364
imp 8934 8948
all 8949
all 8950
spec 1493 112 1778
spec 8951 17 8952
spec 8923 5 8953
spec 8890 1 8954
mp 926 8955 1778
mp 1424 8956 1778
mp 895 8864 8957
intro 8958
mp 8270 1778 8959
intro 8960
gen 8961
mp 8846 8863 8962
intro 8963
dne 8964
intro 8965
gen 8966
gen 8967
gen 8968
mp 1500 8844 8969
intro 8970
imp 908 89
imp 8888 919
imp 8875 8973
imp 417 8974
imp 8920 1468
imp 8906 8976
imp 1621 8977
all 8978
imp 8947 8367
imp 8934 8980
imp 550 8981
all 8982
all 8983
spec 1487 112 1778
spec 8984 17 8985
spec 8979 5 8986
spec 8975 1 8987
= 0 17
imp 8989 89
= 2 112
imp 8991 89
all 8992
imp 8993 89
= 0 1
imp 8995 89
imp 8996 302
imp 97 8997
spec 210 0 1778
spec 8998 17 8999
spec 97 17 1778
mp 8994 9000 9001
refl 0
law 9003
subst 191 0 17 1778 9004
mp 908 1778 9005
intro 9006
mp 8990 9002 9007
mp 550 8988 9008
mp 926 9009 1778
mp 1424 9010 1778
mp 897 9011 8706
intro 9012
dne 9013
mp 895 1778 9014
intro 9015
mp 1412 1778 1778
intro 9017
intro 9018
mp 1423 1778 9019
intro 9020
dne 9021
mp 908 9022 1778
spec 3 1 1778
= 406 1
* 0 5
spec 49 5 1778
= 406 7146
refl 69
law 9029
subst 9028 17 0 1778 9030
subst 9025 9026 0 9027 9031
subst 8547 69 0 9032 8549
subst 8534 2 1 9024 9033
subst 8534 1 112 9023 9034
mp 895 1778 9035
intro 9036
mp 8972 9016 9037
intro 9038
dne 9039
intro 9040
intro 9041
gen 9042
gen 9043
gen 9044
gen 9045
mp 1494 8971 9046
intro 9047
mp 923 1778 1778
intro 9049
intro 9050
mp 925 1778 9051
intro 9052
dne 9053
mp 550 9054 1778
= 502 127
imp 9056 89
imp 8608 9057
imp 9058 89
+ 3360 17
= 9060 252
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 8608 9065
imp 9066 89
imp 1452 9062
imp 9068 89
+ 4948 1
= 9070 569
imp 9071 89
imp 8895 9072
imp 9073 89
= 112 1
= 5 17
imp 9076 89
imp 9075 9077
+ 1453 5
= 9079 252
imp 9080 89
imp 568 9081
imp 9082 89
= 722 569
imp 9084 89
all 9085
imp 9086 89
+ 4948 17
= 9088 569
imp 9089 89
imp 9087 9090
imp 9091 89
+ 5120 1
= 9093 569
imp 9094 89
imp 8895 9095
imp 9096 89
= 127 5
imp 9098 1471
imp 9099 89
imp 9097 9100
imp 9092 9101
= 619 576
imp 9103 89
all 9104
imp 9105 89
+ 2913 112
= 9107 576
imp 9108 89
imp 9106 9109
imp 9110 89
= 7 576
imp 9112 89
all 9113
imp 9114 89
+ 4940 1
= 9116 576
imp 9117 89
imp 9115 9118
imp 9119 89
= 252 5
imp 9075 89
imp 9121 9122
imp 9123 89
imp 9120 9124
imp 9111 9125
all 9126
= 722 747
imp 9128 89
all 9129
imp 9130 89
+ 2659 17
= 9132 747
imp 9133 89
imp 9131 9134
imp 9135 89
+ 4963 1
= 9137 747
imp 9138 89
imp 2658 9139
imp 9140 89
= 569 5
imp 9142 1471
imp 9143 89
imp 9141 9144
imp 9136 9145
all 9146
all 9147
= 722 780
imp 9149 89
all 9150
imp 9151 89
* 747 112
+ 9153 17
= 9154 780
imp 9155 89
imp 9152 9156
imp 9157 89
= 2683 780
imp 9159 89
imp 2681 9160
imp 9161 89
imp 9162 1473
imp 9158 9163
all 9164
all 9165
all 9166
= 1454 1983
imp 9168 89
imp 1452 9169
imp 9170 89
= 1464 1983
imp 9172 89
imp 1462 9173
imp 9174 89
imp 9175 1473
imp 9171 9176
all 9177
all 9178
all 9179
all 9180
spec 1480 252 1778
spec 9181 127 9182
spec 9167 112 9183
spec 9148 5 9184
spec 9127 1 9185
spec 9102 17 9186
mp 9083 9187 1778
mp 9069 9188 1778
mp 9076 1778 1778
intro 9190
intro 9191
mp 9078 9189 9192
intro 9193
dne 9194
subst 9074 5 17 9195 1778
intro 9196
mp 1452 1778 1778
mp 9061 9198 1778
intro 9199
mp 9069 9197 9200
mp 1458 1778 9201
intro 9202
gen 9203
mp 9063 1778 9204
intro 9205
dne 9206
intro 9207
mp 9064 1778 1778
intro 9209
intro 9210
mp 9066 1778 9211
intro 9212
dne 9213
mp 9064 9208 9214
intro 9215
mp 8608 1778 1778
intro 9217
intro 9218
mp 9066 1778 9219
intro 9220
dne 9221
mp 8608 9216 9222
intro 9223
= 5 127
imp 1658 9225
imp 417 9067
imp 9227 89
imp 9226 9228
mp 9227 1778 1778
intro 9230
intro 9231
mp 9229 1778 9232
intro 9233
dne 9234
mp 417 9235 1778
mp 9067 9224 9236
intro 9237
mp 916 1778 1778
intro 9239
intro 9240
mp 918 1778 9241
intro 9242
dne 9243
mp 916 9238 9244
intro 9245
mp 914 1778 1778
intro 9247
intro 9248
mp 918 1778 9249
intro 9250
dne 9251
mp 914 9246 9252
intro 9253
mp 919 9254 1778
mp 9059 1778 9255
intro 9256
gen 9257
mp 921 9055 9258
intro 9259
dne 9260
intro 9261
intro 9262
intro 9263
gen 9264
gen 9265
gen 9266
gen 9267
mp 1488 9048 9268
intro 9269
= 252 193
imp 9271 89
all 9272
spec 395 127 1778
= 289 356
imp 9275 89
all 9276
imp 9277 89
= 289 618
imp 9279 89
all 9280
imp 9281 89
imp 1390 302
imp 9282 9283
imp 108 302
imp 298 9285
all 9286
spec 125 51 1778
spec 9287 168 9288
spec 9284 127 9289
imp 97 293
spec 175 0 1778
spec 9291 17 9292
mp 8994 9293 9001
mp 9278 9290 9294
intro 9198
intro 9296
mp 1457 1778 9297
intro 9298
dne 9299
mp 1452 9295 9300
mp 1621 9274 9301
= 127 17
imp 1469 89
imp 9303 9304
imp 9305 89
* 193 127
+ 9307 112
= 9308 569
imp 9309 89
imp 2280 9310
imp 9311 89
* 193 17
+ 9313 5
= 9314 569
imp 9315 89
imp 173 9316
imp 9317 89
= 2927 5
imp 9319 89
all 9320
imp 9321 89
= 252 1
imp 2349 9323
imp 9322 9324
spec 214 127 1778
spec 9325 17 9326
= 722 168
imp 9328 89
all 9329
imp 9330 89
* 6 112
+ 9332 17
= 9333 576
+ 58 127
= 9335 576
imp 9336 421
imp 9334 9337
imp 9331 9338
= 619 356
imp 9340 89
all 9341
imp 9342 89
* 168 5
+ 9344 112
= 9345 747
* 168 1
+ 9347 252
= 9348 747
imp 9349 204
imp 9346 9350
imp 9343 9351
all 9352
= 1228 618
imp 9354 89
all 9355
imp 9356 89
+ 1080 127
= 9358 780
= 644 780
imp 9360 204
imp 9359 9361
imp 9357 9362
all 9363
all 9364
= 626 1983
= 629 1983
imp 9367 204
imp 9366 9368
imp 624 9369
all 9370
all 9371
all 9372
= 626 1622
= 629 1622
imp 9375 204
imp 9374 9376
imp 624 9377
all 9378
all 9379
all 9380
all 9381
spec 638 569 1778
spec 9382 1 9383
spec 9373 5 9384
spec 9365 112 9385
spec 9353 17 9386
spec 9339 127 9387
mp 173 9388 1778
mp 9315 9389 1778
mp 9309 9390 1778
mp 3792 9327 9391
= 1228 168
imp 9393 89
all 9394
imp 9395 89
* 6 252
+ 9397 127
= 9398 576
+ 58 17
= 9400 576
imp 9401 2349
imp 9399 9402
imp 9396 9403
= 1630 356
imp 9405 89
all 9406
imp 9407 89
+ 9344 252
= 9409 747
+ 9347 112
= 9411 747
imp 9412 204
imp 9410 9413
imp 9408 9414
all 9415
= 1969 618
imp 9417 89
all 9418
imp 9419 89
+ 1080 569
= 9421 780
imp 9422 9361
imp 9420 9423
all 9424
all 9425
spec 9373 112 9384
spec 9426 5 9427
spec 9416 127 9428
spec 9404 17 9429
mp 2280 9430 1778
mp 9309 9431 1778
mp 9315 9432 1778
mp 2276 9392 9433
mp 9303 1778 9434
+ 9307 5
= 9308 9436
+ 1 127
= 9438 42
imp 9439 9303
= 5148 13
imp 9441 9121
all 9442
spec 46 112 1778
spec 9443 5 9444
spec 9440 9307 9445
= 9398 1
= 576 1
= 9333 9400
refl 127
law 9450
subst 8907 127 17 9434 9451
refl 9314
law 9453
subst 9449 17 127 9452 9454
= 1 9333
subst 9456 9314 569 1778 9454
subst 9448 9314 9436 9455 9457
subst 9447 569 9436 9458 1778
mp 9437 9446 9459
mp 1469 9435 9460
intro 9461
intro 9462
mp 9315 1778 1778
intro 9464
intro 9465
mp 9317 1778 9466
intro 9467
dne 9468
mp 9315 9463 9469
intro 9470
mp 173 1778 1778
intro 9472
intro 9473
mp 9317 1778 9474
intro 9475
dne 9476
mp 173 9471 9477
intro 9478
+ 1016 17
= 9480 576
imp 9481 89
imp 8462 9482
imp 9483 89
subst 9484 252 193 1778 1778
mp 9318 9479 9485
intro 9486
mp 9309 1778 1778
intro 9488
intro 9489
mp 9311 1778 9490
intro 9491
dne 9492
mp 9309 9487 9493
intro 9494
mp 2280 1778 1778
intro 9496
intro 9497
mp 9311 1778 9498
intro 9499
dne 9500
mp 2280 9495 9501
intro 9502
+ 4292 127
= 9504 576
imp 9505 89
imp 8402 9506
imp 9507 89
subst 9508 252 193 1778 1778
mp 9312 9503 9509
mp 9306 1778 9510
intro 9511
gen 9512
mp 9273 9302 9513
intro 9514
dne 9515
intro 9516
intro 9517
gen 9518
gen 9519
gen 9520
gen 9521
gen 9522
gen 9523
mp 1481 9270 9524
intro 9525
= 894 127
imp 9527 89
imp 480 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 302 9536
spec 906 5 1778
spec 9537 1 9538
spec 8998 1 8999
spec 97 1 1778
mp 97 9540 9541
subst 191 0 1 1778 9004
mp 191 1778 9543
intro 9544
mp 8996 9542 9545
mp 302 9539 9546
imp 8846 89
imp 8888 89
all 9549
imp 9550 89
spec 9549 1 1778
imp 919 8888
imp 1468 8920
all 9554
imp 8367 8947
all 9556
all 9557
spec 1428 112 1778
spec 9558 17 9559
spec 9555 5 9560
spec 9553 1 9561
mp 898 9562 1778
mp 1424 9552 9563
intro 9564
mp 9551 1778 9565
intro 9566
gen 9567
mp 900 1778 9568
intro 9569
dne 9570
mp 9548 1778 9571
intro 9572
gen 9573
mp 903 9547 9574
intro 9575
dne 9576
mp 1446 1778 9577
intro 9578
= 5 5
imp 191 9580
+ 59 17
= 9582 17
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 186 9587
imp 9588 89
imp 302 9589
imp 9590 89
imp 9581 9591
imp 9592 89
spec 1444 5 1778
intro 4170
mp 9581 1778 9595
imp 302 8996
spec 189 0 1778
spec 9597 1 9598
mp 302 9599 1778
subst 4180 1 0 1778 4200
mp 8995 9600 9601
intro 9602
dne 9603
intro 9604
mp 9590 9596 9605
intro 9606
mp 9593 9594 9607
intro 9608
mp 1446 1778 9609
intro 9610
mp 192 9579 9611
intro 9612
dne 9613
gen 9614
gen 9615
mp 1448 9526 9616
intro 9617
spec 9597 17 9598
= 289 168
imp 9620 89
all 9621
imp 9622 89
imp 186 302
imp 9623 9624
spec 9287 193 9288
spec 9625 17 9626
spec 9291 1 9292
mp 97 9628 9541
mp 293 9627 9629
mp 480 9630 8717
mp 550 9619 9631
subst 1411 17 0 1778 4565
mp 8989 9632 9633
intro 9634
dne 9635
intro 9636
mp 1412 1778 9637
mp 480 1778 8717
spec 1415 5 1778
mp 895 9640 8709
intro 9641
mp 1417 9639 9642
intro 9643
intro 9644
mp 1421 9638 9645
intro 9646
intro 9647
gen 9648
gen 9649
gen 9650
gen 9651
mp 1429 9618 9652
intro 9653
= 25 618
imp 9655 89
all 9656
imp 9657 89
+ 857 1
= 9659 5
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
imp 9666 89
imp 1382 9667
imp 9668 89
imp 9669 89
imp 1339 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 1408 9681
all 9682
imp 4260 830
all 9684
all 9685
imp 9686 4462
imp 9687 89
imp 9688 89
imp 232 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 4260 1355
all 9698
all 9699
imp 9700 4280
imp 9701 89
imp 9702 89
imp 232 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
= 25 0
imp 9712 89
all 9713
imp 9714 89
imp 302 89
imp 9715 9716
imp 9717 89
imp 9718 89
imp 9711 9719
imp 9720 89
imp 9721 89
imp 9697 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
ind 1408
imp 1237 1043
all 9735
all 9736
imp 9737 1257
imp 9738 89
imp 9739 89
imp 232 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 1237 1076
all 9749
all 9750
imp 9751 1284
imp 9752 89
imp 9753 89
imp 232 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 9719
imp 9763 89
imp 9764 89
imp 9748 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
spec 9731 0 1778
= 289 859
imp 9775 89
all 9776
imp 9777 89
+ 864 0
= 17 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 89
imp 1046 9787
imp 9788 89
imp 9789 89
imp 232 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 850 1076
all 9799
all 9800
imp 9801 954
imp 9802 89
imp 9803 89
imp 232 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
= 2 0
imp 9813 89
all 9814
imp 9815 89
imp 9816 9716
imp 9817 89
imp 9818 89
imp 9812 9819
imp 9820 89
imp 9821 89
imp 9798 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
spec 9771 0 1778
= 169 620
imp 9829 89
all 9830
imp 9831 89
imp 9832 1043
all 9833
all 9834
* 3959 5
s 9836
= 289 9837
imp 9838 89
all 9839
imp 9840 89
* 1 9837
+ 9842 0
= 17 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
imp 9850 89
imp 9835 9851
imp 9852 89
imp 9853 89
imp 232 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9832 1076
all 9863
all 9864
= 217 9837
imp 9866 89
all 9867
imp 9868 89
+ 9842 51
= 17 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9869 9875
imp 9876 89
imp 9877 89
imp 9865 9878
imp 9879 89
imp 9880 89
imp 232 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
= 289 51
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9816 9894
imp 9895 89
imp 9896 89
imp 9889 9897
imp 9898 89
imp 9899 89
imp 9862 9900
imp 9901 89
spec 9825 51 1778
imp 1057 89
all 9904
imp 740 1043
all 9906
all 9907
imp 9908 834
imp 9909 89
imp 9910 89
imp 232 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
spec 892 0 1778
spec 9922 193 9923
imp 9737 1284
imp 9925 89
imp 9926 89
imp 232 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 191
spec 1059 5 1778
spec 9936 1 9937
mp 1057 9938 1778
subst 9935 1 0 9939 1778
mp 9798 1778 9940
intro 9941
gen 9942
mp 9905 9924 9943
intro 9944
dne 9945
mp 9862 1778 9946
spec 1106 193 1778
mp 9889 1778 9948
spec 92 0 1778
mp 9816 1778 9950
spec 293 0 1778
mp 9893 9951 9952
intro 9953
mp 9896 9949 9954
intro 9955
mp 9899 9947 9956
intro 9957
mp 9902 9903 9958
intro 9959
mp 9827 9828 9960
intro 9961
mp 9773 9774 9962
intro 9963
mp 9733 9734 9964
imp 6095 830
all 9966
all 9967
= 619 6100
imp 9969 89
all 9970
imp 9971 89
+ 6105 127
= 17 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9972 9978
imp 9979 89
imp 9980 89
imp 9968 9981
imp 9982 89
imp 9983 89
imp 232 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 6095 1355
all 9993
all 9994
= 722 6100
imp 9996 89
all 9997
imp 9998 89
+ 6105 112
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9999 10005
imp 10006 89
imp 10007 89
imp 9995 10008
imp 10009 89
imp 10010 89
imp 232 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
= 25 620
imp 10020 89
all 10021
imp 10022 89
+ 1241 1
= 10024 5
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
imp 10031 89
imp 10019 10032
imp 10033 89
imp 10034 89
imp 9992 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 1702 830
all 10047
all 10048
imp 10049 6150
imp 10050 89
imp 10051 89
imp 232 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 1702 1355
all 10061
all 10062
imp 10063 1738
imp 10064 89
imp 10065 89
imp 232 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 25 846
imp 10075 89
all 10076
imp 10077 89
+ 4264 1
= 10079 5
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 10074 10087
imp 10088 89
imp 10089 89
imp 10060 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 169 1805
imp 10102 89
all 10103
imp 10104 89
imp 10105 830
all 10106
all 10107
s 1984
* 10109 5
s 10110
= 619 10111
imp 10112 89
all 10113
imp 10114 89
* 1 10111
+ 10116 127
= 17 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10115 10122
imp 10123 89
imp 10124 89
imp 10108 10125
imp 10126 89
imp 10127 89
imp 232 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10105 1355
all 10137
all 10138
= 722 10111
imp 10140 89
all 10141
imp 10142 89
+ 10116 112
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 10139 10152
imp 10153 89
imp 10154 89
imp 232 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
= 25 1233
imp 10164 89
all 10165
imp 10166 89
+ 1312 1
= 10168 5
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 10163 10176
imp 10177 89
imp 10178 89
imp 10136 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
= 1 356
imp 10191 89
imp 1702 1170
all 10193
all 10194
imp 10195 6150
imp 10196 89
imp 10197 89
imp 232 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 1702 2027
all 10207
all 10208
imp 10209 1738
imp 10210 89
imp 10211 89
imp 232 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 10087
imp 10221 89
imp 10222 89
imp 10206 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
spec 10188 17 1778
imp 6095 985
all 10233
all 10234
imp 10235 6114
imp 10236 89
imp 10237 89
imp 232 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 6095 2070
all 10247
all 10248
imp 10249 10008
imp 10250 89
imp 10251 89
imp 232 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
= 113 620
imp 10261 89
all 10262
imp 10263 89
imp 10264 10029
imp 10265 89
imp 10266 89
imp 10260 10267
imp 10268 89
imp 10269 89
imp 10246 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
spec 10229 5 1778
spec 10273 1 1778
mp 1339 1778 1778
mp 1382 1778 1778
= 128 618
imp 10280 89
all 10281
imp 10282 89
= 3788 5
imp 10284 89
all 10285
imp 10286 89
imp 10287 121
imp 2276 10288
= 128 17
imp 10290 89
all 10291
imp 10292 89
imp 108 692
imp 10293 10294
all 10295
spec 125 5 1778
spec 10296 112 10297
spec 10289 356 10298
mp 1386 10299 1778
spec 102 112 1778
mp 10283 10300 10301
mp 9658 1778 10302
= 356 1
imp 10304 89
imp 8529 89
imp 10306 10028
imp 8402 10307
spec 210 356 1778
spec 10308 1 10309
mp 1390 10310 1778
= 1 618
subst 10312 356 1 1778 8557
mp 10191 1778 10313
intro 10314
mp 10305 10311 10315
mp 9663 10303 10316
intro 10317
mp 9666 10279 10318
intro 10319
mp 9669 10278 10320
intro 10321
mp 9672 10277 10322
intro 10323
mp 10275 10276 10324
intro 10325
mp 10231 10232 10326
intro 10327
mp 10190 1778 10328
intro 10329
* 5 4299
s 10331
+ 10332 1
= 10333 258
imp 10334 89
all 10335
imp 10336 89
+ 263 10331
= 127 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 251 10345
imp 6095 10346
all 10347
all 10348
imp 10349 10008
imp 10350 89
imp 10351 89
imp 232 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
* 5 1722
s 10363
+ 10364 1
= 10365 258
imp 10366 89
all 10367
imp 10368 89
+ 263 10363
= 127 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
imp 251 10377
imp 740 10378
all 10379
all 10380
imp 10381 834
imp 10382 89
imp 10383 89
imp 232 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
spec 892 256 1778
spec 10395 618 10396
= 169 1897
imp 10398 89
all 10399
imp 10400 89
imp 10401 830
all 10402
all 10403
s 1698
* 10405 5
s 10406
= 619 10407
imp 10408 89
all 10409
imp 10410 89
* 1 10407
+ 10412 127
= 17 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 10411 10418
imp 10419 89
imp 10420 89
imp 10404 10421
imp 10422 89
imp 10423 89
imp 232 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10401 1355
all 10433
all 10434
= 722 10407
imp 10436 89
all 10437
imp 10438 89
+ 10412 112
= 17 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10439 10445
imp 10446 89
imp 10447 89
imp 10435 10448
imp 10449 89
imp 10450 89
imp 232 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
= 25 1678
imp 10460 89
all 10461
imp 10462 89
+ 4299 1
= 10464 5
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10463 10469
imp 10470 89
imp 10471 89
imp 10459 10472
imp 10473 89
imp 10474 89
imp 10432 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10105 2100
all 10487
all 10488
imp 10489 10125
imp 10490 89
imp 10491 89
imp 232 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
* 5 10109
s 10501
+ 10502 1
= 10503 258
imp 10504 89
all 10505
imp 10506 89
+ 263 10501
= 127 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10507 10513
imp 10514 89
imp 251 10515
imp 10105 10516
all 10517
all 10518
imp 10519 10152
imp 10520 89
imp 10521 89
imp 232 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 10176
imp 10531 89
imp 10532 89
imp 10500 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
spec 10484 356 1778
= 1228 1724
imp 10543 89
all 10544
imp 10545 89
+ 1729 252
= 17 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 89
imp 10209 10555
imp 10556 89
imp 10557 89
imp 232 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 1702 10378
all 10567
all 10568
imp 10569 1738
imp 10570 89
imp 10571 89
imp 232 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
= 113 846
imp 10581 89
all 10582
imp 10583 89
imp 10584 10084
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
imp 10589 89
imp 10566 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
spec 10539 5 1778
imp 10249 9981
imp 10597 89
imp 10598 89
imp 232 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10360 10032
imp 10608 89
imp 10609 89
imp 10607 10610
imp 10611 89
spec 10593 1 1778
mp 10607 1778 1778
mp 10360 1778 1778
= 5 618
imp 1470 121
spec 110 5 1778
spec 10617 618 10618
mp 10616 10619 1778
mp 10023 1778 10620
= 9659 857
imp 10622 89
all 10623
imp 10624 89
= 10024 1241
imp 10626 89
all 10627
imp 10628 89
imp 10580 8462
imp 10566 10630
imp 10629 10631
= 10079 4264
imp 10633 89
all 10634
imp 10635 89
imp 10530 186
imp 10500 10637
imp 10636 10638
all 10639
= 10168 1312
imp 10641 89
all 10642
imp 10643 89
imp 1237 2169
all 10645
all 10646
imp 10647 1257
imp 10648 89
imp 10649 89
imp 232 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
* 5 10405
s 10659
+ 10660 1
= 10661 258
imp 10662 89
all 10663
imp 10664 89
+ 263 10659
= 127 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10665 10671
imp 10672 89
imp 251 10673
imp 1237 10674
all 10675
all 10676
imp 10677 1284
imp 10678 89
imp 10679 89
imp 232 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 186
imp 10658 10689
imp 10644 10690
all 10691
all 10692
= 10464 127
imp 10694 89
all 10695
imp 10696 89
imp 1237 2229
all 10698
all 10699
imp 10700 1257
imp 10701 89
imp 10702 89
imp 232 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 1296
imp 10697 10712
all 10713
all 10714
all 10715
spec 1302 356 1778
spec 10716 3959 10717
spec 10693 252 10718
spec 10640 5 10719
spec 10632 1 10720
spec 92 3959 1778
mp 10625 10721 10722
mp 10607 10723 1778
mp 10360 10724 1778
subst 436 5 618 1778 10725
mp 10028 10621 10726
intro 10727
mp 10031 10615 10728
intro 10729
mp 10609 10614 10730
intro 10731
mp 10612 10613 10732
intro 10733
mp 10595 10596 10734
intro 10735
mp 10541 10542 10736
intro 10737
mp 10486 1778 10738
intro 10739
gen 10740
mp 10362 10397 10741
intro 10742
dne 10743
mp 10190 1778 10744
intro 10745
mp 10192 10330 10746
intro 10747
dne 10748
intro 10749
mp 1390 1778 1778
intro 10751
intro 10752
mp 1392 1778 10753
intro 10754
dne 10755
mp 1390 10750 10756
intro 10757
mp 1386 1778 1778
intro 10759
intro 10760
mp 1392 1778 10761
intro 10762
dne 10763
mp 1386 10758 10764
intro 10765
mp 1393 1778 1778
intro 10767
intro 10768
mp 1395 1778 10769
intro 10770
dne 10771
mp 1393 10766 10772
intro 10773
intro 10279
intro 10775
mp 1395 1778 10776
intro 10777
dne 10778
mp 1382 10774 10779
intro 10780
mp 1396 1778 1778
intro 10782
intro 10783
mp 1398 1778 10784
intro 10785
dne 10786
mp 1396 10781 10787
intro 10788
intro 10278
intro 10790
mp 1398 1778 10791
intro 10792
dne 10793
mp 1339 10789 10794
intro 10795
mp 1399 10796 1778
mp 10190 1778 10797
intro 10798
gen 10799
mp 1401 1778 10800
intro 10801
dne 10802
mp 10101 1778 10803
intro 10804
gen 10805
mp 1404 1778 10806
intro 10807
dne 10808
mp 10046 1778 10809
intro 10810
gen 10811
mp 1407 1778 10812
intro 10813
dne 10814
intro 10815
gen 10816
mp 9683 9965 10817
gen 10818
mp 1410 9654 10819
intro 10820
imp 8060 3656
all 10822
all 10823
imp 10824 8079
imp 10825 89
imp 10826 89
imp 232 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 4294
imp 10836 89
imp 10837 89
all 10838
imp 4412 3730
all 10840
all 10841
imp 10842 4431
imp 10843 89
imp 10844 89
imp 232 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 4351
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 4291 10858
spec 4394 17 4395
spec 10859 5 10860
mp 1268 10861 1778
= 722 17
imp 10863 89
all 10864
imp 10865 89
s 4557
+ 10867 1
= 10868 5
imp 10869 89
all 10870
imp 10871 89
= 817 1108
imp 10873 89
all 10874
imp 10875 89
s 4576
+ 10877 1
= 10878 816
imp 10879 89
all 10880
imp 10881 89
* 17 747
s 10883
= 10868 10884
imp 10885 89
all 10886
imp 10887 89
+ 10884 1
= 10889 5
imp 10890 89
all 10891
imp 10892 89
imp 10893 10872
imp 10888 10894
* 127 780
s 10896
+ 10897 1
= 10898 17
imp 10899 89
all 10900
imp 10901 89
= 10898 5
imp 10903 89
all 10904
imp 10905 89
imp 108 10906
imp 10902 10907
all 10908
s 4349
spec 125 1109 1778
spec 10909 10910 10911
spec 10895 4292 10912
= 6369 815
imp 10914 89
all 10915
imp 10916 89
= 6381 5
imp 10918 89
all 10919
imp 10920 89
= 10868 6
imp 10922 89
all 10923
imp 10924 89
imp 10921 10925
spec 175 1108 1778
spec 10926 4349 10927
= 6381 69
imp 10929 89
all 10930
imp 10931 89
imp 6039 10932
imp 117 10933
= 8324 148
imp 10935 89
all 10936
imp 10937 89
imp 108 10938
imp 3792 10939
all 10940
all 10941
spec 157 5 1778
spec 10942 1 10943
spec 155 569 10944
spec 10934 569 10945
imp 10842 8158
imp 10947 89
imp 10948 89
imp 232 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 4491 2742
all 10958
all 10959
imp 10960 8182
imp 10961 89
imp 10962 89
imp 232 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 4521 121
imp 10971 10972
imp 1626 2791
all 10974
all 10975
imp 10976 8208
imp 10977 89
imp 10978 89
imp 232 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 6188 108
imp 10987 10988
all 10989
imp 969 2838
all 10991
all 10992
imp 10993 1186
imp 10994 89
imp 10995 89
imp 232 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 969 2791
all 11005
all 11006
imp 11007 1004
imp 11008 89
imp 11009 89
imp 232 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 108
imp 11004 11019
all 11020
all 11021
= 2891 569
imp 11023 89
all 11024
imp 11025 89
imp 3689 1186
imp 11027 89
imp 11028 89
imp 232 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 1198
all 11038
all 11039
all 11040
imp 6039 11041
spec 1204 569 1778
spec 11042 252 11043
= 1969 569
imp 11045 89
all 11046
imp 11047 89
= 2891 1233
imp 11049 89
all 11050
imp 11051 89
= 2895 1678
imp 11053 89
all 11054
imp 11055 89
= 1974 5
imp 11057 89
all 11058
imp 11059 89
imp 11060 6039
imp 11056 11061
= 3273 17
imp 11063 89
all 11064
imp 11065 89
= 3273 5
imp 11067 89
all 11068
imp 11069 89
imp 108 11070
imp 11066 11071
all 11072
spec 125 569 1778
spec 11073 846 11074
spec 11062 252 11075
spec 102 569 1778
mp 11052 11076 11077
mp 11048 11078 1778
mp 11026 11044 11079
spec 11022 127 11080
spec 10990 5 11081
spec 10973 1 11082
mp 10957 11083 1778
mp 4442 11084 1778
mp 108 10946 11085
mp 3257 11086 3306
mp 10917 10928 11087
mp 10882 10913 11088
s 4963
+ 11090 1
= 11091 1108
imp 11092 89
all 11093
imp 11094 89
= 817 11090
imp 11096 89
all 11097
imp 11098 89
* 747 17
s 11100
= 10889 11101
imp 11102 89
all 11103
imp 11104 89
+ 11101 1
= 11106 5
imp 11107 89
all 11108
imp 11109 89
imp 11110 10893
imp 11105 11111
* 112 780
s 11113
+ 11114 1
= 11115 17
imp 11116 89
all 11117
imp 11118 89
= 11115 5
imp 11120 89
all 11121
imp 11122 89
imp 108 11123
imp 11119 11124
all 11125
s 4937
spec 125 10910 1778
spec 11126 11127 11128
spec 11112 4292 11129
= 10910 11127
= 816 1
imp 11132 10893
spec 110 10910 1778
spec 11133 11127 11134
+ 51 4349
= 1 11090
= 11090 1
+ 4349 51
+ 815 1
+ 1 815
= 11140 11141
spec 15 4349 1778
spec 11142 51 11143
+ 815 51
= 1 11145
= 11145 1
+ 4349 0
s 11148
+ 815 0
s 11150
= 11151 193
add0 4349
law 11153
refl 11149
law 11155
subst 11152 11148 4349 11154 11156
addS 4349 0
law 11158
subst 11147 11149 10910 11157 11159
refl 11139
law 11161
subst 11146 11139 10910 11160 11162
= 11090 193
refl 11127
law 11165
subst 11164 4937 4349 5022 11166
subst 11138 10910 11139 11163 11167
subst 11138 11139 11136 11144 11168
subst 11137 11127 11136 11169 11166
subst 11132 11139 11136 11144 11163
subst 11132 11136 11127 11170 11171
mp 11131 11135 11172
mp 11099 11130 11173
= 9116 1108
imp 11175 89
all 11176
imp 11177 89
= 11091 4940
imp 11179 89
all 11180
imp 11181 89
* 576 17
= 11106 11183
imp 11184 89
all 11185
imp 11186 89
+ 11183 1
= 11188 5
imp 11189 89
all 11190
imp 11191 89
imp 11192 11110
imp 11187 11193
* 780 112
s 11195
+ 11196 1
= 11197 17
imp 11198 89
all 11199
imp 11200 89
= 11197 5
imp 11202 89
all 11203
imp 11204 89
imp 108 11205
imp 11201 11206
all 11207
spec 125 11127 1778
spec 11208 4960 11209
spec 11194 4292 11210
= 1974 576
imp 11212 89
all 11213
imp 11214 89
= 11106 4963
imp 11216 89
all 11217
imp 11218 89
imp 108 11219
imp 298 11220
imp 11215 11221
= 1865 747
imp 11223 89
all 11224
imp 11225 89
s 3278
+ 11227 1
= 11228 2682
imp 11229 89
all 11230
imp 11231 89
imp 108 11232
imp 298 11233
imp 11226 11234
all 11235
= 1985 112
imp 11237 89
all 11238
imp 11239 89
s 3292
+ 11241 1
= 11242 148
imp 11243 89
all 11244
imp 11245 89
imp 108 11246
imp 298 11247
imp 11240 11248
all 11249
all 11250
spec 1221 569 1778
spec 11251 252 11252
spec 11236 1 11253
spec 11222 1 11254
mp 11048 11255 1778
imp 4521 302
imp 740 2742
all 11258
all 11259
imp 11260 834
imp 11261 89
imp 11262 89
imp 232 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 302
all 11272
= 289 569
imp 11274 89
all 11275
imp 11276 89
spec 1226 252 1778
= 289 1678
imp 11279 89
all 11280
imp 11281 89
imp 11060 302
imp 11282 11283
spec 9287 846 9288
spec 11284 252 11285
= 2 576
imp 11287 89
all 11288
imp 11289 89
spec 9291 569 9292
spec 97 569 1778
mp 11290 11291 11292
mp 1677 11286 11293
mp 11048 11294 1778
mp 11277 11278 11295
spec 11273 127 11296
spec 11257 1 11297
mp 4442 11298 1778
mp 302 11256 11299
spec 92 1 1778
mp 92 11300 11301
mp 11182 11211 11302
= 4940 1
imp 11304 11192
spec 110 4960 1778
spec 11305 4292 11306
mp 5126 11307 4988
mp 11178 11303 11308
mp 11095 11174 11309
mp 10876 11089 11310
subst 10872 4292 17 4566 11311
subst 914 1108 112 4554 11312
intro 11313
mp 4293 11314 7028
intro 11315
mp 4442 11316 7036
intro 11317
mp 4444 11318 1778
mp 1209 1778 11319
intro 11320
gen 11321
mp 4446 4530 11322
intro 11323
dne 11324
intro 11325
mp 10836 1778 7025
intro 11327
dne 11328
mp 4293 11326 11329
intro 11330
mp 10835 1778 1778
intro 11332
intro 11333
mp 10836 1778 11334
intro 11335
dne 11336
mp 10835 11331 11337
intro 11338
mp 10837 11339 1778
mp 10866 1778 11340
intro 11341
gen 11342
mp 10839 10862 11343
intro 11344
dne 11345
intro 11346
intro 11347
intro 11348
gen 11349
gen 11350
gen 11351
gen 11352
gen 11353
mp 1303 10821 11354
intro 11355
imp 965 302
all 11357
imp 1224 11358
all 11359
imp 1150 302
all 11361
ind 1224
imp 4015 1151
spec 1153 5 1778
spec 11364 1 11365
mp 1150 11366 1778
subst 4180 1 51 11367 4200
spec 92 51 1778
subst 302 51 1 11368 11369
intro 11370
gen 11371
mp 11362 11363 11372
= 5 4854
imp 11374 89
imp 8090 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 1295 11380
imp 850 1170
all 11382
all 11383
imp 11384 954
imp 11385 89
imp 11386 89
imp 232 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 969 3656
all 11396
all 11397
imp 11398 1004
imp 11399 89
imp 11400 89
imp 232 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 8109
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11395 11414
all 11415
spec 1026 17 1778
spec 11416 5 11417
spec 11381 1 11418
mp 965 11419 1778
mp 1017 1778 1778
intro 11421
intro 11422
mp 1019 1778 11423
intro 11424
dne 11425
subst 1430 5 1016 11426 4170
spec 309 1 1778
spec 308 112 11428
imp 8090 302
spec 11430 1 1778
mp 1015 1778 1778
intro 11432
intro 11433
mp 1019 1778 11434
intro 11435
dne 11436
mp 1015 11431 11437
mp 302 11429 11438
mp 417 11439 1778
subst 302 1016 5 11427 11440
mp 298 1778 11441
intro 11442
gen 11443
mp 1022 11420 11444
intro 11445
dne 11446
intro 11447
gen 11448
intro 11449
gen 11450
mp 11360 11373 11451
intro 11452
gen 11453
mp 1227 11356 11454
intro 11455
* 618 17
+ 11457 1
= 11458 148
imp 11459 89
all 11460
imp 11461 89
= 1211 11457
imp 11463 89
all 11464
imp 11465 89
s 8289
+ 11467 1
* 620 112
= 11468 11469
imp 11470 89
all 11471
imp 11472 89
+ 11469 1
= 11474 5
imp 11475 89
all 11476
imp 11477 89
= 11468 5
imp 11479 89
all 11480
imp 11481 89
imp 11478 11482
imp 11473 11483
s 5005
+ 11485 1
= 11486 17
imp 11487 89
all 11488
imp 11489 89
= 11486 5
imp 11491 89
all 11492
imp 11493 89
imp 108 11494
imp 11490 11495
all 11496
s 148
spec 125 11498 1778
spec 11497 1080 11499
spec 11484 70 11500
+ 146 51
+ 11502 1
= 11503 11457
imp 11504 89
all 11505
imp 11506 89
= 1211 11502
imp 11508 89
all 11509
imp 11510 89
+ 8289 51
= 11468 11512
imp 11513 89
all 11514
imp 11515 89
+ 11512 1
= 11517 5
imp 11518 89
all 11519
imp 11520 89
imp 11521 11482
imp 11516 11522
+ 148 51
spec 11497 11524 11499
spec 11523 1080 11525
= 11498 11524
= 1210 1
imp 11528 11482
spec 110 11498 1778
spec 11529 11524 11530
+ 51 7651
= 1 11502
= 11502 1
+ 7651 51
+ 1 7786
= 7788 11536
spec 15 7651 1778
spec 11537 51 11538
+ 1 51
= 11502 11540
= 3360 4854
spec 66 112 1778
spec 11542 5 11543
refl 11524
law 11545
subst 11541 148 7651 11544 11546
subst 11534 11535 11532 11539 11547
subst 11533 11524 11532 11548 11546
s 7651
+ 7786 51
= 1 11551
= 11551 1
+ 7651 0
s 11554
+ 7786 0
s 11556
= 11557 193
add0 7651
law 11559
refl 11555
law 11561
subst 11558 11554 7651 11560 11562
addS 7651 0
law 11564
subst 11553 11555 11550 11563 11565
refl 11535
law 11567
subst 11552 11535 11550 11566 11568
= 1210 193
refl 11498
law 11571
subst 11570 148 7651 11544 11572
subst 11528 11550 11535 11569 11573
subst 11528 11535 11532 11539 11574
subst 11528 11532 11524 11549 11575
mp 11527 11531 11576
mp 11511 11526 11577
+ 146 17
+ 11579 1
= 11580 11457
imp 11581 89
all 11582
imp 11583 89
= 11503 11579
imp 11585 89
all 11586
imp 11587 89
+ 8289 112
= 11517 11589
imp 11590 89
all 11591
imp 11592 89
+ 11589 1
= 11594 5
imp 11595 89
all 11596
imp 11597 89
imp 11598 11521
imp 11593 11599
+ 5005 51
+ 11601 1
= 11602 17
imp 11603 89
all 11604
imp 11605 89
= 11602 5
imp 11607 89
all 11608
imp 11609 89
imp 108 11610
imp 11606 11611
all 11612
+ 148 5
spec 125 11524 1778
spec 11613 11614 11615
spec 11600 1080 11616
= 147 146
imp 11618 89
all 11619
imp 11620 89
= 8290 8289
imp 11622 89
all 11623
imp 11624 89
+ 8289 5
= 11517 11626
imp 11627 89
all 11628
imp 11629 89
imp 302 11630
imp 11625 11631
+ 5005 1
= 11633 5005
imp 11634 89
all 11635
imp 11636 89
+ 5005 17
+ 11638 1
+ 5005 5
= 11639 11640
imp 11641 89
all 11642
imp 11643 89
imp 108 11644
imp 11637 11645
all 11646
+ 1685 1
= 11648 112
imp 11649 89
all 11650
imp 11651 89
+ 1685 17
+ 11653 1
= 11654 135
imp 11655 89
all 11656
imp 11657 89
imp 108 11658
imp 11652 11659
all 11660
all 11661
spec 144 148 1778
spec 11662 148 11663
spec 11647 51 11664
spec 11632 5 11665
spec 92 148 1778
mp 11621 11666 11667
mp 298 11668 1778
mp 11588 11617 11669
= 11614 1080
= 11579 1
imp 11672 11598
spec 110 11614 1778
spec 11673 1080 11674
+ 5 7651
= 1 11457
= 11457 1
+ 51 112
* 11679 5
* 5115 17
= 11681 1
+ 218 148
+ 3375 146
= 11684 1
+ 5 148
+ 17 146
= 11687 25
refl 11686
law 11689
subst 11688 148 7651 11544 11690
+ 1 146
= 11684 11692
refl 11683
law 11694
subst 11693 218 5 7218 11695
subst 11685 11686 11676 11691 11696
= 5116 5119
spec 3402 112 3403
spec 11698 5 11699
subst 11682 11683 11676 11697 11700
= 11457 7146
+ 112 51
= 128 9438
spec 15 112 1778
spec 11704 51 11705
= 1 5147
= 5147 1
s 4222
= 5155 193
refl 11709
law 11711
subst 11710 4222 112 4224 11712
addS 112 0
law 11714
subst 11708 11709 356 11713 11715
refl 11703
law 11717
subst 11707 11703 356 11716 11718
subst 8529 11703 11679 11706 11719
refl 1080
law 11721
subst 11702 356 11679 11720 11722
subst 11678 11680 11676 11701 11723
subst 11677 1080 11676 11724 11722
+ 7651 5
spec 11537 5 11538
= 11579 42
refl 11614
law 11729
subst 11728 148 7651 11544 11730
subst 11672 11726 11676 11727 11731
subst 11672 11676 1080 11725 11732
mp 11671 11675 11733
mp 11584 11670 11734
mp 11507 11578 11735
mp 11466 11501 11736
= 11474 1463
imp 11738 89
all 11739
imp 11740 89
imp 121 11741
imp 1232 11742
= 6221 5120
imp 11744 89
all 11745
imp 11746 89
imp 108 11747
imp 8806 11748
all 11749
= 1684 148
imp 11751 89
all 11752
imp 11753 89
imp 108 11754
imp 8819 11755
all 11756
all 11757
spec 157 356 1778
spec 11758 17 11759
spec 11750 5 11760
spec 11743 1 11761
mp 1209 11762 1778
mp 108 11763 1778
mp 11462 11737 11764
intro 11765
intro 11766
intro 11767
gen 11768
gen 11769
gen 11770
gen 11771
mp 1222 11456 11772
intro 11773
imp 1295 108
imp 1268 11775
all 11776
all 11777
imp 1201 11778
all 11779
imp 4183 8032
imp 11781 89
imp 11782 89
imp 232 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 4015 108
imp 11791 11792
all 11793
all 11794
ind 1201
spec 10617 1 10618
imp 236 1170
all 11798
all 11799
imp 11800 1139
imp 11801 89
imp 11802 89
imp 232 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 1151
spec 1153 112 1778
spec 11812 5 11813
mp 11791 11814 1778
subst 1430 5 51 11815 4170
= 51 1
refl 51
law 11818
subst 11817 51 1 4201 11819
subst 4180 51 5 11816 11820
mp 104 11797 11821
intro 11822
intro 11823
gen 11824
gen 11825
mp 11795 11796 11826
= 6369 112
imp 11828 89
all 11829
imp 11830 89
= 128 4576
imp 11832 89
all 11833
imp 11834 89
= 3788 4557
imp 11836 89
all 11837
imp 11838 89
imp 10921 10287
imp 11839 11840
= 2927 17
imp 11842 89
all 11843
imp 11844 89
imp 108 9322
imp 11845 11846
all 11847
spec 125 112 1778
spec 11848 1108 11849
spec 11841 17 11850
= 112 1108
imp 8142 10287
spec 110 112 1778
spec 11853 1108 11854
mp 11852 11855 1778
mp 11835 11851 11856
+ 1108 1
= 11858 112
imp 11859 89
all 11860
imp 11861 89
= 6369 1108
imp 11863 89
all 11864
imp 11865 89
= 6381 4576
imp 11867 89
all 11868
imp 11869 89
= 6369 5
imp 11871 89
all 11872
imp 11873 89
imp 11874 10921
imp 11870 11875
+ 10896 1
= 11877 17
imp 11878 89
all 11879
imp 11880 89
= 11877 5
imp 11882 89
all 11883
imp 11884 89
imp 108 11885
imp 11881 11886
all 11887
spec 125 1108 1778
spec 11888 4292 11889
spec 11876 17 11890
spec 10934 252 10945
spec 10990 5 1778
spec 10973 1 11893
mp 10957 11894 1778
mp 4442 11895 1778
mp 108 11892 11896
mp 11026 11897 1778
mp 11866 11891 11898
= 4292 17
= 1108 1
imp 11901 11874
spec 110 4292 1778
spec 11902 17 11903
mp 11900 11904 4566
mp 11862 11899 11905
mp 11831 11857 11906
intro 11907
mp 4293 11908 7028
intro 11909
mp 4442 11910 7036
intro 11911
mp 4444 11912 1778
mp 132 1778 11913
intro 11914
gen 11915
mp 4446 4530 11916
intro 11917
dne 11918
intro 11919
mp 4293 11920 11329
intro 11921
mp 10835 11922 11337
intro 11923
mp 10837 11924 1778
mp 117 1778 11925
intro 11926
gen 11927
mp 10839 10862 11928
intro 11929
dne 11930
intro 11931
intro 11932
gen 11933
gen 11934
intro 11935
gen 11936
mp 11780 11827 11937
intro 11938
gen 11939
gen 11940
mp 1205 11774 11941
intro 11942
= 5 51
= 17 51
s 3375
= 619 11946
imp 11947 89
all 11948
imp 11949 89
* 1 11946
+ 11951 127
= 112 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11950 11957
imp 11958 89
= 7 11946
imp 11960 89
all 11961
imp 11962 89
+ 11951 5
= 112 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 9075
imp 11959 11972
s 3377
= 169 11974
imp 11975 89
all 11976
imp 11977 89
* 1 11974
+ 11979 17
= 127 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11978 11985
imp 11986 89
= 7 11974
imp 11988 89
all 11989
imp 11990 89
+ 11979 5
= 127 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11991 11997
imp 11998 89
imp 11999 104
imp 11987 12000
all 12001
= 569 519
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 517 12007
imp 12008 89
= 569 674
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 673 12014
imp 12015 89
imp 12016 104
imp 12009 12017
all 12018
all 12019
all 12020
spec 687 5 1778
spec 12021 1 12022
spec 685 0 12023
spec 12002 17 12024
spec 11973 51 12025
mp 1138 12026 1778
mp 232 12027 1778
intro 12028
mp 1138 1778 1778
intro 12030
intro 12031
mp 1140 1778 12032
intro 12033
dne 12034
mp 1138 12029 12035
intro 12036
mp 1126 1778 1778
intro 12038
intro 12039
mp 1140 1778 12040
intro 12041
dne 12042
mp 1126 12037 12043
intro 12044
mp 1141 1778 1778
intro 12046
intro 12047
mp 1143 1778 12048
intro 12049
dne 12050
mp 1141 12045 12051
intro 12052
mp 232 1778 1778
intro 12054
intro 12055
mp 1143 1778 12056
intro 12057
dne 12058
mp 232 12053 12059
intro 12060
mp 1144 12061 1778
mp 11945 1778 12062
intro 12063
gen 12064
mp 1146 1778 12065
intro 12066
dne 12067
mp 11944 1778 12068
intro 12069
gen 12070
mp 1149 1778 12071
intro 12072
dne 12073
intro 12074
gen 12075
gen 12076
mp 1154 11943 12077
intro 12078
imp 1106 9889
all 12080
imp 236 1076
all 12082
all 12083
imp 12084 276
imp 12085 89
imp 12086 89
imp 232 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
ind 1106
spec 287 51 1778
mp 12095 12096 12097
* 51 51
spec 56 51 1778
imp 740 1076
all 12101
all 12102
imp 12103 834
imp 12104 89
imp 12105 89
imp 232 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
s 4240
+ 12115 1
= 12116 859
imp 12117 89
all 12118
imp 12119 89
+ 864 4240
= 17 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12120 12126
imp 12127 89
imp 12128 89
imp 9801 12129
imp 12130 89
imp 12131 89
imp 232 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12114 12140
all 12141
spec 887 51 1778
spec 12142 1 12143
spec 12141 51 12144
mp 1106 12145 1778
subst 9812 12099 51 12100 12146
intro 12147
gen 12148
mp 12081 12098 12149
mp 1107 12079 12150
intro 12151
imp 969 1043
all 12153
all 12154
imp 12155 1004
imp 12156 89
imp 12157 89
imp 232 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
* 1 0
= 5 12167
imp 12168 89
imp 12166 12169
imp 12170 89
imp 12171 89
all 12172
imp 8060 1043
all 12174
all 12175
imp 12176 8079
imp 12177 89
imp 12178 89
imp 232 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 12169
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 9935 12192
imp 12173 89
imp 1057 12194
all 12195
spec 1026 0 1778
spec 12196 5 12197
spec 12193 1 12198
mp 1057 12199 1778
mul0 1
law 12201
subst 1470 12167 0 12202 1778
intro 12203
mp 12168 1778 1778
intro 12205
intro 12206
mp 12170 1778 12207
intro 12208
dne 12209
mp 12168 12204 12210
intro 12211
mp 12166 1778 1778
intro 12213
intro 12214
mp 12170 1778 12215
intro 12216
dne 12217
mp 12166 12212 12218
intro 12219
mp 12171 12220 1778
mp 909 1778 12221
intro 12222
gen 12223
mp 12173 12200 12224
intro 12225
dne 12226
intro 12227
gen 12228
gen 12229
mp 1060 12152 12230
intro 12231
imp 8096 89
= 112 4292
imp 12234 89
imp 4442 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
* 620 17
s 12241
= 7 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 5
= 112 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 89
all 12256
= 252 244
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 242 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
all 12267
spec 393 5 1778
spec 12268 1 12269
spec 391 112 12270
= 127 4349
imp 12272 89
imp 4521 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
spec 12276 1 1778
= 127 225
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 223 12284
imp 12285 89
= 569 244
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 242 12291
imp 12292 89
= 569 1162
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 1161 12298
imp 12299 89
imp 12293 12300
imp 8060 12301
all 12302
all 12303
= 169 8065
imp 12305 89
all 12306
imp 12307 89
+ 8070 17
= 127 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
imp 12304 12317
imp 12318 89
imp 12319 89
imp 12286 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
spec 4440 17 1778
= 217 11946
imp 12327 89
all 12328
imp 12329 89
+ 11951 51
= 112 12331
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 12330 12336
imp 12337 89
* 256 127
s 12339
= 972 12340
imp 12341 89
all 12342
imp 12343 89
* 1 12340
+ 12345 970
= 252 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12344 12351
imp 12352 89
imp 804 12353
imp 969 12354
all 12355
all 12356
imp 12357 12256
imp 12358 89
imp 12359 89
imp 12338 12360
imp 12361 89
spec 12323 5 1778
mp 12338 1778 1778
= 722 1678
imp 12365 89
all 12366
imp 12367 89
= 7 441
imp 12369 89
all 12370
imp 12371 89
* 1 441
+ 12373 5
= 569 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
s 3960
= 1157 12382
imp 12383 89
all 12384
imp 12385 89
* 1 12382
+ 12387 1155
= 569 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12386 12393
imp 12394 89
imp 12381 12395
imp 12368 12396
* 256 569
s 12398
= 3643 12399
imp 12400 89
all 12401
imp 12402 89
* 1 12399
+ 12404 3641
= 576 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12403 12410
imp 12411 89
imp 585 12412
imp 1308 12413
all 12414
spec 12415 5 1778
spec 12397 1 12416
imp 6039 8462
imp 9131 12418
= 619 17
imp 12420 89
all 12421
imp 12422 89
imp 108 1390
imp 12423 12424
all 12425
spec 125 6 1778
spec 12426 569 12427
spec 12419 846 12428
mp 969 12429 1778
mp 11052 12430 11077
mp 1237 12417 12431
mp 804 12432 1778
intro 12433
intro 12434
gen 12435
gen 12436
mp 12357 1778 12437
mp 12255 12438 1778
intro 12439
mp 12359 12364 12440
intro 12441
mp 12362 12363 12442
intro 12443
mp 12325 12326 12444
intro 12445
mp 4442 1778 12446
* 1241 17
s 12448
= 1110 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 1108
= 112 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
= 619 12449
imp 12463 89
all 12464
imp 12465 89
+ 12454 127
= 112 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12466 12472
imp 12473 89
* 4264 112
s 12475
= 1228 12476
imp 12477 89
all 12478
imp 12479 89
* 1 12476
+ 12481 252
= 127 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12480 12487
imp 12488 89
= 7 12476
imp 12490 89
all 12491
imp 12492 89
+ 12481 5
= 127 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12493 12499
imp 12500 89
imp 12501 8142
imp 12489 12502
* 1312 127
s 12504
= 169 12505
imp 12506 89
all 12507
imp 12508 89
* 1 12505
+ 12510 17
= 252 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
= 7 12505
imp 12519 89
all 12520
imp 12521 89
+ 12510 5
= 252 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
imp 12530 104
imp 12518 12531
all 12532
= 169 441
imp 12534 89
all 12535
imp 12536 89
+ 12373 17
= 569 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12381 104
imp 12545 12546
all 12547
all 12548
= 576 519
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 517 12554
imp 12555 89
= 576 674
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 673 12561
imp 12562 89
imp 12563 104
imp 12556 12564
all 12565
all 12566
all 12567
spec 687 17 1778
spec 12568 5 12569
spec 12549 618 12570
spec 12533 112 12571
spec 12503 4292 12572
mp 12474 12573 1778
= 1228 620
imp 12575 89
all 12576
imp 12577 89
= 1630 846
imp 12579 89
all 12580
imp 12581 89
* 846 112
s 12583
= 7 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 5
= 127 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
= 817 12476
imp 12598 89
all 12599
imp 12600 89
+ 12481 815
= 127 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
imp 12597 12609
imp 12582 12610
imp 1237 12354
all 12612
spec 12613 127 1778
spec 12611 1 12614
spec 92 618 1778
mp 12578 12615 12616
mp 12255 12617 1778
mp 12462 12574 12618
mp 12234 12447 12619
intro 12620
mp 12237 12279 12621
intro 12622
mp 12278 1778 12623
intro 12624
gen 12625
mp 12257 12271 12626
intro 12627
dne 12628
intro 12629
mp 953 1778 1778
intro 12631
intro 12632
mp 955 1778 12633
intro 12634
dne 12635
mp 953 12630 12636
intro 12637
mp 853 1778 1778
intro 12639
intro 12640
mp 955 1778 12641
intro 12642
dne 12643
mp 853 12638 12644
intro 12645
mp 956 1778 1778
intro 12647
intro 12648
mp 958 1778 12649
intro 12650
dne 12651
mp 956 12646 12652
intro 12653
mp 958 1778 12056
intro 12655
dne 12656
mp 232 12654 12657
intro 12658
mp 959 12659 1778
mp 12240 1778 12660
intro 12661
gen 12662
mp 961 1778 12663
intro 12664
dne 12665
mp 12233 1778 12666
intro 12667
gen 12668
mp 964 1778 12669
intro 12670
dne 12671
intro 12672
gen 12673
gen 12674
gen 12675
mp 1027 12232 12676
intro 12677
imp 908 191
imp 914 1525
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 550 12684
imp 12685 89
imp 12679 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 8360 89
all 12692
imp 12693 89
spec 12692 5 1778
imp 919 8875
imp 1468 8906
all 12697
imp 8367 8934
all 12699
all 12700
spec 930 112 1778
spec 12701 17 12702
spec 12698 5 12703
spec 12696 1 12704
mp 898 12705 1778
mp 926 12695 12706
intro 12707
mp 12694 1778 12708
intro 12709
gen 12710
mp 900 1778 12711
intro 12712
dne 12713
mp 12691 1778 12714
intro 12715
gen 12716
mp 903 9547 12717
intro 12718
dne 12719
mp 939 1778 12720
intro 12721
= 0 0
imp 191 12723
+ 1028 1
= 12725 17
imp 12726 89
imp 436 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 302 12732
imp 12733 89
imp 12724 12734
imp 12735 89
spec 937 0 1778
intro 9004
mp 12724 1778 12738
mp 12733 12739 9605
intro 12740
mp 12736 12737 12741
intro 12742
mp 939 1778 12743
intro 12744
mp 192 12722 12745
intro 12746
dne 12747
gen 12748
gen 12749
mp 941 12678 12750
intro 12751
mp 910 1778 9637
spec 920 1 1778
mp 898 12754 1778
intro 12755
intro 12756
mp 923 12753 12757
intro 12758
intro 12759
gen 12760
gen 12761
gen 12762
gen 12763
mp 931 12752 12764
intro 12765
spec 395 1 1778
mp 302 12767 1778
imp 12684 89
all 12769
imp 12770 89
= 894 252
imp 12772 89
imp 480 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
subst 1430 5 193 1778 4170
= 7 168
imp 12783 89
all 12784
imp 12785 89
+ 9347 5
= 12787 127
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12786 12792
imp 12793 89
imp 12794 89
all 12795
spec 373 1 1778
spec 372 17 12797
= 7 618
imp 12799 89
all 12800
imp 12801 89
+ 1080 1
= 12803 252
imp 12804 89
imp 12802 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
= 7 620
imp 12814 89
all 12815
imp 12816 89
+ 625 1
= 12818 569
imp 12819 89
imp 12817 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
spec 12826 1 1778
imp 643 12789
imp 12830 89
spec 12808 5 1778
mp 643 1778 1778
mp 12788 12833 1778
intro 12834
mp 12831 12832 12835
intro 12836
mp 12810 12829 12837
intro 12838
mp 12828 1778 12839
intro 12840
gen 12841
mp 12790 1778 12842
intro 12843
dne 12844
intro 12845
mp 12791 1778 1778
intro 12847
intro 12848
mp 12793 1778 12849
intro 12850
dne 12851
mp 12791 12846 12852
intro 12853
mp 12786 1778 1778
intro 12855
intro 12856
mp 12793 1778 12857
intro 12858
dne 12859
mp 12786 12854 12860
intro 12861
mp 12794 12862 1778
mp 12813 1778 12863
intro 12864
gen 12865
mp 12796 12798 12866
intro 12867
dne 12868
subst 12781 193 5 12782 12869
mp 12771 1778 12870
intro 12871
gen 12872
mp 196 12768 12873
intro 12874
dne 12875
intro 12876
gen 12877
gen 12878
mp 907 12766 12879
intro 12880
imp 965 89
all 12882
imp 12883 89
imp 891 12884
all 12885
imp 1150 89
all 12887
imp 12888 89
ind 891
spec 12887 51 1778
mp 287 12891 7997
intro 12892
mp 12889 12890 12893
imp 1295 89
all 12895
imp 12896 89
spec 12895 7146 1778
* 112 569
s 12899
+ 12900 1
= 12901 1243
imp 12902 89
all 12903
imp 12904 89
+ 1248 12899
= 17 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12905 12911
imp 12912 89
imp 12913 89
imp 1271 12914
imp 12915 89
imp 12916 89
imp 232 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 1015 12925
imp 740 1170
all 12927
all 12928
imp 12929 834
imp 12930 89
imp 12931 89
imp 232 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
s 3329
+ 12941 1
= 12942 859
imp 12943 89
all 12944
imp 12945 89
+ 864 3329
= 17 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 12946 12952
imp 12953 89
imp 12954 89
imp 11384 12955
imp 12956 89
imp 12957 89
imp 232 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12940 12966
all 12967
spec 887 17 1778
spec 12968 5 12969
spec 12926 1 12970
mp 845 12971 1778
mp 884 12898 12972
intro 12973
mp 12897 1778 12974
intro 12975
gen 12976
mp 890 1778 12977
intro 12978
dne 12979
intro 12980
gen 12981
mp 12886 12894 12982
gen 12983
mp 893 12881 12984
intro 12985
s 4924
+ 12987 1
= 12988 1243
imp 12989 89
all 12990
imp 12991 89
+ 1248 4924
= 17 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12992 12998
imp 12999 89
imp 13000 89
imp 1271 13001
imp 13002 89
imp 13003 89
imp 232 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
s 4927
+ 13013 1
= 13014 4266
imp 13015 89
all 13016
imp 13017 89
+ 4271 4927
= 17 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13018 13024
imp 13025 89
imp 13026 89
imp 4449 13027
imp 13028 89
imp 13029 89
imp 232 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
= 7 438
imp 13039 89
all 13040
imp 13041 89
* 1 438
+ 13043 5
= 569 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13042 13049
imp 13050 89
imp 13051 251
imp 4260 13052
all 13053
all 13054
imp 13055 89
imp 13026 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 585 251
imp 1308 13064
all 13065
all 13066
imp 13067 89
imp 1370 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
= 780 749
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 746 13081
imp 13082 89
imp 13083 251
imp 740 13084
all 13085
all 13086
imp 13087 89
imp 736 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
all 13096
all 13097
spec 772 5 1778
spec 13098 1 13099
spec 770 356 13100
spec 13076 7786 13101
s 5324
+ 13103 1
= 13104 1314
imp 13105 89
all 13106
imp 13107 89
+ 1319 5324
= 17 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
imp 13116 89
imp 4476 13117
imp 13118 89
imp 13119 89
imp 232 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 6095 3730
all 13129
all 13130
s 2872
+ 13132 1
= 13133 6100
imp 13134 89
all 13135
imp 13136 89
+ 6105 2872
= 17 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13137 13143
imp 13144 89
imp 13145 89
imp 13131 13146
imp 13147 89
imp 13148 89
imp 232 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
= 112 225
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 223 13162
imp 13163 89
= 252 3648
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 3647 13169
imp 13170 89
imp 12264 13171
imp 1308 13172
all 13173
all 13174
= 112 13109
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13108 13180
imp 13181 89
imp 13182 89
imp 13175 13183
imp 13184 89
imp 13185 89
imp 13164 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
spec 13155 5 1778
spec 13189 1 1778
= 217 11974
imp 13194 89
all 13195
imp 13196 89
+ 11979 51
= 127 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13197 13203
imp 13204 89
= 289 846
imp 13206 89
all 13207
imp 13208 89
s 4016
= 7 13210
imp 13211 89
all 13212
imp 13213 89
* 1 13210
+ 13215 5
= 252 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13214 13221
imp 13222 89
imp 13223 11971
imp 1677 13224
spec 13054 0 1778
spec 13225 51 13226
spec 293 252 1778
mp 13209 13227 13228
mp 13205 13229 1778
mp 232 1778 13230
= 5 576
imp 13232 89
* 256 252
s 13234
= 1157 13235
imp 13236 89
all 13237
imp 13238 89
* 1 13235
+ 13240 1155
= 569 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13239 13246
imp 13247 89
+ 256 1
= 13249 1678
imp 13250 89
all 13251
imp 13252 89
+ 3959 1
= 13254 1304
imp 13255 89
all 13256
imp 13257 89
* 3959 569
s 13259
= 7 13260
imp 13261 89
all 13262
imp 13263 89
* 1 13260
+ 13265 5
= 576 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13264 13271
imp 13272 89
* 3959 127
s 13274
= 7 13275
imp 13276 89
all 13277
imp 13278 89
* 1 13275
+ 13280 5
= 252 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13279 13286
imp 13287 89
imp 13273 13288
imp 13258 13289
imp 756 13051
imp 6095 13291
all 13292
spec 13293 6 1778
spec 13290 3078 13294
= 13254 6
imp 13296 89
all 13297
imp 13298 89
imp 8462 13299
spec 175 6 1778
spec 13300 576 13301
mp 8060 13302 1778
mp 13253 13295 13303
s 3701
= 7 13305
imp 13306 89
all 13307
imp 13308 89
* 1 13305
+ 13310 5
= 576 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13309 13316
imp 13317 89
= 3643 13260
imp 13319 89
all 13320
imp 13321 89
+ 13265 3641
= 576 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 13322 13328
imp 13329 89
imp 13318 13330
imp 9152 13331
* 256 576
s 13333
= 3717 13334
imp 13335 89
all 13336
imp 13337 89
* 1 13334
+ 13339 3715
= 747 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13338 13345
imp 13346 89
imp 756 13347
imp 4491 13348
all 13349
spec 13350 5 1778
spec 13332 1 13351
mp 8060 13352 1778
all 13293
imp 1702 790
all 13355
all 13356
= 722 1304
imp 13358 89
all 13359
imp 13360 89
imp 681 13318
imp 13361 13362
imp 13357 13363
* 168 780
s 13365
= 7 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 5
= 1983 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
imp 13379 756
imp 10105 13380
all 13381
all 13382
imp 13051 756
imp 6095 13384
imp 13383 13385
all 13386
* 168 1983
s 13388
= 7 13389
imp 13390 89
all 13391
imp 13392 89
* 1 13389
+ 13394 5
= 1622 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13393 13400
imp 13401 89
imp 13402 789
imp 568 13403
all 13404
all 13405
imp 585 789
imp 797 13407
imp 13406 13408
all 13409
all 13410
* 168 1622
s 13412
= 7 13413
imp 13414 89
all 13415
imp 13416 89
* 1 13413
+ 13418 5
= 1804 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13417 13424
imp 13425 89
= 1983 578
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 575 13431
imp 13432 89
imp 13426 13433
imp 568 13434
all 13435
all 13436
= 747 700
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 698 13442
imp 13443 89
imp 13444 13379
imp 797 13445
imp 13437 13446
all 13447
all 13448
all 13449
* 168 1804
s 13451
= 7 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 5
= 1896 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 13465 585
imp 568 13466
all 13467
all 13468
imp 804 13402
imp 797 13470
imp 13469 13471
all 13472
all 13473
all 13474
all 13475
= 1795 782
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 779 13481
imp 13482 89
imp 13483 585
imp 568 13484
all 13485
all 13486
= 1804 578
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 575 13492
imp 13493 89
imp 804 13494
imp 797 13495
imp 13487 13496
all 13497
all 13498
all 13499
all 13500
all 13501
spec 813 252 1778
spec 13502 127 13503
spec 13476 112 13504
spec 13450 17 13505
spec 13411 1233 13506
spec 13387 5 13507
spec 13364 1 13508
mp 13354 13509 1778
mp 4260 13510 1778
mp 251 13511 1778
mp 13051 13353 13512
mp 13248 13304 13513
intro 13514
= 25 747
imp 13516 89
all 13517
imp 13518 89
imp 1471 8462
imp 121 13520
spec 210 5 1778
spec 13521 576 13522
= 722 6
imp 13524 89
all 13525
imp 13526 89
imp 13527 121
spec 325 5 1778
spec 13528 576 13529
mp 4260 13530 1778
mp 13519 13523 13531
mp 13233 13532 1778
mp 8060 13515 13533
mp 1169 1778 13534
intro 13535
* 17 1983
s 13537
+ 13538 1
s 6
* 13540 127
s 13541
= 13539 13542
imp 13543 89
all 13544
imp 13545 89
* 1 13542
+ 13547 13537
= 252 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13546 13553
imp 13554 89
subst 1430 5 576 1778 4170
* 1722 127
s 13557
= 3643 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 3641
= 252 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
* 1678 112
s 13572
= 7 13573
imp 13574 89
all 13575
imp 13576 89
* 1 13573
+ 13578 5
= 127 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
= 1969 13573
imp 13587 89
all 13588
imp 13589 89
+ 13578 576
= 127 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
* 1304 127
s 13599
= 1974 13600
imp 13601 89
all 13602
imp 13603 89
* 1 13600
+ 13605 747
= 252 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
= 7 13600
imp 13614 89
all 13615
imp 13616 89
+ 13605 5
= 252 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
imp 13625 9448
imp 13613 13626
s 2307
= 169 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 17
= 569 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
= 7 13628
imp 13642 89
all 13643
imp 13644 89
+ 13633 5
= 569 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13645 13651
imp 13652 89
imp 13653 104
imp 13641 13654
all 13655
= 169 13305
imp 13657 89
all 13658
imp 13659 89
+ 13310 17
= 576 13661
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13660 13666
imp 13667 89
imp 13318 104
imp 13668 13669
all 13670
all 13671
= 747 519
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 517 13677
imp 13678 89
= 747 674
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 673 13684
imp 13685 89
imp 13686 104
imp 13679 13687
all 13688
all 13689
all 13690
spec 687 112 1778
spec 13691 17 13692
spec 13672 576 13693
spec 13656 569 13694
spec 13627 1 13695
* 1678 252
s 13697
= 1969 13698
imp 13699 89
all 13700
imp 13701 89
* 1 13698
+ 13703 576
= 569 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13702 13709
imp 13710 89
= 1974 1678
imp 13712 89
all 13713
imp 13714 89
= 1865 1304
imp 13716 89
all 13717
imp 13718 89
* 1304 569
s 13720
= 7 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 5
= 576 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
imp 13734 13625
imp 13719 13735
spec 13293 576 1778
spec 13736 569 13737
spec 92 1233 1778
mp 13715 13738 13739
mp 13711 13740 1778
mp 13598 13696 13741
= 169 482
imp 13743 89
all 13744
imp 13745 89
* 1 482
+ 13747 17
= 252 13748
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13746 13753
imp 13754 89
subst 13755 5 576 1778 1778
mp 13586 13742 13756
subst 13571 569 1 13757 1778
subst 13555 576 5 13556 13758
mp 1169 1778 13759
intro 13760
mp 13233 13536 13761
intro 13762
dne 13763
intro 13764
intro 13765
gen 13766
gen 13767
mp 4449 1778 13768
mp 13026 13769 1778
intro 13770
mp 13029 13231 13771
intro 13772
mp 13032 13193 13773
intro 13774
mp 13191 13192 13775
intro 13776
intro 13777
mp 13055 1778 1778
intro 13779
intro 13780
mp 13057 1778 13781
intro 13782
dne 13783
mp 13055 13778 13784
intro 13785
mp 13026 1778 1778
intro 13787
intro 13788
mp 13057 1778 13789
intro 13790
dne 13791
mp 13026 13786 13792
intro 13793
mp 13058 13794 1778
mp 13157 1778 13795
intro 13796
gen 13797
mp 13060 1778 13798
intro 13799
dne 13800
mp 13128 1778 13801
intro 13802
gen 13803
mp 13063 13102 13804
intro 13805
dne 13806
intro 13807
mp 736 1778 1778
intro 13809
intro 13810
mp 835 1778 13811
intro 13812
dne 13813
mp 736 13808 13814
intro 13815
mp 833 1778 1778
intro 13817
intro 13818
mp 835 1778 13819
intro 13820
dne 13821
mp 833 13816 13822
intro 13823
mp 836 1778 1778
intro 13825
intro 13826
mp 838 1778 13827
intro 13828
dne 13829
mp 836 13824 13830
intro 13831
mp 838 1778 12056
intro 13833
dne 13834
mp 232 13832 13835
intro 13836
mp 839 13837 1778
mp 13038 1778 13838
intro 13839
gen 13840
mp 841 1778 13841
intro 13842
dne 13843
mp 13012 1778 13844
intro 13845
gen 13846
mp 844 1778 13847
intro 13848
dne 13849
intro 13850
gen 13851
gen 13852
gen 13853
mp 888 12986 13854
intro 13855
s 3745
= 7 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 5
= 747 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13870 89
all 13871
imp 789 89
all 13873
imp 13874 89
= 1983 244
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 242 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
all 13885
spec 393 569 1778
spec 13886 252 13887
spec 13875 5 13888
= 169 13857
imp 13890 89
all 13891
imp 13892 89
+ 13862 17
= 747 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
* 618 747
s 13902
= 7 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 5
= 780 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
s 4600
= 169 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 17
= 576 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
= 7 13917
imp 13931 89
all 13932
imp 13933 89
+ 13922 5
= 576 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13934 13940
imp 13941 89
imp 13942 104
imp 13930 13943
s 4568
= 169 13945
imp 13946 89
all 13947
imp 13948 89
* 1 13945
+ 13950 17
= 747 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13949 13956
imp 13957 89
= 7 13945
imp 13959 89
all 13960
imp 13961 89
+ 13950 5
= 747 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13962 13968
imp 13969 89
imp 13970 104
imp 13958 13971
all 13972
* 356 747
s 13974
= 169 13975
imp 13976 89
all 13977
imp 13978 89
* 1 13975
+ 13980 17
= 780 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 13979 13986
imp 13987 89
= 7 13975
imp 13989 89
all 13990
imp 13991 89
+ 13980 5
= 780 13993
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 13992 13998
imp 13999 89
imp 14000 104
imp 13988 14001
all 14002
all 14003
= 1983 519
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 517 14009
imp 14010 89
= 1983 674
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 673 14016
imp 14017 89
imp 14018 104
imp 14011 14019
all 14020
all 14021
all 14022
spec 687 252 1778
spec 14023 127 14024
spec 14004 17 14025
spec 13973 1 14026
spec 13944 5 14027
= 722 127
imp 14029 89
all 14030
imp 14031 89
= 619 252
imp 14033 89
all 14034
imp 14035 89
imp 13916 13942
imp 14036 14037
imp 740 13380
all 14039
spec 14040 17 1778
spec 14038 1 14041
mp 14032 14042 1778
mp 13870 14043 1778
mp 12381 14028 14044
mp 12545 14045 1778
subst 13916 1 5 14046 1778
mp 13901 1778 14047
intro 14048
gen 14049
mp 13872 13889 14050
intro 14051
dne 14052
intro 14053
intro 14054
intro 14055
gen 14056
gen 14057
gen 14058
gen 14059
gen 14060
gen 14061
gen 14062
mp 814 13856 14063
intro 14064
imp 421 341
imp 302 14066
all 14067
= 3794 5
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14068 14073
imp 14074 89
imp 14075 89
imp 302 14076
imp 14077 89
imp 14078 89
all 14079
+ 569 112
+ 14081 1
= 14082 5
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 344 14087
imp 14088 89
imp 14089 89
imp 302 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
spec 354 113 1778
spec 14095 5 14096
imp 789 251
imp 969 14098
all 14099
all 14100
imp 14101 89
imp 1185 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 756 707
imp 740 14111
all 14112
all 14113
imp 14114 89
all 14115
= 8 252
imp 14117 89
all 14118
imp 14119 89
imp 14120 341
imp 302 14121
all 14122
imp 789 707
imp 969 14124
all 14125
all 14126
imp 14127 89
all 14128
imp 14129 89
imp 9322 14130
imp 14123 14131
imp 302 14132
= 2891 5
imp 14134 89
all 14135
imp 14136 89
imp 13379 707
imp 568 14138
all 14139
all 14140
imp 14141 89
all 14142
imp 14143 89
imp 14137 14144
imp 344 14145
imp 302 14146
all 14147
= 1622 578
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 575 14153
imp 14154 89
imp 14155 707
imp 568 14156
all 14157
all 14158
imp 14159 89
all 14160
imp 14161 89
imp 6039 14162
imp 344 14163
imp 302 14164
all 14165
all 14166
spec 720 127 1778
spec 14167 112 14168
spec 14148 17 14169
spec 14133 1 14170
mp 302 14171 1778
mp 14068 14172 1778
= 3788 3793
imp 14174 89
all 14175
imp 14176 89
= 2927 14081
imp 14178 89
all 14179
imp 14180 89
imp 14086 9322
imp 14181 14182
= 2891 17
imp 14184 89
all 14185
imp 14186 89
imp 108 14137
imp 14187 14188
all 14189
spec 125 127 1778
spec 14190 3358 14191
spec 14183 1 14192
= 3358 3358
spec 14175 5 1778
refl 3358
law 14196
mp 14194 14195 14197
intro 14198
mp 14177 14193 14199
mp 14072 14200 1778
mp 10287 14173 14201
= 1228 8065
imp 14203 89
all 14204
imp 14205 89
+ 8070 252
= 17 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
imp 13379 251
imp 8060 14215
all 14216
all 14217
imp 14218 89
imp 14214 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
s 11469
= 619 14228
imp 14229 89
all 14230
imp 14231 89
* 1 14228
+ 14233 127
= 5 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
= 127 13044
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 13042 14246
imp 14247 89
= 112 13044
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 13042 14253
imp 14254 89
imp 14248 14255
imp 969 14256
all 14257
all 14258
imp 14259 89
imp 14241 14260
imp 14261 89
imp 14262 89
all 14263
imp 14120 473
imp 302 14265
all 14266
imp 2349 554
imp 302 14268
all 14269
* 846 127
s 14271
= 169 14272
imp 14273 89
all 14274
imp 14275 89
* 1 14272
+ 14277 17
= 5 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14276 14283
imp 14284 89
= 252 578
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 575 14290
imp 14291 89
imp 14292 592
imp 8060 14293
all 14294
all 14295
imp 14296 89
imp 14285 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 337 14302
imp 14270 14303
imp 550 14304
imp 337 425
imp 302 14306
all 14307
= 5 12538
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 12537 14313
imp 14314 89
= 569 749
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 746 14320
imp 14321 89
= 112 749
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 746 14327
imp 14328 89
imp 14322 14329
imp 568 14330
all 14331
all 14332
imp 14333 89
imp 14315 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 421 14339
imp 14308 14340
imp 417 14341
all 14342
spec 608 1 1778
spec 607 5 14344
spec 14343 112 14345
spec 14305 17 14346
mp 298 14347 1778
mp 14267 14348 1778
= 14082 17
imp 14350 89
all 14351
imp 14352 89
= 113 14081
imp 14354 89
all 14355
imp 14356 89
+ 576 127
= 128 14358
imp 14359 89
all 14360
imp 14361 89
+ 14358 1
= 14363 5
imp 14364 89
all 14365
imp 14366 89
imp 14367 692
imp 14362 14368
= 3788 17
imp 14370 89
all 14371
imp 14372 89
imp 108 10287
imp 14373 14374
all 14375
spec 125 17 1778
spec 14376 3793 14377
spec 14369 5 14378
+ 17 252
= 14380 3793
spec 14355 252 1778
spec 7758 252 7759
mp 14381 14382 14383
intro 14384
mp 14357 14379 14385
mp 14353 14386 1778
mp 117 14349 14387
= 1630 4417
imp 14389 89
all 14390
imp 14391 89
+ 4422 569
= 17 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14392 14398
imp 14399 89
imp 13402 251
imp 4412 14401
all 14402
all 14403
imp 14404 89
imp 14400 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
spec 14411 1 1778
imp 789 14255
imp 969 14415
all 14416
all 14417
imp 14418 89
imp 14241 14419
imp 14420 89
spec 14222 17 1778
mp 14241 1778 1778
= 252 13311
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 13309 14428
imp 14429 89
= 127 13311
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 13309 14435
imp 14436 89
imp 14430 14437
imp 9131 14438
= 252 749
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 746 14444
imp 14445 89
imp 14322 14446
imp 4412 14447
all 14448
spec 14449 5 1778
spec 14439 1 14450
mp 969 14451 1778
* 356 780
s 14453
= 7 14454
imp 14455 89
all 14456
imp 14457 89
* 1 14454
+ 14459 5
= 1983 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14458 14465
imp 14466 89
imp 14467 14430
imp 9131 14468
imp 13402 14322
imp 4412 14470
all 14471
spec 14472 5 1778
spec 14469 1 14473
mp 969 14474 1778
mp 789 14475 1778
mp 14248 14452 14476
intro 14477
intro 14478
gen 14479
gen 14480
mp 14418 14423 14481
intro 14482
mp 14421 14422 14483
intro 14484
mp 14224 14414 14485
intro 14486
intro 14487
mp 14259 1778 1778
intro 14489
intro 14490
mp 14261 1778 14491
intro 14492
dne 14493
mp 14259 14488 14494
intro 14495
intro 14423
intro 14497
mp 14261 1778 14498
intro 14499
dne 14500
mp 14241 14496 14501
intro 14502
mp 14262 14503 1778
mp 14413 1778 14504
intro 14505
gen 14506
mp 14264 14388 14507
intro 14508
dne 14509
mp 14227 1778 14510
intro 14511
gen 14512
mp 14116 14202 14513
intro 14514
dne 14515
intro 14516
mp 14072 1778 1778
intro 14518
intro 14519
mp 14074 1778 14520
intro 14521
dne 14522
mp 14072 14517 14523
intro 14524
mp 14068 1778 1778
intro 14526
intro 14527
mp 14074 1778 14528
intro 14529
dne 14530
mp 14068 14525 14531
intro 14532
mp 14075 1778 1778
intro 14534
intro 14535
mp 14077 1778 14536
intro 14537
dne 14538
mp 14075 14533 14539
intro 14540
mp 302 1778 1778
intro 14542
intro 14543
mp 14077 1778 14544
intro 14545
dne 14546
mp 302 14541 14547
intro 14548
mp 14078 14549 1778
mp 14110 1778 14550
intro 14551
gen 14552
mp 14080 14097 14553
intro 14554
dne 14555
gen 14556
gen 14557
gen 14558
gen 14559
mp 773 14065 14560
intro 14561
imp 756 14255
imp 8608 14563
all 14564
all 14565
imp 14566 89
all 14567
imp 14568 89
imp 337 14569
all 14570
= 25 17
imp 14572 89
all 14573
imp 14574 89
spec 14570 5 1778
spec 92 5 1778
mp 14575 14576 14577
intro 14578
= 169 618
imp 14580 89
all 14581
imp 14582 89
imp 14583 14563
all 14584
all 14585
imp 14586 89
all 14587
imp 14588 89
imp 480 14589
imp 14570 14590
all 14591
= 2 17
imp 14593 89
all 14594
imp 14595 89
imp 236 708
all 14597
all 14598
imp 14599 89
all 14600
imp 14601 89
imp 14596 14602
ind 14570
= 0 244
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 242 14609
imp 14610 89
imp 13051 14611
imp 236 14612
all 14613
all 14614
spec 14600 0 1778
= 169 17
imp 14617 89
all 14618
imp 14619 89
spec 181 5 1778
= 722 0
imp 14622 89
all 14623
imp 14624 89
imp 97 8462
imp 14625 14626
spec 12426 0 12427
spec 14627 5 14628
mp 236 14629 1778
spec 97 5 1778
mp 14596 14630 14631
mp 14620 14621 14632
intro 14633
dne 14634
intro 14635
intro 14636
gen 14637
gen 14638
mp 14615 14616 14639
intro 14640
intro 14641
mp 14603 14604 14642
mp 337 1778 1778
imp 789 592
imp 9832 14645
all 14646
all 14647
imp 14648 89
all 14649
imp 14650 89
imp 13318 89
all 14652
imp 756 89
all 14654
imp 14655 89
= 780 244
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 242 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
all 14666
spec 393 252 1778
spec 14667 127 14668
spec 14656 5 14669
imp 13379 14329
imp 850 14671
all 14672
all 14673
imp 14674 89
all 14675
imp 14676 89
s 4402
= 169 14678
imp 14679 89
all 14680
imp 14681 89
* 1 14678
+ 14683 17
= 5 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 14682 14689
imp 14690 89
imp 14446 14329
imp 740 14692
all 14693
all 14694
imp 14695 89
imp 14691 14696
imp 14697 89
imp 14698 89
all 14699
= 59 569
imp 14701 89
all 14702
imp 14703 89
imp 14120 14704
imp 302 14705
all 14706
s 4534
= 169 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 17
= 5 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
= 569 782
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 779 14726
imp 14727 89
= 112 782
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 779 14733
imp 14734 89
imp 14728 14735
imp 969 14736
all 14737
all 14738
imp 14739 89
imp 14721 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14120 14745
imp 14707 14746
imp 1621 14747
= 59 576
imp 14749 89
all 14750
imp 14751 89
imp 337 14752
imp 302 14753
all 14754
= 5 13894
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 13893 14760
imp 14761 89
= 576 13372
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 13370 14767
imp 14768 89
= 112 13372
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 13370 14774
imp 14775 89
imp 14769 14776
imp 568 14777
all 14778
all 14779
imp 14780 89
imp 14762 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 2349 14786
imp 14755 14787
imp 11277 14788
all 14789
= 747 578
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 575 14795
imp 14796 89
imp 14797 592
imp 568 14798
all 14799
all 14800
imp 14801 89
imp 564 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 337 14807
imp 557 14808
imp 550 14809
all 14810
all 14811
spec 608 5 1778
spec 14812 112 14813
spec 14790 17 14814
spec 14748 1 14815
mp 417 14816 1778
= 8 576
imp 14818 89
all 14819
imp 14820 89
imp 14821 14704
imp 302 14822
spec 14823 1 1778
mp 302 14824 1778
= 128 569
imp 14826 89
all 14827
imp 14828 89
= 25 252
imp 14830 89
all 14831
imp 14832 89
imp 10287 108
imp 14833 14834
spec 124 112 7589
spec 14835 252 14836
mp 421 14837 1778
mp 14829 14838 1778
mp 2349 14825 14839
intro 14840
intro 14841
gen 14842
mp 428 14817 14843
= 2891 127
imp 14845 89
all 14846
imp 14847 89
imp 6039 108
imp 13519 14849
spec 124 569 7589
spec 14850 112 14851
* 618 576
s 14853
= 7 14854
imp 14855 89
all 14856
imp 14857 89
* 1 14854
+ 14859 5
= 747 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14858 14865
imp 14866 89
= 8 747
imp 14868 89
all 14869
imp 14870 89
imp 14867 14871
= 8 780
imp 14873 89
all 14874
imp 14875 89
imp 789 14876
all 14877
= 8 1983
imp 14879 89
all 14880
imp 14881 89
imp 13882 14882
all 14883
all 14884
spec 613 569 1778
spec 14885 252 14886
spec 14878 17 14887
spec 14872 1 14888
mp 13318 14889 1778
mp 14821 14852 14890
mp 14848 14891 1778
mp 421 14844 14892
imp 13402 14735
imp 1237 14894
all 14895
all 14896
imp 14897 89
all 14898
imp 14899 89
spec 14898 1 1778
= 5 252
imp 14902 89
= 722 576
imp 14904 89
all 14905
imp 14906 89
= 569 13993
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 13992 14912
imp 14913 89
= 127 13993
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 13992 14919
imp 14920 89
imp 14914 14921
imp 14907 14922
= 252 13372
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 13370 14928
imp 14929 89
imp 14769 14930
imp 8060 14931
all 14932
spec 14933 5 1778
spec 14923 1 14934
mp 740 14935 1778
* 356 1983
s 14937
= 7 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 5
= 1622 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
imp 14951 14914
imp 14907 14952
imp 13426 14769
imp 8060 14954
all 14955
spec 14956 5 1778
spec 14953 1 14957
mp 740 14958 1778
mp 13379 14959 1778
mp 14446 14936 14960
intro 14961
= 25 569
imp 14963 89
all 14964
imp 14965 89
spec 13521 252 13522
spec 13528 252 13529
mp 850 14968 1778
mp 14966 14967 14969
mp 14903 14970 1778
mp 740 14962 14971
mp 14329 1778 14972
intro 14973
* 6 747
s 14975
= 169 14976
imp 14977 89
all 14978
imp 14979 89
* 1 14976
+ 14981 17
= 127 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14980 14987
imp 14988 89
subst 1430 5 252 1778 4170
* 846 780
s 14991
= 7 14992
imp 14993 89
all 14994
imp 14995 89
* 1 14992
+ 14997 5
= 1983 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14996 15003
imp 15004 89
* 1233 747
s 15006
= 7 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 5
= 127 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
= 619 14992
imp 15021 89
all 15022
imp 15023 89
+ 14997 127
= 1983 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
* 1233 1983
s 15033
= 1228 15034
imp 15035 89
all 15036
imp 15037 89
* 1 15034
+ 15039 252
= 1622 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15038 15045
imp 15046 89
= 7 15034
imp 15048 89
all 15049
imp 15050 89
+ 15039 5
= 1622 15052
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 15051 15057
imp 15058 89
imp 15059 8142
imp 15047 15060
* 1678 1622
s 15062
= 169 15063
imp 15064 89
all 15065
imp 15066 89
* 1 15063
+ 15068 17
= 1804 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15067 15074
imp 15075 89
= 7 15063
imp 15077 89
all 15078
imp 15079 89
+ 15068 5
= 1804 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 104
imp 15076 15089
all 15090
* 356 1804
s 15092
= 169 15093
imp 15094 89
all 15095
imp 15096 89
* 1 15093
+ 15098 17
= 1896 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15097 15104
imp 15105 89
= 7 15093
imp 15107 89
all 15108
imp 15109 89
+ 15098 5
= 1896 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
imp 15118 104
imp 15106 15119
all 15120
all 15121
= 1795 519
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 517 15127
imp 15128 89
= 1795 674
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 673 15134
imp 15135 89
imp 15136 104
imp 15129 15137
all 15138
all 15139
all 15140
spec 687 780 1778
spec 15141 747 15142
spec 15122 252 15143
spec 15091 112 15144
spec 15061 1 15145
mp 15032 15146 1778
mp 15005 15147 1778
subst 15020 112 1 15148 1778
intro 15149
* 6 1983
s 15151
= 169 15152
imp 15153 89
all 15154
imp 15155 89
* 1 15152
+ 15157 17
= 1622 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15156 15163
imp 15164 89
refl 252
law 15166
subst 8935 252 5 14990 15167
subst 15165 5 252 15168 1778
mp 15005 15150 15169
subst 14989 252 5 14990 15170
mp 14329 1778 15171
intro 15172
mp 14903 14974 15173
intro 15174
dne 15175
intro 15176
intro 15177
gen 15178
gen 15179
mp 14674 14901 15180
intro 15181
intro 15182
mp 14695 1778 1778
intro 15184
intro 15185
mp 14697 1778 15186
intro 15187
dne 15188
mp 14695 15183 15189
intro 15190
mp 14691 1778 1778
intro 15192
intro 15193
mp 14697 1778 15194
intro 15195
dne 15196
mp 14691 15191 15197
intro 15198
mp 14698 15199 1778
mp 14900 1778 15200
intro 15201
gen 15202
mp 14700 14893 15203
intro 15204
dne 15205
mp 14677 1778 15206
intro 15207
gen 15208
mp 14653 14670 15209
intro 15210
dne 15211
mp 14651 1778 15212
intro 15213
gen 15214
mp 14568 14644 15215
intro 15216
dne 15217
intro 15218
spec 7588 17 7590
mp 102 15220 7592
mp 480 15221 1778
mp 337 15219 15222
intro 15223
intro 15224
gen 15225
mp 14592 14643 15226
mp 14571 14579 15227
intro 15228
intro 15229
intro 15230
gen 15231
gen 15232
gen 15233
gen 15234
mp 721 14562 15235
intro 15236
+ 527 5
= 15238 252
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 673 15243
imp 15244 89
+ 527 17
= 15246 252
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 517 15251
imp 15252 89
= 722 14678
imp 15254 89
all 15255
imp 15256 89
* 14678 1
+ 15258 112
= 15259 569
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
= 7 14678
imp 15267 89
all 15268
imp 15269 89
+ 15258 5
= 15271 569
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15270 15276
imp 15277 89
imp 15278 1470
imp 15266 15279
* 14708 1
+ 15281 17
= 15282 576
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 14712 15287
imp 15288 89
= 7 14708
imp 15290 89
all 15291
imp 15292 89
+ 15281 5
= 15294 576
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15293 15299
imp 15300 89
imp 15301 104
imp 15289 15302
all 15303
= 644 747
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 643 15309
imp 15310 89
= 362 747
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 360 15316
imp 15317 89
imp 15318 104
imp 15311 15319
all 15320
all 15321
spec 663 127 1778
spec 15322 237 15323
spec 15304 5 15324
spec 15280 1 15325
+ 14683 5
= 569 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15270 15332
imp 15333 89
imp 15334 15278
* 571 1
+ 15336 5
= 15337 576
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 575 15342
imp 15343 89
imp 585 15344
all 15345
= 747 244
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 242 15351
imp 15352 89
= 376 747
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 242 15358
imp 15359 89
imp 15353 15360
all 15361
all 15362
spec 668 127 1778
spec 15363 112 15364
spec 15346 17 15365
spec 15335 5 15366
mp 526 15367 1778
mp 15253 15326 15368
spec 15335 1 15366
mp 681 15370 1778
mp 15245 15369 15371
intro 15372
intro 15373
gen 15374
gen 15375
gen 15376
gen 15377
gen 15378
mp 688 15237 15379
intro 15380
mp 242 1778 1778
intro 15382
intro 15383
mp 250 1778 15384
intro 15385
dne 15386
mp 242 1778 15387
mp 248 1778 1778
intro 15389
intro 15390
mp 250 1778 15391
intro 15392
dne 15393
spec 15248 1 1778
* 485 5
+ 15396 17
= 15397 1
subst 8907 127 244 1778 9451
= 15397 42
= 527 518
spec 66 238 1778
spec 15401 1 15402
refl 376
law 15404
subst 15400 375 243 15403 15405
subst 15398 244 127 15399 15406
mp 377 15395 15407
intro 15408
mp 15250 1778 15409
intro 15410
gen 15411
mp 247 15394 15412
intro 15413
dne 15414
mp 380 15388 15415
intro 15416
intro 15417
gen 15418
gen 15419
gen 15420
gen 15421
mp 669 15381 15422
intro 15423
imp 630 89
all 15425
+ 625 17
= 626 15427
= 9438 7757
= 127 112
imp 15429 15430
spec 9443 17 9444
spec 15431 625 15432
+ 12241 127
= 15434 1
= 569 1
* 620 1
+ 15437 112
+ 12241 112
= 15438 15439
imp 337 1470
imp 121 15441
spec 214 5 1778
spec 15442 1 15443
= 619 846
imp 15445 89
all 15446
imp 15447 89
+ 989 112
= 15449 569
+ 15437 127
= 15451 569
imp 15452 204
imp 15450 15453
imp 15448 15454
= 1228 1233
imp 15456 89
all 15457
imp 15458 89
+ 8064 127
= 15460 576
* 846 1
+ 15462 252
= 15463 576
imp 15464 204
imp 15461 15465
imp 15459 15466
all 15467
= 1630 1678
imp 15469 89
all 15470
imp 15471 89
+ 4416 252
= 15473 747
* 1233 1
+ 15475 17
= 15476 747
imp 15477 204
imp 15474 15478
imp 15472 15479
all 15480
all 15481
= 619 1304
imp 15483 89
all 15484
imp 15485 89
+ 4495 112
= 15487 780
* 1678 1
+ 15489 17
= 15490 780
imp 15491 204
imp 15488 15492
imp 15486 15493
all 15494
all 15495
all 15496
all 9373
spec 638 252 1778
spec 15498 127 15499
spec 15497 17 15500
spec 15482 112 15501
spec 15468 1 15502
spec 15455 5 15503
mp 2251 15504 1778
mp 630 15505 1778
mp 627 15506 1778
mp 108 15444 15507
= 1228 846
imp 15509 89
all 15510
imp 15511 89
= 15434 569
= 15438 569
imp 15514 337
imp 15513 15515
imp 15512 15516
= 1630 1233
imp 15518 89
all 15519
imp 15520 89
+ 8064 252
= 15522 576
+ 15462 127
= 15524 576
imp 15525 204
imp 15523 15526
imp 15521 15527
all 15528
= 1969 1678
imp 15530 89
all 15531
imp 15532 89
+ 4416 569
= 15534 747
imp 15535 15478
imp 15533 15536
all 15537
all 15538
spec 15497 112 15500
spec 15539 17 15540
spec 15529 5 15541
spec 15517 1 15542
mp 624 15543 1778
mp 627 15544 1778
mp 630 15545 1778
mp 204 15508 15546
subst 1430 5 1 15547 4170
subst 4180 1 5 15548 4200
refl 15427
law 15550
subst 15440 5 1 15549 15551
= 1 15449
refl 629
law 15554
subst 15553 629 252 1778 15555
subst 15436 629 15427 15552 15556
subst 15435 252 15427 15557 1778
mp 15428 15433 15558
mp 8141 1778 15559
intro 15560
gen 15561
mp 15426 1778 15562
intro 15563
dne 15564
mp 37 1778 15565
intro 15566
gen 15567
mp 647 1778 15568
intro 15569
dne 15570
intro 15571
mp 655 1778 1778
intro 15573
intro 15574
mp 657 1778 15575
intro 15576
dne 15577
mp 655 15572 15578
intro 15579
mp 360 1778 1778
intro 15581
intro 15582
mp 657 1778 15583
intro 15584
dne 15585
mp 360 15580 15586
intro 15587
mp 658 15588 1778
intro 15589
mp 648 1778 1778
intro 15591
intro 15592
mp 650 1778 15593
intro 15594
dne 15595
mp 648 15590 15596
intro 15597
intro 12833
intro 15599
mp 650 1778 15600
intro 15601
dne 15602
mp 643 15598 15603
intro 15604
mp 651 15605 1778
intro 15606
intro 15607
gen 15608
gen 15609
gen 15610
gen 15611
mp 664 15424 15612
intro 15613
s 15434
+ 15615 1
= 15616 15434
imp 15617 89
all 15618
imp 15619 89
spec 181 626 1778
+ 15449 1
= 15622 15434
imp 15623 89
all 15624
imp 15625 89
= 15616 15449
imp 15627 89
all 15628
imp 15629 89
+ 12583 252
s 15631
+ 15632 1
+ 4655 127
= 15633 15634
imp 15635 89
all 15636
imp 15637 89
+ 15634 1
= 15639 5
imp 15640 89
all 15641
imp 15642 89
= 15633 5
imp 15644 89
all 15645
imp 15646 89
imp 15643 15647
imp 15638 15648
* 1233 127
+ 15650 569
s 15651
+ 15652 1
= 15653 17
imp 15654 89
all 15655
imp 15656 89
= 15653 5
imp 15658 89
all 15659
imp 15660 89
imp 108 15661
imp 15657 15662
all 15663
s 626
spec 125 15665 1778
spec 15664 629 15666
spec 15649 626 15667
+ 12241 620
+ 15669 1
= 15670 15449
imp 15671 89
all 15672
imp 15673 89
= 15616 15669
imp 15675 89
all 15676
imp 15677 89
+ 12583 846
= 15633 15679
imp 15680 89
all 15681
imp 15682 89
+ 15679 1
= 15684 5
imp 15685 89
all 15686
imp 15687 89
imp 15688 15647
imp 15683 15689
+ 625 618
spec 15664 15691 15666
spec 15690 629 15692
+ 12241 618
+ 15694 1
= 15695 15669
imp 15696 89
all 15697
imp 15698 89
= 15616 15694
imp 15700 89
all 15701
imp 15702 89
+ 12583 620
= 15633 15704
imp 15705 89
all 15706
imp 15707 89
+ 15704 1
= 15709 5
imp 15710 89
all 15711
imp 15712 89
imp 15713 15647
imp 15708 15714
+ 625 356
spec 15664 15716 15666
spec 15715 15691 15717
= 15665 15716
= 15615 1
imp 15720 15647
spec 110 15665 1778
spec 15721 15716 15722
= 1 15694
addS 625 112
law 15725
refl 15716
law 15727
subst 15724 15716 15665 15726 15728
mp 15719 15723 15729
mp 15703 15718 15730
+ 12241 1
= 15732 12241
imp 15733 89
all 15734
imp 15735 89
+ 12583 1
= 15737 12583
imp 15738 89
all 15739
imp 15740 89
+ 12583 5
= 15709 15742
imp 15743 89
all 15744
imp 15745 89
imp 8402 15746
imp 15741 15747
+ 15650 1
= 15749 15650
imp 15750 89
all 15751
imp 15752 89
+ 15650 17
+ 15754 1
+ 15650 5
= 15755 15756
imp 15757 89
all 15758
imp 15759 89
imp 108 15760
imp 15753 15761
all 15762
+ 13697 1
= 15764 112
imp 15765 89
all 15766
imp 15767 89
+ 13697 17
+ 15769 1
= 15770 135
imp 15771 89
all 15772
imp 15773 89
imp 108 15774
imp 15768 15775
all 15776
all 15777
spec 144 625 1778
spec 15778 625 15779
spec 15763 356 15780
spec 15748 618 15781
spec 92 625 1778
mp 15736 15782 15783
mp 624 15784 1778
mp 15699 15731 15785
mp 15678 15693 15786
= 6206 15449
imp 15788 89
all 15789
imp 15790 89
= 15670 989
imp 15792 89
all 15793
imp 15794 89
= 15684 4655
imp 15796 89
all 15797
imp 15798 89
imp 6225 15688
imp 15799 15800
+ 15650 1233
+ 15802 1
= 15803 17
imp 15804 89
all 15805
imp 15806 89
= 15803 5
imp 15808 89
all 15809
imp 15810 89
imp 108 15811
imp 15807 15812
all 15813
spec 125 15691 1778
spec 15814 628 15815
spec 15801 629 15816
* 620 168
+ 15818 1
= 15819 989
imp 15820 89
all 15821
imp 15822 89
= 15670 15818
imp 15824 89
all 15825
imp 15826 89
* 846 356
= 15684 15828
imp 15829 89
all 15830
imp 15831 89
+ 15828 1
= 15833 5
imp 15834 89
all 15835
imp 15836 89
imp 15837 15688
imp 15832 15838
* 618 6
spec 15814 15840 15815
spec 15839 628 15841
= 15691 15840
= 15669 1
imp 15844 15688
spec 110 15691 1778
spec 15845 15840 15846
= 1 15818
mulS 618 5
law 15849
refl 15840
law 15851
subst 15848 15840 15691 15850 15852
mp 15843 15847 15853
mp 15827 15842 15854
= 15833 8064
imp 15856 89
all 15857
imp 15858 89
imp 8462 15859
imp 12582 15860
= 1969 1233
imp 15862 89
all 15863
imp 15864 89
= 1684 4416
imp 15866 89
all 15867
imp 15868 89
imp 108 15869
imp 15865 15870
all 15871
* 1678 17
+ 15873 1
= 15874 148
imp 15875 89
all 15876
imp 15877 89
imp 108 15878
imp 1978 15879
all 15880
all 15881
spec 157 618 1778
spec 15882 618 15883
spec 15872 6 15884
spec 15861 1 15885
mp 12578 15886 12616
mp 186 15887 1778
mp 15823 15855 15888
mp 15795 15817 15889
= 629 629
spec 15789 17 1778
mp 15891 15892 15555
intro 15893
mp 15791 15890 15894
mp 15674 15787 15895
mp 15630 15668 15896
= 629 626
= 15449 1
imp 15899 15643
spec 110 629 1778
spec 15900 626 15901
= 1 15434
refl 626
law 15904
subst 15903 626 252 1778 15905
subst 15899 252 626 15906 1778
mp 15898 15902 15907
mp 15626 15897 15908
mp 15620 15621 15909
intro 15910
mp 186 15911 8475
intro 15912
dne 15913
intro 15914
intro 15915
intro 15916
gen 15917
gen 15918
gen 15919
gen 15920
gen 15921
gen 15922
mp 639 15614 15923
intro 15924
imp 4180 89
spec 210 1 1778
spec 209 5 15927
imp 345 337
spec 206 5 1778
spec 15929 1 15930
mp 200 15931 1778
mp 204 15928 15932
subst 4180 1 5 1778 4200
mp 104 11797 15934
mp 108 1778 15935
intro 15936
mp 15926 15933 15937
intro 15938
gen 15939
gen 15940
mp 617 15925 15941
intro 15942
+ 5 243
= 15944 127
spec 14831 243 1778
* 5 485
+ 17 15947
= 15948 1
spec 6972 243 6973
subst 15949 244 127 15399 15950
mp 15945 15946 15951
intro 15952
mp 14833 1778 15953
intro 15954
gen 15955
mp 247 15394 15956
intro 15957
dne 15958
intro 15959
gen 15960
gen 15961
gen 15962
gen 15963
mp 614 15943 15964
intro 15965
s 9397
* 15967 1
* 14678 17
s 15969
= 15968 15970
imp 15971 89
all 15972
imp 15973 89
imp 914 15974
all 15975
imp 15976 89
all 15977
imp 204 425
imp 302 15979
all 15980
* 6 569
s 15982
* 15983 1
* 13305 17
s 15985
= 15984 15986
imp 15987 89
all 15988
imp 15989 89
imp 480 15990
all 15991
imp 15992 89
all 15993
imp 15994 89
imp 15981 15995
imp 417 15996
spec 499 17 1778
spec 15997 5 15998
mp 550 15999 1778
mp 557 16000 1778
+ 14683 112
= 5 16002
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 15257 16007
imp 16008 89
imp 756 14329
imp 740 16010
all 16011
all 16012
imp 16013 89
imp 16009 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
s 15396
* 484 252
+ 16021 17
* 16020 16022
+ 252 16023
= 16024 519
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 517 16029
imp 16030 89
* 14708 112
s 16032
* 4534 576
+ 16034 127
* 16033 16035
+ 576 16036
= 16037 578
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 575 16042
imp 16043 89
imp 585 16044
imp 568 16045
all 16046
all 16047
imp 16048 89
imp 16031 16049
imp 16050 89
s 375
* 237 127
+ 16053 5
* 16052 16054
+ 127 16055
spec 16017 16056 1778
= 25 484
imp 16058 89
all 16059
imp 16060 89
imp 121 13527
spec 175 5 1778
spec 16062 237 16063
= 128 484
imp 16065 89
all 16066
imp 16067 89
spec 10289 237 10298
mp 1386 16069 1778
+ 4016 1
= 16071 484
imp 16072 89
all 16073
imp 16074 89
= 128 4016
imp 16076 89
all 16077
imp 16078 89
= 3788 4031
imp 16080 89
all 16081
imp 16082 89
+ 4031 1
= 16084 5
imp 16085 89
all 16086
imp 16087 89
imp 16088 10287
imp 16083 16089
spec 11848 3377 11849
spec 16090 237 16091
= 112 3377
spec 11853 3377 11854
= 1 4016
refl 3377
law 16096
subst 16095 3377 112 4243 16097
mp 16093 16094 16098
mp 16079 16092 16099
= 16084 625
imp 16101 89
all 16102
imp 16103 89
imp 10287 16104
imp 9282 16105
= 289 620
imp 16107 89
all 16108
imp 16109 89
+ 3375 1
= 16111 989
imp 16112 89
all 16113
imp 16114 89
imp 108 16115
imp 16110 16116
all 16117
= 16111 148
imp 16119 89
all 16120
imp 16121 89
imp 108 16122
imp 550 16123
all 16124
all 16125
spec 157 51 1778
spec 16126 168 16127
spec 16118 112 16128
spec 16106 112 16129
spec 293 17 1778
mp 9278 16130 16131
spec 92 112 1778
mp 8312 16132 16133
mp 16075 16100 16134
mp 16068 16070 16135
mp 16061 16064 16136
mp 517 1778 16137
* 1 16054
+ 16139 127
* 16140 238
+ 16141 5
= 16056 16142
spec 16026 16140 1778
s 527
* 16145 16022
+ 252 16146
* 1 16022
+ 16148 252
* 16149 485
+ 16150 17
= 16147 16151
s 15258
* 4402 569
+ 16154 5
* 16153 16155
+ 569 16156
* 1 16155
+ 16158 569
* 16159 14678
+ 16160 5
= 16157 16161
all 16162
s 15281
* 4534 17
+ 16165 5
* 16164 16166
+ 17 16167
* 1 16166
+ 16169 17
* 16170 14708
+ 16171 5
= 16168 16172
all 16173
all 16174
spec 512 237 1778
spec 16175 127 16176
spec 16163 5 16177
spec 16152 1 16178
mp 16143 16144 16179
intro 16180
mp 16028 16138 16181
intro 16182
mp 16031 1778 16183
= 15336 16036
imp 16185 89
all 16186
imp 16187 89
* 13857 1
= 16189 5
imp 16190 89
all 16191
imp 16192 89
= 5201 13894
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 13893 16198
imp 16199 89
imp 16193 16200
imp 13901 16201
+ 16154 112
* 15970 16203
= 169 13903
imp 16205 89
all 16206
imp 16207 89
+ 13908 17
= 780 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16208 16214
imp 16215 89
* 13903 1
= 16217 5
imp 16218 89
all 16219
imp 16220 89
+ 780 5
= 16222 16209
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16208 16227
imp 16228 89
imp 16221 16229
imp 16216 16230
all 16231
= 169 14454
imp 16233 89
all 16234
imp 16235 89
+ 14459 17
= 1983 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16236 16242
imp 16243 89
* 14454 1
= 16245 5
imp 16246 89
all 16247
imp 16248 89
= 3769 16237
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16236 16254
imp 16255 89
imp 16249 16256
imp 16244 16257
all 16258
all 16259
= 1622 519
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 517 16265
imp 16266 89
= 3780 519
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 517 16272
imp 16273 89
imp 531 16274
imp 16267 16275
all 16276
all 16277
all 16278
spec 545 569 1778
spec 16279 252 16280
spec 16260 5 16281
spec 16232 1 16282
spec 16202 16204 16283
mp 585 16284 1778
= 15336 16033
imp 16286 89
all 16287
imp 16288 89
s 4544
* 16290 127
s 16291
= 16189 16292
imp 16293 89
all 16294
imp 16295 89
* 16292 5
= 16189 16297
imp 16298 89
all 16299
imp 16300 89
imp 16296 16301
= 16217 17
imp 16303 89
all 16304
imp 16305 89
= 16217 69
imp 16307 89
all 16308
imp 16309 89
imp 16306 16310
all 16311
spec 322 15967 1778
spec 16312 15970 16313
spec 16302 16203 16314
* 6 576
s 16316
* 16317 1
= 16318 16292
imp 16319 89
all 16320
imp 16321 89
imp 8895 16322
spec 16323 5 1778
mp 568 16324 1778
mp 16289 16315 16325
mp 16188 16285 16326
intro 16327
intro 16328
gen 16329
gen 16330
mp 16048 16184 16331
intro 16332
mp 16051 16057 16333
intro 16334
mp 16019 1778 16335
intro 16336
gen 16337
mp 15978 16001 16338
intro 16339
dne 16340
intro 16341
intro 16342
intro 16343
gen 16344
gen 16345
gen 16346
gen 16347
mp 609 15966 16348
intro 16349
mp 517 1778 1778
intro 16351
intro 16352
mp 525 1778 16353
intro 16354
dne 16355
mp 517 1778 16356
mp 523 1778 1778
intro 16358
intro 16359
mp 525 1778 16360
intro 16361
dne 16362
+ 569 17
= 16364 16002
imp 16365 89
all 16366
imp 16367 89
= 15258 17
imp 16369 89
all 16370
+ 576 112
+ 14713 127
= 16372 16373
imp 16374 89
all 16375
imp 16376 89
* 8 14678
+ 16378 112
= 16364 16379
spec 16375 8 1778
* 18 14708
+ 16382 127
= 7757 16383
* 5 14678
+ 16385 112
= 1 576
refl 569
law 16388
subst 16387 569 16386 1778 16389
* 17 14708
+ 16391 127
+ 16392 1
= 16393 16383
* 14708 5
= 1 16395
refl 15258
law 16397
subst 16396 15258 17 1778 16398
subst 1411 17 15258 16399 4565
+ 16392 16395
= 16401 1
* 5 4603
+ 253 112
+ 16403 16404
+ 5 16405
+ 4292 16406
+ 6787 16407
+ 1 16408
= 1 16383
= 16383 1
+ 16403 253
+ 5 16412
+ 4292 16413
+ 6787 16414
+ 1 16415
+ 16416 112
* 17 2871
+ 16418 3315
+ 17 16419
+ 1108 16420
+ 6789 16421
+ 5 16422
+ 16423 127
= 16424 1
+ 16415 112
+ 1 16426
+ 16422 127
+ 5 16428
= 16429 8
= 16428 1
+ 16414 112
+ 6787 16432
+ 16421 127
+ 6789 16434
+ 6789 1
= 16435 16436
= 16434 1
+ 16413 112
+ 4292 16439
+ 16420 127
+ 1108 16441
= 16442 11858
= 16441 1
+ 16412 112
+ 5 16445
+ 16419 127
+ 17 16447
= 16448 25
+ 16419 1
+ 3315 1
+ 16418 16451
= 16450 16452
* 112 2888
+ 16454 5
+ 16455 1
+ 16454 8
= 16456 16457
all 16458
spec 23 16403 1778
spec 16459 253 16460
spec 16453 112 16461
refl 16446
law 16463
subst 16449 16445 16405 16462 16464
+ 16420 1
+ 17 16450
= 16466 16467
+ 112 8
= 159 16469
all 16470
spec 23 5 1778
spec 16471 16412 16472
spec 16468 112 16473
subst 16444 16446 16406 16465 16474
refl 16440
law 16476
subst 16443 16439 16406 16475 16477
+ 16421 1
+ 1108 16466
= 16479 16480
+ 4576 5
+ 16482 1
+ 4576 8
= 16483 16484
all 16485
spec 23 4292 1778
spec 16486 16413 16487
spec 16481 112 16488
subst 16438 16440 16407 16478 16489
refl 16433
law 16491
subst 16437 16432 16407 16490 16492
+ 16422 1
+ 6789 16479
= 16494 16495
+ 6959 1
+ 6958 8
= 16497 16498
all 16499
spec 23 6787 1778
spec 16500 16414 16501
spec 16496 112 16502
subst 16431 16433 16408 16493 16503
refl 16427
law 16505
subst 16430 16426 16408 16504 16506
+ 16423 1
+ 5 16494
= 16508 16509
spec 23 1 1778
spec 22 16415 16511
spec 16510 112 16512
subst 16425 16427 16409 16507 16513
= 16383 9438
= 16382 1
+ 51 6460
* 13 16517
+ 51 3037
* 7359 16519
= 16520 1
+ 6787 4292
+ 1 16522
+ 16523 16413
+ 6789 1108
+ 5 16525
+ 16526 16420
= 16527 1
+ 16522 16413
+ 1 16529
+ 16525 16420
+ 5 16531
= 16532 8
+ 16525 1
+ 6789 11858
= 16534 16535
spec 16500 4292 16501
spec 16536 16413 16537
refl 16530
law 16539
subst 16533 16529 16415 16538 16540
+ 16526 1
+ 5 16534
= 16542 16543
spec 22 16522 16511
spec 16544 16413 16545
subst 16528 16530 16416 16541 16546
* 1 16517
* 5 16517
+ 16548 16549
* 5 16519
* 17 16519
+ 16551 16552
= 16553 1
+ 16523 16549
+ 16526 16552
= 16556 16542
= 16552 1
* 5 6460
+ 1061 16559
* 17 3037
+ 8647 16561
= 16562 1
+ 5 16559
+ 17 16561
= 16565 25
+ 2871 1
* 17 16567
+ 16418 70
= 16568 16569
spec 7397 4603 7398
spec 16570 252 16571
refl 16564
law 16573
subst 16566 16559 16412 16572 16574
+ 1 16561
= 16562 16576
spec 53 5 1778
refl 16560
law 16579
subst 16577 1061 5 16578 16580
subst 16563 16564 16413 16575 16581
* 17 289
+ 8647 70
= 16583 16584
spec 7397 51 7398
spec 16585 6460 16586
subst 16558 16560 16413 16582 16587
refl 16555
law 16589
subst 16557 16549 16413 16588 16590
+ 1 16552
= 16553 16592
= 16551 1
* 1 6460
+ 52 16595
* 5 3037
+ 1061 16597
= 16598 1
+ 1 16595
+ 5 16597
= 16601 8
* 5 16567
+ 6789 59
= 16603 16604
spec 73 4603 7410
spec 16605 252 16606
refl 16600
law 16608
subst 16602 16595 16522 16607 16609
+ 1 16597
= 16598 16611
spec 53 1 1778
refl 16596
law 16614
subst 16612 52 1 16613 16615
subst 16599 16600 16523 16610 16616
* 5 289
+ 1061 59
= 16618 16619
spec 73 51 7410
spec 16620 6460 16621
subst 16594 16596 16523 16617 16622
refl 16550
law 16624
subst 16593 16548 16523 16623 16625
subst 16554 16555 16524 16591 16626
spec 7419 16517 7420
subst 16521 16550 16524 16627 16628
subst 16521 16524 16416 16547 16629
* 13 14678
* 7359 14708
= 16632 7417
= 14708 1
+ 6460 51
+ 3037 51
= 16636 1
+ 4603 3127
+ 2871 289
+ 51 16567
= 16639 16640
+ 2888 8
+ 5 2889
= 16642 16643
all 16644
spec 34 4603 1778
spec 16645 51 16646
spec 16641 252 16647
+ 4603 3157
+ 2871 3162
= 16650 16567
refl 16649
law 16652
subst 16651 3157 3127 3161 16653
+ 3037 1
+ 2871 2927
= 16655 16656
+ 6526 1
= 16658 16642
all 16659
spec 23 4603 1778
spec 16660 252 16661
spec 16657 51 16662
subst 16637 16649 16638 16654 16663
subst 16637 16638 16517 16648 16664
s 6460
= 1 16636
+ 6460 0
s 16668
+ 3037 0
s 16670
= 16671 193
add0 6460
law 16673
refl 16669
law 16675
subst 16672 16668 6460 16674 16676
addS 6460 0
law 16678
subst 16637 16669 16666 16677 16679
refl 16635
law 16681
subst 16667 16635 16666 16680 16682
= 14708 193
refl 14678
law 16685
subst 16684 4402 6460 6557 16686
subst 16634 16666 16635 16683 16687
subst 16634 16635 16517 16665 16688
refl 16631
law 16690
subst 16633 14678 16517 16689 16691
= 16382 14713
refl 16378
law 16694
subst 16693 8 13 7427 16695
subst 16516 16631 16518 16692 16696
subst 16516 16518 16416 16630 16697
refl 16379
law 16699
subst 16515 16378 16416 16698 16700
subst 16411 16417 16409 16514 16701
subst 16410 16379 16409 16702 16700
+ 16406 16523
+ 3315 127
+ 16418 16705
+ 17 16706
+ 16707 16526
= 16708 1
+ 4292 16405
+ 6787 16710
+ 1 16711
+ 5 16712
+ 1108 16706
+ 6789 16714
+ 5 16715
+ 17 16716
= 16717 1
+ 5 16711
+ 1 16719
+ 17 16715
+ 5 16721
= 16722 8
= 16721 1
+ 5 16710
+ 6787 16725
+ 17 16714
+ 6789 16727
= 16728 16436
+ 17 11858
+ 1108 25
= 16730 16731
+ 5 113
= 16469 16733
all 16734
spec 34 5 1778
spec 16735 4292 16736
spec 16732 16405 16737
refl 16726
law 16739
subst 16729 16725 16407 16738 16740
+ 17 16436
+ 6789 25
= 16742 16743
spec 16735 6787 16736
spec 16744 16710 16745
subst 16724 16726 16408 16741 16746
refl 16720
law 16748
subst 16723 16719 16408 16747 16749
spec 16735 1 16736
spec 32 16711 16751
subst 16718 16720 16409 16750 16752
+ 16405 16523
+ 5 16754
+ 16706 16526
+ 17 16756
= 16757 25
= 16756 1
+ 4292 16404
+ 6787 16760
+ 1 16761
+ 16403 16762
+ 1108 16705
+ 6789 16764
+ 5 16765
+ 16418 16766
= 16767 1
+ 16403 16761
+ 1 16769
+ 16418 16765
+ 5 16771
= 16772 8
= 16771 1
+ 16403 16760
+ 6787 16775
+ 16418 16764
+ 6789 16777
= 16778 16436
+ 16418 11858
+ 16418 1
+ 1108 16781
= 16780 16782
+ 16454 1
+ 5 16784
= 16457 16785
all 16786
spec 34 16403 1778
spec 16787 4292 16788
spec 16783 16404 16789
refl 16776
law 16791
subst 16779 16775 16710 16790 16792
+ 16418 16436
+ 6789 16781
= 16794 16795
spec 16787 6787 16788
spec 16796 16760 16797
subst 16774 16776 16711 16793 16798
refl 16770
law 16800
subst 16773 16769 16711 16799 16801
+ 16418 8
+ 5 16781
= 16803 16804
spec 16787 1 16788
spec 16805 16761 16806
subst 16768 16770 16712 16802 16807
+ 16404 16523
+ 16403 16809
+ 16705 16526
+ 16418 16811
= 16812 16781
= 16811 1
+ 4292 112
+ 6787 16815
+ 1 16816
+ 253 16817
+ 1108 127
+ 6789 16819
+ 5 16820
+ 3315 16821
= 16822 1
+ 253 16816
+ 1 16824
+ 3315 16820
+ 5 16826
= 16827 8
= 16826 1
+ 253 16815
+ 6787 16830
+ 3315 16819
+ 6789 16832
= 16833 16436
+ 3315 11858
+ 1108 16451
= 16835 16836
+ 3329 8
+ 5 3332
= 16838 16839
all 16840
spec 34 253 1778
spec 16841 4292 16842
spec 16837 112 16843
refl 16831
law 16845
subst 16834 16830 16760 16844 16846
+ 3315 16436
+ 6789 16451
= 16848 16849
spec 16841 6787 16842
spec 16850 16815 16851
subst 16829 16831 16761 16847 16852
refl 16825
law 16854
subst 16828 16824 16761 16853 16855
+ 3315 8
+ 5 16451
= 16857 16858
spec 16841 1 16842
spec 16859 16816 16860
subst 16823 16825 16762 16856 16861
+ 112 16523
+ 253 16863
+ 127 16526
+ 3315 16865
= 16866 16451
= 16865 1
+ 112 16522
+ 1 16869
+ 127 16525
+ 5 16871
= 16872 8
= 16871 1
+ 112 4292
+ 6787 16875
+ 127 1108
+ 6789 16877
= 16878 16436
spec 11704 4292 11705
refl 16876
law 16881
subst 16879 16875 16815 16880 16882
+ 127 16436
+ 6789 128
= 16884 16885
+ 252 8
+ 5 3788
= 16887 16888
all 16889
spec 34 112 1778
spec 16890 6787 16891
spec 16886 4292 16892
subst 16874 16876 16816 16883 16893
refl 16870
law 16895
subst 16873 16869 16816 16894 16896
+ 127 8
+ 5 128
= 16898 16899
spec 16890 1 16891
spec 16900 16522 16901
subst 16868 16870 16817 16897 16902
refl 16864
law 16904
subst 16867 16863 16817 16903 16905
+ 16705 1
+ 3315 128
= 16907 16908
+ 3329 5
+ 16910 1
= 16911 16838
all 16912
spec 23 253 1778
spec 16913 112 16914
spec 16909 16523 16915
subst 16814 16864 16818 16906 16916
subst 16814 16818 16762 16862 16917
refl 16810
law 16919
subst 16813 16809 16762 16918 16920
+ 16706 1
+ 16418 16907
= 16922 16923
spec 16459 16404 16460
spec 16924 16523 16925
subst 16759 16810 16763 16921 16926
subst 16759 16763 16712 16808 16927
refl 16755
law 16929
subst 16758 16754 16712 16928 16930
+ 16707 1
+ 17 16922
= 16932 16933
spec 16471 16405 16472
spec 16934 16523 16935
subst 16709 16755 16713 16931 16936
subst 16709 16713 16409 16753 16937
+ 16406 15258
+ 16707 16395
= 16940 16932
= 16395 1
* 16517 1
* 16519 5
= 16944 1
* 6460 1
+ 55 16946
* 3037 5
+ 218 16948
= 16949 1
+ 1 16946
+ 5 16948
= 16952 8
= 16948 1
+ 5949 4960
+ 5898 4940
= 16956 1
+ 6787 4960
+ 6789 4940
= 16959 16436
refl 16958
law 16961
subst 16960 4960 4292 4988 16962
+ 1 4940
= 16956 16964
refl 16955
law 16966
subst 16965 5949 6787 7001 16967
subst 16957 16958 16522 16963 16968
spec 6525 1 6532
subst 16954 16955 16522 16969 16970
refl 16951
law 16972
subst 16953 16946 16522 16971 16973
+ 1 16948
= 16949 16975
refl 16947
law 16977
subst 16976 55 1 5134 16978
subst 16950 16951 16523 16974 16979
* 16519 1
+ 55 6523
= 16981 16982
spec 3402 6460 3403
spec 16983 1 16984
subst 16945 16947 16523 16980 16985
= 16395 64
subst 16987 14678 16517 16689 16398
subst 16942 16943 16523 16986 16988
refl 16939
law 16990
subst 16941 15258 16523 16989 16991
+ 1 16395
= 16401 16993
= 16392 1
= 16392 9438
= 16391 1
= 16391 70
refl 16385
law 16999
subst 16998 14678 16517 16689 17000
subst 16997 16549 16413 16588 17001
refl 16386
law 17003
subst 16996 16385 16413 17002 17004
subst 16995 16439 16406 16475 17005
+ 16386 15258
refl 17007
law 17008
subst 16994 16386 16406 17006 17009
subst 16402 16939 16704 16992 17010
subst 16402 16704 16409 16938 17011
subst 16402 16409 16379 16703 17012
subst 16394 15258 17 16400 17013
subst 16384 16386 569 16390 17014
mp 16380 16381 17015
intro 17016
mp 16377 1778 17017
intro 17018
gen 17019
mp 16371 1778 17020
intro 17021
dne 17022
mp 16368 1778 17023
intro 17024
gen 17025
mp 522 16363 17026
intro 17027
dne 17028
mp 536 16357 17029
intro 17030
intro 17031
intro 17032
gen 17033
gen 17034
gen 17035
gen 17036
gen 17037
mp 546 16350 17038
intro 17039
* 723 1454
+ 112 17041
= 17042 1
* 1 7651
* 1 7453
* 17 7252
* 1 17046
+ 17 7453
+ 5 17048
+ 17047 17049
+ 17045 17050
+ 17044 17051
+ 64 17052
* 5 1454
+ 17054 112
* 17055 618
+ 17056 17
= 1 17057
= 17057 1
+ 17047 17048
+ 17045 17060
+ 17044 17061
+ 64 17062
+ 17063 5
* 5 7786
* 5 1604
* 112 7622
* 5 17067
+ 112 1604
+ 17068 17069
+ 17066 17070
+ 17065 17071
+ 7183 17072
+ 17073 17
= 17074 1
+ 17062 5
+ 64 17076
+ 17072 17
+ 7183 17078
= 17079 7185
= 17078 1
+ 17061 5
+ 17044 17082
+ 17071 17
+ 17065 17084
+ 17065 1
= 17085 17086
= 17084 1
+ 17060 5
+ 17045 17089
+ 17070 17
+ 17066 17091
+ 17066 1
= 17092 17093
= 17091 1
+ 17048 5
+ 17047 17096
+ 17069 17
+ 17068 17098
+ 17068 1
= 17099 17100
= 17098 1
+ 5 7453
+ 17 17103
+ 112 25
+ 17 113
= 17105 17106
all 16900
spec 34 17 1778
spec 17108 5 17109
spec 17107 7453 17110
+ 17 7506
+ 1604 17
+ 112 17113
= 17114 113
+ 1604 1
+ 1 1604
= 17116 17117
spec 15 7453 1778
spec 17118 5 17119
refl 17112
law 17121
subst 17115 7506 17103 17120 17122
+ 17069 1
+ 112 17116
= 17124 17125
+ 3358 1
= 17127 16898
all 17128
spec 23 17 1778
spec 17129 7453 17130
spec 17126 5 17131
subst 17102 17112 17104 17123 17132
subst 17102 17104 17049 17111 17133
refl 17097
law 17135
subst 17101 17096 17049 17134 17136
+ 17070 1
+ 17068 17124
= 17138 17139
* 17 6290
+ 17141 5
+ 17142 1
+ 17141 8
= 17143 17144
all 17145
spec 23 17047 1778
spec 17146 17048 17147
spec 17140 5 17148
subst 17095 17097 17050 17137 17149
refl 17090
law 17151
subst 17094 17089 17050 17150 17152
+ 17071 1
+ 17066 17138
= 17154 17155
* 17 4603
+ 17157 5
+ 17158 1
+ 17157 8
= 17159 17160
all 17161
spec 23 17045 1778
spec 17162 17060 17163
spec 17156 5 17164
subst 17088 17090 17051 17153 17165
refl 17083
law 17167
subst 17087 17082 17051 17166 17168
+ 17072 1
+ 17065 17154
= 17170 17171
* 17 854
+ 17173 5
+ 17174 1
+ 17173 8
= 17175 17176
all 17177
spec 23 17044 1778
spec 17178 17061 17179
spec 17172 5 17180
subst 17081 17083 17052 17169 17181
refl 17077
law 17183
subst 17080 17076 17052 17182 17184
+ 17073 1
+ 7183 17170
= 17186 17187
spec 7509 17062 7510
spec 17188 5 17189
subst 17075 17077 17053 17185 17190
= 17057 42
= 17056 1
+ 17045 17
+ 64 17194
* 17195 11679
+ 17066 112
+ 7183 17197
* 17198 5115
= 17199 1
+ 64 17044
+ 17201 17061
+ 7183 17065
+ 17203 1
+ 7183 17086
= 17204 17205
spec 7509 17044 7510
spec 17206 17061 17207
* 64 11679
* 17194 11679
+ 17209 17210
* 7183 5115
* 17197 5115
+ 17212 17213
= 17214 1
+ 17201 17210
+ 17203 17213
= 17217 17204
= 17213 1
+ 17045 17047
+ 17220 17048
+ 17066 17068
+ 17222 1
+ 17066 17100
= 17223 17224
spec 17162 17047 17163
spec 17225 17048 17226
* 17045 11679
* 17 11679
+ 17228 17229
* 17066 5115
* 112 5115
+ 17231 17232
= 17233 1
+ 17220 17229
+ 17222 17232
= 17236 17223
= 17232 1
+ 8647 7453
+ 4240 1604
= 17240 17117
refl 17239
law 17242
subst 17241 8647 17 8657 17243
spec 8664 112 8665
subst 17238 17239 17048 17244 17245
refl 17235
law 17247
subst 17237 17229 17048 17246 17248
+ 1 17232
= 17233 17250
= 17231 1
* 17045 51
* 17045 112
+ 17253 17254
* 17066 51
* 17066 127
+ 17256 17257
= 17258 1
+ 17045 17254
+ 17066 17257
= 17261 17093
= 17257 1
* 7453 112
* 1 17264
* 1604 127
* 5 17266
= 17267 59
* 1604 1
* 112 3360
= 17269 17270
spec 3347 112 3348
spec 17271 112 17272
refl 17265
law 17274
subst 17268 17264 17046 17273 17275
* 17066 1
* 5 17269
= 17277 17278
spec 85 7453 4981
spec 17279 112 17280
subst 17263 17265 17047 17276 17281
refl 17260
law 17283
subst 17262 17254 17047 17282 17284
+ 1 17257
= 17258 17286
spec 53 17045 1778
refl 17255
law 17289
subst 17287 17253 17045 17288 17290
subst 17259 17260 17220 17285 17291
* 17066 289
+ 17256 17277
= 17293 17294
* 17157 8
* 17157 5
* 17157 1
+ 17297 17298
= 17296 17299
all 17300
spec 74 17045 1778
spec 17301 51 17302
spec 17295 112 17303
subst 17252 17255 17220 17292 17304
refl 17230
law 17306
subst 17251 17228 17220 17305 17307
subst 17234 17235 17221 17249 17308
* 17197 1
+ 17277 311
= 17310 17311
* 17158 1
+ 17298 59
= 17313 17314
all 17315
spec 80 17045 1778
spec 17316 17 17317
spec 17312 11679 17318
subst 17219 17230 17221 17309 17319
subst 17219 17221 17061 17227 17320
refl 17216
law 17322
subst 17218 17210 17061 17321 17323
+ 1 17213
= 17214 17325
= 17212 1
* 64 51
* 64 112
+ 17328 17329
* 7183 51
* 7183 127
+ 17331 17332
= 17333 1
+ 64 17329
+ 7183 17332
= 17336 7185
* 7183 1
* 5 70
= 17338 17339
spec 85 5 4981
spec 17340 112 17341
refl 17335
law 17343
subst 17337 17329 17044 17342 17344
+ 1 17332
= 17333 17346
spec 53 64 1778
refl 17330
law 17349
subst 17347 17328 64 17348 17350
subst 17334 17335 17201 17345 17351
* 7183 289
+ 17331 17338
= 17353 17354
* 7453 8
* 7453 5
* 7453 1
+ 17357 17358
= 17356 17359
all 17360
spec 74 64 1778
spec 17361 51 17362
spec 17355 112 17363
subst 17327 17330 17201 17352 17364
refl 17211
law 17366
subst 17326 17209 17201 17365 17367
subst 17215 17216 17202 17324 17368
* 17198 1
+ 17338 17310
= 17370 17371
* 7506 1
+ 17358 59
= 17373 17374
all 17375
spec 80 64 1778
spec 17376 17194 17377
spec 17372 11679 17378
subst 17200 17211 17202 17369 17379
subst 17200 17202 17063 17208 17380
* 17195 356
* 17198 618
= 17383 17370
refl 17382
law 17385
subst 17384 356 11679 11720 17386
* 1 618
= 17056 17388
= 17055 1
+ 64 17045
+ 17391 17
+ 7183 17066
+ 17393 1
+ 7183 17093
= 17394 17395
spec 7509 17045 7510
spec 17396 17 17397
= 17055 7757
= 17054 1
* 1 17103
* 5 25
+ 7183 59
= 17402 17403
spec 73 5 7410
spec 17404 7453 17405
= 17054 59
= 1454 1
= 1454 42
spec 11542 17 11543
refl 502
law 17411
subst 17409 406 7453 17410 17412
subst 17408 7506 17103 17120 17413
refl 505
law 17415
subst 17407 502 17103 17414 17416
subst 17400 17401 17391 17406 17417
refl 506
law 17419
subst 17399 505 17391 17418 17420
subst 17390 17392 17195 17398 17421
refl 507
law 17423
subst 17389 506 17195 17422 17424
subst 17193 17382 17196 17387 17425
subst 17193 17196 17063 17381 17426
refl 508
law 17428
subst 17192 507 17063 17427 17429
subst 17059 17064 17053 17191 17430
subst 17058 508 17053 17431 17429
+ 17047 17103
+ 17045 17433
+ 17044 17434
+ 64 17435
+ 17 17436
+ 17 1604
+ 17068 17438
+ 17066 17439
+ 17065 17440
+ 7183 17441
+ 112 17442
= 17443 1
+ 17 17435
+ 64 17445
+ 112 17441
+ 7183 17447
= 17448 7185
= 17447 1
+ 17 17434
+ 17044 17451
+ 112 17440
+ 17065 17453
= 17454 17086
= 17453 1
+ 17 17433
+ 17045 17457
+ 112 17439
+ 17066 17459
= 17460 17093
= 17459 1
+ 17047 17104
+ 112 17438
+ 17068 17464
= 17465 17100
refl 17463
law 17467
subst 17466 17104 17049 17111 17468
+ 112 17100
+ 17068 113
= 17470 17471
spec 17108 17047 17109
spec 17472 17103 17473
subst 17462 17463 17050 17469 17474
refl 17458
law 17476
subst 17461 17457 17050 17475 17477
+ 112 17093
+ 17066 113
= 17479 17480
spec 17108 17045 17109
spec 17481 17433 17482
subst 17456 17458 17051 17478 17483
refl 17452
law 17485
subst 17455 17451 17051 17484 17486
+ 112 17086
+ 17065 113
= 17488 17489
spec 17108 17044 17109
spec 17490 17434 17491
subst 17450 17452 17052 17487 17492
refl 17446
law 17494
subst 17449 17445 17052 17493 17495
+ 112 7185
+ 7183 113
= 17497 17498
spec 17108 64 17109
spec 17499 17435 17500
subst 17444 17446 17053 17496 17501
= 17042 113
= 17041 1
+ 1 1016
+ 51 17505
* 17506 17103
* 5 127
+ 5 17508
+ 51 17509
* 17510 17438
= 17511 1
+ 17044 17220
+ 64 17513
+ 17103 17514
+ 17065 17222
+ 7183 17516
+ 17438 17517
= 17518 1
+ 17047 7453
+ 17045 17520
+ 17044 17521
+ 64 17522
+ 5 17523
+ 17068 1604
+ 17066 17525
+ 17065 17526
+ 7183 17527
+ 17 17528
= 17529 1
+ 5 17522
+ 64 17531
+ 17 17527
+ 7183 17533
= 17534 7185
= 17533 1
+ 5 17521
+ 17044 17537
+ 17 17526
+ 17065 17539
= 17540 17086
= 17539 1
+ 5 17520
+ 17045 17543
+ 17 17525
+ 17066 17545
= 17546 17093
+ 17 17100
+ 17068 25
= 17548 17549
spec 16735 17047 16736
spec 17550 7453 17551
refl 17544
law 17553
subst 17547 17543 17433 17552 17554
+ 17 17093
+ 17066 25
= 17556 17557
spec 16735 17045 16736
spec 17558 17520 17559
subst 17542 17544 17434 17555 17560
refl 17538
law 17562
subst 17541 17537 17434 17561 17563
+ 17 17086
+ 17065 25
= 17565 17566
spec 16735 17044 16736
spec 17567 17521 17568
subst 17536 17538 17435 17564 17569
refl 17532
law 17571
subst 17535 17531 17435 17570 17572
+ 17 7185
+ 7183 25
= 17574 17575
spec 16735 64 16736
spec 17576 17522 17577
subst 17530 17532 17436 17573 17578
+ 7453 17514
+ 5 17580
+ 1604 17517
+ 17 17582
= 17583 25
= 17582 1
+ 7453 17513
+ 64 17586
+ 1604 17516
+ 7183 17588
= 17589 7185
= 17588 1
+ 7453 17220
+ 17044 17592
+ 1604 17222
+ 17065 17594
= 17595 17086
= 17594 1
+ 7453 17047
+ 17045 17598
+ 1604 17068
+ 17066 17600
= 17601 17093
spec 17118 17047 17119
refl 17599
law 17604
subst 17602 17598 17520 17603 17605
+ 1604 17093
+ 17066 17116
= 17607 17608
+ 4603 8
+ 4603 1
+ 5 17611
= 17610 17612
all 17613
spec 34 7453 1778
spec 17614 17045 17615
spec 17609 17047 17616
subst 17597 17599 17521 17606 17617
refl 17593
law 17619
subst 17596 17592 17521 17618 17620
+ 1604 17086
+ 17065 17116
= 17622 17623
spec 17614 17044 17615
spec 17624 17220 17625
subst 17591 17593 17522 17621 17626
refl 17587
law 17628
subst 17590 17586 17522 17627 17629
+ 1604 7185
+ 7183 17116
= 17631 17632
spec 17614 64 17615
spec 17633 17513 17634
subst 17585 17587 17523 17630 17635
refl 17581
law 17637
subst 17584 17580 17523 17636 17638
+ 17438 1
+ 17 17116
= 17640 17641
spec 16471 7453 16472
spec 17642 17514 17643
subst 17519 17581 17524 17639 17644
subst 17519 17524 17436 17579 17645
* 51 17103
* 17505 17103
+ 17647 17648
* 51 17438
* 17509 17438
+ 17650 17651
= 17652 1
+ 17103 17648
+ 17438 17651
= 17655 17640
= 17651 1
+ 17044 17047
+ 17391 17658
+ 17065 17068
+ 17393 17660
= 17661 1
+ 17045 17658
+ 64 17663
+ 17066 17660
+ 7183 17665
= 17666 7185
+ 17066 17086
+ 17065 17093
= 17668 17669
+ 17157 1
+ 5 17671
= 17160 17672
all 17673
spec 34 17045 1778
spec 17674 17044 17675
spec 17670 17047 17676
refl 17664
law 17678
subst 17667 17663 17513 17677 17679
spec 17396 17658 17397
subst 17662 17664 17514 17680 17681
* 1016 17103
+ 17401 17683
* 5 17438
* 17508 17438
+ 17685 17686
= 17687 1
+ 17391 17683
+ 17393 17686
= 17690 17394
= 17686 1
* 1016 5
* 1016 7453
+ 17693 17694
* 17508 17
* 17508 1604
+ 17696 17697
= 17698 1
+ 17044 17694
+ 17065 17697
= 17701 17086
= 17697 1
* 112 7453
* 1 17704
* 127 1604
* 5 17706
= 17707 59
= 17706 1
* 406 112
* 1453 127
= 17711 4854
refl 17710
law 17713
subst 17712 406 7453 17410 17714
= 1 17711
* 1453 1
* 127 311
= 17717 17718
all 5376
spec 86 112 1778
spec 17720 17 17721
spec 17719 112 17722
subst 17716 17710 17704 17723 17714
subst 17709 17710 17264 17715 17724
subst 17709 17264 17046 17273 17725
refl 17705
law 17727
subst 17708 17704 17046 17726 17728
* 17508 1
* 5 3360
= 17730 17731
spec 85 112 4981
spec 17732 7453 17733
subst 17703 17705 17047 17729 17734
refl 17700
law 17736
subst 17702 17694 17047 17735 17737
+ 1 17697
= 17698 17739
= 17696 1
* 1 148
* 5 146
= 17743 59
refl 17742
law 17745
subst 17744 148 7651 11544 17746
spec 17732 5 17733
subst 17741 17742 17044 17747 17748
refl 17695
law 17750
subst 17740 17693 17044 17749 17751
subst 17699 17700 17658 17738 17752
* 17508 25
+ 17696 17730
= 17754 17755
* 17 252
* 17757 8
* 17757 5
* 17757 1
+ 17759 17760
= 17758 17761
all 17762
spec 74 1016 1778
spec 17763 5 17764
spec 17756 7453 17765
subst 17692 17695 17658 17753 17766
refl 17689
law 17768
subst 17691 17683 17658 17767 17769
+ 1 17686
= 17687 17771
refl 17684
law 17773
subst 17772 17401 17391 17406 17774
subst 17688 17689 17659 17770 17775
* 17509 1
+ 59 17730
= 17777 17778
spec 79 1016 7143
spec 17779 17103 17780
subst 17657 17684 17659 17776 17781
subst 17657 17659 17514 17682 17782
refl 17654
law 17784
subst 17656 17648 17514 17783 17785
+ 1 17651
= 17652 17787
= 17650 1
* 51 7453
+ 218 17790
* 51 1604
+ 3375 17792
= 17793 1
+ 5 17790
+ 17 17792
= 17796 25
spec 56 7453 1778
refl 17795
law 17799
subst 17797 17790 7453 17798 17800
+ 1 17792
= 17793 17802
refl 17791
law 17804
subst 17803 218 5 7218 17805
subst 17794 17795 17103 17801 17806
* 51 25
+ 3375 55
= 17808 17809
* 51 8
+ 218 55
= 17811 17812
all 17813
spec 74 51 1778
spec 17814 5 17815
spec 17810 7453 17816
subst 17789 17791 17103 17807 17817
refl 17649
law 17819
subst 17788 17647 17103 17818 17820
subst 17653 17654 17515 17786 17821
* 17510 1
+ 55 17777
= 17823 17824
spec 3402 17505 3403
spec 17825 17103 17826
subst 17512 17649 17515 17822 17827
subst 17512 17515 17436 17646 17828
* 17506 502
* 17510 1454
= 17831 17823
refl 17830
law 17833
subst 17832 502 17103 17414 17834
* 1 1454
= 17041 17836
= 723 1
+ 17505 51
+ 17509 51
= 17840 1
+ 51 1016
+ 1 17842
+ 5 289
= 17844 5851
spec 34 1 1778
spec 33 51 17846
spec 17845 1016 17847
+ 1016 51
+ 1 17849
+ 17508 51
+ 5 17851
= 17852 8
+ 17508 1
+ 1 17508
= 17854 17855
spec 15 1016 1778
spec 17856 51 17857
refl 17850
law 17859
subst 17853 17849 17842 17858 17860
+ 17509 1
+ 5 17854
= 17862 17863
spec 22 1016 16511
spec 17864 51 17865
subst 17841 17850 17843 17861 17866
subst 17841 17843 17506 17848 17867
s 17505
= 1 17840
+ 17505 0
s 17871
+ 17509 0
s 17873
= 17874 193
add0 17505
law 17876
refl 17872
law 17878
subst 17875 17871 17505 17877 17879
addS 17505 0
law 17881
subst 17841 17872 17869 17880 17882
refl 17839
law 17884
subst 17870 17839 17869 17883 17885
= 723 193
= 625 1
* 11679 1
* 5115 5
= 17890 1
+ 55 311
+ 218 1463
= 17893 1
+ 1 311
+ 5 1463
= 17896 8
spec 11542 1 11543
refl 17895
law 17899
subst 17897 311 1016 17898 17900
+ 1 1463
= 17893 17902
refl 17892
law 17904
subst 17903 55 1 5134 17905
subst 17894 17895 17505 17901 17906
spec 11698 1 11699
subst 17891 17892 17505 17907 17908
= 625 64
refl 361
law 17911
subst 17910 356 11679 11720 17912
subst 17888 17889 17505 17909 17913
refl 501
law 17915
subst 17887 361 17505 17914 17916
subst 17838 17869 17839 17886 17917
subst 17838 17839 17506 17868 17918
refl 503
law 17920
subst 17837 501 17506 17919 17921
subst 17504 17830 17507 17835 17922
subst 17504 17507 17436 17829 17923
refl 504
law 17925
subst 17503 503 17436 17924 17926
subst 17043 17437 17053 17502 17927
subst 17043 17053 508 17432 17928
gen 17929
gen 17930
gen 17931
gen 17932
mp 513 17040 17933
intro 17934
imp 480 15974
all 17936
imp 17937 89
all 17938
imp 17939 89
imp 204 17940
all 17941
spec 17941 1 1778
mp 92 17943 11301
intro 17944
imp 360 15974
all 17946
imp 17947 89
all 17948
imp 17949 89
imp 436 17950
imp 17941 17951
all 17952
= 7 0
imp 17954 89
all 17955
imp 17956 89
imp 17957 491
all 17958
imp 17959 89
all 17960
imp 17961 89
imp 97 17962
ind 17941
s 9332
* 17965 1
* 238 0
s 17967
= 17966 17968
imp 17969 89
all 17970
imp 17971 89
imp 17957 17972
all 17973
spec 17960 0 1778
spec 181 1 1778
imp 97 186
imp 236 17977
imp 108 8462
imp 10866 17979
all 17980
spec 125 193 1778
spec 17981 0 17982
spec 17978 1 17983
mp 17957 17984 1778
mp 97 17985 9541
mp 180 17976 17986
intro 17987
dne 17988
intro 17989
gen 17990
mp 17974 17975 17991
intro 17992
intro 17993
mp 17963 17964 17994
mp 436 7593 1778
mp 204 1778 17996
* 14708 17
s 17998
= 15984 17999
imp 18000 89
all 18001
imp 18002 89
imp 12802 18003
all 18004
imp 18005 89
all 18006
imp 18007 89
* 441 5
= 18009 16153
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
* 571 5
= 18016 16164
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 914 18023
imp 8312 18024
imp 14707 18025
imp 1621 18026
imp 2349 14752
imp 302 18028
all 18029
* 742 5
s 16189
= 18031 18032
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 436 18039
imp 14833 18040
imp 18030 18041
imp 11277 18042
all 18043
= 59 747
imp 18045 89
all 18046
imp 18047 89
imp 421 18048
imp 302 18049
all 18050
* 775 5
* 13975 1
s 18053
= 18052 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 436 18061
imp 432 18062
imp 18051 18063
imp 2654 18064
all 18065
all 18066
spec 457 112 1778
spec 18067 17 18068
spec 18044 17 18069
spec 18027 5 18070
mp 417 18071 1778
mp 428 18072 1778
mp 8308 18073 8349
mp 797 18074 1778
* 16290 17
s 18076
= 16318 18077
imp 18078 89
all 18079
imp 18080 89
imp 12817 18081
all 18082
imp 18083 89
all 18084
imp 18085 89
= 7 846
imp 18087 89
all 18088
imp 18089 89
* 14976 1
* 15007 17
s 18092
= 18091 18093
imp 18094 89
all 18095
imp 18096 89
imp 18090 18097
all 18098
imp 18099 89
all 18100
imp 18101 89
* 127 18077
+ 18103 17
* 16290 18104
s 18105
= 16318 18106
imp 18107 89
all 18108
imp 18109 89
imp 12817 18110
all 18111
* 17 16153
+ 18113 1
spec 18100 18114 1778
* 775 1
= 18116 5
imp 18117 89
all 18118
imp 18119 89
s 16395
* 16033 18121
* 112 18121
+ 18123 5
* 14708 18124
s 18125
= 1 18106
* 16290 1
s 18128
* 127 18129
+ 18130 1
* 16290 18131
s 18132
* 16292 18129
= 18133 18134
* 15007 1
s 18136
* 5 18137
+ 18138 1
* 15007 18139
s 18140
* 15007 5
s 18142
* 18143 18137
= 18141 18144
all 18145
spec 468 14708 1778
spec 18146 112 18147
spec 18135 5 18148
refl 18126
law 18150
subst 18127 18126 18122 18149 18151
imp 4551 89
* 16292 18077
= 16318 18154
imp 18155 89
all 18156
imp 18157 89
* 15007 252
s 18159
= 18116 18160
imp 18161 89
all 18162
imp 18163 89
* 18160 5
= 18116 18165
imp 18166 89
all 18167
imp 18168 89
imp 18164 18169
= 16245 17
imp 18171 89
all 18172
imp 18173 89
= 16245 69
imp 18175 89
all 18176
imp 18177 89
imp 18174 18178
all 18179
* 193 569
s 18181
spec 322 18182 1778
spec 18180 16033 18183
spec 18170 18121 18184
= 18091 18160
imp 18186 89
all 18187
imp 18188 89
imp 8895 18189
spec 18190 1 1778
spec 209 127 15927
spec 325 1 1778
spec 324 127 18193
mp 12817 18194 1778
mp 14120 18192 18195
mp 18153 18196 1778
mp 1462 18191 18197
mp 16322 18185 18198
mp 18158 1778 18199
intro 18200
* 15007 112
s 18202
* 18160 18203
= 18091 18204
imp 18205 89
all 18206
imp 18207 89
subst 4180 1 127 1778 4200
s 4643
* 18210 1
= 18211 5
imp 18212 89
all 18213
imp 18214 89
* 18121 16033
= 1 18154
* 16292 1
* 1 16292
= 18218 18219
spec 66 16033 1778
spec 18220 18121 18221
refl 18122
law 18223
subst 18217 18122 18216 18222 18224
* 13945 1
= 18226 18077
imp 18227 89
all 18228
imp 18229 89
= 18211 18203
imp 18231 89
all 18232
imp 18233 89
* 18203 5
= 18211 18235
imp 18236 89
all 18237
imp 18238 89
imp 18234 18239
s 4674
* 18241 1
= 18242 17
imp 18243 89
all 18244
imp 18245 89
= 18242 69
imp 18247 89
all 18248
imp 18249 89
imp 18246 18250
all 18251
spec 322 13917 1778
spec 18252 18121 18253
spec 18240 16033 18254
* 13917 17
= 18256 18121
spec 18228 17 1778
mp 18257 18258 1778
intro 18259
mp 18230 18255 18260
subst 18215 18216 18122 18225 18261
subst 18208 127 1 18209 18262
mp 18158 1778 18263
intro 18264
mp 18153 18201 18265
intro 18266
dne 18267
subst 18120 18122 18126 18152 18268
intro 18269
gen 18270
mp 18112 18115 18271
intro 18272
mp 18102 1778 18273
intro 18274
gen 18275
mp 18012 1778 18276
intro 18277
dne 18278
mp 18086 1778 18279
intro 18280
gen 18281
mp 18015 18075 18282
intro 18283
dne 18284
mp 18008 1778 18285
intro 18286
gen 18287
mp 17939 17997 18288
intro 18289
dne 18290
intro 18291
intro 18292
gen 18293
mp 17953 17995 18294
mp 17942 17945 18295
intro 18296
intro 18297
gen 18298
gen 18299
mp 500 17935 18300
intro 18301
* 17 11498
+ 18303 5
* 112 18304
s 18305
= 18306 1
* 5 1594
* 1 18308
+ 7146 7183
+ 18309 18310
+ 51 18311
s 406
* 18313 11498
= 1 18314
= 18314 1
+ 51 7183
+ 51 7146
* 18317 18318
+ 51 7453
* 18320 11532
= 18321 1
+ 18309 7183
+ 18318 18323
* 5 17046
+ 18325 7453
+ 11532 18326
= 18327 1
+ 7146 18323
+ 51 18329
+ 7651 18326
+ 51 18331
= 18332 289
+ 18325 1
+ 7651 18334
+ 18325 7667
= 18335 18336
spec 7791 18309 7792
spec 18337 7183 18338
refl 18330
law 18340
subst 18333 18329 18311 18339 18341
+ 11532 1
+ 51 7667
= 18343 18344
spec 5853 7146 5854
spec 18345 18323 18346
subst 18328 18330 18312 18342 18347
* 51 18318
* 7183 18318
+ 18349 18350
* 51 11532
* 7453 11532
+ 18352 18353
= 18354 1
+ 18318 18350
+ 11532 18353
= 18357 18343
= 18353 1
+ 7183 18309
spec 8544 18309 8545
* 7183 7146
+ 17331 18362
* 7453 51
* 7453 7651
+ 18364 18365
= 18366 1
+ 7183 18362
+ 7453 18365
= 18369 7455
= 18365 1
* 1 1594
* 5 18372
* 5 7252
* 17 18374
= 18375 1
* 64 1594
spec 17340 1594 17341
* 59 1594
* 69 7252
* 1 7252
= 18380 18381
refl 18379
law 18383
subst 18382 59 64 7189 18384
= 1 18380
* 148 1
* 112 59
= 18387 18388
all 18389
spec 86 5 1778
spec 18390 1 18391
spec 84 1594 18392
subst 18386 18379 18373 18393 18384
subst 18376 18379 18377 18385 18394
subst 18376 18377 18309 18378 18395
* 17 7146
* 5 18397
* 112 7651
* 17 18399
= 18400 70
= 18399 1
* 7146 17
* 7651 1
* 5 311
= 18404 18405
spec 85 17 4981
spec 18406 17 18407
* 70 17
* 148 112
= 18410 1016
refl 18409
law 18412
subst 18411 70 7146 7725 18413
= 1 18410
spec 3347 1 3348
spec 18389 17 18416
subst 18415 18409 18397 18417 18413
subst 18402 18409 18403 18414 18418
subst 18402 18403 18372 18408 18419
refl 18398
law 18421
subst 18401 18397 18372 18420 18422
* 17 311
= 17358 18424
spec 18390 17 18391
spec 18425 7146 18426
subst 18371 18398 18373 18423 18427
subst 18371 18373 18309 18396 18428
refl 18368
law 18430
subst 18370 18362 18309 18429 18431
+ 1 18365
= 18366 18433
spec 53 7183 1778
refl 18363
law 18436
subst 18434 17331 7183 18435 18437
subst 18367 18368 18360 18432 18438
* 7453 289
+ 18364 17358
= 18440 18441
* 1604 8
+ 1605 17269
= 18443 18444
all 18445
spec 74 7183 1778
spec 18446 51 18447
spec 18442 7146 18448
subst 18359 18363 18360 18439 18449
subst 18359 18360 18323 18361 18450
refl 18356
law 18452
subst 18358 18350 18323 18451 18453
+ 1 18353
= 18354 18455
= 18352 1
* 51 7146
+ 12099 18458
* 51 7651
+ 12099 18460
= 18461 1
+ 51 18458
+ 51 18460
= 18464 289
spec 56 7146 1778
refl 18463
law 18467
subst 18465 18458 7146 18466 18468
+ 1 18460
= 18461 18470
refl 18459
law 18472
subst 18471 12099 51 12100 18473
subst 18462 18463 18318 18469 18474
* 51 289
+ 12099 55
= 18476 18477
spec 17814 51 17815
spec 18478 7146 18479
subst 18457 18459 18318 18475 18480
refl 18351
law 18482
subst 18456 18349 18318 18481 18483
subst 18355 18356 18324 18454 18484
* 18320 1
+ 55 17358
= 18486 18487
spec 3402 7183 3403
spec 18488 18318 18489
subst 18322 18351 18324 18485 18490
subst 18322 18324 18312 18348 18491
* 18317 459
* 18320 11498
= 18494 18486
= 11498 1
+ 7146 51
+ 1 7651
= 7667 18498
spec 15 7146 1778
spec 18499 51 18500
s 7146
= 1 11535
= 11535 1
+ 7146 0
s 18505
= 11555 193
add0 7146
law 18508
refl 18506
law 18510
subst 18507 18505 7146 18509 18511
addS 7146 0
law 18513
subst 18504 18506 18502 18512 18514
refl 18497
law 18516
subst 18503 18497 18502 18515 18517
= 11498 193
refl 459
law 18520
subst 18519 70 7146 7725 18521
subst 18496 18502 18497 18518 18522
subst 18496 18497 18318 18501 18523
refl 18493
law 18525
subst 18495 459 18318 18524 18526
* 1 11498
= 18314 18528
= 18313 1
+ 7183 51
spec 8544 51 8545
s 7183
+ 7453 51
= 1 18534
= 18534 1
+ 7183 0
s 18537
+ 7453 0
s 18539
= 18540 193
add0 7183
law 18542
refl 18538
law 18544
subst 18541 18537 7183 18543 18545
addS 7183 0
law 18547
subst 18536 18538 18533 18546 18548
refl 18531
law 18550
subst 18535 18531 18533 18549 18551
= 18313 193
refl 464
law 18554
subst 18553 69 7183 8538 18555
subst 18530 18533 18531 18552 18556
subst 18530 18531 18317 18532 18557
refl 465
law 18559
subst 18529 464 18317 18558 18560
subst 18316 18493 18319 18527 18561
subst 18316 18319 18312 18492 18562
subst 18315 465 18312 18563 18560
+ 18311 51
+ 7651 7453
+ 18325 18566
+ 18567 51
= 18568 1
+ 51 18310
+ 18309 18570
+ 18325 289
+ 51 18334
= 18572 18573
* 17 17067
+ 18575 8
+ 18575 1
+ 5 18577
= 18576 18578
all 18579
spec 34 18309 1778
spec 18580 51 18581
spec 18574 18310 18582
+ 18310 51
+ 18309 18584
+ 18566 51
+ 18325 18586
= 18587 18334
= 18586 1
+ 7146 18317
+ 7651 289
= 18591 18344
spec 7791 51 7792
spec 18592 7183 18593
+ 7146 18531
+ 7651 18534
= 18596 7667
refl 18595
law 18598
subst 18597 18531 18317 18532 18599
+ 18566 1
+ 7651 7455
= 18601 18602
spec 7844 7183 7845
spec 18603 51 18604
subst 18589 18595 18590 18600 18605
subst 18589 18590 18570 18594 18606
refl 18585
law 18608
subst 18588 18584 18570 18607 18609
+ 18567 1
+ 18325 18601
= 18611 18612
+ 18575 5
+ 18614 1
= 18615 18576
all 18616
spec 23 18309 1778
spec 18617 18310 18618
spec 18613 51 18619
subst 18569 18585 18571 18610 18620
subst 18569 18571 18312 18583 18621
s 18311
= 1 18568
+ 18311 0
s 18625
+ 18567 0
s 18627
= 18628 193
add0 18311
law 18630
refl 18626
law 18632
subst 18629 18625 18311 18631 18633
addS 18311 0
law 18635
subst 18569 18626 18623 18634 18636
refl 18565
law 18638
subst 18624 18565 18623 18637 18639
= 18306 193
= 18305 1
* 1 7183
+ 18643 5
+ 1 18644
* 17 18645
* 5 7453
+ 18647 17
+ 5 18648
* 112 18649
= 18650 1
* 17 18644
+ 70 18652
* 112 18648
+ 148 18654
= 18655 1
+ 7146 18652
+ 7651 18654
= 18658 7667
= 18654 1
* 17 18643
+ 18661 69
* 112 18647
+ 18663 406
= 18664 1
+ 18309 69
+ 18325 406
= 18667 18334
refl 18666
law 18669
subst 18668 69 7183 8538 18670
= 18664 8655
= 18663 1
* 17 7183
* 1 18674
* 5 17704
= 18676 59
= 17704 1
* 7183 17
spec 18425 17 18426
* 69 17
= 17710 1016
refl 18681
law 18683
subst 18682 69 7183 8538 18684
= 1 17710
* 406 1
* 112 70
= 18687 18688
spec 3347 5 3348
spec 18689 17 18690
subst 18686 18681 18674 18691 18684
subst 18678 18681 18679 18685 18692
subst 18678 18679 18308 18680 18693
refl 18675
law 18695
subst 18677 18674 18308 18694 18696
* 7146 7183
spec 18406 7183 18407
* 70 7183
* 148 7453
= 18701 17045
refl 18700
law 18703
subst 18702 70 7146 7725 18704
= 1 18701
spec 18389 7183 18416
subst 18706 18700 18661 18707 18704
subst 18673 18700 18698 18705 18708
subst 18673 18698 18675 18699 18709
subst 18673 18675 18309 18697 18710
refl 18662
law 18712
subst 18672 18661 18309 18711 18713
subst 18665 18666 18323 18671 18714
+ 18647 1
* 112 18716
+ 18663 311
= 18717 18718
spec 7732 18643 7733
spec 18719 5 18720
subst 18660 18662 18323 18715 18721
refl 18657
law 18723
subst 18659 18652 18323 18722 18724
+ 1 18654
= 18655 18726
refl 18653
law 18728
subst 18727 70 7146 7725 18729
subst 18656 18657 18329 18725 18730
spec 7396 18644 7734
subst 18651 18653 18329 18731 18732
subst 18651 18329 18311 18339 18733
= 18305 311
= 18304 1
+ 18644 1
+ 18648 5
= 18738 1
+ 18643 13
+ 18647 8
+ 5 18716
= 18741 18742
* 17 1604
+ 18744 8
+ 18744 1
+ 5 18746
= 18745 18747
all 18748
spec 34 18643 1778
spec 18749 1 18750
spec 18743 5 18751
+ 18643 8
+ 18647 18
= 18754 18716
refl 18753
law 18756
subst 18755 8 13 7427 18757
+ 18648 1
+ 18647 25
= 18759 18760
+ 18744 5
+ 18762 1
= 18763 18745
all 18764
spec 23 18643 1778
spec 18765 5 18766
spec 18761 1 18767
subst 18739 18753 18740 18758 18768
subst 18739 18740 18645 18752 18769
= 18304 13
= 18303 1
* 5 18318
* 17 11532
= 18774 1
+ 5 18643
spec 6972 18643 6973
* 5 7146
+ 1061 18778
* 17 7651
+ 8647 18780
= 18781 1
+ 5 18778
+ 17 18780
= 18784 25
= 18780 1
* 64 17
spec 17340 17 17341
* 59 17
* 69 112
= 18790 1016
refl 18789
law 18792
subst 18791 59 64 7189 18793
= 1 18790
spec 84 17 18392
subst 18795 18789 18778 18796 18793
subst 18786 18789 18787 18794 18797
subst 18786 18787 18643 18788 18798
refl 18783
law 18800
subst 18785 18778 18643 18799 18801
+ 1 18780
= 18781 18803
refl 18779
law 18805
subst 18804 1061 5 16578 18806
subst 18782 18783 18776 18802 18807
spec 16585 7146 16586
subst 18775 18779 18776 18808 18809
subst 18775 18776 18644 18777 18810
= 18303 70
refl 460
law 18813
subst 18812 459 18318 18524 18814
subst 18772 18773 18644 18811 18815
refl 461
law 18817
subst 18771 460 18644 18816 18818
subst 18736 18737 18645 18770 18819
refl 462
law 18821
subst 18735 461 18645 18820 18822
subst 18642 18646 18311 18734 18823
refl 463
law 18825
subst 18641 462 18311 18824 18826
subst 18307 18623 18565 18640 18827
subst 18307 18565 18312 18622 18828
subst 18307 18312 465 18564 18829
gen 18830
gen 18831
gen 18832
mp 469 18302 18833
intro 18834
* 13305 5
* 13917 1
s 18837
= 18836 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
= 58 252
imp 18846 89
all 18847
spec 14706 193 1778
spec 293 1 1778
mp 293 18849 18850
= 113 127
imp 18852 89
all 18853
imp 18854 89
imp 692 186
imp 8608 18856
spec 17981 17 17982
spec 18857 112 18858
+ 193 5
= 18860 17
spec 478 5 1778
+ 6 17
= 18863 1
+ 51 13
+ 168 5
= 1 18866
= 18866 1
+ 8642 5
= 18869 1
+ 51 18
= 18871 289
refl 5851
law 18873
subst 18872 8 13 7427 18874
+ 8642 1
+ 51 25
= 18876 18877
spec 5853 5 5854
spec 18878 1 18879
subst 18870 5851 18865 18875 18880
= 18866 13
refl 7
law 18883
subst 18882 6 3398 8692 18884
subst 18868 5850 18865 18881 18885
subst 18867 7 18865 18886 18884
+ 289 5
spec 5853 1 5854
spec 5852 5 18889
= 18863 42
= 6 1
spec 15 1 1778
spec 14 51 18893
= 1 8671
= 8671 1
+ 1 0
s 18897
= 8677 193
add0 1
law 18900
refl 18898
law 18902
subst 18899 18897 1 18901 18903
addS 1 0
law 18905
subst 18896 18898 193 18904 18906
refl 11540
law 18908
subst 18895 11540 193 18907 18909
subst 18892 11540 289 18894 18910
refl 18860
law 18912
subst 18891 193 289 18911 18913
subst 18864 18888 18865 18890 18914
subst 18864 18865 7 18887 18915
subst 18864 7 17 1778 18916
mp 18861 18862 18917
intro 18918
mp 480 18859 18919
mp 18855 18920 1778
mp 914 18851 18921
* 14854 5
s 18226
= 18923 18924
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
* 13305 1
* 3701 3701
* 3701 18933
s 18934
= 18932 18935
imp 18936 89
all 18937
= 289 3701
imp 18939 89
all 18940
imp 18941 89
spec 404 437 1778
= 289 625
imp 18944 89
all 18945
imp 18946 89
imp 302 18947
imp 9282 18948
spec 309 168 1778
spec 18949 252 18950
mp 9278 18951 16131
mp 11277 18952 1778
mp 18942 18943 18953
* 620 747
s 18955
* 18956 5
s 18211
= 18957 18958
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
* 618 14853
* 11457 18966
+ 18967 5
* 14854 18968
= 18969 18924
imp 18970 89
all 18971
imp 18972 89
* 356 3701
* 1080 18974
+ 18975 1
spec 18963 18976 1778
* 13305 18976
* 13917 18975
s 18979
= 18978 18980
spec 18971 18975 1778
= 18969 1
* 13305 18975
+ 18984 18932
* 14854 18967
+ 18986 18923
= 18987 1
+ 18984 18935
* 14853 14853
* 14853 18990
s 18991
+ 18986 18992
= 18993 1
* 570 18975
s 18995
+ 18984 18996
* 3745 18967
s 18998
+ 18986 18999
= 19000 1
+ 13305 570
* 19002 18975
s 19003
+ 14854 3745
* 19005 18967
s 19006
* 1 18967
s 19008
= 19007 19009
= 1 13945
= 13945 1
+ 356 168
* 19013 569
s 19014
+ 618 356
* 19016 576
s 19017
= 19018 1
+ 3701 570
s 19020
= 1 19005
+ 14854 1
+ 14853 1
s 19024
= 19023 19025
spec 11 3701 1778
spec 19026 570 19027
refl 19002
law 19029
subst 19022 19002 19021 19028 19030
= 19018 193
* 19016 1
+ 628 361
= 19033 19034
+ 620 5
* 19036 1
+ 15437 59
= 19037 19038
all 19039
spec 80 356 1778
spec 19040 168 19041
spec 19035 569 19042
refl 19015
law 19044
subst 19032 19014 19020 19043 19045
subst 19019 19021 19002 19031 19046
s 2920
= 13945 19048
+ 356 17
s 19050
= 1 19016
addS 356 17
law 19053
refl 19013
law 19055
subst 19052 19013 19051 19054 19056
= 620 193
+ 618 112
= 1 19059
refl 19050
law 19061
subst 19060 19050 127 1778 19062
refl 618
law 19064
subst 19058 127 19050 19063 19065
subst 5146 19051 19013 19057 19066
refl 13917
law 19068
subst 19049 618 19013 19067 19069
subst 19012 19015 19002 19047 19070
subst 19011 13917 19002 19071 19069
refl 19004
law 19073
subst 19010 19002 13917 19072 19074
+ 18984 18995
s 19076
+ 18986 18998
s 19078
= 19079 193
= 1 19006
* 19005 1
* 14854 1
* 3745 1
+ 19083 19084
= 19082 19085
+ 18956 5
* 19087 1
* 18956 1
+ 19089 59
= 19088 19090
all 19091
spec 80 13305 1778
spec 19092 570 19093
spec 19086 18975 19094
refl 19003
law 19096
subst 19081 19003 19076 19095 19097
refl 19077
law 19099
subst 19080 19076 19003 19098 19100
addS 18984 18995
law 19102
subst 19001 19077 19004 19101 19103
subst 19001 19004 18980 19075 19104
+ 18986 193
= 18993 19106
= 1 18998
= 18998 1
* 168 1080
* 569 18974
* 19110 19111
* 576 18966
* 1 19113
= 19114 18991
* 356 11457
= 1 19116
= 19116 1
* 356 9344
* 356 17
* 618 19120
= 19121 628
refl 19119
law 19123
subst 19122 9344 569 1778 19124
+ 18647 7651
+ 7183 19126
+ 5 19127
= 1 19121
= 19121 1
+ 5 7183
* 11679 19131
* 5115 17048
= 19133 1
+ 19131 19126
+ 17048 1
+ 17 7455
= 19136 19137
spec 16471 7183 16472
spec 19138 19126 19139
* 51 19131
* 112 19131
+ 19141 19142
* 51 17048
* 127 17048
+ 19144 19145
= 19146 1
+ 19131 19142
+ 17048 19145
= 19149 19136
= 19145 1
+ 7651 18647
spec 11537 18647 11538
* 112 7183
+ 148 19154
* 127 7453
+ 146 19156
= 19157 1
+ 7651 19154
+ 7786 19156
= 19160 7788
= 19156 1
* 5 406
* 17 1453
= 19164 70
refl 19163
law 19166
subst 19165 406 7453 17410 19167
* 7651 17
* 7786 1
* 17 3360
= 19170 19171
spec 18390 112 18391
spec 19172 17 19173
* 148 17
* 146 112
= 19176 1016
refl 19175
law 19178
subst 19177 148 7651 11544 19179
= 1 19176
* 146 1
* 127 70
= 19182 19183
spec 17720 5 17721
spec 19184 17 19185
subst 19181 19175 19154 19186 19179
subst 19162 19175 19169 19180 19187
subst 19162 19169 19163 19174 19188
subst 19162 19163 18647 19168 19189
refl 19159
law 19191
subst 19161 19154 18647 19190 19192
+ 1 19156
= 19157 19194
refl 19155
law 19196
subst 19195 148 7651 11544 19197
subst 19158 19159 19152 19193 19198
* 127 25
+ 146 3360
= 19200 19201
* 252 8
+ 5120 4960
= 19203 19204
all 19205
spec 74 112 1778
spec 19206 5 19207
spec 19202 7183 19208
subst 19151 19155 19152 19199 19209
subst 19151 19152 19126 19153 19210
refl 19148
law 19212
subst 19150 19142 19126 19211 19213
+ 1 19145
= 19146 19215
= 19144 1
* 51 7183
+ 218 19218
+ 3375 17790
= 19220 1
+ 5 19218
+ 17 17790
= 19223 25
spec 56 7183 1778
refl 19222
law 19226
subst 19224 19218 7183 19225 19227
+ 1 17790
= 19220 19229
refl 19219
law 19231
subst 19230 218 5 7218 19232
subst 19221 19222 19131 19228 19233
spec 17810 7183 17816
subst 19217 19219 19131 19234 19235
refl 19143
law 19237
subst 19216 19141 19131 19236 19238
subst 19147 19148 19135 19214 19239
spec 11698 19131 11699
subst 19134 19143 19135 19240 19241
subst 19134 19135 19128 19140 19242
* 11679 9344
* 5115 19120
= 19245 5116
= 19120 1
* 8642 5
* 11679 17
= 19249 1
+ 218 69
+ 3375 406
= 19252 1
+ 5 69
+ 17 406
= 19255 25
refl 19254
law 19257
subst 19256 69 7183 8538 19258
= 19252 8655
refl 19251
law 19261
subst 19260 218 5 7218 19262
subst 19253 19254 19131 19259 19263
= 17889 17892
spec 3402 17 3403
spec 19265 5 19266
subst 19250 19251 19131 19264 19267
= 19120 7146
spec 7758 51 7759
= 1 11703
= 11703 1
= 11709 193
add0 17
law 19274
refl 8679
law 19276
subst 19273 8678 17 19275 19277
addS 17 0
law 19279
subst 19272 8679 168 19278 19280
refl 8673
law 19282
subst 19271 8673 168 19281 19283
subst 10304 8673 8642 19270 19284
refl 9344
law 19286
subst 19269 168 8642 19285 19287
subst 19247 19248 19131 19268 19288
refl 19244
law 19290
subst 19246 9344 19131 19289 19291
* 1 19120
= 19121 19293
subst 19294 356 11679 11720 19124
subst 19130 19244 19132 19292 19295
subst 19130 19132 19128 19243 19296
subst 19129 19119 19128 19297 19124
* 8642 11676
+ 17 7786
* 11679 19300
= 19301 1
+ 7183 18647
+ 11676 19303
+ 7453 18744
+ 19300 19305
= 19306 1
+ 7651 19303
+ 5 19308
+ 7786 19305
+ 17 19310
= 19311 25
= 19310 1
+ 7183 19152
+ 7786 18744
+ 7453 19315
= 19316 7455
refl 19314
law 19318
subst 19317 19152 19126 19153 19319
+ 7786 7455
+ 7453 7788
= 19321 19322
+ 854 8
+ 854 1
+ 5 19325
= 19324 19326
all 19327
spec 34 7651 1778
spec 19328 7183 19329
spec 19323 18647 19330
subst 19313 19314 19127 19320 19331
refl 19309
law 19333
subst 19312 19308 19127 19332 19334
+ 19300 1
+ 17 7788
= 19336 19337
spec 16471 7651 16472
spec 19338 19303 19339
subst 19307 19309 19128 19335 19340
* 51 11676
* 17 11676
+ 19342 19343
* 51 19300
* 112 19300
+ 19345 19346
= 19347 1
+ 11676 19343
+ 19300 19346
= 19350 19336
= 19346 1
+ 69 18780
* 112 7786
+ 406 19354
= 19355 1
+ 7183 18780
+ 7453 19354
= 19358 7455
= 19354 1
* 7183 112
spec 18425 112 18426
* 406 127
= 19363 4854
refl 18790
law 19365
subst 19364 69 7183 8538 19366
= 1 19363
spec 18689 112 18690
subst 19368 18790 18780 19369 19366
subst 19360 18790 19361 19367 19370
subst 19360 19361 18647 19362 19371
refl 19357
law 19373
subst 19359 18780 18647 19372 19374
+ 1 19354
= 19355 19376
refl 19353
law 19378
subst 19377 69 7183 8538 19379
subst 19356 19357 19303 19375 19380
* 112 25
+ 406 311
= 19382 19383
spec 7732 5 7733
spec 19384 7651 19385
subst 19352 19353 19303 19381 19386
refl 19349
law 19388
subst 19351 19343 19303 19387 19389
+ 1 19346
= 19347 19391
= 19345 1
+ 218 18460
* 51 7786
+ 3375 19395
= 19396 1
+ 5 18460
+ 17 19395
= 19399 25
spec 56 7651 1778
refl 19398
law 19402
subst 19400 18460 7651 19401 19403
+ 1 19395
= 19396 19405
refl 19394
law 19407
subst 19406 218 5 7218 19408
subst 19397 19398 11676 19404 19409
spec 17810 7651 17816
subst 19393 19394 11676 19410 19411
refl 19344
law 19413
subst 19392 19342 11676 19412 19414
subst 19348 19349 19304 19390 19415
spec 19265 11676 19266
subst 19302 19344 19304 19416 19417
subst 19302 19304 19128 19341 19418
* 8642 1080
* 11679 11457
= 19421 17889
refl 19420
law 19423
subst 19422 1080 11676 11724 19424
* 1 11457
= 19116 19426
refl 19110
law 19428
subst 19427 168 8642 19285 19429
subst 19118 19420 19299 19425 19430
subst 19118 19299 19128 19419 19431
subst 19118 19128 19119 19298 19432
subst 19118 19119 3701 19125 19433
subst 19117 19110 3701 19434 19429
* 14853 1
= 19436 18991
= 1 19113
= 19113 1
* 569 356
* 19440 3701
* 576 618
* 19442 14853
* 1 14853
= 19443 19444
spec 2921 356 2922
refl 19441
law 19447
subst 19445 19440 3701 19446 19448
= 1 19443
* 19442 1
* 576 628
= 19451 19452
spec 3070 356 3071
spec 19453 3701 19454
subst 19450 19441 19111 19455 19448
subst 19439 19441 18933 19449 19456
refl 19111
law 19458
subst 19438 19111 18933 19457 19459
refl 18934
law 19461
subst 19437 18933 19111 19460 19462
subst 19115 3701 19110 19435 19463
* 11457 1
* 3745 19465
* 19116 2919
= 19466 19467
* 13902 59
* 625 2932
= 19469 19470
all 19471
* 12241 59
* 989 70
= 19473 19474
all 19475
all 19476
spec 412 168 1778
spec 19477 569 19478
spec 19472 1080 19479
spec 19468 18974 19480
subst 19109 19112 18934 19464 19481
refl 18995
law 19483
subst 19108 18995 18934 19482 19484
refl 18989
law 19486
subst 19107 18934 18995 19485 19487
subst 18994 18997 18980 19105 19488
+ 18986 1
= 18987 19490
refl 18985
law 19492
subst 19491 18932 18935 1778 19493
subst 18988 18989 18980 19489 19494
+ 18967 1
* 14854 19496
+ 18986 19083
= 19497 19498
* 18956 8
+ 18957 19089
= 19500 19501
all 19502
spec 74 13305 1778
spec 19503 18975 19504
spec 19499 1 19505
subst 18983 18985 18980 19495 19506
mp 18981 18982 19507
intro 19508
mp 18973 18977 19509
intro 19510
mp 18965 1778 19511
intro 19512
gen 19513
mp 18938 18954 19514
intro 19515
dne 19516
mp 18931 1778 19517
intro 19518
gen 19519
mp 18848 18922 19520
intro 19521
dne 19522
mp 18845 1778 19523
intro 19524
gen 19525
mp 435 1778 19526
intro 19527
dne 19528
intro 19529
intro 19530
intro 19531
intro 19532
gen 19533
gen 19534
gen 19535
gen 19536
mp 458 18835 19537
intro 19538
* 1453 69
= 19540 1
* 112 83
* 112 69
* 127 19543
= 19544 1
* 112 17339
* 146 148
= 1 19547
spec 19184 70 19185
refl 408
law 19550
subst 19548 408 19546 19549 19551
= 19544 3360
= 19543 1
* 17 148
= 1 19555
= 19555 1
= 19555 70
refl 17339
law 19559
subst 19558 70 7146 7725 19560
subst 19557 18778 18643 18799 19561
subst 19556 17339 18643 19562 19560
* 17 64
= 19154 1
* 1 69
= 19163 59
refl 19566
law 19568
subst 19567 69 7183 8538 19569
* 7146 5
spec 18406 5 18407
* 70 5
= 19175 7146
refl 19573
law 19575
subst 19574 70 7146 7725 19576
= 1 19175
spec 18389 5 18416
subst 19578 19573 19564 19579 19576
subst 19565 19573 19571 19577 19580
subst 19565 19571 19566 19572 19581
subst 19565 19566 18643 19570 19582
= 19543 311
refl 83
law 19585
subst 19584 59 64 7189 19586
subst 19554 19564 18643 19583 19587
subst 19554 18643 17339 19563 19588
refl 19542
law 19590
subst 19553 83 17339 19589 19591
subst 19545 19546 408 19552 19592
spec 17719 59 17722
subst 19541 19542 408 19593 19594
gen 19595
gen 19596
gen 19597
gen 19598
mp 413 19539 19599
intro 19600
* 17 1594
s 19602
= 9347 19603
imp 19604 89
all 19605
imp 19606 89
s 59
* 6 19608
= 19609 399
spec 19605 19608 1778
s 64
* 193 19612
* 1 7107
s 19614
= 19613 19615
* 6 5
s 19617
* 13540 19618
= 19619 1
+ 7107 19614
+ 7107 19621
+ 7107 19622
+ 1 19623
+ 1 19624
+ 1 19625
+ 51 19626
+ 51 19627
* 193 193
* 193 19629
s 19630
* 6 6
* 6 19632
s 19633
= 1 19634
= 19634 1
+ 19627 51
+ 397 398
+ 397 19638
+ 397 19639
+ 5 19640
+ 5 19641
+ 5 19642
+ 51 19643
+ 19644 51
= 19645 1
+ 19626 51
+ 51 19647
+ 19643 51
+ 51 19649
= 19650 289
= 19649 1
+ 51 19625
+ 1 19653
spec 17845 19625 17847
+ 19625 51
+ 1 19656
+ 19642 51
+ 5 19658
= 19659 8
= 19658 1
+ 51 19624
+ 1 19662
spec 17845 19624 17847
+ 19624 51
+ 1 19665
+ 19641 51
+ 5 19667
= 19668 8
= 19667 1
+ 51 19623
+ 1 19671
spec 17845 19623 17847
+ 19623 51
+ 1 19674
+ 19640 51
+ 5 19676
= 19677 8
= 19676 1
+ 51 19622
+ 7107 19680
+ 397 289
+ 51 7322
= 19682 19683
+ 5 7331
= 7370 19685
all 19686
spec 34 7107 1778
spec 19687 51 19688
spec 19684 19622 19689
+ 19622 51
+ 7107 19691
+ 19639 51
+ 397 19693
= 19694 7322
= 19693 1
+ 51 19621
+ 7107 19697
spec 19684 19621 19689
+ 19621 51
+ 7107 19700
+ 19638 51
+ 397 19702
= 19703 7322
= 19702 1
+ 51 19614
+ 7107 19706
spec 19684 19614 19689
+ 19614 51
+ 7107 19709
+ 398 51
+ 397 19711
= 19712 7322
+ 398 1
+ 1 398
= 19714 19715
spec 15 19614 1778
spec 19716 51 19717
refl 19710
law 19719
subst 19713 19709 19706 19718 19720
+ 19638 1
+ 397 19714
= 19722 19723
spec 7372 19614 7373
spec 19724 51 19725
subst 19705 19710 19707 19721 19726
subst 19705 19707 19697 19708 19727
refl 19701
law 19729
subst 19704 19700 19697 19728 19730
+ 19639 1
+ 397 19722
= 19732 19733
spec 7372 19621 7373
spec 19734 51 19735
subst 19696 19701 19698 19731 19736
subst 19696 19698 19680 19699 19737
refl 19692
law 19739
subst 19695 19691 19680 19738 19740
+ 19640 1
+ 397 19732
= 19742 19743
spec 7372 19622 7373
spec 19744 51 19745
subst 19679 19692 19681 19741 19746
subst 19679 19681 19671 19690 19747
refl 19675
law 19749
subst 19678 19674 19671 19748 19750
+ 19641 1
+ 5 19742
= 19752 19753
spec 22 19623 16511
spec 19754 51 19755
subst 19670 19675 19672 19751 19756
subst 19670 19672 19662 19673 19757
refl 19666
law 19759
subst 19669 19665 19662 19758 19760
+ 19642 1
+ 5 19752
= 19762 19763
spec 22 19624 16511
spec 19764 51 19765
subst 19661 19666 19663 19761 19766
subst 19661 19663 19653 19664 19767
refl 19657
law 19769
subst 19660 19656 19653 19768 19770
+ 19643 1
+ 5 19762
= 19772 19773
spec 22 19625 16511
spec 19774 51 19775
subst 19652 19657 19654 19771 19776
subst 19652 19654 19627 19655 19777
refl 19648
law 19779
subst 19651 19647 19627 19778 19780
+ 19644 1
+ 51 19772
= 19782 19783
spec 5853 19626 5854
spec 19784 51 19785
subst 19646 19648 19628 19781 19786
s 19627
= 1 19645
+ 19627 0
s 19790
+ 19644 0
s 19792
= 19793 193
add0 19627
law 19795
refl 19791
law 19797
subst 19794 19790 19627 19796 19798
addS 19627 0
law 19800
subst 19646 19791 19788 19799 19801
refl 19637
law 19803
subst 19789 19637 19788 19802 19804
= 19634 193
= 19633 1
+ 1 7107
+ 1 19808
+ 51 19809
* 289 19810
+ 5 397
+ 5 19812
+ 51 19813
* 3398 19814
= 19815 1
+ 1 19622
+ 19810 19817
+ 5 19639
+ 19814 19819
= 19820 1
+ 19809 19817
+ 51 19822
+ 19813 19819
+ 51 19824
= 19825 289
= 19824 1
+ 19808 19817
+ 1 19828
+ 19812 19819
+ 5 19830
= 19831 8
= 19830 1
+ 7107 19817
+ 1 19834
+ 397 19819
+ 5 19836
= 19837 8
+ 397 8
+ 5 7322
= 19839 19840
spec 19687 1 19688
spec 19841 19622 19842
refl 19835
law 19844
subst 19838 19834 19624 19843 19845
+ 19812 1
= 19847 19840
spec 22 7107 16511
spec 19848 19817 19849
subst 19833 19835 19625 19846 19850
refl 19829
law 19852
subst 19832 19828 19625 19851 19853
+ 19813 1
+ 5 19847
= 19855 19856
spec 22 19808 16511
spec 19857 19817 19858
subst 19827 19829 19626 19854 19859
refl 19823
law 19861
subst 19826 19822 19626 19860 19862
+ 19814 1
+ 51 19855
= 19864 19865
spec 5853 19809 5854
spec 19866 19817 19867
subst 19821 19823 19627 19863 19868
* 51 19810
* 1 19810
+ 19870 19871
* 51 19814
* 5 19814
+ 19873 19874
= 19875 1
+ 19810 19871
+ 19814 19874
= 19878 19864
= 19874 1
* 1 19809
+ 52 19881
* 5 19813
+ 1061 19883
= 19884 1
+ 1 19881
+ 5 19883
= 19887 8
= 19883 1
* 1 19808
+ 7107 19890
* 5 19812
+ 397 19892
= 19893 7322
spec 7409 7107 7411
refl 19891
law 19896
subst 19894 19890 19621 19895 19897
spec 7409 19808 7411
subst 19889 19891 19622 19898 19899
refl 19886
law 19901
subst 19888 19881 19622 19900 19902
+ 1 19883
= 19884 19904
refl 19882
law 19906
subst 19905 52 1 16613 19907
subst 19885 19886 19817 19903 19908
spec 16620 19809 16621
subst 19880 19882 19817 19909 19910
refl 19877
law 19912
subst 19879 19871 19817 19911 19913
+ 1 19874
= 19875 19915
= 19873 1
* 51 19809
+ 12099 19918
* 51 19813
+ 12099 19920
= 19921 1
+ 51 19918
+ 51 19920
= 19924 289
= 19920 1
* 51 19808
+ 55 19927
* 51 19812
+ 218 19929
= 19930 1
+ 1 19927
+ 5 19929
= 19933 8
= 19929 1
* 51 7107
+ 55 19936
* 51 397
+ 218 19938
= 19939 1
+ 1 19936
+ 5 19938
= 19942 8
spec 56 7107 1778
refl 19941
law 19945
subst 19943 19936 7107 19944 19946
+ 1 19938
= 19939 19948
refl 19937
law 19950
subst 19949 55 1 5134 19951
subst 19940 19941 19808 19947 19952
spec 17814 1 17815
spec 17813 7107 19954
subst 19935 19937 19808 19953 19955
refl 19932
law 19957
subst 19934 19927 19808 19956 19958
+ 1 19929
= 19930 19960
refl 19928
law 19962
subst 19961 55 1 5134 19963
subst 19931 19932 19809 19959 19964
spec 17813 19808 19954
subst 19926 19928 19809 19965 19966
refl 19923
law 19968
subst 19925 19918 19809 19967 19969
+ 1 19920
= 19921 19971
refl 19919
law 19973
subst 19972 12099 51 12100 19974
subst 19922 19923 19810 19970 19975
spec 18478 19809 18479
subst 19917 19919 19810 19976 19977
refl 19872
law 19979
subst 19916 19870 19810 19978 19980
subst 19876 19877 19818 19914 19981
spec 3402 1 3403
spec 3401 19810 19983
subst 19816 19872 19818 19982 19984
subst 19816 19818 19627 19869 19985
* 289 19629
* 3398 19632
= 19988 3399
= 19632 1
* 289 289
* 3398 3398
= 19992 1
+ 289 19808
spec 5852 19808 18889
* 1 289
+ 18476 19996
* 51 3398
* 5 3398
+ 19998 19999
= 20000 1
+ 289 19996
+ 3398 19999
= 20003 5850
= 19999 1
+ 52 7107
+ 1061 397
= 20007 7525
refl 20006
law 20009
subst 20008 52 1 16613 20010
spec 16620 1 16621
subst 20005 20006 19808 20011 20012
refl 20002
law 20014
subst 20004 19996 19808 20013 20015
+ 1 19999
= 20000 20017
= 19998 1
+ 12099 218
= 20020 1
+ 51 55
+ 51 218
= 20023 289
refl 20022
law 20025
subst 20024 55 1 5134 20026
= 20020 7159
refl 18477
law 20029
subst 20028 12099 51 12100 20030
subst 20021 20022 289 20027 20031
spec 18478 1 18479
subst 20019 18477 289 20032 20033
refl 19997
law 20035
subst 20018 18476 289 20034 20036
subst 20001 20002 19994 20016 20037
spec 3401 289 19983
subst 19993 19997 19994 20038 20039
subst 19993 19994 19810 19995 20040
* 289 193
* 3398 6
= 20043 3399
refl 20042
law 20045
subst 20044 193 289 18911 20046
* 1 6
= 19632 20048
refl 19629
law 20050
subst 20049 193 289 18911 20051
subst 19990 20042 19991 20047 20052
subst 19990 19991 19810 20041 20053
refl 19987
law 20055
subst 19989 19629 19810 20054 20056
* 1 19632
= 19633 20058
refl 19630
law 20060
subst 20059 193 289 18911 20061
subst 19807 19987 19811 20057 20062
subst 19807 19811 19627 19986 20063
refl 19631
law 20065
subst 19806 19630 19627 20064 20066
subst 19636 19788 19637 19805 20067
subst 19636 19637 19628 19787 20068
subst 19635 19631 19628 20069 20066
+ 51 289
+ 51 19808
* 20071 20072
+ 51 3398
+ 51 19812
* 20074 20075
= 20076 1
+ 1 19817
+ 51 20078
+ 20072 20079
+ 5 19819
+ 51 20081
+ 20075 20082
= 20083 1
+ 19808 20079
+ 51 20085
+ 19812 20082
+ 51 20087
= 20088 289
= 20087 1
+ 7107 20079
+ 1 20091
+ 397 20082
+ 5 20093
= 20094 8
= 20093 1
+ 7107 20078
+ 51 20097
+ 397 20081
+ 51 20099
= 20100 289
= 20099 1
spec 19841 19817 19842
subst 20102 19835 19625 19846 20103
refl 20098
law 20105
subst 20101 20097 19625 20104 20106
spec 19684 20078 19689
subst 20096 20098 19653 20107 20108
refl 20092
law 20110
subst 20095 20091 19653 20109 20111
spec 19848 20079 19849
subst 20090 20092 19654 20112 20113
subst 20090 19654 19627 19655 20114
refl 20086
law 20116
subst 20089 20085 19627 20115 20117
+ 20075 1
+ 51 19847
= 20119 20120
spec 5853 19808 5854
spec 20121 20079 20122
subst 20084 20086 19628 20118 20123
* 51 20072
* 289 20072
+ 20125 20126
* 51 20075
* 3398 20075
+ 20128 20129
= 20130 1
+ 20072 20126
+ 20075 20129
= 20133 20119
= 20129 1
+ 1 19621
+ 20072 20136
+ 5 19638
+ 20075 20138
= 20139 1
+ 19808 20136
+ 51 20141
+ 19812 20138
+ 51 20143
= 20144 289
= 20143 1
+ 7107 20136
+ 1 20147
+ 397 20138
+ 5 20149
= 20150 8
spec 19841 19621 19842
refl 20148
law 20153
subst 20151 20147 19817 20152 20154
spec 19848 20136 19849
subst 20146 20148 20078 20155 20156
refl 20142
law 20158
subst 20145 20141 20078 20157 20159
spec 20121 20136 20122
subst 20140 20142 20079 20160 20161
* 1 20072
+ 20125 20163
* 5 20075
+ 20128 20165
= 20166 1
+ 20072 20163
+ 20075 20165
= 20169 20119
= 20165 1
+ 52 19890
+ 1061 19892
= 20173 1
+ 1 19890
+ 5 19892
= 20176 8
refl 20175
law 20178
subst 20177 19890 19621 19895 20179
+ 1 19892
= 20173 20181
refl 20172
law 20183
subst 20182 52 1 16613 20184
subst 20174 20175 20136 20180 20185
spec 16620 19808 16621
subst 20171 20172 20136 20186 20187
refl 20168
law 20189
subst 20170 20163 20136 20188 20190
+ 1 20165
= 20166 20192
= 20128 1
+ 12099 19927
+ 12099 19929
= 20196 1
+ 51 19927
+ 51 19929
= 20199 289
refl 20198
law 20201
subst 20200 19927 19808 19956 20202
= 20196 19960
refl 20195
law 20205
subst 20204 12099 51 12100 20206
subst 20197 20198 20072 20203 20207
spec 18478 19808 18479
subst 20194 20195 20072 20208 20209
refl 20164
law 20211
subst 20193 20125 20072 20210 20212
subst 20167 20168 20137 20191 20213
spec 3401 20072 19983
subst 20135 20164 20137 20214 20215
subst 20135 20137 20079 20162 20216
refl 20132
law 20218
subst 20134 20126 20079 20217 20219
+ 1 20129
= 20130 20221
refl 20127
law 20223
subst 20222 20125 20072 20210 20224
subst 20131 20132 20080 20220 20225
* 20074 1
+ 55 3399
= 20227 20228
spec 3402 289 3403
spec 20229 20072 20230
subst 20077 20127 20080 20226 20231
subst 20077 20080 19628 20124 20232
* 193 1
s 20234
* 20071 20235
* 20074 19618
= 20237 20227
= 19618 1
+ 19808 51
+ 19812 51
= 20241 1
+ 51 7107
+ 1 20243
spec 17845 7107 17847
+ 7107 51
+ 1 20246
+ 397 51
+ 5 20248
= 20249 8
= 7322 7525
spec 15 7107 1778
spec 20251 51 20252
refl 20247
law 20254
subst 20250 20246 20243 20253 20255
spec 19848 51 19849
subst 20242 20247 20244 20256 20257
subst 20242 20244 20072 20245 20258
s 19808
= 1 20241
+ 19808 0
s 20262
+ 19812 0
s 20264
= 20265 193
add0 19808
law 20267
refl 20263
law 20269
subst 20266 20262 19808 20268 20270
addS 19808 0
law 20272
subst 20242 20263 20260 20271 20273
refl 20240
law 20275
subst 20261 20240 20260 20274 20276
= 19618 193
= 19617 1
* 289 1
* 3398 5
= 20281 1
+ 55 7107
+ 218 397
= 20284 7525
refl 20283
law 20286
subst 20285 55 1 5134 20287
spec 3401 1 19983
subst 20282 20283 19808 20288 20289
= 19617 64
refl 20234
law 20292
subst 20291 193 289 18911 20293
subst 20279 20280 19808 20290 20294
refl 20235
law 20296
subst 20278 20234 19808 20295 20297
subst 20239 20260 20240 20277 20298
subst 20239 20240 20072 20259 20299
refl 20236
law 20301
subst 20238 20235 20072 20300 20302
* 1 19618
= 19619 20304
s 193
= 13540 1
+ 289 51
+ 3398 51
= 20309 1
+ 51 11540
+ 51 8671
= 20312 289
refl 20311
law 20314
subst 20313 11540 289 18894 20315
spec 5852 51 18889
subst 20310 20311 20071 20316 20317
s 289
= 1 20309
+ 289 0
s 20321
+ 3398 0
s 20323
= 20324 193
add0 289
law 20326
refl 20322
law 20328
subst 20325 20321 289 20327 20329
addS 289 0
law 20331
subst 20310 20322 20319 20330 20332
refl 20308
law 20334
subst 20320 20308 20319 20333 20335
= 13540 193
refl 20306
law 20338
subst 20337 193 289 18911 20339
subst 20307 20319 20308 20336 20340
subst 20307 20308 20071 20318 20341
* 20306 20235
refl 20343
law 20344
subst 20305 20306 20071 20342 20345
subst 19620 20236 20073 20303 20346
subst 19620 20073 19628 20233 20347
subst 19620 19628 19631 20070 20348
subst 19616 193 5 12782 20349
mp 19610 19611 20350
intro 20351
mp 19607 1778 20352
intro 20353
gen 20354
mp 196 12768 20355
intro 20356
dne 20357
intro 20358
gen 20359
mp 405 19601 20360
intro 20361
spec 198 1 1778
mp 192 20363 9603
intro 20364
gen 20365
mp 396 20362 20366
intro 20367
imp 383 89
all 20369
= 15238 17
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 673 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
* 193 5
spec 373 20381 1778
spec 20380 17 20382
imp 681 89
all 20384
imp 20385 89
spec 20384 1 1778
imp 15245 681
* 438 1
+ 20389 5
= 20390 569
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 13042 20395
imp 20396 89
imp 20397 13051
all 20398
= 376 576
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 242 20404
imp 20405 89
= 576 244
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 242 20411
imp 20412 89
imp 20406 20413
all 20414
all 20415
spec 387 112 1778
spec 20416 17 20417
spec 20399 5 20418
spec 20388 1 20419
mp 383 20420 1778
mp 251 20387 20421
intro 20422
mp 20386 1778 20423
intro 20424
gen 20425
mp 20370 20383 20426
intro 20427
dne 20428
gen 20429
gen 20430
gen 20431
mp 394 20368 20432
intro 20433
mp 382 1778 15384
intro 20435
dne 20436
mp 242 1778 20437
mp 380 1778 1778
intro 20439
intro 20440
mp 382 1778 20441
intro 20442
dne 20443
spec 521 1 1778
= 1 15397
subst 20446 376 127 1778 15405
subst 9323 376 244 15406 20447
mp 245 20445 20448
intro 20449
mp 523 1778 20450
intro 20451
gen 20452
mp 379 20444 20453
intro 20454
dne 20455
mp 248 20438 20456
intro 20457
intro 20458
gen 20459
gen 20460
gen 20461
gen 20462
mp 388 20434 20463
intro 20464
= 362 168
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
imp 360 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
imp 372 20475
all 20476
= 12787 0
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 12786 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
ind 372
+ 58 0
= 20489 0
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 293 20494
imp 20495 89
spec 20485 0 1778
mp 293 1778 18850
* 193 0
+ 20499 0
= 20500 0
spec 20491 0 1778
* 6 0
+ 20503 0
= 20504 1
mul0 193
law 20506
add0 20499
law 20508
subst 20505 20499 0 20507 20509
mp 20501 20502 20510
intro 20511
mp 20493 20498 20512
intro 20513
mp 20496 20497 20514
intro 20515
mp 20487 20488 20516
+ 628 5
= 20518 356
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 12802 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
mp 366 1778 1778
intro 20529
intro 20530
mp 368 1778 20531
intro 20532
dne 20533
+ 15437 5
= 20535 618
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 12817 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
= 6 356
imp 20546 89
= 13249 618
imp 20548 89
all 20549
imp 20550 89
+ 628 168
= 20552 356
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
imp 20551 20557
imp 20558 89
spec 20543 6 1778
imp 8670 89
= 13254 5
imp 20562 89
all 20563
imp 20564 89
imp 20561 20565
imp 8462 20566
spec 210 6 1778
spec 20567 356 20568
mp 14583 20569 1778
mp 20547 20570 1778
mp 20551 1778 20571
+ 361 6
= 20573 168
spec 20554 1 1778
+ 625 168
= 20576 1
s 362
s 15427
= 20579 193
refl 20578
law 20581
subst 20580 362 17 1778 20582
addS 361 5
law 20584
subst 20577 20578 168 20583 20585
mp 20574 20575 20586
intro 20587
mp 20556 20572 20588
intro 20589
mp 20559 20560 20590
intro 20591
mp 20545 1778 20592
intro 20593
+ 628 0
= 20595 356
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 9282 20600
imp 20601 89
spec 20543 0 1778
spec 293 112 1778
mp 9282 1778 20604
* 356 193
+ 20606 0
= 20607 168
spec 20597 193 1778
+ 15840 0
= 20610 1
+ 361 356
= 15691 1
+ 64 1
+ 64 168
= 20614 20615
= 1 168
refl 6
law 20618
subst 20617 6 356 1778 20619
subst 10312 356 6 20620 8557
+ 58 6
refl 20622
law 20623
subst 20616 6 356 20621 20624
subst 20613 20573 168 20586 20625
mulS 356 1
law 20627
add0 20606
law 20629
subst 20611 20606 20612 20628 20630
subst 20611 20612 168 20626 20631
mp 20608 20609 20632
intro 20633
mp 20599 20605 20634
intro 20635
mp 20602 20603 20636
intro 20637
mp 20545 1778 20638
intro 20639
mp 20547 20594 20640
intro 20641
dne 20642
mp 20545 1778 20643
intro 20644
gen 20645
mp 365 20534 20646
intro 20647
dne 20648
intro 20649
mp 368 1778 15583
intro 20651
dne 20652
mp 360 20650 20653
mp 20528 1778 20654
intro 20655
gen 20656
mp 371 1778 20657
intro 20658
dne 20659
intro 20660
gen 20661
mp 20477 20517 20662
gen 20663
mp 374 20465 20664
intro 20665
= 8 356
imp 20667 89
all 20668
imp 20669 89
imp 20670 341
imp 302 20671
all 20672
imp 20673 345
imp 20674 89
imp 20675 89
imp 302 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 353 20681
all 20682
= 8 0
imp 20684 89
all 20685
imp 20686 89
imp 20687 341
imp 302 20688
all 20689
imp 20690 200
imp 20691 89
imp 20692 89
imp 302 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
ind 353
= 59 168
imp 20700 89
all 20701
imp 20702 89
imp 20687 20703
imp 302 20704
all 20705
imp 102 89
imp 20706 20707
imp 20708 89
imp 20709 89
imp 293 20710
imp 20711 89
spec 20696 193 1778
= 289 0
imp 20714 89
all 20715
imp 20716 89
spec 181 0 1778
spec 9287 1 9288
spec 9286 0 20719
mp 302 20720 1778
mp 20687 20721 1778
mp 20717 20718 20722
intro 20723
dne 20724
intro 20725
intro 20726
gen 20727
mp 20706 1778 20728
mp 102 20729 7592
intro 20730
mp 20709 20498 20731
intro 20732
mp 20712 20713 20733
intro 20734
mp 20698 20699 20735
= 8 618
imp 20737 89
all 20738
imp 20739 89
imp 20740 341
imp 302 20741
all 20742
imp 692 89
imp 20743 20744
imp 20745 89
imp 20746 89
imp 302 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
* 5 168
= 289 20753
imp 20754 89
all 20755
imp 20756 89
* 17 356
= 59 20758
imp 20759 89
all 20760
imp 20761 89
imp 20670 20762
imp 302 20763
all 20764
= 113 20753
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
imp 20765 20770
imp 20771 89
imp 20772 89
imp 20757 20773
imp 20774 89
spec 20750 20048 1778
spec 308 6 11428
mp 302 20777 1778
spec 293 5 1778
mp 9623 20778 20779
mp 20757 1778 20780
imp 20617 89
= 70 112
imp 20783 89
all 20784
imp 20785 89
= 70 148
imp 20787 89
all 20788
imp 20789 89
imp 20786 20790
spec 322 1 1778
spec 321 5 20792
spec 20791 168 20793
imp 421 473
imp 302 20795
spec 20796 1 1778
mp 302 20797 1778
spec 324 17 18193
spec 209 168 15927
mp 20670 20800 1778
mp 20782 20801 1778
mp 360 20799 20802
mp 337 20798 20803
mp 341 20794 20804
mp 20762 1778 20805
intro 20806
= 64 20753
spec 20760 5 1778
= 7146 20758
subst 4180 1 168 1778 4200
* 1 356
= 361 20812
spec 66 168 1778
spec 20813 5 20814
subst 20810 168 1 20811 20815
mp 20808 20809 20816
intro 20817
mp 20762 1778 20818
intro 20819
mp 20782 20807 20820
intro 20821
dne 20822
intro 20823
intro 20824
gen 20825
mp 20765 1778 20826
= 8 20753
imp 20828 89
all 20829
imp 20830 89
spec 14376 1 14377
spec 10295 20048 20832
mp 121 20833 1778
spec 332 1 1778
spec 331 6 20835
mp 9623 20836 20779
mp 20831 20834 20837
mp 20769 20827 20838
intro 20839
mp 20772 20781 20840
intro 20841
mp 20775 20776 20842
intro 20843
intro 20844
mp 121 1778 1778
intro 20846
intro 20847
mp 346 1778 20848
intro 20849
dne 20850
mp 121 20845 20851
intro 20852
mp 344 1778 1778
intro 20854
intro 20855
mp 346 1778 20856
intro 20857
dne 20858
mp 344 20853 20859
intro 20860
mp 347 1778 1778
intro 20862
intro 20863
mp 349 1778 20864
intro 20865
dne 20866
mp 347 20861 20867
intro 20868
mp 349 1778 14544
intro 20870
dne 20871
mp 302 20869 20872
intro 20873
mp 350 20874 1778
mp 20752 1778 20875
intro 20876
gen 20877
mp 352 1778 20878
intro 20879
dne 20880
intro 20881
gen 20882
mp 20683 20736 20883
gen 20884
mp 355 20666 20885
intro 20886
+ 8647 1
= 20888 69
imp 20889 89
all 20890
imp 20891 89
= 25 8647
imp 20893 89
all 20894
imp 20895 89
= 113 4240
imp 20897 89
all 20898
imp 20899 89
+ 4240 1
= 20901 5
imp 20902 89
all 20903
imp 20904 89
imp 20905 121
imp 20900 20906
spec 10296 1061 10297
spec 20907 59 20908
= 5 1061
spec 10617 1061 10618
= 1 8647
refl 1061
law 20913
subst 20912 1061 5 16578 20914
mp 20910 20911 20915
mp 20896 20909 20916
= 20901 148
imp 20918 89
all 20919
imp 20920 89
imp 302 20921
imp 8308 20922
all 8318
spec 10942 5 10943
spec 20924 51 20925
spec 20923 1 20926
mp 14575 20927 14577
mp 302 20928 1778
mp 20892 20917 20929
intro 20930
gen 20931
gen 20932
mp 333 20887 20933
intro 20934
+ 8673 1
= 20936 8671
imp 20937 89
all 20938
imp 20939 89
= 17127 18
imp 20941 89
all 20942
imp 20943 89
imp 20944 10293
all 20945
spec 166 5 1778
spec 20946 1 20947
spec 164 51 20948
= 169 8671
imp 20950 89
all 20951
imp 20952 89
= 20936 168
imp 20954 89
all 20955
imp 20956 89
+ 11703 1
= 20958 356
imp 20959 89
all 20960
imp 20961 89
= 20958 5
imp 20963 89
all 20964
imp 20965 89
imp 8462 20966
imp 20962 20967
+ 5147 1
= 20969 17
imp 20970 89
all 20971
imp 20972 89
= 20969 5
imp 20974 89
all 20975
imp 20976 89
imp 108 20977
imp 20973 20978
all 20979
spec 125 8671 1778
spec 20980 6 20981
spec 20968 11540 20982
= 8671 6
imp 8675 20966
spec 110 8671 1778
spec 20985 6 20986
subst 20617 6 3398 8692 20619
subst 8675 3398 6 20988 8672
mp 20984 20987 20989
mp 20957 20983 20990
= 7 8671
imp 20992 89
all 20993
imp 20994 89
imp 186 8462
imp 9331 20996
spec 12426 193 12427
spec 20997 11540 20998
mp 173 20999 1778
= 193 11540
imp 18892 186
spec 110 193 1778
spec 21002 11540 21003
subst 18895 11540 289 18894 18909
subst 18892 289 11540 21005 18911
mp 21001 21004 21006
mp 20995 21000 21007
mp 20953 20991 21008
mp 20940 20949 21009
intro 21010
gen 21011
gen 21012
mp 326 20935 21013
intro 21014
= 3360 406
imp 21016 89
all 21017
imp 21018 89
* 112 64
= 21020 69
spec 21017 64 1778
* 127 7183
= 21023 1
* 311 5
* 1463 17
= 21026 7146
refl 21025
law 21028
subst 21027 311 17 1778 21029
= 1 21026
spec 17720 1 17721
spec 3346 5 21032
subst 21031 21025 21020 21033 21029
subst 21024 21025 69 21030 21034
mp 21021 21022 21035
intro 21036
mp 21019 1778 21037
intro 21038
gen 21039
mp 314 1778 21040
intro 21041
dne 21042
intro 21043
gen 21044
gen 21045
gen 21046
mp 323 21015 21047
intro 21048
+ 12099 1
= 21050 69
imp 21051 89
all 21052
imp 21053 89
= 289 12099
imp 21055 89
all 21056
imp 21057 89
= 21050 5
imp 21059 89
all 21060
imp 21061 89
imp 21062 302
imp 21058 21063
spec 9287 12099 9288
spec 21064 59 21065
= 51 12099
imp 11817 302
spec 110 51 1778
spec 21068 12099 21069
= 1 12099
refl 12099
law 21072
subst 21071 12099 51 12100 21073
mp 21067 21070 21074
mp 21058 21066 21075
= 21050 148
imp 21077 89
all 21078
imp 21079 89
imp 302 21080
imp 550 21081
= 16111 1463
imp 21083 89
all 21084
imp 21085 89
imp 108 21086
imp 417 21087
all 21088
spec 16126 5 16127
spec 21089 51 21090
spec 21082 1 21091
mp 298 21092 1778
mp 302 21093 1778
mp 21054 21076 21094
intro 21095
intro 21096
gen 21097
gen 21098
mp 310 21049 21099
intro 21100
gen 9629
mp 294 21101 21102
intro 21103
= 51 225
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 223 21109
imp 21110 89
= 51 244
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
imp 242 21116
imp 21117 89
s 17508
+ 21119 1
= 21120 258
imp 21121 89
all 21122
imp 21123 89
+ 263 17508
= 51 21125
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 21124 21130
imp 21131 89
imp 21118 21132
imp 236 21133
all 21134
all 21135
imp 21111 89
imp 21136 21137
imp 21138 89
imp 21139 89
imp 21111 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
spec 285 51 1778
s 12099
= 217 21147
imp 21148 89
all 21149
imp 21150 89
* 1 21147
+ 21152 51
= 51 21153
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 21151 21158
imp 21159 89
* 168 51
s 21161
= 7 21162
imp 21163 89
all 21164
imp 21165 89
* 1 21162
+ 21167 5
= 51 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21166 21173
imp 21174 89
+ 11550 1
* 256 51
s 21177
= 21176 21178
imp 21179 89
all 21180
imp 21181 89
* 1 21178
+ 21183 7651
= 51 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 21182 21189
imp 21190 89
imp 21175 21191
imp 236 21192
all 21193
all 21194
imp 21160 89
imp 21195 21196
imp 21197 89
imp 21198 89
imp 21160 21199
imp 21200 89
spec 21143 51 1778
+ 216 0
= 21203 21147
spec 21149 0 1778
= 21203 1
= 1 21147
= 21147 1
= 21147 193
refl 21147
law 21210
subst 21209 12099 51 12100 21211
subst 21208 216 5212 5256 21212
subst 21207 21147 5212 21213 21211
+ 5212 0
add0 5212
law 21216
= 21203 18897
refl 21203
law 21219
subst 21218 216 5212 5256 21220
subst 21206 21215 5212 21217 21221
subst 21206 5212 21147 21214 21222
mp 21204 21205 21223
intro 21224
mp 21151 1778 21225
* 0 21147
+ 21227 51
= 51 21228
spec 21155 0 1778
= 1 21228
= 21228 1
+ 0 51
spec 3 51 1778
= 21228 11540
= 21227 1
* 0 5212
spec 49 5212 1778
= 21227 48
refl 21227
law 21240
subst 21239 21147 5212 21213 21241
subst 21236 21237 0 21238 21242
refl 21228
law 21244
subst 21235 21227 0 21243 21245
subst 21232 21233 51 21234 21246
subst 21231 21228 51 21247 21245
mp 21229 21230 21248
intro 21249
mp 21157 21226 21250
intro 21251
mp 21160 1778 21252
mp 21195 1778 14639
mp 21160 21254 21252
intro 21255
mp 21198 21253 21256
intro 21257
mp 21201 21202 21258
intro 21259
mp 21145 21146 21260
intro 21261
gen 21262
mp 288 21104 21263
intro 21264
spec 12426 1 12427
spec 17980 5 21266
spec 13521 1 13522
mp 108 21268 1778
mp 187 21269 1778
mp 186 21267 21270
mp 204 21271 1778
mp 14620 14621 21272
intro 21273
dne 21274
intro 21275
intro 21276
gen 21277
gen 21278
mp 215 21265 21279
intro 21280
mp 192 20363 1778
spec 1207 1 1778
+ 618 5
= 21284 1
= 1 133
refl 135
law 21287
subst 21286 135 17 1778 21288
subst 1411 17 135 21289 4565
= 21284 128
+ 51 7757
+ 112 193
+ 127 6
= 1 21294
= 21294 1
+ 112 289
+ 127 3398
= 21298 1
+ 51 113
+ 51 3358
= 21301 289
spec 11704 1 11705
refl 21300
law 21304
subst 21302 113 7757 21303 21305
+ 127 289
+ 51 128
= 21307 21308
spec 16890 51 16891
spec 21309 1 21310
subst 21299 21300 21292 21306 21311
= 21294 128
refl 21293
law 21314
subst 21313 193 289 18911 21315
subst 21296 21297 21292 21312 21316
subst 21295 21293 21292 21317 21315
+ 11679 1
+ 5115 5
= 21320 1
+ 5115 1
= 21322 21308
spec 5853 112 5854
spec 21323 1 21324
subst 21321 21300 21292 21306 21325
= 21284 13
refl 722
law 21328
subst 21327 356 11679 11720 21329
subst 21285 21319 21292 21326 21330
subst 21285 21292 21293 21318 21331
subst 21291 193 5 12782 21332
subst 21285 135 17 21290 21333
mp 10863 21283 21334
intro 21335
mp 1209 1778 21336
intro 21337
gen 21338
mp 196 21282 21339
intro 21340
dne 21341
mp 10866 1778 21342
intro 21343
= 112 113
= 1 4222
refl 8678
law 21347
subst 21346 8678 17 19275 21348
subst 21345 0 1 9601 21349
subst 9075 25 5 1778 21350
mp 37 1778 21351
intro 21352
dne 21353
mp 10866 1778 21354
intro 21355
mp 192 21344 21356
intro 21357
dne 21358
mp 10866 1778 21359
intro 21360
gen 21361
mp 107 1778 21362
intro 21363
dne 21364
intro 21365
intro 21366
gen 21367
gen 21368
mp 211 21281 21369
intro 21370
imp 186 89
= 8 168
imp 21373 89
all 21374
imp 21375 89
imp 21372 21376
all 21377
imp 206 21378
all 21379
imp 97 89
imp 21381 20687
all 21382
ind 206
mp 97 1778 9541
intro 21385
dne 21386
intro 21387
gen 21388
mp 21383 21384 21389
= 25 356
imp 21391 89
all 21392
imp 21393 89
spec 175 1 1778
spec 174 17 21395
imp 20744 421
spec 21397 1 1778
spec 2281 1 2282
mp 121 21399 1778
subst 1390 193 5 12782 21400
mp 10866 1778 21401
intro 21402
mp 345 21398 21403
mp 337 21396 21404
subst 20740 193 5 12782 21405
mp 21394 1778 21406
intro 21407
gen 21408
mp 196 21282 21409
intro 21410
dne 21411
mp 21376 1778 21412
intro 21413
spec 97 6 1778
subst 20670 0 1 9601 21415
mp 21376 1778 21416
intro 21417
mp 192 21414 21418
intro 21419
dne 21420
intro 21421
gen 21422
intro 21423
gen 21424
mp 21380 21390 21425
mp 207 21371 21426
intro 21427
= 193 0
imp 21429 89
= 6 193
imp 21431 89
all 21432
imp 21433 89
imp 21430 21434
imp 198 21435
all 21436
imp 12723 89
= 0 193
imp 21439 89
all 21440
imp 21441 89
imp 21438 21442
ind 198
mp 12723 1778 9004
intro 21445
dne 21446
intro 21447
mp 21443 21444 21448
= 193 193
spec 21432 1 1778
refl 193
law 21452
mp 21450 21451 21453
intro 21454
intro 21455
intro 21456
gen 21457
mp 21437 21449 21458
mp 199 21428 21459
intro 21460
mp 186 21267 1778
spec 110 1 1778
spec 109 5 21463
subst 1430 5 1 1778 4170
mp 4180 21464 21465
mp 204 21462 21466
mp 14620 14621 21467
intro 21468
intro 21469
gen 21470
gen 21471
mp 190 21461 21472
intro 21473
nz 1
law 21475
+ 5 193
= 21477 8676
+ 1 6
= 21479 18897
= 6 0
imp 21480 21481
+ 1 168
= 21483 13
= 168 5
imp 21484 21485
all 21486
spec 46 193 1778
spec 21487 0 21488
spec 21482 5 21489
+ 17 6
= 21491 1
= 1 8678
refl 8676
law 21494
subst 21493 8676 5 8682 21495
subst 18868 5 8676 21496 1778
+ 17 3398
= 21498 1
+ 17 289
= 21500 18877
spec 16735 51 16736
spec 21501 1 21502
subst 21499 5851 18865 18875 21503
= 21491 25
refl 21477
law 21506
subst 21505 193 289 18911 21507
subst 21492 17844 18865 21504 21508
subst 21492 18865 7 18887 21509
subst 21492 7 8676 21497 21510
mp 21478 21490 21511
mp 21429 21476 21512
mp 89 1778 21513
intro 21514
gen 21515
mp 179 1778 21516
intro 21517
dne 21518
intro 21519
gen 21520
mp 182 21474 21521
intro 21522
spec 9329 1 1778
= 8777 193
= 1 135
refl 25
law 21527
subst 21526 25 5 1778 21528
subst 1430 5 25 21529 4170
= 8777 1
+ 51 42
s 25
= 1 8778
= 8778 1
+ 42 51
+ 7697 51
= 21537 1
+ 1 8642
spec 17845 17 17847
+ 1 8673
+ 5 11703
= 21542 8
refl 21541
law 21544
subst 21543 8673 8642 19270 21545
+ 7697 1
= 21547 16733
spec 22 17 16511
spec 21548 51 21549
subst 21538 21541 21539 21546 21550
subst 21538 21539 21532 21540 21551
s 42
= 1 21537
+ 42 0
s 21555
+ 7697 0
s 21557
= 21558 193
add0 42
law 21560
refl 21556
law 21562
subst 21559 21555 42 21561 21563
addS 42 0
law 21565
subst 21538 21556 21553 21564 21566
refl 21536
law 21568
subst 21554 21536 21553 21567 21569
= 8778 193
refl 21533
law 21572
subst 21571 25 42 7760 21573
subst 21535 21553 21536 21570 21574
subst 21535 21536 21532 21552 21575
subst 21534 21533 21532 21576 21573
+ 11679 5
= 21578 1
+ 51 135
= 21580 289
refl 18877
law 21582
subst 21581 25 42 7760 21583
= 21319 21300
spec 5853 17 5854
spec 21585 1 21586
subst 21579 18877 21532 21584 21587
= 8777 13
refl 169
law 21590
subst 21589 168 8642 19285 21591
subst 21531 18876 21532 21588 21592
subst 21531 21532 21533 21577 21593
subst 21525 25 5 21530 21594
mp 170 21524 21595
intro 21596
mp 9331 1778 21597
intro 21598
gen 21599
mp 107 1778 21600
intro 21601
dne 21602
intro 21603
gen 21604
gen 21605
mp 176 21523 21606
intro 21607
spec 130 1 1778
+ 113 5
= 21610 18
= 17127 113
= 3358 112
imp 21612 21613
= 3794 8
= 3793 5
imp 21615 21616
all 21617
spec 40 113 1778
spec 21618 17 21619
spec 21614 5 21620
+ 3358 17
= 21622 1
+ 1 7697
+ 133 5
= 1 21625
= 21625 1
+ 17 127
+ 21628 5
= 21629 1
+ 5 7757
spec 32 112 16751
+ 17 3358
= 21633 25
refl 16733
law 21635
subst 21634 113 7757 21303 21636
+ 21628 1
+ 17 128
= 21638 21639
spec 16471 112 16472
spec 21640 1 21641
subst 21630 16733 21631 21637 21642
subst 21630 21631 21624 21632 21643
= 21625 13
spec 11704 5 11705
refl 159
law 21647
subst 21645 135 7697 21646 21648
subst 21627 21547 21624 21644 21649
subst 21626 159 21624 21650 21648
+ 7757 5
+ 5 127
+ 21653 17
= 21654 1
+ 1 135
+ 5 133
= 21657 8
refl 21656
law 21659
subst 21658 135 7697 21646 21660
+ 21653 1
= 21662 16899
spec 22 112 16511
spec 21663 5 21664
subst 21655 21656 21624 21661 21665
= 21622 42
refl 21610
law 21668
subst 21667 113 7757 21303 21669
subst 21623 21652 21624 21666 21670
subst 21623 21624 159 21651 21671
subst 21623 159 18 1778 21672
mp 21611 21621 21673
mp 114 21609 21674
intro 21675
mp 132 1778 21676
intro 21677
gen 21678
mp 162 1778 21679
intro 21680
dne 21681
intro 21682
gen 21683
gen 21684
gen 21685
mp 167 21608 21686
intro 21687
= 8290 146
imp 21689 89
all 21690
imp 21691 89
= 11633 8289
imp 21693 89
all 21694
imp 21695 89
+ 7651 3360
+ 8289 21697
= 21698 146
spec 21694 21697 1778
+ 7786 64
+ 5005 21701
= 21702 1016
= 1 16364
refl 532
law 21705
subst 21704 532 127 1778 21706
subst 8907 127 532 21707 9451
* 16364 5
+ 7786 21709
+ 5005 21710
* 16364 1
= 21711 21712
= 1 3358
refl 113
law 21715
subst 21714 113 17 1778 21716
subst 1411 17 113 21717 4565
= 21711 1
+ 7651 854
+ 4292 21720
+ 64 21721
* 532 113
* 16364 3358
= 1 21724
= 21724 1
+ 5 252
* 21727 7757
+ 17 569
* 21729 21653
= 21730 1
+ 64 7651
+ 4292 854
+ 21732 21733
+ 7183 7786
+ 1108 4924
+ 21735 21736
= 21737 1
+ 7651 21733
+ 64 21739
+ 7786 21736
+ 7183 21741
= 21742 7185
+ 7786 11858
+ 1108 7788
= 21744 21745
spec 19328 4292 19329
spec 21746 854 21747
refl 21740
law 21749
subst 21743 21739 21721 21748 21750
+ 21735 1
+ 7183 7788
= 21752 21753
spec 7509 7651 7510
spec 21754 21733 21755
subst 21738 21740 21722 21751 21756
* 5 7757
* 252 7757
+ 21758 21759
* 17 21653
* 569 21653
+ 21761 21762
= 21763 1
+ 21732 21759
+ 21735 21762
= 21766 21752
= 21762 1
+ 4960 8289
+ 4940 5005
= 21770 1
+ 4292 8289
+ 1108 5005
= 21773 11858
spec 4952 112 4953
refl 21772
law 21776
subst 21774 8289 854 21775 21777
+ 1 5005
= 21770 21779
refl 21769
law 21781
subst 21780 4960 4292 4988 21782
subst 21771 21772 21733 21778 21783
* 569 8
+ 4940 4937
= 21785 21786
* 576 8
+ 4963 2919
= 21788 21789
all 21790
spec 74 252 1778
spec 21791 1 21792
spec 21787 112 21793
subst 21768 21769 21733 21784 21794
refl 21765
law 21796
subst 21767 21759 21733 21795 21797
+ 1 21762
= 21763 21799
= 21761 1
+ 59 7651
+ 69 7786
= 21803 11536
refl 21802
law 21805
subst 21804 59 64 7189 21806
spec 72 112 7399
subst 21801 21802 21732 21807 21808
refl 21760
law 21810
subst 21800 21758 21732 21809 21811
subst 21764 21765 21734 21798 21812
* 21729 1
+ 70 4937
= 21814 21815
spec 7205 252 7206
spec 21816 7757 21817
subst 21731 21760 21734 21813 21818
subst 21731 21734 21722 21757 21819
* 21727 113
* 21729 3358
= 21822 21814
refl 21821
law 21824
subst 21823 113 7757 21303 21825
* 1 3358
= 21724 21827
spec 3159 5 3160
refl 21723
law 21830
subst 21828 532 21727 21829 21831
subst 21726 21821 21728 21826 21832
subst 21726 21728 21722 21820 21833
subst 21725 21723 21722 21834 21831
+ 4292 7651
+ 64 21836
+ 854 21837
+ 1108 7786
+ 7183 21839
+ 4924 21840
= 21841 1
+ 854 21836
+ 64 21843
+ 4924 21839
+ 7183 21845
= 21846 7185
= 21845 1
+ 854 7651
+ 4292 21849
+ 4924 7786
+ 1108 21851
= 21852 11858
+ 4924 1
+ 1 4924
= 21854 21855
spec 15 854 1778
spec 21856 7651 21857
refl 21850
law 21859
subst 21853 21849 21720 21858 21860
+ 4924 11858
+ 1108 21854
= 21862 21863
+ 4927 8
+ 5 5808
= 21865 21866
all 21867
spec 34 854 1778
spec 21868 4292 21869
spec 21864 7651 21870
subst 21848 21850 21721 21861 21871
refl 21844
law 21873
subst 21847 21843 21721 21872 21874
+ 4924 7185
+ 7183 21854
= 21876 21877
spec 21868 64 21869
spec 21878 21836 21879
subst 21842 21844 21722 21875 21880
* 532 1
+ 7651 21882
+ 854 21883
+ 4924 21710
= 21885 21854
= 21710 1
+ 64 4292
+ 7651 21888
+ 7183 1108
+ 7786 21890
= 21891 1
+ 7651 4292
+ 64 21893
+ 7786 1108
+ 7183 21895
= 21896 7185
spec 11537 4292 11538
refl 21894
law 21899
subst 21897 21893 21836 21898 21900
+ 7786 7185
= 21902 21753
spec 19328 64 19329
spec 21903 4292 21904
subst 21892 21894 21837 21901 21905
= 21710 7788
= 21709 1
* 21727 1
* 21729 5
= 21910 1
+ 59 4960
+ 69 4940
= 21913 1
+ 64 4960
+ 7183 4940
= 21916 7185
refl 21915
law 21918
subst 21917 4960 4292 4988 21919
= 21913 16964
refl 21912
law 21922
subst 21921 59 64 7189 21923
subst 21914 21915 21888 21920 21924
spec 21816 1 21817
subst 21911 21912 21888 21925 21926
= 21709 64
refl 21882
law 21929
subst 21928 532 21727 21829 21930
subst 21908 21909 21888 21927 21931
refl 21883
law 21933
subst 21907 21882 21888 21932 21934
subst 21887 21889 21837 21906 21935
refl 21884
law 21937
subst 21886 21883 21837 21936 21938
+ 1 21710
= 21711 21940
+ 8289 21883
refl 21942
law 21943
subst 21941 8289 854 21775 21944
subst 21719 21884 21838 21939 21945
subst 21719 21838 21722 21881 21946
subst 21719 21722 21723 21835 21947
subst 21713 113 17 21718 21948
subst 21703 532 127 21708 21949
mp 21699 21700 21950
intro 21951
mp 21696 1778 21952
intro 21953
gen 21954
mp 116 1778 21955
intro 21956
dne 21957
mp 21692 1778 21958
intro 21959
gen 21960
mp 131 1778 21961
intro 21962
dne 21963
intro 21964
intro 21965
gen 21966
gen 21967
gen 21968
gen 21969
mp 158 21688 21970
intro 21971
+ 8744 1
= 21973 133
imp 21974 89
all 21975
imp 21976 89
+ 8763 1
= 21978 8744
imp 21979 89
all 21980
imp 21981 89
+ 8744 8
= 21983 133
spec 21980 8 1778
+ 8763 18
= 21986 7757
+ 16364 1
= 21986 21988
= 21986 1
+ 112 252
+ 5 21991
+ 1 21992
+ 532 113
+ 16364 3358
= 1 21995
= 21995 1
+ 21727 7757
+ 21729 21653
= 21999 1
+ 1 21991
+ 5 22001
spec 32 21991 16751
+ 252 7757
+ 5 22004
+ 569 21653
+ 17 22006
= 22007 25
= 22006 1
+ 1 8744
+ 5 8763
= 22011 8
spec 3159 112 3160
refl 22010
law 22014
subst 22012 8744 21991 22013 22015
+ 569 8
+ 5 2927
= 22017 22018
spec 2970 1 2971
spec 22019 112 22020
subst 22009 22010 22001 22016 22021
refl 22005
law 22023
subst 22008 22004 22001 22022 22024
+ 21729 1
+ 17 2927
= 22026 22027
spec 16471 252 16472
spec 22028 7757 22029
subst 22000 22005 22002 22025 22030
subst 22000 22002 21993 22003 22031
+ 21727 113
+ 21729 3358
= 22034 22026
refl 22033
law 22036
subst 22035 113 7757 21303 22037
+ 1 3358
= 21995 22039
refl 21994
law 22041
subst 22040 532 21727 21829 22042
subst 21997 22033 21998 22038 22043
subst 21997 21998 21993 22032 22044
subst 21996 21994 21993 22045 22042
+ 21991 13
+ 127 569
+ 22048 7359
= 22049 1
+ 1 21727
+ 112 22051
+ 5 21729
+ 127 22053
= 22054 1
+ 112 21727
+ 1 22056
+ 127 21729
+ 5 22058
= 22059 8
+ 127 25
= 22061 21639
spec 16890 5 16891
spec 22062 252 22063
refl 22057
law 22065
subst 22060 22056 21992 22064 22066
spec 16900 21727 16901
subst 22055 22057 21993 22067 22068
+ 252 13
+ 112 22070
+ 569 7359
+ 127 22072
= 22073 128
= 22072 1
+ 1 532
+ 5 16364
= 22077 8
refl 22076
law 22079
subst 22078 532 21727 21829 22080
spec 22019 5 22020
subst 22075 22076 22051 22081 22082
refl 22071
law 22084
subst 22074 22070 22051 22083 22085
+ 22048 1
+ 127 2927
= 22087 22088
+ 532 1
= 22090 16887
all 22091
spec 23 112 1778
spec 22092 252 22093
spec 22089 13 22094
subst 22050 22071 22052 22086 22095
subst 22050 22052 21993 22069 22096
+ 21991 8
+ 22048 18
= 22099 22087
refl 22098
law 22101
subst 22100 8 13 7427 22102
+ 1 18
= 21986 22104
refl 21983
law 22106
subst 22105 8744 21991 22013 22107
subst 21990 22098 22047 22103 22108
subst 21990 22047 21993 22097 22109
subst 21990 21993 21994 22046 22110
subst 21989 113 17 21718 22111
subst 21987 532 127 21708 22112
mp 21984 21985 22113
intro 22114
mp 21982 1778 22115
intro 22116
gen 22117
mp 116 1778 22118
intro 22119
dne 22120
mp 21977 1778 22121
intro 22122
gen 22123
mp 131 1778 22124
intro 22125
dne 22126
intro 22127
intro 22128
gen 22129
gen 22130
gen 22131
gen 22132
mp 145 21972 22133
intro 22134
= 16898 17
spec 3790 8 1778
+ 252 18
= 22138 1
= 22138 13
= 1 3793
subst 22141 3358 112 1778 14197
subst 4551 112 3358 22142 4553
+ 1 21653
+ 3793 5
= 1 22145
= 22145 1
+ 14380 5
= 22148 1
+ 5 9438
spec 32 127 16751
+ 17 532
= 22152 25
spec 5149 1 5150
refl 16899
law 22155
subst 22153 128 9438 22154 22156
+ 14380 1
+ 17 3788
= 22158 22159
spec 16471 127 16472
spec 22160 1 22161
subst 22149 16899 22150 22157 22162
subst 22149 22150 22144 22151 22163
= 22145 13
spec 5149 5 5150
refl 17127
law 22167
subst 22165 3358 21653 22166 22168
subst 22147 21662 22144 22164 22169
subst 22146 17127 22144 22170 22168
+ 127 13
+ 252 7359
= 22173 1
+ 5 3793
= 22175 8
refl 22039
law 22177
subst 22176 3358 21653 22166 22178
all 22019
spec 34 127 1778
spec 22180 1 22181
spec 16889 5 22182
subst 22174 22039 22144 22179 22183
= 22138 3788
refl 16898
law 22186
subst 22185 8 13 7427 22187
subst 22139 22172 22144 22184 22188
subst 22139 22144 17127 22171 22189
subst 22140 3358 112 22143 22190
subst 22139 113 17 21718 22191
mp 22136 22137 22192
intro 22193
mp 3792 1778 22194
intro 22195
gen 22196
mp 116 1778 22197
intro 22198
dne 22199
mp 10293 1778 22200
intro 22201
gen 22202
mp 116 1778 22203
intro 22204
dne 22205
intro 22206
intro 22207
gen 22208
gen 22209
gen 22210
mp 126 22135 22211
intro 22212
= 8676 1
spec 106 0 1778
= 8678 1
subst 22216 5 1 1778 8682
mp 22214 22215 22217
intro 22218
intro 22219
gen 22220
gen 22221
mp 111 22213 22222
intro 22223
= 11540 193
spec 100 51 1778
= 1 6
subst 22227 193 289 18911 21453
subst 18896 289 193 22228 18894
mp 22225 22226 22229
intro 22230
gen 22231
mp 103 22224 22232
intro 22233
spec 95 1 1778
mp 3 22235 9024
intro 22236
gen 22237
mp 98 22234 22238
intro 22239
= 18897 1
spec 90 0 1778
mp 22241 22242 18901
intro 22243
gen 22244
mp 93 22240 22245
intro 22246
* 69 193
* 5 193
* 17 22249
= 22248 22250
imp 84 22251
all 22252
* 59 0
* 5 12167
= 22254 22255
ind 84
* 69 0
= 22258 1
* 17 0
= 22260 70
= 1 1028
refl 12167
law 22263
subst 22262 12167 0 12202 22264
refl 1028
law 22266
subst 22261 0 12167 22265 22267
= 1 22260
mul0 5
law 22270
subst 22269 1028 0 22271 22267
subst 8995 1028 22255 22268 22272
mul0 59
law 22274
subst 22259 0 22255 22273 22275
mp 22256 22257 22276
* 406 6
= 22278 1
+ 82 69
* 406 5
+ 22281 406
= 22282 1
+ 83 69
+ 19543 406
= 22285 1
+ 59 5
* 17 22287
+ 69 17
* 112 22289
= 22290 311
= 1 1513
mulS 5 1
law 22293
refl 22249
law 22295
subst 22292 22249 22287 22294 22296
refl 22288
law 22298
subst 22291 22287 22249 22297 22299
= 1 22290
* 112 894
+ 19543 311
= 22302 22303
spec 7732 59 7733
spec 22304 5 22305
subst 22301 22288 22284 22306 22299
subst 22286 22288 22250 22300 22307
= 22282 8655
refl 22280
law 22310
subst 22309 82 83 1778 22311
subst 22283 22284 22250 22308 22312
mulS 69 1
law 22314
subst 22279 22280 22250 22313 22315
intro 22316
gen 22317
mp 22253 22277 22318
gen 22319
gen 22320
mp 87 22247 22321
intro 22322
* 8615 5
= 22324 1
* 5 8615
= 22326 1
+ 7146 64
+ 7651 7183
= 22329 1
+ 70 64
+ 148 7183
= 22332 1523
spec 66 1 1778
spec 65 5 22334
refl 22331
law 22336
subst 22333 64 59 22335 22337
= 22329 8535
spec 65 17 22334
refl 22328
law 22341
subst 22339 7146 70 22340 22342
subst 22330 22331 77 22338 22343
* 5 113
+ 7651 59
= 22345 22346
spec 73 17 7410
spec 22347 5 22348
subst 22327 22328 77 22344 22349
* 8615 1
* 1 8615
= 22351 22352
spec 66 18 1778
spec 22353 1 22354
subst 22325 7431 77 22350 22355
gen 22356
gen 22357
gen 22358
mp 81 22323 22359
intro 22360
* 17 21477
* 17 193
+ 69 22363
= 22362 22364
imp 72 22365
all 22366
* 5 18897
+ 59 1028
= 22368 22369
ind 72
* 17 8676
= 22372 1
= 69 1
+ 59 0
+ 69 0
= 22376 894
refl 22375
law 22378
subst 22377 0 1028 22272 22379
= 1 22376
add0 59
law 22382
subst 22381 22375 59 22383 22379
subst 22374 22375 22369 22380 22384
= 22372 70
refl 22368
law 22387
subst 22386 18897 1 18901 22388
subst 22373 59 22369 22385 22389
mp 22370 22371 22390
* 112 21491
= 22392 1
* 17 9
s 18
* 112 22395
= 22396 1
+ 68 17
* 112 18
+ 22399 112
= 22400 1
+ 71 17
+ 406 148
+ 22403 112
= 22404 1
+ 70 17
+ 69 22406
+ 148 112
+ 406 22408
= 22409 915
* 112 6
= 1 22411
mulS 17 1
law 22413
refl 22363
law 22415
subst 22412 22363 22406 22414 22416
refl 22407
law 22418
subst 22410 22406 22363 22417 22419
+ 22403 1
+ 406 1523
= 22421 22422
+ 9079 1
+ 1453 8
= 22424 22425
all 22426
spec 23 69 1778
spec 22427 70 22428
spec 22423 17 22429
subst 22405 22407 22364 22420 22430
= 22400 7757
refl 22398
law 22433
subst 22432 68 71 1778 22434
subst 22401 22402 22364 22431 22435
mulS 17 8
law 22437
subst 22397 22398 22364 22436 22438
= 22392 311
addS 5 1
law 22441
refl 22362
law 22443
subst 22440 21477 9 22442 22444
subst 22393 22394 22364 22439 22445
intro 22446
gen 22447
mp 22367 22391 22448
gen 22449
gen 22450
mp 75 22361 22451
intro 22452
= 22249 20381
imp 65 22454
all 22455
= 12167 48
ind 65
= 1028 1
= 1 9026
spec 49 1 1778
refl 48
law 22462
subst 22460 48 0 22461 22463
subst 22459 0 48 22464 12202
mp 22457 22458 22465
= 1513 1
= 22289 1
+ 64 5
* 6 17
= 1 22470
spec 62 1 1778
spec 61 5 22472
refl 20381
law 22474
subst 22471 20381 22469 22473 22475
= 22289 42
refl 22287
law 22478
subst 22477 59 64 1778 22479
subst 22468 22469 20381 22476 22480
subst 22467 22287 20381 22481 22294
intro 22482
gen 22483
mp 22456 22466 22484
gen 22485
mp 67 22453 22486
intro 22487
* 6 193
+ 22249 193
= 22489 22490
imp 61 22491
all 22492
+ 12167 0
= 20499 22494
ind 61
= 20503 1
+ 1028 0
= 1 22498
add0 12167
law 22500
refl 22494
law 22502
subst 22499 22494 12167 22501 22503
subst 8995 12167 22494 22504 22265
subst 22497 0 22494 22505 20507
mp 22495 22496 22506
* 168 6
= 22508 1
+ 9344 168
= 22510 1
+ 60 6
+ 69 5
+ 22513 168
= 22514 1
+ 60 5
s 22516
+ 22513 17
s 22518
= 22519 1
+ 22287 1
s 22521
+ 22289 5
s 22523
= 22524 1
+ 22287 193
+ 22289 6
= 22527 21479
refl 22526
law 22529
subst 22528 22287 22249 22297 22530
= 1 22527
addS 22287 1
law 22533
subst 22532 22526 22522 22534 22530
subst 22525 22526 22490 22531 22535
= 22519 193
+ 22513 1
+ 894 5
= 22538 22539
+ 502 1
+ 915 5
= 22541 22542
all 22543
spec 29 59 1778
spec 22544 1 22545
spec 22540 5 22546
refl 22517
law 22548
subst 22537 22516 22521 22547 22549
subst 22520 22522 22490 22536 22550
addS 60 5
law 22552
subst 22515 22517 22490 22551 22553
= 22510 21483
subst 22555 58 60 1778 20624
subst 22511 22512 22490 22554 22556
mulS 6 1
law 22558
subst 22509 20622 22490 22557 22559
intro 22560
gen 22561
mp 22493 22507 22562
gen 22563
mp 63 22488 22564
intro 22565
* 51 193
= 22567 193
imp 56 22568
all 22569
* 51 0
= 22571 0
ind 56
mul0 51
law 22574
mp 22572 22573 22575
* 51 6
= 22577 1
+ 55 51
+ 218 51
= 22580 1
+ 55 0
s 22582
+ 218 0
s 22584
= 22585 1
s 55
= 219 193
refl 22587
law 22589
subst 22588 55 1 1778 22590
= 22585 193
add0 55
law 22593
refl 22583
law 22595
subst 22592 22582 55 22594 22596
subst 22586 22587 193 22591 22597
addS 55 0
law 22599
subst 22581 22583 193 22598 22600
mulS 51 1
law 22602
subst 22578 22579 193 22601 22603
intro 22604
gen 22605
mp 22570 22576 22606
mp 57 22566 22607
intro 22608
= 1061 1
+ 12167 1
+ 1028 5
= 22612 1
= 22612 13
refl 22611
law 22615
subst 22614 12167 0 12202 22616
subst 22613 2 1 9024 22617
mulS 1 0
law 22619
subst 22610 22611 1 22618 22620
gen 22621
mp 54 22609 22622
intro 22623
* 0 193
= 22625 0
imp 49 22626
all 22627
* 0 0
= 22629 0
ind 49
mul0 0
law 22632
mp 22630 22631 22633
* 0 6
= 22635 1
+ 48 0
+ 9026 0
= 22638 1
add0 48
law 22640
subst 22639 48 0 1778 22641
mulS 0 1
law 22643
subst 22636 22637 0 22642 22644
intro 22645
gen 22646
mp 22628 22634 22647
mp 50 22624 22648
intro 22649
= 113 25
imp 22651 8141
= 128 8
imp 22653 9098
all 22654
spec 40 17 1778
spec 22655 5 22656
spec 22652 1 22657
= 135 1
= 7697 1
spec 14 5 18893
subst 22660 13 8 22661 1778
subst 22659 42 8 22662 7760
mp 36 22658 22663
intro 22664
gen 22665
gen 22666
gen 22667
mp 47 22650 22668
intro 22669
+ 17 193
= 22671 21477
imp 22672 37
imp 38 22673
all 22674
= 8676 18897
imp 22676 104
ind 38
subst 22216 18897 1 18901 1778
subst 1470 8676 1 22679 21496
intro 22680
mp 22677 22678 22681
= 21533 9
inj 25 8
law 22684
+ 112 6
= 22686 1
subst 22687 21477 9 22442 1778
= 1 22686
addS 17 1
law 22690
refl 22671
law 22692
subst 22689 22671 21533 22691 22693
subst 21535 22671 9 22688 22694
mp 22683 22685 22695
mp 36 1778 22696
intro 22697
intro 22698
gen 22699
mp 22675 22682 22700
gen 22701
gen 22702
mp 41 22670 22703
intro 22704
+ 112 18
= 22706 1
+ 8615 5
= 22708 1
+ 7359 1
+ 17 112
+ 22711 1
= 22712 17106
spec 16471 17 16472
spec 22713 1 22714
= 22708 13
spec 7758 5 7759
refl 19
law 22718
subst 22716 18 7359 22717 22719
subst 22709 22710 31 22715 22720
= 1 22708
+ 8615 1
= 22723 17105
spec 17129 5 17130
spec 22724 1 22725
subst 22722 19 20 22726 22719
subst 22707 19 31 22721 22727
gen 22728
gen 22729
gen 22730
mp 35 22705 22731
intro 22732
+ 17 13
+ 135 17
= 1 22735
spec 17129 1 17130
spec 16470 5 22737
refl 26
law 22739
subst 22736 26 22734 22738 22740
= 22706 113
refl 20
law 22743
subst 22742 8 13 7427 22744
subst 22707 22734 26 22741 22745
subst 22709 20 26 22746 22726
gen 22747
gen 22748
gen 22749
mp 30 22733 22750
intro 22751
+ 18 193
+ 17 21477
= 22753 22754
imp 21 22755
all 22756
+ 8 0
+ 5 18897
= 22758 22759
ind 21
+ 18 0
= 22762 1
= 18 25
= 1 8676
refl 18897
law 22766
subst 22765 18897 1 18901 22767
refl 8
law 22769
subst 22764 1 18897 22768 22770
add0 8
law 22772
subst 22763 8 22759 22771 22773
mp 22760 22761 22774
+ 8615 6
= 22776 1
s 19
s 22708
= 22779 1
s 20
s 22706
= 22782 1
+ 17 9
+ 112 22395
= 22785 113
= 1 21491
subst 22787 21477 9 22442 21507
refl 22784
law 22789
subst 22786 9 21477 22788 22790
= 1 22785
addS 17 8
law 22793
subst 22792 22784 22781 22794 22790
subst 22783 22784 22754 22791 22795
= 22779 193
refl 22778
law 22798
subst 22797 19 20 1778 22799
subst 22780 22781 22754 22796 22800
addS 18 1
law 22802
subst 22777 22778 22754 22801 22803
intro 22804
gen 22805
mp 22757 22775 22806
gen 22807
gen 22808
mp 24 22752 22809
intro 22810
= 21477 18860
imp 14 22812
all 22813
= 18897 2
ind 14
+ 0 5
= 1 22817
refl 2
law 22819
subst 22818 2 1 9024 22820
subst 22214 1 2 22821 18901
mp 22815 22816 22822
= 22395 1
s 13
= 1 18863
spec 11 1 1778
spec 10 5 22827
subst 22826 18860 22825 22828 18913
= 22395 193
refl 9
law 22831
subst 22830 8 13 1778 22832
subst 22824 22825 18860 22829 22833
subst 21492 9 18860 22834 22442
intro 22835
gen 22836
mp 22814 22823 22837
gen 22838
mp 16 22811 22839
intro 22840
+ 6 193
s 21477
= 22842 22843
imp 10 22844
all 22845
+ 193 0
= 22847 18898
ind 10
+ 6 0
= 22850 1
subst 21431 1 18897 22768 21453
add0 193
law 22853
subst 22851 193 18898 22852 22854
mp 22848 22849 22855
+ 168 6
= 22857 1
s 7
s 18866
= 22860 1
s 9
s 22395
= 22863 193
refl 22862
law 22865
subst 22864 9 21477 22788 22866
= 22860 193
refl 22859
law 22869
subst 22868 7 9 1778 22870
subst 22861 22862 22843 22867 22871
addS 6 1
law 22873
subst 22858 22859 22843 22872 22874
intro 22875
gen 22876
mp 22846 22856 22877
gen 22878
mp 12 22841 22879
intro 22880
+ 0 193
= 22882 193
imp 3 22883
all 22884
+ 0 0
= 22886 0
ind 3
add0 0
law 22889
mp 22887 22888 22890
+ 0 6
= 22892 1
s 2
s 22817
= 22895 193
refl 22894
law 22897
subst 22896 2 1 1778 22898
addS 0 1
law 22900
subst 22893 22894 193 22899 22901
intro 22902
gen 22903
mp 22885 22891 22904
mp 4 22881 22905"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n4) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((((Nat.succ n2) * n0) * n4) + n5) = (n3 + ((n2 * n1) * n4))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n4) + n7) = n1))))) → (((((Nat.succ n0) = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n0))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)))))))) → (∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((((Nat.succ n2) * n0) * n4) + n5) = (n3 + ((n2 * n1) * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))))))) :=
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
