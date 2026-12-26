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
+ 83 2
= 84 6
imp 85 10
all 86
imp 87 10
* 83 6
s 89
= 84 90
imp 91 10
all 92
imp 93 10
* 2 90
+ 95 82
= 14 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 94 101
imp 102 10
v n5
= 32 104
imp 105 10
all 106
imp 107 10
* 1 4
s 109
= 25 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 14
= 104 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
+ 33 14
= 124 82
= 2 82
imp 125 126
+ 40 0
= 84 128
imp 129 10
all 130
imp 131 10
= 2 83
imp 132 133
imp 134 10
imp 127 135
imp 136 10
+ 14 6
s 138
+ 139 2
s 1
* 141 4
s 142
= 140 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 138
= 104 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
imp 156 10
imp 137 157
imp 158 10
imp 159 10
imp 123 160
imp 161 10
imp 162 10
all 163
imp 164 10
imp 165 10
all 166
imp 167 10
imp 108 168
all 169
imp 170 10
imp 23 171
imp 172 10
imp 173 10
imp 103 174
imp 175 10
imp 176 10
all 177
imp 178 10
imp 179 10
all 180
imp 181 10
= 2 6
imp 182 183
all 184
all 185
imp 88 186
all 187
+ 33 2
= 189 26
imp 190 10
all 191
imp 192 10
= 4 26
imp 193 194
+ 26 2
= 196 33
imp 197 10
all 198
imp 199 10
= 4 104
imp 200 201
imp 202 10
imp 195 203
imp 204 10
= 0 104
imp 193 206
= 0 26
imp 200 208
imp 209 10
imp 207 210
imp 211 10
+ 104 2
= 213 5
imp 214 10
all 215
imp 216 10
+ 4 14
= 218 1
imp 217 219
+ 5 2
= 221 104
imp 222 10
all 223
imp 224 10
= 14 82
imp 225 226
imp 227 10
imp 220 228
imp 229 10
+ 104 6
= 231 26
imp 200 232
= 6 82
imp 193 234
imp 235 10
imp 233 236
imp 237 10
= 196 104
imp 193 239
imp 200 126
imp 241 10
imp 240 242
imp 243 10
+ 6 2
s 245
= 14 246
imp 244 247
imp 238 248
imp 230 249
imp 212 250
imp 205 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
imp 259 10
imp 188 260
imp 261 10
imp 262 10
imp 81 263
imp 264 10"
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
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
= 665 718
imp 732 89
all 733
imp 734 89
+ 723 112
= 17 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 735 741
imp 742 89
= 7 0
imp 744 89
all 745
imp 746 89
+ 512 17
= 748 0
imp 749 191
+ 519 112
= 216 751
imp 752 89
all 753
imp 754 89
= 1 51
imp 755 756
imp 757 89
imp 750 758
imp 759 89
s 18
+ 761 1
s 283
* 763 127
s 764
= 762 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 18
= 364 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
imp 778 89
imp 760 779
imp 780 89
imp 781 89
imp 469 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 747 790
all 791
imp 792 89
imp 743 793
imp 794 89
imp 795 89
imp 731 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 191
all 805
all 806
s 561
* 808 5
s 809
= 665 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 112
= 17 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
= 7 563
imp 824 89
all 825
imp 826 89
+ 519 17
= 828 0
imp 829 191
+ 690 112
= 216 831
imp 832 89
all 833
imp 834 89
imp 835 756
imp 836 89
imp 830 837
imp 838 89
imp 839 779
imp 840 89
imp 841 89
imp 469 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 827 850
all 851
imp 852 89
imp 823 853
imp 854 89
imp 855 89
imp 731 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
s 512
* 865 5
s 866
= 562 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 127
= 17 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
= 7 519
imp 881 89
all 882
imp 883 89
v n9
+ 885 17
= 886 0
imp 887 191
v n10
+ 889 112
= 216 890
imp 891 89
all 892
imp 893 89
imp 894 756
imp 895 89
imp 888 896
imp 897 89
imp 898 779
imp 899 89
imp 900 89
imp 469 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 884 909
all 910
imp 911 89
imp 880 912
imp 913 89
imp 914 89
imp 731 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
+ 127 112
= 924 0
imp 925 191
+ 364 127
= 216 927
imp 928 89
all 929
imp 930 89
imp 931 756
imp 932 89
imp 926 933
imp 934 89
= 17 8
imp 936 89
imp 935 937
imp 938 89
imp 939 89
imp 923 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 864 948
all 949
all 950
all 951
= 562 112
imp 953 89
all 954
imp 955 89
s 133
+ 957 1
= 958 135
imp 959 89
all 960
imp 961 89
imp 108 962
imp 956 963
all 964
all 965
all 966
all 967
= 7 364
imp 969 89
all 970
imp 971 89
imp 972 850
all 973
imp 974 89
imp 679 975
imp 976 89
imp 977 89
imp 731 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
= 1 5
imp 986 987
all 988
all 989
imp 229 990
all 991
+ 519 1
= 993 512
imp 994 89
all 995
imp 996 89
= 127 512
imp 997 998
+ 512 1
= 1000 519
imp 1001 89
all 1002
imp 1003 89
= 127 364
imp 1004 1005
imp 1006 89
imp 999 1007
imp 1008 89
= 112 364
imp 997 1010
= 112 512
imp 1004 1012
imp 1013 89
imp 1011 1014
imp 1015 89
+ 364 1
= 1017 561
imp 1018 89
all 1019
imp 1020 89
= 133 283
imp 1021 1022
= 562 364
imp 1024 89
all 1025
imp 1026 89
= 17 0
imp 1027 1028
imp 1029 89
imp 1023 1030
imp 1031 89
= 475 512
imp 1004 1033
= 5 0
imp 997 1035
imp 1036 89
imp 1034 1037
imp 1038 89
= 1000 364
imp 997 1040
imp 1004 191
imp 1042 89
imp 1041 1043
imp 1044 89
= 17 9
imp 1045 1046
imp 1039 1047
imp 1032 1048
imp 1016 1049
imp 1009 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
imp 1058 89
imp 992 1059
imp 1060 89
hyp
mp 716 1062 1062
mp 992 1062 1062
mp 1058 1064 1062
intro 1065
mp 1061 1063 1066
intro 1067
intro 1068
imp 997 89
+ 364 17
+ 364 9
= 1071 1072
+ 1 112
+ 1 761
= 1074 1075
= 112 761
imp 1076 1077
+ 1 127
= 1079 13
= 127 5
imp 1080 1081
all 1082
spec 46 17 1062
spec 1083 9 1084
spec 1078 364 1085
+ 512 112
= 1087 1
+ 364 112
= 1089 1
= 561 1
s 519
= 1092 1
s 475
s 748
= 1095 1
+ 5 0
s 1097
+ 364 1098
+ 17 0
s 1100
+ 512 1101
s 25
+ 512 1103
= 1102 1104
mp 1042 1062 1062
intro 1106
intro 1107
mp 1044 1062 1108
intro 1109
dne 1110
mp 1004 1111 1062
refl 1
law 1113
subst 987 1 0 1112 1114
refl 1099
law 1116
subst 1105 0 1 1115 1117
+ 5 364
+ 51 1119
= 1 1102
= 1102 1
+ 51 5
+ 364 1123
+ 51 17
+ 512 1125
= 1126 1
+ 51 475
+ 51 748
= 1129 216
+ 1 512
= 1000 1131
spec 15 364 1062
spec 1132 5 1133
refl 1128
law 1135
subst 1130 475 1119 1134 1136
+ 512 216
+ 51 1000
= 1138 1139
+ 519 8
+ 5 993
= 1141 1142
all 1143
spec 34 364 1062
spec 1144 51 1145
spec 1140 5 1146
subst 1127 1128 1120 1137 1147
= 1102 1000
= 1101 1
+ 5 51
= 25 42
spec 15 5 1062
spec 1152 51 1153
+ 17 51
= 1 1155
= 1155 1
= 1101 193
add0 5
law 1159
refl 1098
law 1161
subst 1158 1097 5 1160 1162
addS 5 0
law 1164
subst 1157 1098 6 1163 1165
refl 1151
law 1167
subst 1156 1151 6 1166 1168
subst 1150 6 1151 1169 1163
subst 1150 1151 1123 1154 1170
subst 1149 1098 1123 1171 1117
subst 1122 1124 1120 1148 1172
subst 1121 1099 1120 1173 1117
+ 1119 51
+ 17 512
+ 1176 51
= 1177 1
+ 51 364
+ 5 1179
+ 17 216
+ 51 25
= 1181 1182
+ 112 8
+ 5 113
= 1184 1185
all 1186
spec 34 5 1062
spec 1187 51 1188
spec 1183 364 1189
+ 364 51
+ 5 1191
+ 512 51
+ 17 1193
= 1194 25
spec 1132 51 1133
refl 1192
law 1197
subst 1195 1191 1179 1196 1198
+ 1176 1
+ 17 1000
= 1200 1201
= 159 1184
all 1203
spec 23 5 1062
spec 1204 364 1205
spec 1202 51 1206
subst 1178 1192 1180 1199 1207
subst 1178 1180 1120 1190 1208
s 1119
= 1 1177
+ 1119 0
s 1212
+ 1176 0
s 1214
= 1215 193
add0 1119
law 1217
refl 1213
law 1219
subst 1216 1212 1119 1218 1220
addS 1119 0
law 1222
subst 1178 1213 1210 1221 1223
refl 1175
law 1225
subst 1211 1175 1210 1224 1226
= 1095 193
refl 1094
law 1229
subst 1228 475 1119 1134 1230
subst 1096 1210 1175 1227 1231
subst 1096 1175 1120 1209 1232
subst 1096 1120 1099 1174 1233
subst 1096 1099 1072 1118 1234
= 1092 193
= 1 748
mp 1034 1062 1062
intro 1238
intro 1239
mp 1038 1062 1240
intro 1241
dne 1242
mp 1004 1243 1062
refl 475
law 1245
subst 1237 475 512 1244 1246
refl 865
law 1248
subst 1236 512 475 1247 1249
subst 1093 1094 1072 1235 1250
= 561 193
mp 1013 1062 1062
intro 1253
intro 1254
mp 1015 1062 1255
intro 1256
dne 1257
mp 1004 1258 1062
refl 283
law 1260
subst 1252 112 512 1259 1261
subst 1091 865 1072 1251 1262
mp 1023 1062 1062
intro 1264
intro 1265
mp 1031 1062 1266
intro 1267
dne 1268
= 1000 561
imp 1270 89
all 1271
imp 1272 89
= 1017 512
imp 1274 89
all 1275
imp 1276 89
= 993 5
imp 1278 89
all 1279
imp 1280 89
= 1000 5
imp 1282 89
all 1283
imp 1284 89
imp 1281 1285
imp 1004 1286
= 993 17
imp 1288 89
all 1289
imp 1290 89
imp 108 1281
imp 1291 1292
all 1293
spec 125 127 1062
spec 1294 364 1295
spec 1287 283 1296
= 364 1
imp 1298 1285
spec 110 127 1062
spec 1299 364 1300
mp 1006 1062 1062
intro 1302
intro 1303
mp 1008 1062 1304
intro 1305
dne 1306
mp 1004 1307 1062
mp 1005 1301 1308
mp 1277 1297 1309
+ 1092 1
= 1311 561
imp 1312 89
all 1313
imp 1314 89
= 1000 1092
imp 1316 89
all 1317
imp 1318 89
s 690
= 993 1320
imp 1321 89
all 1322
imp 1323 89
+ 1320 1
= 1325 5
imp 1326 89
all 1327
imp 1328 89
imp 1329 1281
imp 1324 1330
+ 690 1
= 1332 17
imp 1333 89
all 1334
imp 1335 89
= 1332 5
imp 1337 89
all 1338
imp 1339 89
imp 108 1340
imp 1336 1341
all 1342
spec 125 364 1062
spec 1343 865 1344
spec 1331 283 1345
= 993 1092
imp 1347 89
all 1348
imp 1349 89
= 993 690
imp 1351 89
all 1352
imp 1353 89
imp 1340 1281
imp 1354 1355
spec 1343 512 1344
spec 1356 865 1357
mp 1004 1358 1062
spec 102 512 1062
mp 1350 1359 1360
mp 1319 1346 1361
= 865 283
imp 1093 1329
spec 110 865 1062
spec 1364 283 1365
= 1 127
refl 112
law 1368
subst 1367 112 512 1259 1369
subst 1236 512 112 1370 1249
mp 1363 1366 1371
mp 1315 1362 1372
mp 1273 1310 1373
mp 1021 1269 1374
subst 1090 283 1072 1263 1375
= 1087 1074
= 1 364
refl 127
law 1379
subst 1378 127 364 1308 1380
refl 1071
law 1382
subst 1377 364 127 1381 1383
subst 1088 133 1072 1376 1384
mp 1073 1086 1385
intro 1386
+ 865 1
= 1388 519
imp 1389 89
all 1390
imp 1391 89
= 1000 865
imp 1393 89
all 1394
imp 1395 89
= 1311 5
imp 1397 89
all 1398
imp 1399 89
imp 1400 1281
imp 1350 1401
spec 1343 563 1344
spec 1402 512 1403
spec 102 364 1062
mp 1396 1404 1405
imp 1340 89
= 7 690
imp 1408 89
all 1409
imp 1410 89
imp 1407 1411
spec 559 512 1062
spec 1412 364 1413
mp 1070 1414 1062
mp 1392 1406 1415
mp 1004 1387 1416
mp 1046 1062 1417
intro 1418
+ 512 9
= 748 1420
spec 1078 512 1085
= 751 1
= 865 1
s 1000
+ 519 5
s 1426
= 1427 1
s 2
+ 512 1429
+ 0 5
s 1431
+ 519 1432
s 13
+ 519 1434
= 1433 1435
= 1 17
mp 1036 1062 1062
intro 1438
intro 1439
mp 1038 1062 1440
intro 1441
dne 1442
mp 997 1443 1062
refl 5
law 1445
subst 1437 5 0 1444 1446
refl 1430
law 1448
subst 1436 0 5 1447 1449
+ 51 1131
= 1 1433
= 1433 1
+ 519 1123
= 1454 1
+ 51 1426
= 1456 216
+ 1 519
= 993 1458
spec 15 512 1062
spec 1459 1 1460
refl 1139
law 1462
subst 1457 1000 1131 1461 1463
+ 519 216
+ 51 993
= 1465 1466
+ 690 8
+ 5 1332
= 1468 1469
all 1470
spec 34 512 1062
spec 1471 51 1472
spec 1467 1 1473
subst 1455 1139 1451 1464 1474
= 1433 993
= 1432 1
+ 1 51
spec 15 1 1062
spec 14 51 1479
= 1 1151
= 1151 1
+ 1 0
s 1483
= 1098 193
add0 1
law 1486
refl 1484
law 1488
subst 1485 1483 1 1487 1489
addS 1 0
law 1491
subst 1482 1484 193 1490 1492
refl 1478
law 1494
subst 1481 1478 193 1493 1495
= 1432 193
spec 3 1 1062
refl 1429
law 1499
subst 1497 2 1 1498 1500
subst 1477 193 1478 1496 1501
subst 1477 1478 216 1480 1502
subst 1476 1429 216 1503 1449
subst 1453 1138 1451 1475 1504
subst 1452 1430 1451 1505 1449
+ 1131 51
+ 5 519
+ 1508 51
= 1509 1
+ 51 512
+ 1 1511
+ 5 216
+ 51 8
= 1513 1514
spec 34 1 1062
spec 33 51 1516
spec 1515 512 1517
+ 1 1193
+ 519 51
+ 5 1520
= 1521 8
spec 1459 51 1460
refl 1519
law 1524
subst 1522 1193 1511 1523 1525
+ 1508 1
= 1527 1142
spec 23 1 1062
spec 22 512 1529
spec 1528 51 1530
subst 1510 1519 1512 1526 1531
subst 1510 1512 1451 1518 1532
s 1131
= 1 1509
+ 1131 0
s 1536
+ 1508 0
s 1538
= 1539 193
add0 1131
law 1541
refl 1537
law 1543
subst 1540 1536 1131 1542 1544
addS 1131 0
law 1546
subst 1510 1537 1534 1545 1547
refl 1507
law 1549
subst 1535 1507 1534 1548 1550
= 1427 193
refl 1425
law 1553
subst 1552 1000 1131 1461 1554
subst 1428 1534 1507 1551 1555
subst 1428 1507 1451 1533 1556
subst 1428 1451 1430 1506 1557
subst 1428 1430 1420 1450 1558
= 865 193
= 1 1426
mp 1041 1062 1062
intro 1562
intro 1563
mp 1044 1062 1564
intro 1565
dne 1566
mp 997 1567 1062
refl 1000
law 1569
subst 1561 1000 364 1568 1570
refl 563
law 1572
subst 1560 364 1000 1571 1573
subst 1424 1425 1420 1559 1574
mp 1011 1062 1062
intro 1576
intro 1577
mp 1015 1062 1578
intro 1579
dne 1580
mp 997 1581 1062
subst 1252 112 364 1582 1261
subst 1091 563 1420 1575 1583
= 993 561
imp 1585 89
all 1586
imp 1587 89
= 1017 519
imp 1589 89
all 1590
imp 1591 89
= 1000 690
imp 1593 89
all 1594
imp 1595 89
imp 1340 1285
imp 1596 1597
spec 1294 512 1295
spec 1598 283 1599
spec 1299 512 1300
mp 999 1062 1062
intro 1602
intro 1603
mp 1008 1062 1604
intro 1605
dne 1606
mp 997 1607 1062
mp 998 1601 1608
mp 1592 1600 1609
= 1388 561
imp 1611 89
all 1612
imp 1613 89
= 993 865
imp 1615 89
all 1616
imp 1617 89
= 1332 1092
imp 1619 89
all 1620
imp 1621 89
imp 1400 1340
imp 1622 1623
+ 885 1
= 1625 17
imp 1626 89
all 1627
imp 1628 89
= 1625 5
imp 1630 89
all 1631
imp 1632 89
imp 108 1633
imp 1629 1634
all 1635
spec 125 512 1062
spec 1636 563 1637
spec 1624 283 1638
= 1332 519
imp 1640 89
all 1641
imp 1642 89
imp 1281 1340
imp 1643 1644
spec 1636 364 1637
spec 1645 563 1646
mp 997 1647 1062
mp 1396 1648 1405
mp 1618 1639 1649
= 563 283
imp 1424 1400
spec 110 563 1062
spec 1652 283 1653
subst 1367 112 364 1582 1369
subst 1560 364 112 1655 1573
mp 1651 1654 1656
mp 1614 1650 1657
mp 1588 1610 1658
mp 1021 1269 1659
subst 1090 283 1420 1584 1660
= 751 1074
subst 1378 127 512 1608 1380
refl 748
law 1664
subst 1662 512 127 1663 1665
subst 1423 133 1420 1661 1666
mp 1421 1422 1667
mp 1046 1062 1668
intro 1669
mp 1070 1419 1670
intro 1671
dne 1672
intro 1673
intro 1674
intro 1675
intro 1676
intro 1677
gen 1678
gen 1679
gen 1680
gen 1681
gen 1682
gen 1683
gen 1684
mp 1058 1069 1685
intro 1686
= 1 6
imp 864 1688
all 1689
imp 989 1690
all 1691
ind 989
imp 747 850
all 1694
imp 1695 89
imp 743 1696
imp 1697 89
imp 1698 89
imp 731 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 191
spec 806 5 1062
spec 1708 1 1709
mp 804 1710 1062
intro 1711
gen 1712
mp 806 1693 1713
s 563
* 1715 5
s 1716
= 665 1717
imp 1718 89
all 1719
imp 1720 89
* 1 1717
+ 1722 112
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
= 7 865
imp 1731 89
all 1732
imp 1733 89
+ 690 17
= 1735 0
imp 1736 191
+ 885 112
= 216 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 756
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 779
imp 1747 89
imp 1748 89
imp 469 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1734 1757
all 1758
imp 1759 89
imp 1730 1760
imp 1761 89
imp 1762 89
imp 731 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 1092 5
s 1772
= 562 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 127
= 17 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
+ 889 17
= 1787 0
imp 1788 191
v n11
+ 1790 112
= 216 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 756
imp 1796 89
imp 1789 1797
imp 1798 89
imp 1799 779
imp 1800 89
imp 1801 89
imp 469 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1411 1810
all 1811
imp 1812 89
imp 1786 1813
imp 1814 89
imp 1815 89
imp 731 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 927 0
imp 1825 191
+ 512 364
= 216 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 756
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 937
imp 1836 89
imp 1837 89
imp 1824 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1771 1846
imp 827 909
all 1848
imp 1849 89
imp 823 1850
imp 1851 89
imp 1852 89
imp 731 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
+ 1790 17
= 1862 0
imp 1863 191
v n12
+ 1865 112
= 216 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 756
imp 1871 89
imp 1864 1872
imp 1873 89
imp 1874 779
imp 1875 89
imp 1876 89
imp 469 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 884 1885
all 1886
imp 1887 89
imp 880 1888
imp 1889 89
imp 1890 89
imp 731 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
= 1087 0
imp 1900 191
+ 519 127
= 216 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 756
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 937
imp 1911 89
imp 1912 89
imp 1899 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1861 1921
all 1922
spec 951 17 1062
spec 1923 5 1924
spec 1847 1 1925
mp 864 1926 1062
= 5 168
= 17 283
= 112 1
= 18 1
+ 127 5
= 1932 1
+ 112 51
+ 127 51
= 1935 1
+ 51 112
= 1 561
= 128 1079
spec 15 112 1062
spec 1939 51 1940
= 1 1935
+ 112 0
s 1943
+ 127 0
s 1945
= 1946 193
add0 112
law 1948
refl 1944
law 1950
subst 1947 1943 112 1949 1951
addS 112 0
law 1953
subst 1936 1944 283 1952 1954
refl 1934
law 1956
subst 1942 1934 283 1955 1957
subst 1091 1934 1937 1941 1958
subst 1938 283 1937 1959 1261
subst 1936 1937 283 1960 1941
= 1932 128
mp 932 1062 1062
intro 1963
intro 1964
mp 934 1062 1965
intro 1966
dne 1967
+ 0 0
s 1969
+ 1970 1
= 1971 927
imp 1972 89
all 1973
imp 1974 89
= 216 1970
imp 1976 89
all 1977
imp 1978 89
= 1971 5
imp 1980 89
all 1981
imp 1982 89
imp 1983 229
imp 1979 1984
imp 108 229
imp 225 1986
all 1987
spec 125 51 1062
spec 1988 1970 1989
spec 1985 924 1990
= 51 1970
= 51 1
imp 1993 229
spec 110 51 1062
spec 1994 1970 1995
= 1 1970
= 1970 193
add0 0
law 1999
refl 1970
law 2001
subst 1998 1969 0 2000 2002
subst 1997 1970 51 2003 2002
mp 1992 1996 2004
mp 1979 1991 2005
+ 927 1
= 2007 927
imp 2008 89
all 2009
imp 2010 89
= 1971 1827
imp 2012 89
all 2013
imp 2014 89
+ 1827 1
= 2016 5
imp 2017 89
all 2018
imp 2019 89
imp 2020 1983
imp 2015 2021
= 1971 17
imp 2023 89
all 2024
imp 2025 89
imp 108 1983
imp 2026 2027
all 2028
spec 125 1970 1062
spec 2029 924 2030
spec 2022 924 2031
= 2 127
imp 2033 89
all 2034
imp 2035 89
= 216 364
imp 2037 89
all 2038
imp 2039 89
= 216 512
imp 2041 89
all 2042
imp 2043 89
+ 512 5
= 1971 2045
imp 2046 89
all 2047
imp 2048 89
imp 97 2049
imp 2044 2050
= 216 519
imp 2052 89
all 2053
imp 2054 89
+ 0 17
s 2056
+ 2057 1
= 2058 1426
imp 2059 89
all 2060
imp 2061 89
imp 108 2062
imp 2055 2063
all 2064
= 2058 135
imp 2066 89
all 2067
imp 2068 89
imp 108 2069
imp 493 2070
all 2071
all 2072
spec 967 0 1062
spec 2073 127 2074
spec 2065 0 2075
spec 2051 112 2076
mp 2040 2077 1062
spec 97 112 1062
mp 2036 2078 2079
mp 1975 2032 2080
= 924 924
= 927 1
imp 2083 2020
spec 110 924 1062
spec 2084 924 2085
refl 924
law 2087
mp 2082 2086 2088
mp 2011 2081 2089
mp 1975 2006 2090
mp 931 1968 2091
refl 113
law 2093
subst 1962 1 51 2092 2094
subst 1933 1934 283 1961 2095
= 18 13
= 665 1773
imp 2098 89
all 2099
imp 2100 89
+ 1778 112
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 2109 1813
imp 2110 89
imp 2111 89
imp 731 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 1367
spec 2121 5 1062
mp 923 2122 1062
refl 8
law 2124
subst 2097 5 112 2123 2125
subst 1931 113 283 2096 2126
subst 1930 8 283 2127 1062
intro 2128
mp 936 1062 1062
intro 2130
intro 2131
mp 938 1062 2132
intro 2133
dne 2134
mp 936 2129 2135
intro 2136
mp 935 1062 1062
intro 2138
intro 2139
mp 938 1062 2140
intro 2141
dne 2142
mp 935 2137 2143
intro 2144
mp 939 1062 1062
intro 2146
intro 2147
mp 941 1062 2148
intro 2149
dne 2150
mp 939 2145 2151
intro 2152
mp 923 1062 1062
intro 2154
intro 2155
mp 941 1062 2156
intro 2157
dne 2158
mp 923 2153 2159
intro 2160
mp 942 2161 1062
mp 1929 1062 2162
intro 2163
gen 2164
mp 944 1062 2165
intro 2166
dne 2167
mp 1928 1062 2168
intro 2169
gen 2170
mp 947 1927 2171
intro 2172
dne 2173
intro 2174
gen 2175
intro 2176
gen 2177
mp 1692 1714 2178
intro 2179
gen 2180
mp 992 1687 2181
intro 2182
+ 561 17
+ 2184 1
= 2185 135
imp 2186 89
all 2187
imp 2188 89
= 958 2184
imp 2190 89
all 2191
imp 2192 89
s 1089
+ 2194 1
+ 563 112
= 2195 2196
imp 2197 89
all 2198
imp 2199 89
+ 2196 1
= 2201 5
imp 2202 89
all 2203
imp 2204 89
= 2195 5
imp 2206 89
all 2207
imp 2208 89
imp 2205 2209
imp 2200 2210
+ 512 127
s 2212
+ 2213 1
= 2214 17
imp 2215 89
all 2216
imp 2217 89
= 2214 5
imp 2219 89
all 2220
imp 2221 89
imp 108 2222
imp 2218 2223
all 2224
+ 283 5
s 135
spec 125 2227 1062
spec 2225 2226 2228
spec 2211 25 2229
= 2227 2226
= 957 1
imp 2232 2209
spec 110 2227 1062
spec 2233 2226 2234
= 1 2184
s 128
= 562 2237
spec 11 112 1062
spec 2238 5 2239
refl 2226
law 2241
subst 2236 2226 2227 2240 2242
mp 2231 2235 2243
mp 2193 2230 2244
+ 563 1
= 2246 127
imp 2247 89
all 2248
imp 2249 89
= 2201 1932
imp 2251 89
all 2252
imp 2253 89
imp 121 2254
imp 2250 2255
= 1388 364
imp 2257 89
all 2258
imp 2259 89
+ 865 17
+ 2261 1
= 2262 475
imp 2263 89
all 2264
imp 2265 89
imp 108 2266
imp 2260 2267
all 2268
= 1311 112
imp 2270 89
all 2271
imp 2272 89
+ 1092 17
+ 2274 1
= 2275 135
imp 2276 89
all 2277
imp 2278 89
imp 108 2279
imp 2273 2280
all 2281
all 2282
spec 144 283 1062
spec 2283 17 2284
spec 2269 5 2285
spec 2256 1 2286
mp 956 2287 1062
mp 108 2288 1062
mp 2189 2245 2289
intro 2290
intro 2291
gen 2292
gen 2293
gen 2294
gen 2295
mp 968 2183 2296
intro 2297
= 112 8
imp 2299 89
imp 1835 2300
imp 2301 89
imp 2302 89
imp 1824 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
* 1320 5
s 2312
= 562 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 127
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
= 7 885
imp 2327 89
all 2328
imp 2329 89
imp 2330 1885
all 2331
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 89
imp 731 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
= 1827 0
imp 2345 191
+ 519 512
= 216 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 756
imp 2352 89
imp 2346 2353
imp 2354 89
= 127 8
imp 2356 89
imp 2355 2357
imp 2358 89
imp 2359 89
imp 2344 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
* 865 112
s 2369
= 169 2370
imp 2371 89
all 2372
imp 2373 89
* 1 2370
+ 2375 17
= 127 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2374 2381
imp 2382 89
s 865
* 2384 112
s 2385
= 762 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 18
= 127 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2355 2400
imp 2401 89
imp 2402 89
imp 2383 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
= 562 561
imp 2411 89
all 2412
imp 2413 89
spec 851 112 1062
spec 92 283 1062
mp 2414 2415 2416
s 885
* 2418 5
s 2419
= 562 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 127
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
= 7 889
imp 2434 89
all 2435
imp 2436 89
+ 1865 17
= 2438 0
imp 2439 191
v n13
+ 2441 112
= 216 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 756
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 779
imp 2451 89
imp 2452 89
imp 469 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2437 2461
all 2462
imp 2463 89
imp 2433 2464
imp 2465 89
imp 2466 89
imp 731 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 2347 0
imp 2476 191
+ 690 519
= 216 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 756
imp 2483 89
imp 2477 2484
imp 2485 89
= 364 8
imp 2487 89
imp 2486 2488
imp 2489 89
imp 2490 89
imp 2475 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
s 889
* 2500 5
s 2501
= 562 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 127
= 17 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
= 7 1790
imp 2516 89
all 2517
imp 2518 89
+ 2441 17
= 2520 0
imp 2521 191
v n14
+ 2523 112
= 216 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 756
imp 2529 89
imp 2522 2530
imp 2531 89
imp 2532 779
imp 2533 89
imp 2534 89
imp 469 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2519 2543
all 2544
imp 2545 89
imp 2515 2546
imp 2547 89
imp 2548 89
imp 731 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 2478 0
imp 2558 191
+ 885 690
= 216 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 756
imp 2565 89
imp 2559 2566
imp 2567 89
= 512 8
imp 2569 89
imp 2568 2570
imp 2571 89
imp 2572 89
imp 2557 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
= 2246 2420
imp 2582 89
all 2583
imp 2584 89
+ 2425 364
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 2464
imp 2594 89
imp 2595 89
imp 731 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
= 364 25
imp 2605 89
imp 2486 2606
imp 2607 89
imp 2608 89
imp 2604 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
spec 2579 5 1062
spec 2612 1 1062
= 364 724
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 722 2621
imp 2622 89
= 364 2102
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2101 2628
imp 2629 89
= 690 462
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 460 2635
imp 2636 89
= 690 771
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 769 2642
imp 2643 89
imp 2644 89
imp 1799 2645
imp 2646 89
imp 2647 89
imp 2637 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 1411 2656
all 2657
imp 2658 89
imp 2630 2659
imp 2660 89
imp 2661 89
imp 2623 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
spec 2342 112 1062
* 51 112
s 2669
= 216 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 0
= 127 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
* 283 512
s 2684
= 169 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 17
= 519 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
* 763 512
s 2699
= 762 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 18
= 519 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
imp 2713 89
imp 898 2714
imp 2715 89
imp 2716 89
imp 2698 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 884 2725
all 2726
imp 2727 89
imp 2383 2728
imp 2729 89
imp 2730 89
imp 2683 2731
imp 2732 89
spec 2665 17 1062
mp 2683 1062 1062
mp 2383 1062 1062
= 7 1092
imp 2737 89
all 2738
imp 2739 89
= 7 1320
imp 2741 89
all 2742
imp 2743 89
* 283 519
s 2745
= 169 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 17
= 690 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
* 763 519
s 2760
= 762 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 18
= 690 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 1799 2775
imp 2776 89
imp 2777 89
imp 2759 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2744 2786
spec 2787 1 1062
= 169 690
imp 2789 89
all 2790
imp 2791 89
imp 1340 186
imp 2792 2793
= 665 17
imp 2795 89
all 2796
imp 2797 89
= 665 5
imp 2799 89
all 2800
imp 2801 89
imp 108 2802
imp 2798 2803
all 2804
spec 125 193 1062
spec 2805 512 2806
spec 2794 865 2807
mp 884 2808 1062
mp 1350 2809 1360
mp 2740 2788 2810
intro 2811
gen 2812
mp 2727 2736 2813
intro 2814
mp 2730 2735 2815
intro 2816
mp 2733 2734 2817
intro 2818
mp 2667 2668 2819
intro 2820
mp 2344 1062 2821
mp 2355 1062 1062
= 2246 2386
imp 2824 89
all 2825
imp 2826 89
+ 2391 364
= 127 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
s 1092
* 2836 127
s 2837
= 1388 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 512
= 364 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
= 7 2838
imp 2852 89
all 2853
imp 2854 89
+ 2843 5
= 364 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 2863 1298
imp 2851 2864
s 1320
* 2866 364
s 2867
= 169 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 17
= 512 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
= 7 2868
imp 2882 89
all 2883
imp 2884 89
+ 2873 5
= 512 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2885 2891
imp 2892 89
imp 2893 104
imp 2881 2894
all 2895
= 7 2685
imp 2897 89
all 2898
imp 2899 89
+ 2690 5
= 519 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
imp 2908 104
imp 2698 2909
all 2910
all 2911
= 690 617
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 616 2917
imp 2918 89
imp 2919 104
imp 2637 2920
all 2921
all 2922
all 2923
spec 630 112 1062
spec 2924 17 2925
spec 2912 563 2926
spec 2896 127 2927
spec 2865 8 2928
mp 2835 2929 1062
mp 2399 2930 1062
mp 2356 2823 2931
intro 2932
mp 2359 2822 2933
intro 2934
mp 2362 2616 2935
intro 2936
mp 2614 2615 2937
intro 2938
intro 2939
mp 2399 1062 1062
intro 2941
intro 2942
mp 2401 1062 2943
intro 2944
dne 2945
mp 2399 2940 2946
intro 2947
intro 2823
intro 2949
mp 2401 1062 2950
intro 2951
dne 2952
mp 2355 2948 2953
intro 2954
mp 2402 1062 1062
intro 2956
intro 2957
mp 2404 1062 2958
intro 2959
dne 2960
mp 2402 2955 2961
intro 2962
intro 2736
intro 2964
mp 2404 1062 2965
intro 2966
dne 2967
mp 2383 2963 2968
intro 2969
mp 2405 2970 1062
mp 2581 1062 2971
intro 2972
gen 2973
mp 2407 1062 2974
intro 2975
dne 2976
mp 2499 1062 2977
intro 2978
gen 2979
mp 2410 2417 2980
intro 2981
dne 2982
intro 2983
mp 852 1062 1062
intro 2985
intro 2986
mp 854 1062 2987
intro 2988
dne 2989
mp 852 2984 2990
intro 2991
mp 823 1062 1062
intro 2993
intro 2994
mp 854 1062 2995
intro 2996
dne 2997
mp 823 2992 2998
intro 2999
mp 855 1062 1062
intro 3001
intro 3002
mp 857 1062 3003
intro 3004
dne 3005
mp 855 3000 3006
intro 3007
mp 731 1062 1062
intro 3009
intro 3010
mp 857 1062 3011
intro 3012
dne 3013
mp 731 3008 3014
intro 3015
mp 858 3016 1062
mp 2368 1062 3017
intro 3018
gen 3019
mp 860 1062 3020
intro 3021
dne 3022
mp 2311 1062 3023
intro 3024
gen 3025
mp 863 1062 3026
intro 3027
dne 3028
intro 3029
gen 3030
gen 3031
gen 3032
mp 952 2298 3033
intro 3034
* 51 17
s 3036
= 562 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 127
= 112 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
= 7 3037
imp 3051 89
all 3052
imp 3053 89
+ 3042 5
= 112 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 1930
imp 3050 3063
= 169 2670
imp 3065 89
all 3066
imp 3067 89
+ 2675 17
= 127 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
= 7 2670
imp 3077 89
all 3078
imp 3079 89
+ 2675 5
= 127 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 104
imp 3076 3089
all 3090
= 512 462
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 460 3096
imp 3097 89
= 512 617
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 616 3103
imp 3104 89
imp 3105 104
imp 3098 3106
all 3107
all 3108
all 3109
spec 630 5 1062
spec 3110 1 3111
spec 628 0 3112
spec 3091 17 3113
spec 3064 0 3114
mp 743 3115 1062
mp 731 3116 1062
intro 3117
mp 792 1062 1062
intro 3119
intro 3120
mp 794 1062 3121
intro 3122
dne 3123
mp 792 3118 3124
intro 3125
mp 743 1062 1062
intro 3127
intro 3128
mp 794 1062 3129
intro 3130
dne 3131
mp 743 3126 3132
intro 3133
mp 795 1062 1062
intro 3135
intro 3136
mp 797 1062 3137
intro 3138
dne 3139
mp 795 3134 3140
intro 3141
mp 797 1062 3011
intro 3143
dne 3144
mp 731 3142 3145
intro 3146
mp 798 3147 1062
mp 1028 1062 3148
intro 3149
gen 3150
mp 800 1062 3151
intro 3152
dne 3153
mp 1035 1062 3154
intro 3155
gen 3156
mp 803 1062 3157
intro 3158
dne 3159
intro 3160
gen 3161
gen 3162
mp 807 3035 3163
intro 3164
imp 363 268
imp 229 3166
all 3167
+ 1071 1
= 3169 5
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3168 3174
imp 3175 89
imp 3176 89
imp 229 3177
imp 3178 89
imp 3179 89
all 3180
+ 1087 1
= 3182 5
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 271 3187
imp 3188 89
imp 3189 89
imp 229 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
spec 281 113 1062
spec 3195 5 3196
* 563 5
s 3198
= 562 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 127
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
= 169 519
imp 3213 89
all 3214
imp 3215 89
* 168 690
s 3217
= 7 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 5
= 885 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 325
imp 3216 3232
all 3233
all 3234
imp 3235 89
imp 3212 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 699 650
imp 683 3245
all 3246
all 3247
imp 3248 89
all 3249
= 1017 5
imp 3251 89
all 3252
imp 3253 89
= 8 364
imp 3255 89
all 3256
imp 3257 89
imp 3258 268
imp 229 3259
all 3260
imp 3231 650
imp 3216 3262
all 3263
all 3264
imp 3265 89
all 3266
imp 3267 89
imp 1285 3268
imp 3261 3269
imp 229 3270
* 168 885
s 3272
= 7 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 5
= 889 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 650
imp 511 3287
all 3288
all 3289
imp 3290 89
all 3291
imp 3292 89
imp 1281 3293
imp 271 3294
imp 229 3295
all 3296
= 1790 521
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 518 3302
imp 3303 89
imp 3304 650
imp 511 3305
all 3306
all 3307
imp 3308 89
all 3309
imp 3310 89
imp 1340 3311
imp 271 3312
imp 229 3313
all 3314
all 3315
spec 663 127 1062
spec 3316 112 3317
spec 3297 17 3318
spec 3271 1 3319
mp 229 3320 1062
mp 3168 3321 1062
= 1017 1071
imp 3323 89
all 3324
imp 3325 89
= 1000 1087
imp 3327 89
all 3328
imp 3329 89
imp 3186 1285
imp 3330 3331
spec 1294 1932 1295
spec 3332 1 3333
= 1932 1932
spec 3324 5 1062
refl 1932
law 3337
mp 3335 3336 3338
intro 3339
mp 3326 3334 3340
mp 3173 3341 1062
mp 3254 3322 3342
= 2246 867
imp 3344 89
all 3345
imp 3346 89
+ 872 364
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
imp 3286 325
imp 2792 3356
all 3357
all 3358
imp 3359 89
imp 3355 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
* 563 112
s 3369
= 562 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 127
= 5 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
= 7 381
imp 3384 89
all 3385
imp 3386 89
* 1 381
+ 3388 5
= 127 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
= 112 3389
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3387 3401
imp 3402 89
imp 3396 3403
imp 3216 3404
all 3405
all 3406
imp 3407 89
imp 3383 3408
imp 3409 89
imp 3410 89
all 3411
imp 3258 416
imp 229 3413
all 3414
= 8 512
imp 3416 89
all 3417
imp 3418 89
imp 3419 497
imp 229 3420
all 3421
* 865 127
s 3423
= 169 3424
imp 3425 89
all 3426
imp 3427 89
* 1 3424
+ 3429 17
= 5 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3428 3435
imp 3436 89
= 364 521
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 518 3442
imp 3443 89
imp 3444 535
imp 2792 3445
all 3446
all 3447
imp 3448 89
imp 3437 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 264 3454
imp 3422 3455
imp 493 3456
imp 264 368
imp 229 3458
all 3459
= 169 384
imp 3461 89
all 3462
imp 3463 89
* 1 384
+ 3465 17
= 5 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 512 692
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 689 3478
imp 3479 89
= 112 692
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 689 3485
imp 3486 89
imp 3480 3487
imp 511 3488
all 3489
all 3490
imp 3491 89
imp 3473 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 363 3497
imp 3460 3498
imp 359 3499
all 3500
spec 551 1 1062
spec 550 5 3502
spec 3501 112 3503
spec 3457 17 3504
mp 225 3505 1062
mp 3415 3506 1062
= 3182 17
imp 3508 89
all 3509
imp 3510 89
= 113 1087
imp 3512 89
all 3513
imp 3514 89
= 128 1902
imp 3516 89
all 3517
imp 3518 89
+ 1902 1
= 3520 5
imp 3521 89
all 3522
imp 3523 89
imp 3524 635
imp 3519 3525
= 1017 17
imp 3527 89
all 3528
imp 3529 89
imp 108 3254
imp 3530 3531
all 3532
spec 125 17 1062
spec 3533 1071 3534
spec 3526 5 3535
+ 17 364
= 3537 1071
spec 3513 364 1062
= 113 1074
spec 15 17 1062
spec 3540 364 3541
mp 3538 3539 3542
intro 3543
mp 3515 3536 3544
mp 3511 3545 1062
mp 117 3507 3546
= 1388 1773
imp 3548 89
all 3549
imp 3550 89
+ 1778 512
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
= 169 885
imp 3560 89
all 3561
imp 3562 89
* 168 889
s 3564
= 7 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 5
= 1790 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
imp 3578 325
imp 3563 3579
all 3580
all 3581
imp 3582 89
imp 3559 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
spec 3589 1 1062
imp 3231 3403
imp 3216 3593
all 3594
all 3595
imp 3596 89
imp 3383 3597
imp 3598 89
spec 3363 17 1062
mp 3383 1062 1062
= 665 690
imp 3602 89
all 3603
imp 3604 89
= 364 2901
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 2900 3610
imp 3611 89
= 127 2901
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 2900 3617
imp 3618 89
imp 3612 3619
imp 3605 3620
= 364 692
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 689 3626
imp 3627 89
imp 3480 3628
imp 3563 3629
all 3630
spec 3631 5 1062
spec 3621 1 3632
mp 3216 3633 1062
* 283 885
s 3635
= 7 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 5
= 889 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
imp 3649 3612
imp 3605 3650
imp 3578 3480
imp 3563 3652
all 3653
spec 3654 5 1062
spec 3651 1 3655
mp 3216 3656 1062
mp 3231 3657 1062
mp 3396 3634 3658
intro 3659
intro 3660
gen 3661
gen 3662
mp 3596 3601 3663
intro 3664
mp 3599 3600 3665
intro 3666
mp 3365 3592 3667
intro 3668
intro 3669
mp 3407 1062 1062
intro 3671
intro 3672
mp 3409 1062 3673
intro 3674
dne 3675
mp 3407 3670 3676
intro 3677
intro 3601
intro 3679
mp 3409 1062 3680
intro 3681
dne 3682
mp 3383 3678 3683
intro 3684
mp 3410 3685 1062
mp 3591 1062 3686
intro 3687
gen 3688
mp 3412 3547 3689
intro 3690
dne 3691
mp 3368 1062 3692
intro 3693
gen 3694
mp 3250 3343 3695
intro 3696
dne 3697
intro 3698
mp 3173 1062 1062
intro 3700
intro 3701
mp 3175 1062 3702
intro 3703
dne 3704
mp 3173 3699 3705
intro 3706
mp 3168 1062 1062
intro 3708
intro 3709
mp 3175 1062 3710
intro 3711
dne 3712
mp 3168 3707 3713
intro 3714
mp 3176 1062 1062
intro 3716
intro 3717
mp 3178 1062 3718
intro 3719
dne 3720
mp 3176 3715 3721
intro 3722
mp 229 1062 1062
intro 3724
intro 3725
mp 3178 1062 3726
intro 3727
dne 3728
mp 229 3723 3729
intro 3730
mp 3179 3731 1062
mp 3244 1062 3732
intro 3733
gen 3734
mp 3181 3197 3735
intro 3736
dne 3737
gen 3738
gen 3739
gen 3740
gen 3741
mp 716 3165 3742
intro 3743
= 169 127
imp 3745 89
all 3746
imp 3747 89
imp 699 3403
imp 3748 3749
all 3750
all 3751
imp 3752 89
all 3753
imp 3754 89
imp 264 3755
all 3756
= 25 17
imp 3758 89
all 3759
imp 3760 89
spec 3756 5 1062
spec 92 5 1062
mp 3761 3762 3763
intro 3764
= 169 561
imp 3766 89
all 3767
imp 3768 89
imp 3769 3749
all 3770
all 3771
imp 3772 89
all 3773
imp 3774 89
imp 423 3775
imp 3756 3776
all 3777
= 2 17
imp 3779 89
all 3780
imp 3781 89
= 169 0
imp 3783 89
all 3784
imp 3785 89
imp 3786 651
all 3787
all 3788
imp 3789 89
all 3790
imp 3791 89
imp 3782 3792
ind 3756
= 512 3389
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3387 3799
imp 3800 89
= 0 318
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 307 3806
imp 3807 89
imp 3801 3808
imp 3786 3809
all 3810
all 3811
spec 3790 0 1062
= 169 17
imp 3814 89
all 3815
imp 3816 89
spec 181 5 1062
= 665 0
imp 3819 89
all 3820
imp 3821 89
imp 97 2802
imp 3822 3823
= 562 17
imp 3825 89
all 3826
imp 3827 89
= 562 5
imp 3829 89
all 3830
imp 3831 89
imp 108 3832
imp 3828 3833
all 3834
spec 125 6 1062
spec 3835 0 3836
spec 3824 5 3837
mp 3786 3838 1062
spec 97 5 1062
mp 3782 3839 3840
mp 3817 3818 3841
intro 3842
dne 3843
intro 3844
intro 3845
gen 3846
gen 3847
mp 3812 3813 3848
intro 3849
intro 3850
mp 3793 3794 3851
mp 264 1062 1062
= 169 563
imp 3854 89
all 3855
imp 3856 89
imp 3231 535
imp 3857 3858
all 3859
all 3860
imp 3861 89
all 3862
imp 3863 89
imp 2908 89
all 3865
imp 699 89
all 3867
imp 3868 89
= 885 318
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 307 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
all 3879
spec 335 364 1062
spec 3880 127 3881
spec 3869 5 3882
= 169 865
imp 3884 89
all 3885
imp 3886 89
imp 3286 3487
imp 3887 3888
all 3889
all 3890
imp 3891 89
all 3892
imp 3893 89
* 561 364
s 3895
= 169 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 17
= 5 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3628 3487
imp 683 3910
all 3911
all 3912
imp 3913 89
imp 3909 3914
imp 3915 89
imp 3916 89
all 3917
= 59 512
imp 3919 89
all 3920
imp 3921 89
imp 3258 3922
imp 229 3923
all 3924
* 563 512
s 3926
= 169 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 17
= 5 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
= 512 3224
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3222 3945
imp 3946 89
= 112 3224
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3222 3952
imp 3953 89
imp 3947 3954
imp 3216 3955
all 3956
all 3957
imp 3958 89
imp 3940 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3258 3964
imp 3925 3965
imp 2040 3966
= 59 519
imp 3968 89
all 3969
imp 3970 89
imp 264 3971
imp 229 3972
all 3973
= 5 2752
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 2750 3979
imp 3980 89
= 519 3279
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3277 3986
imp 3987 89
= 112 3279
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3277 3993
imp 3994 89
imp 3988 3995
imp 511 3996
all 3997
all 3998
imp 3999 89
imp 3981 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 3419 4005
imp 3974 4006
imp 2044 4007
all 4008
= 690 521
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 518 4014
imp 4015 89
imp 4016 535
imp 511 4017
all 4018
all 4019
imp 4020 89
imp 507 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 264 4026
imp 500 4027
imp 493 4028
all 4029
all 4030
spec 551 5 1062
spec 4031 112 4032
spec 4009 17 4033
spec 3967 1 4034
mp 359 4035 1062
= 8 519
imp 4037 89
all 4038
imp 4039 89
imp 4040 3922
imp 229 4041
spec 4042 1 1062
mp 229 4043 1062
= 128 512
imp 4045 89
all 4046
imp 4047 89
= 25 364
imp 4049 89
all 4050
imp 4051 89
imp 3254 108
imp 4052 4053
spec 125 1 1062
spec 124 112 4055
spec 4054 364 4056
mp 363 4057 1062
mp 4048 4058 1062
mp 3419 4044 4059
intro 4060
intro 4061
gen 4062
mp 371 4036 4063
= 993 127
imp 4065 89
all 4066
imp 4067 89
= 25 690
imp 4069 89
all 4070
imp 4071 89
imp 1340 108
imp 4072 4073
spec 124 512 4055
spec 4074 112 4075
* 561 519
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 690 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 8 690
imp 4092 89
all 4093
imp 4094 89
imp 4091 4095
= 8 885
imp 4097 89
all 4098
imp 4099 89
imp 3231 4100
all 4101
= 889 318
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 307 4107
imp 4108 89
= 8 889
imp 4110 89
all 4111
imp 4112 89
imp 4109 4113
all 4114
all 4115
spec 556 512 1062
spec 4116 364 4117
spec 4102 17 4118
spec 4096 1 4119
mp 2908 4120 1062
mp 4040 4076 4121
mp 4068 4122 1062
mp 363 4064 4123
= 169 1092
imp 4125 89
all 4126
imp 4127 89
imp 3578 3954
imp 4128 4129
all 4130
all 4131
imp 4132 89
all 4133
imp 4134 89
spec 4133 1 1062
= 5 364
imp 4137 89
= 665 519
imp 4139 89
all 4140
imp 4141 89
* 283 690
s 4143
= 7 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 5
= 512 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
= 127 4150
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4148 4162
imp 4163 89
imp 4157 4164
imp 4142 4165
= 364 3279
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 3277 4171
imp 4172 89
imp 3988 4173
imp 2792 4174
all 4175
spec 4176 5 1062
spec 4166 1 4177
mp 683 4178 1062
* 283 889
s 4180
= 7 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 5
= 1790 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 4157
imp 4142 4195
* 168 1790
s 4197
= 7 4198
imp 4199 89
all 4200
imp 4201 89
* 1 4198
+ 4203 5
= 1865 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4202 4209
imp 4210 89
imp 4211 3988
imp 2792 4212
all 4213
spec 4214 5 1062
spec 4196 1 4215
mp 683 4216 1062
mp 3286 4217 1062
mp 3628 4179 4218
intro 4219
= 25 512
imp 4221 89
all 4222
imp 4223 89
= 17 1
imp 4225 89
imp 4226 2802
imp 121 4227
spec 210 5 1062
spec 4228 364 4229
= 665 6
imp 4231 89
all 4232
imp 4233 89
imp 4234 121
spec 252 5 1062
spec 4235 364 4236
mp 3887 4237 1062
mp 4224 4230 4238
mp 4138 4239 1062
mp 683 4220 4240
mp 3487 1062 4241
intro 4242
* 6 690
s 4244
= 169 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 17
= 127 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
subst 1437 5 364 1062 1446
* 865 885
s 4260
= 7 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 5
= 889 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
* 1092 690
s 4275
= 7 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 5
= 127 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
= 562 4261
imp 4290 89
all 4291
imp 4292 89
+ 4266 127
= 889 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
* 1092 889
s 4302
= 2246 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 364
= 1790 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
= 7 4303
imp 4317 89
all 4318
imp 4319 89
+ 4308 5
= 1790 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
= 127 1
imp 4328 4329
imp 4316 4330
* 1320 1790
s 4332
= 169 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 17
= 1865 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
= 7 4333
imp 4347 89
all 4348
imp 4349 89
+ 4338 5
= 1865 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 104
imp 4346 4359
all 4360
* 283 1865
s 4362
= 169 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 17
= 2441 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
= 7 4363
imp 4377 89
all 4378
imp 4379 89
+ 4368 5
= 2441 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 104
imp 4376 4389
all 4390
all 4391
= 2523 462
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 460 4397
imp 4398 89
= 2523 617
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 616 4404
imp 4405 89
imp 4406 104
imp 4399 4407
all 4408
all 4409
all 4410
spec 630 885 1062
spec 4411 690 4412
spec 4392 364 4413
spec 4361 112 4414
spec 4331 1 4415
mp 4301 4416 1062
mp 4274 4417 1062
subst 4289 112 1 4418 1062
intro 4419
* 6 889
s 4421
= 169 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 17
= 1790 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
= 1 512
refl 364
law 4437
subst 4436 364 5 4259 4438
subst 4435 5 364 4439 1062
mp 4274 4420 4440
subst 4258 364 5 4259 4441
mp 3487 1062 4442
intro 4443
mp 4138 4243 4444
intro 4445
dne 4446
intro 4447
intro 4448
gen 4449
gen 4450
mp 3891 4136 4451
intro 4452
intro 4453
mp 3913 1062 1062
intro 4455
intro 4456
mp 3915 1062 4457
intro 4458
dne 4459
mp 3913 4454 4460
intro 4461
mp 3909 1062 1062
intro 4463
intro 4464
mp 3915 1062 4465
intro 4466
dne 4467
mp 3909 4462 4468
intro 4469
mp 3916 4470 1062
mp 4135 1062 4471
intro 4472
gen 4473
mp 3918 4124 4474
intro 4475
dne 4476
mp 3894 1062 4477
intro 4478
gen 4479
mp 3866 3883 4480
intro 4481
dne 4482
mp 3864 1062 4483
intro 4484
gen 4485
mp 3754 3853 4486
intro 4487
dne 4488
intro 4489
= 25 168
imp 4491 89
all 4492
imp 4493 89
imp 186 108
imp 4494 4495
spec 124 193 4055
spec 4496 17 4497
spec 102 1 1062
mp 102 4498 4499
mp 423 4500 1062
mp 264 4490 4501
intro 4502
intro 4503
gen 4504
mp 3778 3852 4505
mp 3757 3765 4506
intro 4507
intro 4508
intro 4509
gen 4510
gen 4511
gen 4512
gen 4513
mp 664 3744 4514
intro 4515
+ 470 5
= 4517 364
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 616 4522
imp 4523 89
+ 470 17
= 4525 364
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 460 4530
imp 4531 89
= 665 3896
imp 4533 89
all 4534
imp 4535 89
* 3896 1
+ 4537 112
= 4538 512
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
= 7 3896
imp 4546 89
all 4547
imp 4548 89
+ 4537 5
= 4550 512
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 4225
imp 4545 4558
* 3927 1
+ 4560 17
= 4561 519
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 3931 4566
imp 4567 89
= 7 3927
imp 4569 89
all 4570
imp 4571 89
+ 4560 5
= 4573 519
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 104
imp 4568 4581
all 4582
= 587 690
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 586 4588
imp 4589 89
= 289 690
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 287 4595
imp 4596 89
imp 4597 104
imp 4590 4598
all 4599
all 4600
spec 606 127 1062
spec 4601 302 4602
spec 4583 5 4603
spec 4559 1 4604
+ 3901 5
= 512 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4549 4611
imp 4612 89
imp 4613 4557
* 514 1
+ 4615 5
= 4616 519
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 518 4621
imp 4622 89
imp 528 4623
all 4624
= 690 318
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 307 4630
imp 4631 89
= 309 690
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 307 4637
imp 4638 89
imp 4632 4639
all 4640
all 4641
spec 611 127 1062
spec 4642 112 4643
spec 4625 17 4644
spec 4614 5 4645
mp 469 4646 1062
mp 4532 4605 4647
spec 4614 1 4645
mp 624 4649 1062
mp 4524 4648 4650
intro 4651
intro 4652
gen 4653
gen 4654
gen 4655
gen 4656
gen 4657
mp 631 4516 4658
intro 4659
mp 307 1062 1062
intro 4661
intro 4662
mp 324 1062 4663
intro 4664
dne 4665
mp 307 1062 4666
mp 322 1062 1062
intro 4668
intro 4669
mp 324 1062 4670
intro 4671
dne 4672
spec 4527 1 1062
* 428 5
+ 4675 17
= 4676 1
subst 1378 127 318 1062 1380
= 4676 42
= 470 461
spec 66 303 1062
spec 4680 1 4681
refl 309
law 4683
subst 4679 308 317 4682 4684
subst 4677 318 127 4678 4685
mp 310 4674 4686
intro 4687
mp 4529 1062 4688
intro 4689
gen 4690
mp 321 4673 4691
intro 4692
dne 4693
mp 313 4667 4694
intro 4695
intro 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 612 4660 4701
intro 4702
imp 573 89
all 4704
= 112 17
+ 568 17
= 569 4707
= 1079 1074
= 127 112
imp 4709 4710
+ 1 364
= 4712 13
= 364 5
imp 4713 4714
all 4715
spec 46 112 1062
spec 4716 17 4717
spec 4711 568 4718
* 563 17
+ 4720 127
= 4721 1
= 512 1
* 563 1
+ 4724 112
+ 4720 112
= 4725 4726
imp 264 4225
imp 121 4728
spec 214 5 1062
spec 4729 1 4730
= 665 563
imp 4732 89
all 4733
imp 4734 89
= 562 865
imp 4736 89
all 4737
imp 4738 89
+ 3198 112
= 4740 512
+ 4724 127
= 4742 512
imp 4743 204
imp 4741 4744
imp 4739 4745
= 2246 1092
imp 4747 89
all 4748
imp 4749 89
+ 866 127
= 4751 519
* 865 1
+ 4753 364
= 4754 519
imp 4755 204
imp 4752 4756
imp 4750 4757
all 4758
= 1388 1320
imp 4760 89
all 4761
imp 4762 89
+ 1772 364
= 4764 690
* 1092 1
+ 4766 17
= 4767 690
imp 4768 204
imp 4765 4769
imp 4763 4770
all 4771
all 4772
= 562 2418
imp 4774 89
all 4775
imp 4776 89
+ 2312 112
= 4778 885
* 1320 1
+ 4780 17
= 4781 885
imp 4782 204
imp 4779 4783
imp 4777 4784
all 4785
all 4786
all 4787
= 569 889
= 572 889
imp 4790 204
imp 4789 4791
imp 567 4792
all 4793
all 4794
all 4795
all 4796
spec 581 364 1062
spec 4797 127 4798
spec 4788 17 4799
spec 4773 112 4800
spec 4759 1 4801
spec 4746 5 4802
mp 4735 4803 1062
mp 573 4804 1062
mp 570 4805 1062
mp 108 4731 4806
= 2246 865
imp 4808 89
all 4809
imp 4810 89
= 4721 512
= 4725 512
imp 4813 264
imp 4812 4814
imp 4811 4815
= 1388 1092
imp 4817 89
all 4818
imp 4819 89
+ 866 364
= 4821 519
+ 4753 127
= 4823 519
imp 4824 204
imp 4822 4825
imp 4820 4826
all 4827
= 1311 1320
imp 4829 89
all 4830
imp 4831 89
+ 1772 512
= 4833 690
imp 4834 4769
imp 4832 4835
all 4836
all 4837
spec 4788 112 4799
spec 4838 17 4839
spec 4828 5 4840
spec 4816 1 4841
mp 567 4842 1062
mp 570 4843 1062
mp 573 4844 1062
mp 204 4807 4845
subst 1437 5 1 4846 1446
subst 987 1 5 4847 1114
refl 4707
law 4849
subst 4727 5 1 4848 4850
= 1 4740
refl 572
law 4853
subst 4852 572 364 1062 4854
subst 4723 572 4707 4851 4855
subst 4722 364 4707 4856 1062
mp 4708 4719 4857
mp 4706 1062 4858
intro 4859
gen 4860
mp 4705 1062 4861
intro 4862
dne 4863
mp 37 1062 4864
intro 4865
gen 4866
mp 590 1062 4867
intro 4868
dne 4869
intro 4870
mp 598 1062 1062
intro 4872
intro 4873
mp 600 1062 4874
intro 4875
dne 4876
mp 598 4871 4877
intro 4878
mp 287 1062 1062
intro 4880
intro 4881
mp 600 1062 4882
intro 4883
dne 4884
mp 287 4879 4885
intro 4886
mp 601 4887 1062
intro 4888
mp 591 1062 1062
intro 4890
intro 4891
mp 593 1062 4892
intro 4893
dne 4894
mp 591 4889 4895
intro 4896
mp 586 1062 1062
intro 4898
intro 4899
mp 593 1062 4900
intro 4901
dne 4902
mp 586 4897 4903
intro 4904
mp 594 4905 1062
intro 4906
intro 4907
gen 4908
gen 4909
gen 4910
gen 4911
mp 607 4703 4912
intro 4913
s 4721
+ 4915 1
= 4916 4721
imp 4917 89
all 4918
imp 4919 89
spec 181 569 1062
+ 4740 1
= 4922 4721
imp 4923 89
all 4924
imp 4925 89
= 4916 4740
imp 4927 89
all 4928
imp 4929 89
+ 2369 364
s 4931
+ 4932 1
* 865 17
+ 4934 127
= 4933 4935
imp 4936 89
all 4937
imp 4938 89
+ 4935 1
= 4940 5
imp 4941 89
all 4942
imp 4943 89
= 4933 5
imp 4945 89
all 4946
imp 4947 89
imp 4944 4948
imp 4939 4949
* 1092 127
+ 4951 512
s 4952
+ 4953 1
= 4954 17
imp 4955 89
all 4956
imp 4957 89
= 4954 5
imp 4959 89
all 4960
imp 4961 89
imp 108 4962
imp 4958 4963
all 4964
s 569
spec 125 4966 1062
spec 4965 572 4967
spec 4950 569 4968
+ 4720 563
+ 4970 1
= 4971 4740
imp 4972 89
all 4973
imp 4974 89
= 4916 4970
imp 4976 89
all 4977
imp 4978 89
+ 2369 865
= 4933 4980
imp 4981 89
all 4982
imp 4983 89
+ 4980 1
= 4985 5
imp 4986 89
all 4987
imp 4988 89
imp 4989 4948
imp 4984 4990
+ 568 561
spec 4965 4992 4967
spec 4991 572 4993
+ 4720 561
+ 4995 1
= 4996 4970
imp 4997 89
all 4998
imp 4999 89
= 4916 4995
imp 5001 89
all 5002
imp 5003 89
+ 2369 563
= 4933 5005
imp 5006 89
all 5007
imp 5008 89
+ 5005 1
= 5010 5
imp 5011 89
all 5012
imp 5013 89
imp 5014 4948
imp 5009 5015
+ 568 283
spec 4965 5017 4967
spec 5016 4992 5018
= 4966 5017
= 4915 1
imp 5021 4948
spec 110 4966 1062
spec 5022 5017 5023
= 1 4995
addS 568 112
law 5026
refl 5017
law 5028
subst 5025 5017 4966 5027 5029
mp 5020 5024 5030
mp 5004 5019 5031
+ 4720 1
= 5033 4720
imp 5034 89
all 5035
imp 5036 89
+ 2369 1
= 5038 2369
imp 5039 89
all 5040
imp 5041 89
= 2246 5
imp 5043 89
all 5044
imp 5045 89
+ 2369 5
= 5010 5047
imp 5048 89
all 5049
imp 5050 89
imp 5046 5051
imp 5042 5052
+ 4951 1
= 5054 4951
imp 5055 89
all 5056
imp 5057 89
+ 4951 17
+ 5059 1
+ 4951 5
= 5060 5061
imp 5062 89
all 5063
imp 5064 89
imp 108 5065
imp 5058 5066
all 5067
* 1320 364
+ 5069 1
= 5070 112
imp 5071 89
all 5072
imp 5073 89
+ 5069 17
+ 5075 1
= 5076 135
imp 5077 89
all 5078
imp 5079 89
imp 108 5080
imp 5074 5081
all 5082
all 5083
spec 144 568 1062
spec 5084 568 5085
spec 5068 283 5086
spec 5053 561 5087
spec 92 568 1062
mp 5037 5088 5089
mp 567 5090 1062
mp 5000 5032 5091
mp 4979 4994 5092
+ 3198 1
= 5094 4740
imp 5095 89
all 5096
imp 5097 89
= 4971 3198
imp 5099 89
all 5100
imp 5101 89
= 4985 4934
imp 5103 89
all 5104
imp 5105 89
+ 4934 1
= 5107 5
imp 5108 89
all 5109
imp 5110 89
imp 5111 4989
imp 5106 5112
+ 4951 1092
+ 5114 1
= 5115 17
imp 5116 89
all 5117
imp 5118 89
= 5115 5
imp 5120 89
all 5121
imp 5122 89
imp 108 5123
imp 5119 5124
all 5125
spec 125 4992 1062
spec 5126 571 5127
spec 5113 572 5128
* 563 168
+ 5130 1
= 5131 3198
imp 5132 89
all 5133
imp 5134 89
= 4971 5130
imp 5136 89
all 5137
imp 5138 89
* 865 283
= 4985 5140
imp 5141 89
all 5142
imp 5143 89
+ 5140 1
= 5145 5
imp 5146 89
all 5147
imp 5148 89
imp 5149 4989
imp 5144 5150
* 561 6
spec 5126 5152 5127
spec 5151 571 5153
= 4992 5152
= 4970 1
imp 5156 4989
spec 110 4992 1062
spec 5157 5152 5158
= 1 5130
mulS 561 5
law 5161
refl 5152
law 5163
subst 5160 5152 4992 5162 5164
mp 5155 5159 5165
mp 5139 5154 5166
= 2246 563
imp 5168 89
all 5169
imp 5170 89
= 1388 865
imp 5172 89
all 5173
imp 5174 89
= 5145 866
imp 5176 89
all 5177
imp 5178 89
imp 2802 5179
imp 5175 5180
= 1311 1092
imp 5182 89
all 5183
imp 5184 89
* 1092 17
+ 5186 1
= 5187 1772
imp 5188 89
all 5189
imp 5190 89
imp 108 5191
imp 5185 5192
all 5193
= 1325 112
imp 5195 89
all 5196
imp 5197 89
* 1320 17
+ 5199 1
= 5200 148
imp 5201 89
all 5202
imp 5203 89
imp 108 5204
imp 5198 5205
all 5206
all 5207
spec 157 561 1062
spec 5208 561 5209
spec 5194 6 5210
spec 5181 1 5211
spec 92 561 1062
mp 5171 5212 5213
mp 186 5214 1062
mp 5135 5167 5215
mp 5102 5129 5216
= 572 572
spec 5096 17 1062
mp 5218 5219 4854
intro 5220
mp 5098 5217 5221
mp 4975 5093 5222
mp 4930 4969 5223
= 572 569
= 4740 1
imp 5226 4944
spec 110 572 1062
spec 5227 569 5228
= 1 4721
refl 569
law 5231
subst 5230 569 364 1062 5232
subst 5226 364 569 5233 1062
mp 5225 5229 5234
mp 4926 5224 5235
mp 4920 4921 5236
intro 5237
imp 204 89
spec 559 1 1062
spec 558 5 5240
mp 5239 5241 1062
mp 186 5238 5242
intro 5243
dne 5244
intro 5245
intro 5246
intro 5247
gen 5248
gen 5249
gen 5250
gen 5251
gen 5252
gen 5253
mp 582 4914 5254
intro 5255
imp 987 89
spec 210 1 1062
spec 209 5 5258
imp 272 264
spec 206 5 1062
spec 5260 1 5261
mp 200 5262 1062
mp 204 5259 5263
imp 4225 121
spec 110 5 1062
spec 5265 1 5266
subst 987 1 5 1062 1114
mp 104 5267 5268
mp 108 1062 5269
intro 5270
mp 5257 5264 5271
intro 5272
gen 5273
gen 5274
mp 560 5256 5275
intro 5276
+ 5 317
= 5278 127
spec 4050 317 1062
* 5 428
+ 17 5281
= 5282 1
spec 1152 317 1153
subst 5283 318 127 4678 5284
mp 5279 5280 5285
intro 5286
mp 4052 1062 5287
intro 5288
gen 5289
mp 321 4673 5290
intro 5291
dne 5292
intro 5293
gen 5294
gen 5295
gen 5296
gen 5297
mp 557 5277 5298
intro 5299
= 7 127
imp 5301 89
all 5302
imp 5303 89
* 6 364
s 5305
* 5306 1
* 3896 17
s 5308
= 5307 5309
imp 5310 89
all 5311
imp 5312 89
imp 5304 5313
all 5314
imp 5315 89
all 5316
imp 204 368
imp 229 5318
all 5319
* 6 512
s 5321
* 5322 1
* 2685 17
s 5324
= 5323 5325
imp 5326 89
all 5327
imp 5328 89
imp 423 5329
all 5330
imp 5331 89
all 5332
imp 5333 89
imp 5320 5334
imp 359 5335
spec 442 17 1062
spec 5336 5 5337
mp 493 5338 1062
mp 500 5339 1062
+ 3901 112
= 5 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 4536 5346
imp 5347 89
imp 699 3487
imp 683 5349
all 5350
all 5351
imp 5352 89
imp 5348 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
s 4675
* 427 364
+ 5360 17
* 5359 5361
+ 364 5362
= 5363 462
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 460 5368
imp 5369 89
* 3927 112
s 5371
* 3926 519
+ 5373 127
* 5372 5374
+ 519 5375
= 5376 521
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 518 5381
imp 5382 89
imp 528 5383
imp 511 5384
all 5385
all 5386
imp 5387 89
imp 5370 5388
imp 5389 89
s 308
* 302 127
+ 5392 5
* 5391 5393
+ 127 5394
spec 5356 5395 1062
= 25 427
imp 5397 89
all 5398
imp 5399 89
imp 121 4234
spec 175 5 1062
spec 5401 302 5402
= 128 427
imp 5404 89
all 5405
imp 5406 89
= 25 127
imp 5408 89
all 5409
imp 5410 89
= 113 364
imp 5412 89
all 5413
imp 5414 89
imp 3254 121
imp 5415 5416
= 128 17
imp 5418 89
all 5419
imp 5420 89
imp 108 635
imp 5421 5422
all 5423
spec 125 5 1062
spec 5424 112 5425
spec 5417 302 5426
mp 5411 5427 1062
* 51 127
+ 5429 1
= 5430 427
imp 5431 89
all 5432
imp 5433 89
= 128 5429
imp 5435 89
all 5436
imp 5437 89
* 51 364
= 1017 5439
imp 5440 89
all 5441
imp 5442 89
+ 5439 1
= 5444 5
imp 5445 89
all 5446
imp 5447 89
imp 5448 3254
imp 5443 5449
= 1000 17
imp 5451 89
all 5452
imp 5453 89
imp 108 1285
imp 5454 5455
all 5456
spec 125 112 1062
spec 5457 2669 5458
spec 5450 302 5459
= 112 2669
imp 4329 3254
spec 110 112 1062
spec 5462 2669 5463
= 1 5429
spec 56 112 1062
refl 2669
law 5467
subst 5465 2669 112 5466 5468
mp 5461 5464 5469
mp 5438 5460 5470
= 128 127
imp 5472 89
all 5473
imp 5474 89
= 216 283
imp 5476 89
all 5477
imp 5478 89
= 216 561
imp 5480 89
all 5481
imp 5482 89
= 5444 568
imp 5484 89
all 5485
imp 5486 89
imp 3254 5487
imp 5483 5488
= 216 563
imp 5490 89
all 5491
imp 5492 89
+ 3036 1
= 5494 3198
imp 5495 89
all 5496
imp 5497 89
imp 108 5498
imp 5493 5499
all 5500
= 5494 148
imp 5502 89
all 5503
imp 5504 89
imp 108 5505
imp 493 5506
all 5507
all 5508
spec 157 51 1062
spec 5509 168 5510
spec 5501 112 5511
spec 5489 112 5512
spec 220 17 1062
mp 5479 5513 5514
spec 92 112 1062
mp 5475 5515 5516
mp 5434 5471 5517
mp 5407 5428 5518
mp 5400 5403 5519
mp 460 1062 5520
* 1 5393
+ 5522 127
* 5523 303
+ 5524 5
= 5395 5525
spec 5365 5523 1062
s 470
* 5528 5361
+ 364 5529
* 1 5361
+ 5531 364
* 5532 428
+ 5533 17
= 5530 5534
s 4537
* 3895 512
+ 5537 5
* 5536 5538
+ 512 5539
* 1 5538
+ 5541 512
* 5542 3896
+ 5543 5
= 5540 5544
all 5545
s 4560
* 3926 17
+ 5548 5
* 5547 5549
+ 17 5550
* 1 5549
+ 5552 17
* 5553 3927
+ 5554 5
= 5551 5555
all 5556
all 5557
spec 455 302 1062
spec 5558 127 5559
spec 5546 5 5560
spec 5535 1 5561
mp 5526 5527 5562
intro 5563
mp 5367 5521 5564
intro 5565
mp 5370 1062 5566
= 4615 5375
imp 5568 89
all 5569
imp 5570 89
* 2746 1
= 5572 5
imp 5573 89
all 5574
imp 5575 89
+ 690 5
= 5577 2752
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 2750 5582
imp 5583 89
imp 5576 5584
imp 2759 5585
+ 5537 112
* 5309 5587
* 561 690
s 5589
= 169 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 17
= 885 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
* 5590 1
= 5604 5
imp 5605 89
all 5606
imp 5607 89
+ 885 5
= 5609 5596
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5594 5614
imp 5615 89
imp 5608 5616
imp 5603 5617
all 5618
= 169 3636
imp 5620 89
all 5621
imp 5622 89
+ 3641 17
= 889 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
* 3636 1
= 5632 5
imp 5633 89
all 5634
imp 5635 89
+ 889 5
= 5637 5624
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5623 5642
imp 5643 89
imp 5636 5644
imp 5631 5645
all 5646
all 5647
= 1790 462
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 460 5653
imp 5654 89
+ 1790 5
= 5656 462
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 460 5661
imp 5662 89
imp 474 5663
imp 5655 5664
all 5665
all 5666
all 5667
spec 488 512 1062
spec 5668 364 5669
spec 5648 5 5670
spec 5619 1 5671
spec 5586 5588 5672
mp 528 5673 1062
= 4615 5372
imp 5675 89
all 5676
imp 5677 89
* 865 519
s 5679
* 5680 127
s 5681
= 5572 5682
imp 5683 89
all 5684
imp 5685 89
* 5682 5
= 5572 5687
imp 5688 89
all 5689
imp 5690 89
imp 5686 5691
= 5604 17
imp 5693 89
all 5694
imp 5695 89
= 5604 69
imp 5697 89
all 5698
imp 5699 89
imp 5696 5700
all 5701
spec 249 5306 1062
spec 5702 5309 5703
spec 5692 5587 5704
= 7 512
imp 5706 89
all 5707
imp 5708 89
* 6 519
s 5710
* 5711 1
= 5712 5682
imp 5713 89
all 5714
imp 5715 89
imp 5709 5716
spec 5717 5 1062
mp 511 5718 1062
mp 5678 5705 5719
mp 5571 5674 5720
intro 5721
intro 5722
gen 5723
gen 5724
mp 5387 5567 5725
intro 5726
mp 5390 5396 5727
intro 5728
mp 5358 1062 5729
intro 5730
gen 5731
mp 5317 5340 5732
intro 5733
dne 5734
intro 5735
intro 5736
intro 5737
gen 5738
gen 5739
gen 5740
gen 5741
mp 552 5300 5742
intro 5743
mp 460 1062 1062
intro 5745
intro 5746
mp 468 1062 5747
intro 5748
dne 5749
mp 460 1062 5750
mp 466 1062 1062
intro 5752
intro 5753
mp 468 1062 5754
intro 5755
dne 5756
= 748 5341
imp 5758 89
all 5759
imp 5760 89
= 4537 17
imp 5762 89
all 5763
+ 3932 127
= 751 5765
imp 5766 89
all 5767
imp 5768 89
* 8 3896
+ 5770 112
= 748 5771
spec 5767 8 1062
* 18 3927
+ 5774 127
= 1074 5775
* 5 3896
+ 5777 112
= 1 519
refl 512
law 5780
subst 5779 512 5778 1062 5781
* 17 3927
+ 5783 127
+ 5784 1
= 5785 5775
= 1 112
* 3927 5
= 1 5788
refl 4537
law 5790
subst 5789 4537 17 1062 5791
refl 17
law 5793
subst 5787 17 4537 5792 5794
+ 5784 5788
= 5796 1
* 127 364
* 1 5798
* 1 364
* 5 5798
* 5 364
+ 5802 112
+ 5801 5803
+ 5 5804
+ 5800 5805
+ 5799 5806
+ 1 5807
= 1 5775
= 5775 1
+ 5801 5802
+ 5 5811
+ 5800 5812
+ 5799 5813
+ 1 5814
+ 5815 112
* 364 512
* 5 5817
* 5 512
* 17 5817
* 17 512
+ 5820 5821
+ 17 5822
+ 5819 5823
+ 5818 5824
+ 5 5825
+ 5826 127
= 5827 1
+ 5814 112
+ 1 5829
+ 5825 127
+ 5 5831
= 5832 8
= 5831 1
+ 5813 112
+ 5799 5835
+ 5824 127
+ 5818 5837
+ 5818 1
= 5838 5839
= 5837 1
+ 5812 112
+ 5800 5842
+ 5823 127
+ 5819 5844
+ 5819 1
= 5845 5846
= 5844 1
+ 5811 112
+ 5 5849
+ 5822 127
+ 17 5851
= 5852 25
+ 5822 1
+ 5821 1
+ 5820 5855
= 5854 5856
* 512 519
* 112 5858
+ 5859 5
+ 5860 1
+ 5859 8
= 5861 5862
all 5863
spec 23 5801 1062
spec 5864 5802 5865
spec 5857 112 5866
refl 5850
law 5868
subst 5853 5849 5804 5867 5869
+ 5823 1
+ 17 5854
= 5871 5872
spec 1204 5811 1205
spec 5873 112 5874
subst 5848 5850 5805 5870 5875
refl 5843
law 5877
subst 5847 5842 5805 5876 5878
+ 5824 1
+ 5819 5871
= 5880 5881
* 17 519
+ 5883 5
+ 5884 1
+ 5883 8
= 5885 5886
all 5887
spec 23 5800 1062
spec 5888 5812 5889
spec 5882 112 5890
subst 5841 5843 5806 5879 5891
refl 5836
law 5893
subst 5840 5835 5806 5892 5894
+ 5825 1
+ 5818 5880
= 5896 5897
* 17 5858
+ 5899 5
+ 5900 1
+ 5899 8
= 5901 5902
all 5903
spec 23 5799 1062
spec 5904 5813 5905
spec 5898 112 5906
subst 5834 5836 5807 5895 5907
refl 5830
law 5909
subst 5833 5829 5807 5908 5910
+ 5826 1
+ 5 5896
= 5912 5913
spec 22 5814 1529
spec 5914 112 5915
subst 5828 5830 5808 5911 5916
= 5775 1079
= 5774 1
+ 5798 364
+ 51 5920
* 13 5921
+ 5 17
+ 5817 512
+ 51 5924
* 5923 5925
= 5926 1
+ 5799 5800
+ 1 5928
+ 5929 5812
+ 5818 5819
+ 5 5931
+ 5932 5823
= 5933 1
+ 5928 5812
+ 1 5935
+ 5931 5823
+ 5 5937
= 5938 8
+ 5931 1
+ 5818 5846
= 5940 5941
spec 5904 5800 5905
spec 5942 5812 5943
refl 5936
law 5945
subst 5939 5935 5814 5944 5946
+ 5932 1
+ 5 5940
= 5948 5949
spec 22 5928 1529
spec 5950 5812 5951
subst 5934 5936 5815 5947 5952
* 1 5921
* 5 5921
+ 5954 5955
* 5 5925
* 17 5925
+ 5957 5958
= 5959 1
+ 5929 5955
+ 5932 5958
= 5962 5948
= 5958 1
* 5 51
* 5 5920
+ 5965 5966
* 17 51
* 17 5924
+ 5968 5969
= 5970 1
+ 5 5966
+ 17 5969
= 5973 25
+ 5817 1
* 17 5975
+ 5820 70
= 5976 5977
* 112 8
+ 148 238
= 5979 5980
all 5981
spec 74 5 1062
spec 5982 5798 5983
spec 5978 364 5984
refl 5972
law 5986
subst 5974 5966 5811 5985 5987
+ 1 5969
= 5970 5989
spec 53 5 1062
refl 5967
law 5992
subst 5990 5965 5 5991 5993
subst 5971 5972 5812 5988 5994
* 17 216
+ 5968 70
= 5996 5997
spec 5982 51 5983
spec 5998 5920 5999
subst 5964 5967 5812 5995 6000
refl 5961
law 6002
subst 5963 5955 5812 6001 6003
+ 1 5958
= 5959 6005
= 5957 1
* 1 5920
+ 52 6008
* 5 5924
+ 5965 6010
= 6011 1
+ 1 6008
+ 5 6010
= 6014 8
* 5 5975
+ 5818 59
= 6016 6017
spec 74 1 1062
spec 73 5798 6019
spec 6018 364 6020
refl 6013
law 6022
subst 6015 6008 5928 6021 6023
+ 1 6010
= 6011 6025
spec 53 1 1062
refl 6009
law 6028
subst 6026 52 1 6027 6029
subst 6012 6013 5929 6024 6030
* 5 216
+ 5965 59
= 6032 6033
spec 73 51 6019
spec 6034 5920 6035
subst 6007 6009 5929 6031 6036
refl 5956
law 6038
subst 6006 5954 5929 6037 6039
subst 5960 5961 5930 6004 6040
* 5923 1
+ 59 70
= 6042 6043
spec 80 1 1062
spec 79 5 6045
spec 6044 5921 6046
subst 5927 5956 5930 6041 6047
subst 5927 5930 5815 5953 6048
* 13 3896
* 5923 3927
= 6051 6042
= 3927 1
+ 5920 51
+ 5924 51
= 6055 1
+ 5798 1179
+ 5817 216
+ 51 5975
= 6058 6059
+ 5858 8
+ 5858 1
+ 5 6062
= 6061 6063
all 6064
spec 34 5798 1062
spec 6065 51 6066
spec 6060 364 6067
+ 5798 1191
+ 5817 1193
= 6070 5975
refl 6069
law 6072
subst 6071 1191 1179 1196 6073
+ 5924 1
+ 5817 1000
= 6075 6076
+ 5858 5
+ 6078 1
= 6079 6061
all 6080
spec 23 5798 1062
spec 6081 364 6082
spec 6077 51 6083
subst 6056 6069 6057 6074 6084
subst 6056 6057 5921 6068 6085
s 5920
= 1 6055
+ 5920 0
s 6089
+ 5924 0
s 6091
= 6092 193
add0 5920
law 6094
refl 6090
law 6096
subst 6093 6089 5920 6095 6097
addS 5920 0
law 6099
subst 6056 6090 6087 6098 6100
refl 6054
law 6102
subst 6088 6054 6087 6101 6103
= 3927 193
= 3926 1
+ 51 127
* 6107 364
* 1179 512
= 6109 1
+ 364 5798
spec 1132 5798 1133
+ 5439 5798
* 51 512
+ 6114 5817
+ 1 5817
= 6115 6116
spec 56 364 1062
refl 6113
law 6119
subst 6117 5439 364 6118 6120
* 1179 1
* 364 1
+ 55 6123
= 6122 6124
* 1123 1
+ 55 59
= 6126 6127
all 6128
spec 80 51 1062
spec 6129 127 6130
spec 6125 364 6131
subst 6110 6113 6111 6121 6132
subst 6110 6111 5920 6112 6133
* 1 512
= 3926 6135
= 563 1
= 1017 4712
spec 15 127 1062
spec 6138 51 6139
= 1 1191
= 1191 1
+ 364 0
s 6143
= 6144 193
add0 127
law 6146
refl 1946
law 6148
subst 6145 1945 127 6147 6149
addS 127 0
law 6151
subst 6142 1946 561 6150 6152
refl 1935
law 6154
subst 6141 1935 561 6153 6155
subst 6137 1935 6107 6140 6156
refl 3895
law 6158
subst 6136 561 6107 6157 6159
subst 6106 6108 5920 6134 6160
refl 3896
law 6162
subst 6105 3895 5920 6161 6163
subst 6053 6087 6054 6104 6164
subst 6053 6054 5921 6086 6165
refl 6050
law 6167
subst 6052 3896 5921 6166 6168
= 5774 3932
spec 1152 1 1153
refl 5770
law 6172
subst 6170 8 13 6171 6173
subst 5919 6050 5922 6169 6174
subst 5919 5922 5815 6049 6175
refl 5771
law 6177
subst 5918 5770 5815 6176 6178
subst 5810 5816 5808 5917 6179
subst 5809 5771 5808 6180 6178
+ 5805 5929
+ 5821 127
+ 5820 6183
+ 17 6184
+ 6185 5932
= 6186 1
+ 5800 5804
+ 5799 6188
+ 1 6189
+ 5 6190
+ 5819 6184
+ 5818 6192
+ 5 6193
+ 17 6194
= 6195 1
+ 5 6189
+ 1 6197
+ 17 6193
+ 5 6199
= 6200 8
= 6199 1
+ 5 6188
+ 5799 6203
+ 17 6192
+ 5818 6205
= 6206 5839
+ 17 5846
+ 5819 25
= 6208 6209
spec 1187 5800 1188
spec 6210 5804 6211
refl 6204
law 6213
subst 6207 6203 5806 6212 6214
+ 17 5839
+ 5818 25
= 6216 6217
spec 1187 5799 1188
spec 6218 6188 6219
subst 6202 6204 5807 6215 6220
refl 6198
law 6222
subst 6201 6197 5807 6221 6223
spec 1187 1 1188
spec 32 6189 6225
subst 6196 6198 5808 6224 6226
+ 5804 5929
+ 5 6228
+ 6184 5932
+ 17 6230
= 6231 25
= 6230 1
+ 5800 5803
+ 5799 6234
+ 1 6235
+ 5801 6236
+ 5819 6183
+ 5818 6238
+ 5 6239
+ 5820 6240
= 6241 1
+ 5801 6235
+ 1 6243
+ 5820 6239
+ 5 6245
= 6246 8
= 6245 1
+ 5801 6234
+ 5799 6249
+ 5820 6238
+ 5818 6251
= 6252 5839
+ 5820 5846
+ 5820 1
+ 5819 6255
= 6254 6256
+ 5859 1
+ 5 6258
= 5862 6259
all 6260
spec 34 5801 1062
spec 6261 5800 6262
spec 6257 5803 6263
refl 6250
law 6265
subst 6253 6249 6188 6264 6266
+ 5820 5839
+ 5818 6255
= 6268 6269
spec 6261 5799 6262
spec 6270 6234 6271
subst 6248 6250 6189 6267 6272
refl 6244
law 6274
subst 6247 6243 6189 6273 6275
+ 5820 8
+ 5 6255
= 6277 6278
spec 6261 1 6262
spec 6279 6235 6280
subst 6242 6244 6190 6276 6281
+ 5803 5929
+ 5801 6283
+ 6183 5932
+ 5820 6285
= 6286 6255
= 6285 1
+ 5800 112
+ 5799 6289
+ 1 6290
+ 5802 6291
+ 5819 127
+ 5818 6293
+ 5 6294
+ 5821 6295
= 6296 1
+ 5802 6290
+ 1 6298
+ 5821 6294
+ 5 6300
= 6301 8
= 6300 1
+ 5802 6289
+ 5799 6304
+ 5821 6293
+ 5818 6306
= 6307 5839
+ 5821 5846
+ 5819 5855
= 6309 6310
* 112 519
+ 6312 8
+ 6312 1
+ 5 6314
= 6313 6315
all 6316
spec 34 5802 1062
spec 6317 5800 6318
spec 6311 112 6319
refl 6305
law 6321
subst 6308 6304 6234 6320 6322
+ 5821 5839
+ 5818 5855
= 6324 6325
spec 6317 5799 6318
spec 6326 6289 6327
subst 6303 6305 6235 6323 6328
refl 6299
law 6330
subst 6302 6298 6235 6329 6331
+ 5821 8
+ 5 5855
= 6333 6334
spec 6317 1 6318
spec 6335 6290 6336
subst 6297 6299 6236 6332 6337
+ 112 5929
+ 5802 6339
+ 127 5932
+ 5821 6341
= 6342 5855
= 6341 1
+ 112 5928
+ 1 6345
+ 127 5931
+ 5 6347
= 6348 8
= 6347 1
+ 112 5800
+ 5799 6351
+ 127 5819
+ 5818 6353
= 6354 5839
spec 1939 5800 1940
refl 6352
law 6357
subst 6355 6351 6289 6356 6358
+ 127 5839
+ 5818 128
= 6360 6361
+ 364 8
+ 5 1017
= 6363 6364
all 6365
spec 34 112 1062
spec 6366 5799 6367
spec 6362 5800 6368
subst 6350 6352 6290 6359 6369
refl 6346
law 6371
subst 6349 6345 6290 6370 6372
+ 127 8
+ 5 128
= 6374 6375
spec 6366 1 6367
spec 6376 5928 6377
subst 6344 6346 6291 6373 6378
refl 6340
law 6380
subst 6343 6339 6291 6379 6381
+ 6183 1
+ 5821 128
= 6383 6384
+ 6312 5
+ 6386 1
= 6387 6313
all 6388
spec 23 5802 1062
spec 6389 112 6390
spec 6385 5929 6391
subst 6288 6340 6292 6382 6392
subst 6288 6292 6236 6338 6393
refl 6284
law 6395
subst 6287 6283 6236 6394 6396
+ 6184 1
+ 5820 6383
= 6398 6399
spec 5864 5803 5865
spec 6400 5929 6401
subst 6233 6284 6237 6397 6402
subst 6233 6237 6190 6282 6403
refl 6229
law 6405
subst 6232 6228 6190 6404 6406
+ 6185 1
+ 17 6398
= 6408 6409
spec 1204 5804 1205
spec 6410 5929 6411
subst 6187 6229 6191 6407 6412
subst 6187 6191 5808 6227 6413
+ 5805 4537
+ 6185 5788
= 6416 6408
= 5788 1
* 5921 1
* 5925 5
= 6420 1
* 5920 1
+ 55 6422
* 5924 5
+ 717 6424
= 6425 1
+ 1 6422
+ 5 6424
= 6428 8
= 6424 1
* 5798 1
+ 6431 6123
* 5817 5
* 512 5
+ 6433 6434
= 6435 1
+ 5799 6123
+ 5818 6434
= 6438 5839
* 512 1
= 6440 6135
spec 66 364 1062
spec 6441 1 6442
refl 6437
law 6444
subst 6439 6123 5800 6443 6445
+ 1 6434
= 6435 6447
= 6433 1
* 127 5800
* 364 5819
= 6451 1
* 1 127
* 6453 364
* 5802 1
* 5 6123
= 6455 6456
spec 86 1 1062
spec 85 127 6458
spec 6457 364 6459
* 127 1
* 6461 364
* 364 5
* 6463 512
= 6464 6135
= 6123 5800
spec 66 127 1062
spec 6466 1 6467
refl 6462
law 6469
subst 6465 6461 6453 6468 6470
= 1 6464
* 6463 1
* 364 59
= 6473 6474
* 6434 1
* 512 59
= 6476 6477
all 6478
spec 86 127 1062
spec 6479 1 6480
spec 6475 364 6481
subst 6472 6462 6450 6482 6470
subst 6452 6462 6454 6471 6483
subst 6452 6454 5799 6460 6484
* 127 6123
* 364 6434
= 6487 6123
refl 6486
law 6489
subst 6488 6123 5800 6443 6490
* 5817 1
* 364 6440
= 6492 6493
spec 6479 364 6480
spec 6494 1 6495
subst 6449 6486 6450 6491 6496
subst 6449 6450 5799 6485 6497
refl 6432
law 6499
subst 6448 6431 5799 6498 6500
subst 6436 6437 5928 6446 6501
* 5924 1
+ 6492 6440
= 6503 6504
* 6078 1
* 5858 1
+ 6507 59
= 6506 6508
all 6509
spec 80 5798 1062
spec 6510 364 6511
spec 6505 1 6512
subst 6430 6432 5928 6502 6513
refl 6427
law 6515
subst 6429 6422 5928 6514 6516
+ 1 6424
= 6425 6518
spec 56 1 1062
refl 6423
law 6521
subst 6519 55 1 6520 6522
subst 6426 6427 5929 6517 6523
* 5925 1
+ 55 6503
= 6525 6526
spec 6129 5920 6130
spec 6527 1 6528
subst 6421 6423 5929 6524 6529
= 5788 64
subst 6531 3896 5921 6166 5791
subst 6418 6419 5929 6530 6532
refl 6415
law 6534
subst 6417 4537 5929 6533 6535
+ 1 5788
= 5796 6537
= 5784 1
= 5784 1079
= 5783 1
= 5783 70
refl 5777
law 6543
subst 6542 3896 5921 6166 6544
subst 6541 5955 5812 6001 6545
refl 5778
law 6547
subst 6540 5777 5812 6546 6548
subst 6539 5842 5805 5876 6549
+ 5778 4537
refl 6551
law 6552
subst 6538 5778 5805 6550 6553
subst 5797 6415 6182 6536 6554
subst 5797 6182 5808 6414 6555
subst 5797 5808 5771 6181 6556
subst 5786 4537 17 5795 6557
subst 5776 5778 512 5782 6558
mp 5772 5773 6559
intro 6560
mp 5769 1062 6561
intro 6562
gen 6563
mp 5764 1062 6564
intro 6565
dne 6566
mp 5761 1062 6567
intro 6568
gen 6569
mp 465 5757 6570
intro 6571
dne 6572
mp 479 5751 6573
intro 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
gen 6581
mp 489 5744 6582
intro 6583
* 127 112
+ 6585 17
* 666 6586
+ 112 6587
= 6588 1
* 5 112
* 1 6590
* 17 112
* 1 6592
* 112 112
* 17 6594
* 1 6595
+ 17 6592
+ 5 6597
+ 6596 6598
+ 6593 6599
+ 6591 6600
+ 64 6601
* 5 6586
+ 6603 112
* 6604 561
+ 6605 17
= 1 6606
= 6606 1
+ 6596 6597
+ 6593 6609
+ 6591 6610
+ 64 6611
+ 6612 5
* 5 17
* 17 127
* 5 6615
* 112 127
* 5 6617
* 127 127
* 112 6619
* 5 6620
+ 112 6617
+ 6621 6622
+ 6618 6623
+ 6616 6624
+ 6614 6625
+ 6626 17
= 6627 1
+ 6611 5
+ 64 6629
+ 6625 17
+ 6614 6631
+ 6614 1
= 6632 6633
= 6631 1
+ 6610 5
+ 6591 6636
+ 6624 17
+ 6616 6638
+ 6616 1
= 6639 6640
= 6638 1
+ 6609 5
+ 6593 6643
+ 6623 17
+ 6618 6645
+ 6618 1
= 6646 6647
= 6645 1
+ 6597 5
+ 6596 6650
+ 6622 17
+ 6621 6652
+ 6621 1
= 6653 6654
= 6652 1
+ 5 6592
+ 17 6657
+ 112 25
+ 17 113
= 6659 6660
all 6376
spec 34 17 1062
spec 6662 5 6663
spec 6661 6592 6664
+ 6592 5
+ 17 6666
+ 6617 17
+ 112 6668
= 6669 113
+ 6617 1
+ 1 6617
= 6671 6672
spec 15 6592 1062
spec 6673 5 6674
refl 6667
law 6676
subst 6670 6666 6657 6675 6677
+ 6622 1
+ 112 6671
= 6679 6680
+ 1932 1
= 6682 6374
all 6683
spec 23 17 1062
spec 6684 6592 6685
spec 6681 5 6686
subst 6656 6667 6658 6678 6687
subst 6656 6658 6598 6665 6688
refl 6651
law 6690
subst 6655 6650 6598 6689 6691
+ 6623 1
+ 6621 6679
= 6693 6694
* 364 364
* 127 6696
* 17 6697
+ 6698 5
+ 6699 1
+ 6698 8
= 6700 6701
all 6702
spec 23 6596 1062
spec 6703 6597 6704
spec 6695 5 6705
subst 6649 6651 6599 6692 6706
refl 6644
law 6708
subst 6648 6643 6599 6707 6709
+ 6624 1
+ 6618 6693
= 6711 6712
* 17 5798
+ 6714 5
+ 6715 1
+ 6714 8
= 6716 6717
all 6718
spec 23 6593 1062
spec 6719 6609 6720
spec 6713 5 6721
subst 6642 6644 6600 6710 6722
refl 6637
law 6724
subst 6641 6636 6600 6723 6725
+ 6625 1
+ 6616 6711
= 6727 6728
* 112 364
* 17 6730
+ 6731 5
+ 6732 1
+ 6731 8
= 6733 6734
all 6735
spec 23 6591 1062
spec 6736 6610 6737
spec 6729 5 6738
subst 6635 6637 6601 6726 6739
refl 6630
law 6741
subst 6634 6629 6601 6740 6742
+ 6626 1
+ 6614 6727
= 6744 6745
+ 6666 1
+ 6592 8
= 6747 6748
all 6749
spec 23 64 1062
spec 6750 6611 6751
spec 6746 5 6752
subst 6628 6630 6602 6743 6753
= 6606 42
= 6605 1
+ 6593 17
+ 64 6757
* 6758 1937
+ 6618 112
+ 6614 6760
* 6761 6107
= 6762 1
+ 64 6591
+ 6764 6610
+ 6614 6616
+ 6766 1
+ 6614 6640
= 6767 6768
spec 6750 6591 6751
spec 6769 6610 6770
* 64 1937
* 6757 1937
+ 6772 6773
* 6614 6107
* 6760 6107
+ 6775 6776
= 6777 1
+ 6764 6773
+ 6766 6776
= 6780 6767
= 6776 1
+ 6593 6596
+ 6783 6597
+ 6618 6621
+ 6785 1
+ 6618 6654
= 6786 6787
spec 6719 6596 6720
spec 6788 6597 6789
* 6593 1937
* 17 1937
+ 6791 6792
* 6618 6107
* 112 6107
+ 6794 6795
= 6796 1
+ 6783 6792
+ 6785 6795
= 6799 6786
= 6795 1
+ 5968 6592
* 112 51
+ 6803 6617
= 6804 6672
spec 53 17 1062
refl 6802
law 6807
subst 6805 5968 17 6806 6808
* 112 216
+ 6803 238
= 6810 6811
* 127 8
* 127 5
+ 6814 6461
= 6813 6815
all 6816
spec 74 17 1062
spec 6817 51 6818
spec 6812 112 6819
subst 6801 6802 6597 6809 6820
refl 6798
law 6822
subst 6800 6792 6597 6821 6823
+ 1 6795
= 6796 6825
= 6794 1
* 6593 51
* 6593 112
+ 6828 6829
* 6618 51
* 6618 127
+ 6831 6832
= 6833 1
+ 6593 6829
+ 6618 6832
= 6836 6647
= 6832 1
* 6592 112
* 1 6839
* 6617 127
* 5 6841
= 6842 59
* 6617 1
* 112 6461
= 6844 6845
* 6814 1
* 127 59
= 6847 6848
all 6849
spec 86 17 1062
spec 6850 112 6851
spec 6846 112 6852
refl 6840
law 6854
subst 6843 6839 6595 6853 6855
* 6618 1
* 5 6844
= 6857 6858
spec 85 6592 6458
spec 6859 112 6860
subst 6838 6840 6596 6856 6861
refl 6835
law 6863
subst 6837 6829 6596 6862 6864
+ 1 6832
= 6833 6866
spec 53 6593 1062
refl 6830
law 6869
subst 6867 6828 6593 6868 6870
subst 6834 6835 6783 6865 6871
* 6618 216
+ 6831 6857
= 6873 6874
* 6714 8
* 6714 5
* 6714 1
+ 6877 6878
= 6876 6879
all 6880
spec 74 6593 1062
spec 6881 51 6882
spec 6875 112 6883
subst 6827 6830 6783 6872 6884
refl 6793
law 6886
subst 6826 6791 6783 6885 6887
subst 6797 6798 6784 6824 6888
* 6760 1
+ 6857 238
= 6890 6891
* 6715 1
+ 6878 59
= 6893 6894
all 6895
spec 80 6593 1062
spec 6896 17 6897
spec 6892 1937 6898
subst 6782 6793 6784 6889 6899
subst 6782 6784 6610 6790 6900
refl 6779
law 6902
subst 6781 6773 6610 6901 6903
+ 1 6776
= 6777 6905
= 6775 1
* 64 51
* 64 112
+ 6908 6909
* 6614 51
* 6614 127
+ 6911 6912
= 6913 1
+ 64 6909
+ 6614 6912
= 6916 6633
* 6614 1
* 5 70
= 6918 6919
spec 85 5 6458
spec 6920 112 6921
refl 6915
law 6923
subst 6917 6909 6591 6922 6924
+ 1 6912
= 6913 6926
spec 53 64 1062
refl 6910
law 6929
subst 6927 6908 64 6928 6930
subst 6914 6915 6764 6925 6931
* 6614 216
+ 6911 6918
= 6933 6934
* 6592 8
* 6592 5
* 6592 1
+ 6937 6938
= 6936 6939
all 6940
spec 74 64 1062
spec 6941 51 6942
spec 6935 112 6943
subst 6907 6910 6764 6932 6944
refl 6774
law 6946
subst 6906 6772 6764 6945 6947
subst 6778 6779 6765 6904 6948
* 6761 1
+ 6918 6890
= 6950 6951
* 6666 1
+ 6938 59
= 6953 6954
all 6955
spec 80 64 1062
spec 6956 6757 6957
spec 6952 1937 6958
subst 6763 6774 6765 6949 6959
subst 6763 6765 6612 6771 6960
* 6758 283
* 6761 561
= 6963 6950
refl 6962
law 6965
subst 6964 283 1937 1959 6966
* 1 561
= 6605 6968
= 6604 1
+ 64 6593
+ 6971 17
+ 6614 6618
+ 6973 1
+ 6614 6647
= 6974 6975
spec 6750 6593 6751
spec 6976 17 6977
= 6604 1074
= 6603 1
* 1 6657
* 5 25
+ 6614 59
= 6982 6983
spec 73 5 6019
spec 6984 6592 6985
= 6603 59
= 6586 1
= 6586 42
= 6461 6453
spec 66 112 1062
spec 6990 17 6991
refl 445
law 6993
subst 6989 348 6592 6992 6994
subst 6988 6666 6657 6675 6995
refl 448
law 6997
subst 6987 445 6657 6996 6998
subst 6980 6981 6971 6986 6999
refl 449
law 7001
subst 6979 448 6971 7000 7002
subst 6970 6972 6758 6978 7003
refl 450
law 7005
subst 6969 449 6758 7004 7006
subst 6756 6962 6759 6967 7007
subst 6756 6759 6612 6961 7008
refl 451
law 7010
subst 6755 450 6612 7009 7011
subst 6608 6613 6602 6754 7012
subst 6607 451 6602 7013 7011
+ 6596 6657
+ 6593 7015
+ 6591 7016
+ 64 7017
+ 17 7018
+ 17 6617
+ 6621 7020
+ 6618 7021
+ 6616 7022
+ 6614 7023
+ 112 7024
= 7025 1
+ 17 7017
+ 64 7027
+ 112 7023
+ 6614 7029
= 7030 6633
= 7029 1
+ 17 7016
+ 6591 7033
+ 112 7022
+ 6616 7035
= 7036 6640
= 7035 1
+ 17 7015
+ 6593 7039
+ 112 7021
+ 6618 7041
= 7042 6647
= 7041 1
+ 6596 6658
+ 112 7020
+ 6621 7046
= 7047 6654
refl 7045
law 7049
subst 7048 6658 6598 6665 7050
+ 112 6654
+ 6621 113
= 7052 7053
spec 6662 6596 6663
spec 7054 6657 7055
subst 7044 7045 6599 7051 7056
refl 7040
law 7058
subst 7043 7039 6599 7057 7059
+ 112 6647
+ 6618 113
= 7061 7062
spec 6662 6593 6663
spec 7063 7015 7064
subst 7038 7040 6600 7060 7065
refl 7034
law 7067
subst 7037 7033 6600 7066 7068
+ 112 6640
+ 6616 113
= 7070 7071
spec 6662 6591 6663
spec 7072 7016 7073
subst 7032 7034 6601 7069 7074
refl 7028
law 7076
subst 7031 7027 6601 7075 7077
+ 112 6633
+ 6614 113
= 7079 7080
spec 6662 64 6663
spec 7081 7017 7082
subst 7026 7028 6602 7078 7083
= 6588 113
= 6587 1
* 1 112
+ 1 7087
+ 51 7088
* 7089 6657
* 5 127
+ 5 7091
+ 51 7092
* 7093 7020
= 7094 1
+ 6591 6783
+ 64 7096
+ 6657 7097
+ 6616 6785
+ 6614 7099
+ 7020 7100
= 7101 1
+ 6596 6592
+ 6593 7103
+ 6591 7104
+ 64 7105
+ 5 7106
+ 6621 6617
+ 6618 7108
+ 6616 7109
+ 6614 7110
+ 17 7111
= 7112 1
+ 5 7105
+ 64 7114
+ 17 7110
+ 6614 7116
= 7117 6633
= 7116 1
+ 5 7104
+ 6591 7120
+ 17 7109
+ 6616 7122
= 7123 6640
= 7122 1
+ 5 7103
+ 6593 7126
+ 17 7108
+ 6618 7128
= 7129 6647
+ 17 6654
+ 6621 25
= 7131 7132
spec 1187 6596 1188
spec 7133 6592 7134
refl 7127
law 7136
subst 7130 7126 7015 7135 7137
+ 17 6647
+ 6618 25
= 7139 7140
spec 1187 6593 1188
spec 7141 7103 7142
subst 7125 7127 7016 7138 7143
refl 7121
law 7145
subst 7124 7120 7016 7144 7146
+ 17 6640
+ 6616 25
= 7148 7149
spec 1187 6591 1188
spec 7150 7104 7151
subst 7119 7121 7017 7147 7152
refl 7115
law 7154
subst 7118 7114 7017 7153 7155
+ 17 6633
+ 6614 25
= 7157 7158
spec 1187 64 1188
spec 7159 7105 7160
subst 7113 7115 7018 7156 7161
+ 6592 7097
+ 5 7163
+ 6617 7100
+ 17 7165
= 7166 25
= 7165 1
+ 6592 7096
+ 64 7169
+ 6617 7099
+ 6614 7171
= 7172 6633
= 7171 1
+ 6592 6783
+ 6591 7175
+ 6617 6785
+ 6616 7177
= 7178 6640
= 7177 1
+ 6592 6596
+ 6593 7181
+ 6617 6621
+ 6618 7183
= 7184 6647
spec 6673 6596 6674
refl 7182
law 7187
subst 7185 7181 7103 7186 7188
+ 6617 6647
+ 6618 6671
= 7190 7191
+ 5798 8
+ 5798 1
+ 5 7194
= 7193 7195
all 7196
spec 34 6592 1062
spec 7197 6593 7198
spec 7192 6596 7199
subst 7180 7182 7104 7189 7200
refl 7176
law 7202
subst 7179 7175 7104 7201 7203
+ 6617 6640
+ 6616 6671
= 7205 7206
spec 7197 6591 7198
spec 7207 6783 7208
subst 7174 7176 7105 7204 7209
refl 7170
law 7211
subst 7173 7169 7105 7210 7212
+ 6617 6633
+ 6614 6671
= 7214 7215
spec 7197 64 7198
spec 7216 7096 7217
subst 7168 7170 7106 7213 7218
refl 7164
law 7220
subst 7167 7163 7106 7219 7221
+ 7020 1
+ 17 6671
= 7223 7224
spec 1204 6592 1205
spec 7225 7097 7226
subst 7102 7164 7107 7222 7227
subst 7102 7107 7018 7162 7228
* 51 6657
* 7088 6657
+ 7230 7231
* 51 7020
* 7092 7020
+ 7233 7234
= 7235 1
+ 6657 7231
+ 7020 7234
= 7238 7223
= 7234 1
+ 6591 6596
+ 6971 7241
+ 6616 6621
+ 6973 7243
= 7244 1
+ 6593 7241
+ 64 7246
+ 6618 7243
+ 6614 7248
= 7249 6633
+ 6618 6640
+ 6616 6647
= 7251 7252
+ 6714 1
+ 5 7254
= 6717 7255
all 7256
spec 34 6593 1062
spec 7257 6591 7258
spec 7253 6596 7259
refl 7247
law 7261
subst 7250 7246 7096 7260 7262
spec 6976 7241 6977
subst 7245 7247 7097 7263 7264
* 7087 6657
+ 6981 7266
* 5 7020
* 7091 7020
+ 7268 7269
= 7270 1
+ 6971 7266
+ 6973 7269
= 7273 6974
= 7269 1
* 7087 5
* 7087 6592
+ 7276 7277
* 7091 17
* 7091 6617
+ 7279 7280
= 7281 1
+ 6591 7277
+ 6616 7280
= 7284 6640
= 7280 1
* 112 6592
* 1 7287
* 127 6617
* 5 7289
= 7290 59
= 7289 1
* 348 112
* 6585 127
= 7294 6453
refl 7293
law 7296
subst 7295 348 6592 6992 7297
= 1 7294
* 6585 1
* 127 238
= 7300 7301
all 6475
spec 86 112 1062
spec 7303 17 7304
spec 7302 112 7305
subst 7299 7293 7287 7306 7297
subst 7292 7293 6839 7298 7307
subst 7292 6839 6595 6853 7308
refl 7288
law 7310
subst 7291 7287 6595 7309 7311
* 7091 1
* 5 6461
= 7313 7314
spec 85 112 6458
spec 7315 6592 7316
subst 7286 7288 6596 7312 7317
refl 7283
law 7319
subst 7285 7277 6596 7318 7320
+ 1 7280
= 7281 7322
= 7279 1
* 1 148
* 5 146
= 7326 59
spec 6990 5 6991
refl 7325
law 7329
subst 7327 148 6590 7328 7330
spec 7315 5 7316
subst 7324 7325 6591 7331 7332
refl 7278
law 7334
subst 7323 7276 6591 7333 7335
subst 7282 7283 7241 7321 7336
* 7091 25
+ 7279 7313
= 7338 7339
* 17 364
* 7341 8
* 7341 5
* 7341 1
+ 7343 7344
= 7342 7345
all 7346
spec 74 7087 1062
spec 7347 5 7348
spec 7340 6592 7349
subst 7275 7278 7241 7337 7350
refl 7272
law 7352
subst 7274 7266 7241 7351 7353
+ 1 7269
= 7270 7355
refl 7267
law 7357
subst 7356 6981 6971 6986 7358
subst 7271 7272 7242 7354 7359
* 7092 1
+ 59 7313
= 7361 7362
spec 79 7087 6045
spec 7363 6657 7364
subst 7240 7267 7242 7360 7365
subst 7240 7242 7097 7265 7366
refl 7237
law 7368
subst 7239 7231 7097 7367 7369
+ 1 7234
= 7235 7371
= 7233 1
* 51 6592
+ 717 7374
* 51 6617
+ 3036 7376
= 7377 1
+ 5 7374
+ 17 7376
= 7380 25
spec 56 6592 1062
refl 7379
law 7383
subst 7381 7374 6592 7382 7384
+ 1 7376
= 7377 7386
spec 56 5 1062
refl 7375
law 7389
subst 7387 717 5 7388 7390
subst 7378 7379 6657 7385 7391
* 51 25
+ 3036 55
= 7393 7394
* 51 8
+ 717 55
= 7396 7397
all 7398
spec 74 51 1062
spec 7399 5 7400
spec 7395 6592 7401
subst 7373 7375 6657 7392 7402
refl 7232
law 7404
subst 7372 7230 6657 7403 7405
subst 7236 7237 7098 7370 7406
* 7093 1
+ 55 7361
= 7408 7409
spec 6129 7088 6130
spec 7410 6657 7411
subst 7095 7232 7098 7407 7412
subst 7095 7098 7018 7229 7413
* 7089 445
* 7093 6586
= 7416 7408
refl 7415
law 7418
subst 7417 445 6657 6996 7419
* 1 6586
= 6587 7421
= 666 1
+ 7088 51
+ 7092 51
= 7425 1
+ 51 7087
+ 1 7427
spec 1515 7087 1517
+ 7087 51
+ 1 7430
+ 7091 51
+ 5 7432
= 7433 8
+ 7091 1
+ 1 7091
= 7435 7436
spec 15 7087 1062
spec 7437 51 7438
refl 7431
law 7440
subst 7434 7430 7427 7439 7441
+ 7092 1
+ 5 7435
= 7443 7444
spec 22 7087 1529
spec 7445 51 7446
subst 7426 7431 7428 7442 7447
subst 7426 7428 7089 7429 7448
s 7088
= 1 7425
+ 7088 0
s 7452
+ 7092 0
s 7454
= 7455 193
add0 7088
law 7457
refl 7453
law 7459
subst 7456 7452 7088 7458 7460
addS 7088 0
law 7462
subst 7426 7453 7450 7461 7463
refl 7424
law 7465
subst 7451 7424 7450 7464 7466
= 666 193
= 568 1
* 1937 1
* 6107 5
= 7471 1
+ 55 238
+ 717 6814
= 7474 1
+ 1 238
+ 5 6814
= 7477 8
spec 6990 1 6991
refl 7476
law 7480
subst 7478 238 7087 7479 7481
+ 1 6814
= 7474 7483
refl 7473
law 7485
subst 7484 55 1 6520 7486
subst 7475 7476 7088 7482 7487
* 6107 1
+ 55 6461
= 7489 7490
spec 6129 112 6130
spec 7491 1 7492
subst 7472 7473 7088 7488 7493
= 568 64
refl 288
law 7496
subst 7495 283 1937 1959 7497
subst 7469 7470 7088 7494 7498
refl 444
law 7500
subst 7468 288 7088 7499 7501
subst 7423 7450 7424 7467 7502
subst 7423 7424 7089 7449 7503
refl 446
law 7505
subst 7422 444 7089 7504 7506
subst 7086 7415 7090 7420 7507
subst 7086 7090 7018 7414 7508
refl 447
law 7510
subst 7085 446 7018 7509 7511
subst 6589 7019 6602 7084 7512
subst 6589 6602 451 7014 7513
gen 7514
gen 7515
gen 7516
gen 7517
mp 456 6584 7518
intro 7519
imp 423 5313
all 7521
imp 7522 89
all 7523
imp 7524 89
imp 204 7525
all 7526
spec 7526 1 1062
spec 92 1 1062
mp 92 7528 7529
intro 7530
imp 287 5313
all 7532
imp 7533 89
all 7534
imp 7535 89
imp 379 7536
imp 7526 7537
all 7538
imp 747 434
all 7540
imp 7541 89
all 7542
imp 7543 89
imp 97 7544
ind 7526
* 6 112
s 7547
* 7548 1
* 303 0
s 7550
= 7549 7551
imp 7552 89
all 7553
imp 7554 89
imp 747 7555
all 7556
spec 7542 0 1062
spec 181 1 1062
imp 97 186
imp 3786 7560
spec 2805 0 2806
spec 7561 1 7562
mp 747 7563 1062
spec 97 1 1062
mp 97 7564 7565
mp 180 7559 7566
intro 7567
dne 7568
intro 7569
gen 7570
mp 7557 7558 7571
intro 7572
intro 7573
mp 7545 7546 7574
spec 4496 5 4497
mp 102 7576 4499
mp 379 7577 1062
mp 204 1062 7578
= 7 561
imp 7580 89
all 7581
imp 7582 89
* 3927 17
s 7584
= 5323 7585
imp 7586 89
all 7587
imp 7588 89
imp 7583 7589
all 7590
imp 7591 89
all 7592
imp 7593 89
* 384 5
= 7595 5536
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
= 169 112
imp 7602 89
all 7603
imp 7604 89
= 113 112
imp 7606 89
all 7607
imp 7608 89
* 514 5
= 7610 5547
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 5304 7617
imp 5475 7618
imp 3925 7619
imp 2040 7620
imp 3419 3971
imp 229 7622
all 7623
* 685 5
s 5572
= 7625 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 379 7633
imp 4052 7634
imp 7624 7635
imp 2044 7636
all 7637
= 59 690
imp 7639 89
all 7640
imp 7641 89
imp 363 7642
imp 229 7643
all 7644
* 3218 5
* 4144 1
s 7647
= 7646 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 379 7655
imp 375 7656
imp 7645 7657
imp 2055 7658
all 7659
all 7660
spec 400 112 1062
spec 7661 17 7662
spec 7638 17 7663
spec 7621 5 7664
mp 359 7665 1062
mp 371 7666 1062
spec 92 17 1062
mp 7609 7667 7668
mp 7605 7669 1062
* 5680 17
s 7671
= 5712 7672
imp 7673 89
all 7674
imp 7675 89
imp 827 7676
all 7677
imp 7678 89
all 7679
imp 7680 89
* 4245 1
* 4276 17
s 7683
= 7682 7684
imp 7685 89
all 7686
imp 7687 89
imp 1734 7688
all 7689
imp 7690 89
all 7691
imp 7692 89
* 127 7672
+ 7694 17
* 5680 7695
s 7696
= 5712 7697
imp 7698 89
all 7699
imp 7700 89
imp 827 7701
all 7702
* 17 5536
+ 7704 1
spec 7691 7705 1062
* 3218 1
= 7707 5
imp 7708 89
all 7709
imp 7710 89
s 5788
* 5372 7712
* 112 7712
+ 7714 5
* 3927 7715
s 7716
= 1 7697
* 5680 1
s 7719
* 127 7720
+ 7721 1
* 5680 7722
s 7723
* 5682 7720
= 7724 7725
* 4276 1
s 7727
* 5 7728
+ 7729 1
* 4276 7730
s 7731
* 4276 5
s 7733
* 7734 7728
= 7732 7735
all 7736
spec 411 3927 1062
spec 7737 112 7738
spec 7726 5 7739
refl 7717
law 7741
subst 7718 7717 7713 7740 7742
imp 1367 89
* 5682 7672
= 5712 7745
imp 7746 89
all 7747
imp 7748 89
* 4276 364
s 7750
= 7707 7751
imp 7752 89
all 7753
imp 7754 89
* 7751 5
= 7707 7756
imp 7757 89
all 7758
imp 7759 89
imp 7755 7760
= 5632 17
imp 7762 89
all 7763
imp 7764 89
= 5632 69
imp 7766 89
all 7767
imp 7768 89
imp 7765 7769
all 7770
* 193 512
s 7772
spec 249 7773 1062
spec 7771 5372 7774
spec 7761 7712 7775
= 7682 7751
imp 7777 89
all 7778
imp 7779 89
imp 5709 7780
spec 7781 1 1062
spec 209 127 5258
spec 252 1 1062
spec 251 127 7784
mp 827 7785 1062
mp 3258 7783 7786
mp 7744 7787 1062
mp 972 7782 7788
mp 5716 7776 7789
mp 7749 1062 7790
intro 7791
* 4276 112
s 7793
* 7751 7794
= 7682 7795
imp 7796 89
all 7797
imp 7798 89
subst 987 1 127 1062 1114
* 865 690
s 7801
* 7802 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
* 7712 5372
= 1 7745
* 5682 1
* 1 5682
= 7810 7811
spec 66 5372 1062
spec 7812 7712 7813
refl 7713
law 7815
subst 7809 7713 7808 7814 7816
* 563 519
s 7818
* 7819 1
= 7820 7672
imp 7821 89
all 7822
imp 7823 89
= 7803 7794
imp 7825 89
all 7826
imp 7827 89
* 7794 5
= 7803 7829
imp 7830 89
all 7831
imp 7832 89
imp 7828 7833
* 1092 885
s 7835
* 7836 1
= 7837 17
imp 7838 89
all 7839
imp 7840 89
= 7837 69
imp 7842 89
all 7843
imp 7844 89
imp 7841 7845
all 7846
* 561 512
s 7848
spec 249 7849 1062
spec 7847 7712 7850
spec 7834 5372 7851
* 7849 17
= 7853 7712
spec 7822 17 1062
mp 7854 7855 1062
intro 7856
mp 7824 7852 7857
subst 7807 7808 7713 7817 7858
subst 7799 127 1 7800 7859
mp 7749 1062 7860
intro 7861
mp 7744 7792 7862
intro 7863
dne 7864
subst 7711 7713 7717 7743 7865
intro 7866
gen 7867
mp 7703 7706 7868
intro 7869
mp 7693 1062 7870
intro 7871
gen 7872
mp 7598 1062 7873
intro 7874
dne 7875
mp 7681 1062 7876
intro 7877
gen 7878
mp 7601 7670 7879
intro 7880
dne 7881
mp 7594 1062 7882
intro 7883
gen 7884
mp 7524 7579 7885
intro 7886
dne 7887
intro 7888
intro 7889
gen 7890
mp 7539 7575 7891
mp 7527 7531 7892
intro 7893
intro 7894
gen 7895
gen 7896
mp 443 7520 7897
intro 7898
s 148
* 17 7900
+ 7901 5
* 112 7902
s 7903
= 7904 1
* 17 17
* 5 7906
* 1 7907
* 1 17
+ 7909 6614
+ 7908 7910
+ 51 7911
s 348
* 7913 7900
= 1 7914
= 7914 1
+ 51 6614
+ 51 7909
* 7917 7918
+ 51 6592
+ 51 6590
* 7920 7921
= 7922 1
+ 7908 6614
+ 7918 7924
* 5 6595
+ 7926 6592
+ 7921 7927
= 7928 1
+ 7909 7924
+ 51 7930
+ 6590 7927
+ 51 7932
= 7933 216
+ 7926 1
+ 6590 7935
+ 6590 1
+ 7926 7937
= 7936 7938
+ 6615 8
+ 6615 1
+ 5 7941
= 7940 7942
all 7943
spec 34 7909 1062
spec 7944 7908 7945
spec 7939 6614 7946
refl 7931
law 7948
subst 7934 7930 7911 7947 7949
+ 7921 1
+ 51 7937
= 7951 7952
+ 1123 1
= 7954 1514
all 7955
spec 23 51 1062
spec 7956 7909 7957
spec 7953 7924 7958
subst 7929 7931 7912 7950 7959
* 51 7918
* 6614 7918
+ 7961 7962
* 51 7921
* 6592 7921
+ 7964 7965
= 7966 1
+ 7918 7962
+ 7921 7965
= 7969 7951
= 7965 1
+ 6614 7908
+ 6592 1
+ 1 6592
= 7973 7974
spec 15 6614 1062
spec 7975 7908 7976
* 6614 7909
+ 6911 7978
* 6592 51
* 6592 6590
+ 7980 7981
= 7982 1
+ 6614 7978
+ 6592 7981
= 7985 7973
= 7981 1
* 1 7906
* 5 7988
* 5 6594
* 17 7990
= 7991 1
* 64 7906
spec 6920 7906 6921
* 59 7906
* 69 6594
* 1 6594
= 7996 7997
= 70 7909
spec 66 5 1062
spec 7999 1 8000
refl 7995
law 8002
subst 7998 59 64 8001 8003
= 1 7996
* 148 1
* 112 59
= 8006 8007
all 8008
spec 86 5 1062
spec 8009 1 8010
spec 84 7906 8011
subst 8005 7995 7989 8012 8003
subst 7992 7995 7993 8004 8013
subst 7992 7993 7908 7994 8014
* 17 7909
* 5 8016
* 112 6590
* 17 8018
= 8019 70
= 8018 1
* 7909 17
* 6590 1
* 5 238
= 8023 8024
spec 85 17 6458
spec 8025 17 8026
* 70 17
* 148 112
= 8029 7087
= 238 7087
spec 66 17 1062
spec 8031 1 8032
refl 8028
law 8034
subst 8030 70 7909 8033 8035
= 1 8029
spec 6850 1 6851
spec 8008 17 8038
subst 8037 8028 8016 8039 8035
subst 8021 8028 8022 8036 8040
subst 8021 8022 7988 8027 8041
refl 8017
law 8043
subst 8020 8016 7988 8042 8044
* 17 238
= 6938 8046
spec 8009 17 8010
spec 8047 7909 8048
subst 7987 8017 7989 8045 8049
subst 7987 7989 7908 8015 8050
refl 7984
law 8052
subst 7986 7978 7908 8051 8053
+ 1 7981
= 7982 8055
spec 53 6614 1062
refl 7979
law 8058
subst 8056 6911 6614 8057 8059
subst 7983 7984 7972 8054 8060
* 6592 216
+ 7980 6938
= 8062 8063
* 6617 8
* 6617 5
+ 8066 6844
= 8065 8067
all 8068
spec 74 6614 1062
spec 8069 51 8070
spec 8064 7909 8071
subst 7971 7979 7972 8061 8072
subst 7971 7972 7924 7977 8073
refl 7968
law 8075
subst 7970 7962 7924 8074 8076
+ 1 7965
= 7966 8078
= 7964 1
* 51 51
* 51 7909
+ 8081 8082
* 51 6590
+ 8081 8084
= 8085 1
+ 51 8082
+ 51 8084
= 8088 216
spec 56 7909 1062
refl 8087
law 8091
subst 8089 8082 7909 8090 8092
+ 1 8084
= 8085 8094
spec 56 51 1062
refl 8083
law 8097
subst 8095 8081 51 8096 8098
subst 8086 8087 7918 8093 8099
* 51 216
+ 8081 55
= 8101 8102
spec 7399 51 7400
spec 8103 7909 8104
subst 8080 8083 7918 8100 8105
refl 7963
law 8107
subst 8079 7961 7918 8106 8108
subst 7967 7968 7925 8077 8109
* 7920 1
+ 55 6938
= 8111 8112
spec 6129 6614 6130
spec 8113 7918 8114
subst 7923 7963 7925 8110 8115
subst 7923 7925 7912 7960 8116
* 7917 402
* 7920 7900
= 8119 8111
= 7900 1
+ 7909 51
+ 1 6590
= 7937 8123
spec 15 7909 1062
spec 8124 51 8125
s 7909
+ 6590 51
= 1 8128
= 8128 1
+ 7909 0
s 8131
+ 6590 0
s 8133
= 8134 193
add0 7909
law 8136
refl 8132
law 8138
subst 8135 8131 7909 8137 8139
addS 7909 0
law 8141
subst 8130 8132 8127 8140 8142
refl 8122
law 8144
subst 8129 8122 8127 8143 8145
= 7900 193
refl 402
law 8148
subst 8147 70 7909 8033 8149
subst 8121 8127 8122 8146 8150
subst 8121 8122 7918 8126 8151
refl 8118
law 8153
subst 8120 402 7918 8152 8154
* 1 7900
= 7914 8156
= 7913 1
+ 6614 51
spec 7975 51 7976
s 6614
+ 6592 51
= 1 8162
= 8162 1
+ 6614 0
s 8165
+ 6592 0
s 8167
= 8168 193
add0 6614
law 8170
refl 8166
law 8172
subst 8169 8165 6614 8171 8173
addS 6614 0
law 8175
subst 8164 8166 8161 8174 8176
refl 8159
law 8178
subst 8163 8159 8161 8177 8179
= 7913 193
spec 8031 5 8032
refl 407
law 8183
subst 8181 69 6614 8182 8184
subst 8158 8161 8159 8180 8185
subst 8158 8159 7917 8160 8186
refl 408
law 8188
subst 8157 407 7917 8187 8189
subst 7916 8118 7919 8155 8190
subst 7916 7919 7912 8117 8191
subst 7915 408 7912 8192 8189
+ 7911 51
+ 6590 6592
+ 7926 8195
+ 8196 51
= 8197 1
+ 51 7910
+ 7908 8199
+ 7926 216
+ 51 7935
= 8201 8202
* 17 6620
+ 8204 8
+ 8204 1
+ 5 8206
= 8205 8207
all 8208
spec 34 7908 1062
spec 8209 51 8210
spec 8203 7910 8211
+ 7910 51
+ 7908 8213
+ 8195 51
+ 7926 8215
= 8216 7935
= 8215 1
+ 7909 7917
+ 6590 216
= 8220 7952
spec 7944 51 7945
spec 8221 6614 8222
+ 7909 8159
+ 6590 8162
= 8225 7937
refl 8224
law 8227
subst 8226 8159 7917 8160 8228
+ 8195 1
+ 6590 7973
= 8230 8231
+ 6615 5
+ 8233 1
= 8234 7940
all 8235
spec 23 7909 1062
spec 8236 6614 8237
spec 8232 51 8238
subst 8218 8224 8219 8229 8239
subst 8218 8219 8199 8223 8240
refl 8214
law 8242
subst 8217 8213 8199 8241 8243
+ 8196 1
+ 7926 8230
= 8245 8246
+ 8204 5
+ 8248 1
= 8249 8205
all 8250
spec 23 7908 1062
spec 8251 7910 8252
spec 8247 51 8253
subst 8198 8214 8200 8244 8254
subst 8198 8200 7912 8212 8255
s 7911
= 1 8197
+ 7911 0
s 8259
+ 8196 0
s 8261
= 8262 193
add0 7911
law 8264
refl 8260
law 8266
subst 8263 8259 7911 8265 8267
addS 7911 0
law 8269
subst 8198 8260 8257 8268 8270
refl 8194
law 8272
subst 8258 8194 8257 8271 8273
= 7904 193
= 7903 1
* 1 6614
+ 8277 5
+ 1 8278
* 17 8279
* 5 6592
+ 8281 17
+ 5 8282
* 112 8283
= 8284 1
* 17 8278
+ 70 8286
* 112 8282
+ 148 8288
= 8289 1
+ 7909 8286
+ 6590 8288
= 8292 7937
= 8288 1
* 17 8277
+ 8295 69
* 112 8281
+ 8297 348
= 8298 1
+ 7908 69
+ 7926 348
= 8301 7935
refl 8300
law 8303
subst 8302 69 6614 8182 8304
+ 1 348
= 8298 8306
= 8297 1
* 17 6614
* 1 8309
* 5 7287
= 8311 59
= 7287 1
* 6614 17
spec 8047 17 8048
* 69 17
= 7293 7087
refl 8316
law 8318
subst 8317 69 6614 8182 8319
= 1 7293
* 348 1
* 112 70
= 8322 8323
spec 6850 5 6851
spec 8324 17 8325
subst 8321 8316 8309 8326 8319
subst 8313 8316 8314 8320 8327
subst 8313 8314 7907 8315 8328
refl 8310
law 8330
subst 8312 8309 7907 8329 8331
* 7909 6614
spec 8025 6614 8026
* 70 6614
* 148 6592
= 8336 6593
refl 8335
law 8338
subst 8337 70 7909 8033 8339
= 1 8336
spec 8008 6614 8038
subst 8341 8335 8295 8342 8339
subst 8308 8335 8333 8340 8343
subst 8308 8333 8310 8334 8344
subst 8308 8310 7908 8332 8345
refl 8296
law 8347
subst 8307 8295 7908 8346 8348
subst 8299 8300 7924 8305 8349
+ 8281 1
* 112 8351
+ 8297 238
= 8352 8353
spec 6817 8277 6818
spec 8354 5 8355
subst 8294 8296 7924 8350 8356
refl 8291
law 8358
subst 8293 8286 7924 8357 8359
+ 1 8288
= 8289 8361
refl 8287
law 8363
subst 8362 70 7909 8033 8364
subst 8290 8291 7930 8360 8365
spec 6817 1 6818
spec 5981 8278 8367
subst 8285 8287 7930 8366 8368
subst 8285 7930 7911 7947 8369
= 7903 238
= 7902 1
+ 8278 1
+ 8282 5
= 8374 1
+ 8277 13
+ 8281 8
+ 5 8351
= 8377 8378
* 17 6617
+ 8380 8
+ 8380 1
+ 5 8382
= 8381 8383
all 8384
spec 34 8277 1062
spec 8385 1 8386
spec 8379 5 8387
+ 8277 8
+ 8281 18
= 8390 8351
refl 8389
law 8392
subst 8391 8 13 6171 8393
+ 8282 1
+ 8281 25
= 8395 8396
+ 8380 5
+ 8398 1
= 8399 8381
all 8400
spec 23 8277 1062
spec 8401 5 8402
spec 8397 1 8403
subst 8375 8389 8376 8394 8404
subst 8375 8376 8279 8388 8405
= 7902 13
= 7901 1
* 5 7918
* 17 7921
= 8410 1
+ 5 8277
spec 1152 8277 1153
* 5 7909
+ 5965 8414
* 17 6590
+ 5968 8416
= 8417 1
+ 5 8414
+ 17 8416
= 8420 25
= 8416 1
* 64 17
spec 6920 17 6921
* 59 17
* 69 112
= 8426 7087
refl 8425
law 8428
subst 8427 59 64 8001 8429
= 1 8426
spec 84 17 8011
subst 8431 8425 8414 8432 8429
subst 8422 8425 8423 8430 8433
subst 8422 8423 8277 8424 8434
refl 8419
law 8436
subst 8421 8414 8277 8435 8437
+ 1 8416
= 8417 8439
refl 8415
law 8441
subst 8440 5965 5 5991 8442
subst 8418 8419 8412 8438 8443
spec 5998 7909 5999
subst 8411 8415 8412 8444 8445
subst 8411 8412 8278 8413 8446
= 7901 70
refl 403
law 8449
subst 8448 402 7918 8152 8450
subst 8408 8409 8278 8447 8451
refl 404
law 8453
subst 8407 403 8278 8452 8454
subst 8372 8373 8279 8406 8455
refl 405
law 8457
subst 8371 404 8279 8456 8458
subst 8276 8280 7911 8370 8459
refl 406
law 8461
subst 8275 405 7911 8460 8462
subst 7905 8257 8194 8274 8463
subst 7905 8194 7912 8256 8464
subst 7905 7912 408 8193 8465
gen 8466
gen 8467
gen 8468
mp 412 7899 8469
intro 8470
* 2685 5
* 7849 1
s 8473
= 8472 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
= 58 364
imp 8482 89
all 8483
spec 3924 193 1062
spec 220 1 1062
mp 220 8485 8486
= 113 127
imp 8488 89
all 8489
imp 8490 89
imp 635 186
imp 3748 8492
spec 2805 17 2806
spec 8493 112 8494
+ 193 5
= 8496 17
spec 421 5 1062
+ 6 17
= 8499 1
+ 51 13
+ 168 5
= 1 8502
= 8502 1
+ 1125 5
= 8505 1
+ 51 18
= 8507 216
refl 1514
law 8509
subst 8508 8 13 6171 8510
+ 1125 1
= 8512 1182
spec 7956 5 7957
spec 8513 1 8514
subst 8506 1514 8501 8511 8515
= 8502 13
= 168 1
subst 8518 1151 1123 1154 1169
refl 7
law 8520
subst 8517 6 1123 8519 8521
subst 8504 7954 8501 8516 8522
subst 8503 7 8501 8523 8521
+ 216 5
spec 7956 1 7957
spec 7955 5 8526
= 8499 42
= 6 1
subst 8529 1478 216 1480 1496
refl 8496
law 8531
subst 8528 193 216 8530 8532
subst 8500 8525 8501 8527 8533
subst 8500 8501 7 8524 8534
subst 8500 7 17 1062 8535
mp 8497 8498 8536
intro 8537
mp 423 8495 8538
mp 8491 8539 1062
mp 5304 8487 8540
* 4078 5
s 7820
= 8542 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
* 2685 1
* 2684 2684
* 2684 8552
s 8553
= 8551 8554
imp 8555 89
all 8556
= 216 2684
imp 8558 89
all 8559
imp 8560 89
spec 346 380 1062
= 216 568
imp 8563 89
all 8564
imp 8565 89
imp 229 8566
imp 5483 8567
spec 236 168 1062
spec 8568 364 8569
mp 5479 8570 5514
mp 2044 8571 1062
mp 8561 8562 8572
* 563 690
s 8574
* 8575 5
s 7803
= 8576 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
* 561 17
* 561 4077
* 8585 8586
+ 8587 5
* 4078 8588
= 8589 8543
imp 8590 89
all 8591
imp 8592 89
* 283 5
* 283 2684
* 8594 8595
+ 8596 1
spec 8582 8597 1062
* 2685 8597
* 7849 8596
s 8600
= 8599 8601
spec 8591 8596 1062
= 8589 1
* 2685 8596
+ 8605 8551
* 4078 8587
+ 8607 8542
= 8608 1
+ 8605 8554
* 4077 4077
* 4077 8611
s 8612
+ 8607 8613
= 8614 1
* 513 8596
s 8616
+ 8605 8617
* 2745 8587
s 8619
+ 8607 8620
= 8621 1
+ 2685 513
* 8623 8596
s 8624
+ 4078 2745
* 8626 8587
s 8627
* 1 8587
s 8629
= 8628 8630
= 1 7819
= 7819 1
+ 283 168
* 8634 512
s 8635
+ 561 283
* 8637 519
s 8638
= 8639 1
+ 2684 513
s 8641
= 1 8626
+ 4078 1
+ 4077 1
s 8645
= 8644 8646
spec 11 2684 1062
spec 8647 513 8648
refl 8623
law 8650
subst 8643 8623 8642 8649 8651
= 8639 193
* 8637 1
+ 571 288
= 8654 8655
+ 563 5
* 8657 1
+ 4724 59
= 8658 8659
all 8660
spec 80 283 1062
spec 8661 168 8662
spec 8656 512 8663
refl 8636
law 8665
subst 8653 8635 8641 8664 8666
subst 8640 8642 8623 8652 8667
* 1 519
s 8669
= 7819 8670
+ 283 17
s 8672
= 1 8637
addS 283 17
law 8675
refl 8634
law 8677
subst 8674 8634 8673 8676 8678
= 563 193
+ 561 112
= 1 8681
refl 8672
law 8683
subst 8682 8672 127 1062 8684
refl 561
law 8686
subst 8680 127 8672 8685 8687
subst 6137 8673 8634 8679 8688
refl 7849
law 8690
subst 8671 561 8634 8689 8691
subst 8633 8636 8623 8668 8692
subst 8632 7849 8623 8693 8691
refl 8625
law 8695
subst 8631 8623 7849 8694 8696
+ 8605 8616
s 8698
+ 8607 8619
s 8700
= 8701 193
= 1 8627
* 8626 1
* 4078 1
* 2745 1
+ 8705 8706
= 8704 8707
+ 8575 5
* 8709 1
* 8575 1
+ 8711 59
= 8710 8712
all 8713
spec 80 2685 1062
spec 8714 513 8715
spec 8708 8596 8716
refl 8624
law 8718
subst 8703 8624 8698 8717 8719
refl 8699
law 8721
subst 8702 8698 8624 8720 8722
addS 8605 8616
law 8724
subst 8622 8699 8625 8723 8725
subst 8622 8625 8601 8697 8726
+ 8607 193
= 8614 8728
= 1 8619
= 8619 1
* 168 8594
* 512 8595
* 8732 8733
* 519 8586
* 1 8735
= 8736 8612
* 283 8585
= 1 8738
= 8738 1
* 168 5
* 283 8741
* 283 17
* 561 8743
= 8744 571
refl 8742
law 8746
subst 8745 8741 512 1062 8747
+ 8281 6590
+ 6614 8749
+ 5 8750
= 1 8744
= 8744 1
+ 5 6614
* 1937 8754
* 6107 6597
= 8756 1
+ 8754 8749
+ 6597 1
+ 17 7973
= 8759 8760
spec 1204 6614 1205
spec 8761 8749 8762
* 51 8754
* 112 8754
+ 8764 8765
* 51 6597
* 127 6597
+ 8767 8768
= 8769 1
+ 8754 8765
+ 6597 8768
= 8772 8759
= 8768 1
+ 6590 8281
+ 1 6615
= 7941 8776
spec 15 6590 1062
spec 8777 8281 8778
* 112 6614
+ 148 8780
* 127 6592
+ 146 8782
= 8783 1
+ 6590 8780
+ 6615 8782
= 8786 7941
= 8782 1
* 5 348
* 17 6585
= 8790 70
refl 8789
law 8792
subst 8791 348 6592 6992 8793
* 6590 17
* 6615 1
* 17 6461
= 8796 8797
spec 8009 112 8010
spec 8798 17 8799
* 148 17
* 146 112
= 8802 7087
refl 8801
law 8804
subst 8803 148 6590 7328 8805
= 1 8802
* 146 1
* 127 70
= 8808 8809
spec 7303 5 7304
spec 8810 17 8811
subst 8807 8801 8780 8812 8805
subst 8788 8801 8795 8806 8813
subst 8788 8795 8789 8800 8814
subst 8788 8789 8281 8794 8815
refl 8785
law 8817
subst 8787 8780 8281 8816 8818
+ 1 8782
= 8783 8820
refl 8781
law 8822
subst 8821 148 6590 7328 8823
subst 8784 8785 8775 8819 8824
* 127 25
+ 146 6461
= 8826 8827
* 364 8
+ 6463 6123
= 8829 8830
all 8831
spec 74 112 1062
spec 8832 5 8833
spec 8828 6614 8834
subst 8774 8781 8775 8825 8835
subst 8774 8775 8749 8779 8836
refl 8771
law 8838
subst 8773 8765 8749 8837 8839
+ 1 8768
= 8769 8841
= 8767 1
* 51 6614
+ 717 8844
+ 3036 7374
= 8846 1
+ 5 8844
+ 17 7374
= 8849 25
spec 56 6614 1062
refl 8848
law 8852
subst 8850 8844 6614 8851 8853
+ 1 7374
= 8846 8855
refl 8845
law 8857
subst 8856 717 5 7388 8858
subst 8847 8848 8754 8854 8859
spec 7395 6614 7401
subst 8843 8845 8754 8860 8861
refl 8766
law 8863
subst 8842 8764 8754 8862 8864
subst 8770 8771 8758 8840 8865
spec 7491 8754 7492
subst 8757 8766 8758 8866 8867
subst 8757 8758 8751 8763 8868
* 1937 8741
* 6107 8743
= 8871 7489
= 8743 1
* 1125 5
* 1937 17
= 8875 1
+ 717 69
+ 3036 348
= 8878 1
+ 5 69
+ 17 348
= 8881 25
refl 8880
law 8883
subst 8882 69 6614 8182 8884
= 8878 8306
refl 8877
law 8887
subst 8886 717 5 7388 8888
subst 8879 8880 8754 8885 8889
= 7470 7473
spec 6129 17 6130
spec 8891 5 8892
subst 8876 8877 8754 8890 8893
= 8743 7909
= 283 1
spec 3540 51 3541
= 1 1934
= 1934 1
= 1944 193
add0 17
law 8901
refl 1101
law 8903
subst 8900 1100 17 8902 8904
addS 17 0
law 8906
subst 8899 1101 168 8905 8907
refl 1155
law 8909
subst 8898 1155 168 8908 8910
subst 8896 1155 1125 8897 8911
refl 8741
law 8913
subst 8895 168 1125 8912 8914
subst 8873 8874 8754 8894 8915
refl 8870
law 8917
subst 8872 8741 8754 8916 8918
* 1 8743
= 8744 8920
subst 8921 283 1937 1959 8747
subst 8753 8870 8755 8919 8922
subst 8753 8755 8751 8869 8923
subst 8752 8742 8751 8924 8747
+ 5 6590
* 1125 8926
+ 17 6615
* 1937 8928
= 8929 1
+ 6614 8281
+ 8926 8931
+ 6592 8380
+ 8928 8933
= 8934 1
+ 6590 8931
+ 5 8936
+ 6615 8933
+ 17 8938
= 8939 25
= 8938 1
+ 6614 8775
+ 6615 8380
+ 6592 8943
= 8944 7973
refl 8942
law 8946
subst 8945 8775 8749 8779 8947
+ 6615 7973
+ 6592 7941
= 8949 8950
+ 6730 8
+ 6730 1
+ 5 8953
= 8952 8954
all 8955
spec 34 6590 1062
spec 8956 6614 8957
spec 8951 8281 8958
subst 8941 8942 8750 8948 8959
refl 8937
law 8961
subst 8940 8936 8750 8960 8962
+ 8928 1
+ 17 7941
= 8964 8965
spec 1204 6590 1205
spec 8966 8931 8967
subst 8935 8937 8751 8963 8968
* 51 8926
* 17 8926
+ 8970 8971
* 51 8928
* 112 8928
+ 8973 8974
= 8975 1
+ 8926 8971
+ 8928 8974
= 8978 8964
= 8974 1
+ 69 8416
* 112 6615
+ 348 8982
= 8983 1
+ 6614 8416
+ 6592 8982
= 8986 7973
= 8982 1
* 6614 112
spec 8047 112 8048
* 348 127
= 8991 6453
refl 8426
law 8993
subst 8992 69 6614 8182 8994
= 1 8991
spec 8324 112 8325
subst 8996 8426 8416 8997 8994
subst 8988 8426 8989 8995 8998
subst 8988 8989 8281 8990 8999
refl 8985
law 9001
subst 8987 8416 8281 9000 9002
+ 1 8982
= 8983 9004
refl 8981
law 9006
subst 9005 69 6614 8182 9007
subst 8984 8985 8931 9003 9008
* 112 25
+ 348 238
= 9010 9011
spec 6817 5 6818
spec 9012 6590 9013
subst 8980 8981 8931 9009 9014
refl 8977
law 9016
subst 8979 8971 8931 9015 9017
+ 1 8974
= 8975 9019
= 8973 1
+ 717 8084
* 51 6615
+ 3036 9023
= 9024 1
+ 5 8084
+ 17 9023
= 9027 25
spec 56 6590 1062
refl 9026
law 9030
subst 9028 8084 6590 9029 9031
+ 1 9023
= 9024 9033
refl 9022
law 9035
subst 9034 717 5 7388 9036
subst 9025 9026 8926 9032 9037
spec 7395 6590 7401
subst 9021 9022 8926 9038 9039
refl 8972
law 9041
subst 9020 8970 8926 9040 9042
subst 8976 8977 8932 9018 9043
spec 8891 8926 8892
subst 8930 8972 8932 9044 9045
subst 8930 8932 8751 8969 9046
* 1125 8594
* 1937 8585
= 9049 7470
= 8585 1
* 1937 5
* 6107 17
= 9053 1
+ 717 148
+ 3036 146
= 9056 1
+ 5 148
+ 17 146
= 9059 25
refl 9058
law 9061
subst 9060 148 6590 7328 9062
+ 1 146
= 9056 9064
refl 9055
law 9066
subst 9065 717 5 7388 9067
subst 9057 9058 8926 9063 9068
spec 7491 5 7492
subst 9054 9055 8926 9069 9070
= 8585 7909
refl 8594
law 9073
subst 9072 283 1937 1959 9074
subst 9051 9052 8926 9071 9075
refl 9048
law 9077
subst 9050 8594 8926 9076 9078
* 1 8585
= 8738 9080
refl 8732
law 9082
subst 9081 168 1125 8912 9083
subst 8740 9048 8927 9079 9084
subst 8740 8927 8751 9047 9085
subst 8740 8751 8742 8925 9086
subst 8740 8742 2684 8748 9087
subst 8739 8732 2684 9088 9083
* 4077 1
= 9090 8612
= 1 8735
= 8735 1
* 512 283
* 9094 2684
* 519 561
* 9096 4077
* 1 4077
= 9097 9098
* 519 1
= 9100 8669
spec 66 512 1062
spec 9101 283 9102
refl 9095
law 9104
subst 9099 9094 2684 9103 9105
= 1 9097
* 9096 1
* 519 571
= 9108 9109
* 690 5
* 9111 1
* 690 59
= 9112 9113
all 9114
spec 86 512 1062
spec 9115 283 9116
spec 9110 2684 9117
subst 9107 9095 8733 9118 9105
subst 9093 9095 8552 9106 9119
refl 8733
law 9121
subst 9092 8733 8552 9120 9122
refl 8553
law 9124
subst 9091 8552 8733 9123 9125
subst 8737 2684 8732 9089 9126
* 8585 1
* 2745 9128
* 8738 9100
= 9129 9130
* 5589 59
* 690 1
* 568 9133
= 9132 9134
all 9135
* 4720 59
* 3198 70
= 9137 9138
all 9139
all 9140
spec 354 168 1062
spec 9141 512 9142
spec 9136 8594 9143
spec 9131 8595 9144
subst 8731 8734 8553 9127 9145
refl 8616
law 9147
subst 8730 8616 8553 9146 9148
refl 8610
law 9150
subst 8729 8553 8616 9149 9151
subst 8615 8618 8601 8727 9152
+ 8607 1
= 8608 9154
refl 8606
law 9156
subst 9155 8551 8554 1062 9157
subst 8609 8610 8601 9153 9158
+ 8587 1
* 4078 9160
+ 8607 8705
= 9161 9162
* 8575 8
+ 8576 8711
= 9164 9165
all 9166
spec 74 2685 1062
spec 9167 8596 9168
spec 9163 1 9169
subst 8604 8606 8601 9159 9170
mp 8602 8603 9171
intro 9172
mp 8593 8598 9173
intro 9174
mp 8584 1062 9175
intro 9176
gen 9177
mp 8557 8573 9178
intro 9179
dne 9180
mp 8550 1062 9181
intro 9182
gen 9183
mp 8484 8541 9184
intro 9185
dne 9186
mp 8481 1062 9187
intro 9188
gen 9189
mp 378 1062 9190
intro 9191
dne 9192
intro 9193
intro 9194
intro 9195
intro 9196
gen 9197
gen 9198
gen 9199
gen 9200
mp 401 8471 9201
intro 9202
* 6585 69
= 9204 1
* 112 83
* 112 69
* 127 9207
= 9208 1
* 112 6919
* 146 148
= 1 9211
spec 8810 70 8811
refl 350
law 9214
subst 9212 350 9210 9213 9215
= 9208 6461
= 9207 1
* 17 148
= 1 9219
= 9219 1
= 9219 70
refl 6919
law 9223
subst 9222 70 7909 8033 9224
subst 9221 8414 8277 8435 9225
subst 9220 6919 8277 9226 9224
* 17 64
= 8780 1
* 1 69
= 8789 59
refl 9230
law 9232
subst 9231 69 6614 8182 9233
* 7909 5
spec 8025 5 8026
* 70 5
= 8801 7909
refl 9237
law 9239
subst 9238 70 7909 8033 9240
= 1 8801
spec 8008 5 8038
subst 9242 9237 9228 9243 9240
subst 9229 9237 9235 9241 9244
subst 9229 9235 9230 9236 9245
subst 9229 9230 8277 9234 9246
= 9207 238
refl 83
law 9249
subst 9248 59 64 8001 9250
subst 9218 9228 8277 9247 9251
subst 9218 8277 6919 9227 9252
refl 9206
law 9254
subst 9217 83 6919 9253 9255
subst 9209 9210 350 9216 9256
spec 7302 59 7305
subst 9205 9206 350 9257 9258
gen 9259
gen 9260
gen 9261
gen 9262
mp 355 9203 9263
intro 9264
spec 337 1 1062
mp 229 9266 1062
* 168 1
* 17 7906
s 9269
= 9268 9270
imp 9271 89
all 9272
imp 9273 89
s 59
* 6 9275
= 9276 341
spec 9272 9275 1062
s 64
* 193 9279
* 1 1
* 1 9281
s 9282
= 9280 9283
subst 1437 5 193 1062 1446
s 6
* 6 5
s 9287
* 9286 9288
= 9289 1
+ 9281 9282
+ 9281 9291
+ 9281 9292
+ 1 9293
+ 1 9294
+ 1 9295
+ 51 9296
+ 51 9297
* 193 193
* 193 9299
s 9300
* 6 6
* 6 9302
s 9303
= 1 9304
= 9304 1
+ 9297 51
+ 339 340
+ 339 9308
+ 339 9309
+ 5 9310
+ 5 9311
+ 5 9312
+ 51 9313
+ 9314 51
= 9315 1
+ 9296 51
+ 51 9317
+ 9313 51
+ 51 9319
= 9320 216
= 9319 1
+ 51 9295
+ 1 9323
spec 1515 9295 1517
+ 9295 51
+ 1 9326
+ 9312 51
+ 5 9328
= 9329 8
= 9328 1
+ 51 9294
+ 1 9332
spec 1515 9294 1517
+ 9294 51
+ 1 9335
+ 9311 51
+ 5 9337
= 9338 8
= 9337 1
+ 51 9293
+ 1 9341
spec 1515 9293 1517
+ 9293 51
+ 1 9344
+ 9310 51
+ 5 9346
= 9347 8
= 9346 1
+ 51 9292
+ 9281 9350
+ 339 216
+ 339 1
+ 51 9353
= 9352 9354
+ 7906 8
+ 7906 1
+ 5 9357
= 9356 9358
all 9359
spec 34 9281 1062
spec 9360 51 9361
spec 9355 9292 9362
+ 9292 51
+ 9281 9364
+ 9309 51
+ 339 9366
= 9367 9353
= 9366 1
+ 51 9291
+ 9281 9370
spec 9355 9291 9362
+ 9291 51
+ 9281 9373
+ 9308 51
+ 339 9375
= 9376 9353
= 9375 1
+ 51 9282
+ 9281 9379
spec 9355 9282 9362
+ 9282 51
+ 9281 9382
+ 340 51
+ 339 9384
= 9385 9353
+ 340 1
+ 1 340
= 9387 9388
spec 15 9282 1062
spec 9389 51 9390
refl 9383
law 9392
subst 9386 9382 9379 9391 9393
+ 9308 1
+ 339 9387
= 9395 9396
+ 7906 5
+ 9398 1
= 9399 9356
all 9400
spec 23 9281 1062
spec 9401 9282 9402
spec 9397 51 9403
subst 9378 9383 9380 9394 9404
subst 9378 9380 9370 9381 9405
refl 9374
law 9407
subst 9377 9373 9370 9406 9408
+ 9309 1
+ 339 9395
= 9410 9411
spec 9401 9291 9402
spec 9412 51 9413
subst 9369 9374 9371 9409 9414
subst 9369 9371 9350 9372 9415
refl 9365
law 9417
subst 9368 9364 9350 9416 9418
+ 9310 1
+ 339 9410
= 9420 9421
spec 9401 9292 9402
spec 9422 51 9423
subst 9349 9365 9351 9419 9424
subst 9349 9351 9341 9363 9425
refl 9345
law 9427
subst 9348 9344 9341 9426 9428
+ 9311 1
+ 5 9420
= 9430 9431
spec 22 9293 1529
spec 9432 51 9433
subst 9340 9345 9342 9429 9434
subst 9340 9342 9332 9343 9435
refl 9336
law 9437
subst 9339 9335 9332 9436 9438
+ 9312 1
+ 5 9430
= 9440 9441
spec 22 9294 1529
spec 9442 51 9443
subst 9331 9336 9333 9439 9444
subst 9331 9333 9323 9334 9445
refl 9327
law 9447
subst 9330 9326 9323 9446 9448
+ 9313 1
+ 5 9440
= 9450 9451
spec 22 9295 1529
spec 9452 51 9453
subst 9322 9327 9324 9449 9454
subst 9322 9324 9297 9325 9455
refl 9318
law 9457
subst 9321 9317 9297 9456 9458
+ 9314 1
+ 51 9450
= 9460 9461
spec 7956 9296 7957
spec 9462 51 9463
subst 9316 9318 9298 9459 9464
s 9297
= 1 9315
+ 9297 0
s 9468
+ 9314 0
s 9470
= 9471 193
add0 9297
law 9473
refl 9469
law 9475
subst 9472 9468 9297 9474 9476
addS 9297 0
law 9478
subst 9316 9469 9466 9477 9479
refl 9307
law 9481
subst 9467 9307 9466 9480 9482
= 9304 193
= 9303 1
+ 1 9281
+ 1 9486
+ 51 9487
* 216 9488
+ 5 339
+ 5 9490
+ 51 9491
* 1123 9492
= 9493 1
+ 1 9292
+ 9488 9495
+ 5 9309
+ 9492 9497
= 9498 1
+ 9487 9495
+ 51 9500
+ 9491 9497
+ 51 9502
= 9503 216
= 9502 1
+ 9486 9495
+ 1 9506
+ 9490 9497
+ 5 9508
= 9509 8
= 9508 1
+ 9281 9495
+ 1 9512
+ 339 9497
+ 5 9514
= 9515 8
+ 339 8
+ 5 9353
= 9517 9518
spec 9360 1 9361
spec 9519 9292 9520
refl 9513
law 9522
subst 9516 9512 9294 9521 9523
+ 9490 1
= 9525 9518
spec 22 9281 1529
spec 9526 9495 9527
subst 9511 9513 9295 9524 9528
refl 9507
law 9530
subst 9510 9506 9295 9529 9531
+ 9491 1
+ 5 9525
= 9533 9534
spec 22 9486 1529
spec 9535 9495 9536
subst 9505 9507 9296 9532 9537
refl 9501
law 9539
subst 9504 9500 9296 9538 9540
+ 9492 1
+ 51 9533
= 9542 9543
spec 7956 9487 7957
spec 9544 9495 9545
subst 9499 9501 9297 9541 9546
* 51 9488
* 1 9488
+ 9548 9549
* 51 9492
* 5 9492
+ 9551 9552
= 9553 1
+ 9488 9549
+ 9492 9552
= 9556 9542
= 9552 1
* 1 9487
+ 52 9559
* 5 9491
+ 5965 9561
= 9562 1
+ 1 9559
+ 5 9561
= 9565 8
= 9561 1
* 1 9486
+ 9281 9568
* 5 9490
+ 339 9570
= 9571 9353
* 5 8
+ 339 59
= 9573 9574
spec 73 1 6019
spec 9575 9281 9576
refl 9569
law 9578
subst 9572 9568 9291 9577 9579
spec 9575 9486 9576
subst 9567 9569 9292 9580 9581
refl 9564
law 9583
subst 9566 9559 9292 9582 9584
+ 1 9561
= 9562 9586
refl 9560
law 9588
subst 9587 52 1 6027 9589
subst 9563 9564 9495 9585 9590
spec 6034 9487 6035
subst 9558 9560 9495 9591 9592
refl 9555
law 9594
subst 9557 9549 9495 9593 9595
+ 1 9552
= 9553 9597
= 9551 1
* 51 9487
+ 8081 9600
* 51 9491
+ 8081 9602
= 9603 1
+ 51 9600
+ 51 9602
= 9606 216
= 9602 1
* 51 9486
+ 55 9609
* 51 9490
+ 717 9611
= 9612 1
+ 1 9609
+ 5 9611
= 9615 8
= 9611 1
* 51 9281
+ 55 9618
* 51 339
+ 717 9620
= 9621 1
+ 1 9618
+ 5 9620
= 9624 8
spec 56 9281 1062
refl 9623
law 9627
subst 9625 9618 9281 9626 9628
+ 1 9620
= 9621 9630
refl 9619
law 9632
subst 9631 55 1 6520 9633
subst 9622 9623 9486 9629 9634
spec 7399 1 7400
spec 7398 9281 9636
subst 9617 9619 9486 9635 9637
refl 9614
law 9639
subst 9616 9609 9486 9638 9640
+ 1 9611
= 9612 9642
refl 9610
law 9644
subst 9643 55 1 6520 9645
subst 9613 9614 9487 9641 9646
spec 7398 9486 9636
subst 9608 9610 9487 9647 9648
refl 9605
law 9650
subst 9607 9600 9487 9649 9651
+ 1 9602
= 9603 9653
refl 9601
law 9655
subst 9654 8081 51 8096 9656
subst 9604 9605 9488 9652 9657
spec 8103 9487 8104
subst 9599 9601 9488 9658 9659
refl 9550
law 9661
subst 9598 9548 9488 9660 9662
subst 9554 9555 9496 9596 9663
spec 6129 1 6130
spec 6128 9488 9665
subst 9494 9550 9496 9664 9666
subst 9494 9496 9297 9547 9667
* 216 9299
* 1123 9302
= 9670 6126
= 9302 1
* 216 216
* 1123 1123
= 9674 1
+ 216 9486
spec 7955 9486 8526
* 1 216
+ 8101 9678
* 51 1123
* 5 1123
+ 9680 9681
= 9682 1
+ 216 9678
+ 1123 9681
= 9685 7954
= 9681 1
+ 52 9281
+ 5965 339
+ 1 339
= 9689 9690
refl 9688
law 9692
subst 9691 52 1 6027 9693
spec 6034 1 6035
subst 9687 9688 9486 9694 9695
refl 9684
law 9697
subst 9686 9678 9486 9696 9698
+ 1 9681
= 9682 9700
= 9680 1
+ 8081 717
= 9703 1
+ 51 55
+ 51 717
= 9706 216
refl 9705
law 9708
subst 9707 55 1 6520 9709
+ 1 717
= 9703 9711
refl 8102
law 9713
subst 9712 8081 51 8096 9714
subst 9704 9705 216 9710 9715
spec 8103 1 8104
subst 9702 8102 216 9716 9717
refl 9679
law 9719
subst 9701 8101 216 9718 9720
subst 9683 9684 9676 9699 9721
spec 6128 216 9665
subst 9675 9679 9676 9722 9723
subst 9675 9676 9488 9677 9724
* 216 193
* 1123 6
= 9727 6126
refl 9726
law 9729
subst 9728 193 216 8530 9730
* 1 6
= 9302 9732
refl 9299
law 9734
subst 9733 193 216 8530 9735
subst 9672 9726 9673 9731 9736
subst 9672 9673 9488 9725 9737
refl 9669
law 9739
subst 9671 9299 9488 9738 9740
* 1 9302
= 9303 9742
refl 9300
law 9744
subst 9743 193 216 8530 9745
subst 9485 9669 9489 9741 9746
subst 9485 9489 9297 9668 9747
refl 9301
law 9749
subst 9484 9300 9297 9748 9750
subst 9306 9466 9307 9483 9751
subst 9306 9307 9298 9465 9752
subst 9305 9301 9298 9753 9750
+ 51 216
+ 51 9486
* 9755 9756
+ 51 1123
+ 51 9490
* 9758 9759
= 9760 1
+ 1 9495
+ 51 9762
+ 9756 9763
+ 5 9497
+ 51 9765
+ 9759 9766
= 9767 1
+ 9486 9763
+ 51 9769
+ 9490 9766
+ 51 9771
= 9772 216
= 9771 1
+ 9281 9763
+ 1 9775
+ 339 9766
+ 5 9777
= 9778 8
= 9777 1
+ 9281 9762
+ 51 9781
+ 339 9765
+ 51 9783
= 9784 216
= 9783 1
spec 9519 9495 9520
subst 9786 9513 9295 9524 9787
refl 9782
law 9789
subst 9785 9781 9295 9788 9790
spec 9355 9762 9362
subst 9780 9782 9323 9791 9792
refl 9776
law 9794
subst 9779 9775 9323 9793 9795
spec 9526 9763 9527
subst 9774 9776 9324 9796 9797
subst 9774 9324 9297 9325 9798
refl 9770
law 9800
subst 9773 9769 9297 9799 9801
+ 9759 1
+ 51 9525
= 9803 9804
spec 7956 9486 7957
spec 9805 9763 9806
subst 9768 9770 9298 9802 9807
* 51 9756
* 216 9756
+ 9809 9810
* 51 9759
* 1123 9759
+ 9812 9813
= 9814 1
+ 9756 9810
+ 9759 9813
= 9817 9803
= 9813 1
+ 1 9291
+ 9756 9820
+ 5 9308
+ 9759 9822
= 9823 1
+ 9486 9820
+ 51 9825
+ 9490 9822
+ 51 9827
= 9828 216
= 9827 1
+ 9281 9820
+ 1 9831
+ 339 9822
+ 5 9833
= 9834 8
spec 9519 9291 9520
refl 9832
law 9837
subst 9835 9831 9495 9836 9838
spec 9526 9820 9527
subst 9830 9832 9762 9839 9840
refl 9826
law 9842
subst 9829 9825 9762 9841 9843
spec 9805 9820 9806
subst 9824 9826 9763 9844 9845
* 1 9756
+ 9809 9847
* 5 9759
+ 9812 9849
= 9850 1
+ 9756 9847
+ 9759 9849
= 9853 9803
= 9849 1
+ 52 9568
+ 5965 9570
= 9857 1
+ 1 9568
+ 5 9570
= 9860 8
refl 9859
law 9862
subst 9861 9568 9291 9577 9863
+ 1 9570
= 9857 9865
refl 9856
law 9867
subst 9866 52 1 6027 9868
subst 9858 9859 9820 9864 9869
spec 6034 9486 6035
subst 9855 9856 9820 9870 9871
refl 9852
law 9873
subst 9854 9847 9820 9872 9874
+ 1 9849
= 9850 9876
= 9812 1
+ 8081 9609
+ 8081 9611
= 9880 1
+ 51 9609
+ 51 9611
= 9883 216
refl 9882
law 9885
subst 9884 9609 9486 9638 9886
= 9880 9642
refl 9879
law 9889
subst 9888 8081 51 8096 9890
subst 9881 9882 9756 9887 9891
spec 8103 9486 8104
subst 9878 9879 9756 9892 9893
refl 9848
law 9895
subst 9877 9809 9756 9894 9896
subst 9851 9852 9821 9875 9897
spec 6128 9756 9665
subst 9819 9848 9821 9898 9899
subst 9819 9821 9763 9846 9900
refl 9816
law 9902
subst 9818 9810 9763 9901 9903
+ 1 9813
= 9814 9905
refl 9811
law 9907
subst 9906 9809 9756 9894 9908
subst 9815 9816 9764 9904 9909
* 9758 1
+ 55 6126
= 9911 9912
spec 6129 216 6130
spec 9913 9756 9914
subst 9761 9811 9764 9910 9915
subst 9761 9764 9298 9808 9916
* 193 1
s 9918
* 9755 9919
* 9758 9288
= 9921 9911
= 9288 1
+ 9486 51
+ 9490 51
= 9925 1
+ 51 9281
+ 1 9927
spec 1515 9281 1517
+ 9281 51
+ 1 9930
+ 339 51
+ 5 9932
= 9933 8
= 9353 9690
spec 15 9281 1062
spec 9935 51 9936
refl 9931
law 9938
subst 9934 9930 9927 9937 9939
spec 9526 51 9527
subst 9926 9931 9928 9940 9941
subst 9926 9928 9756 9929 9942
s 9486
= 1 9925
+ 9486 0
s 9946
+ 9490 0
s 9948
= 9949 193
add0 9486
law 9951
refl 9947
law 9953
subst 9950 9946 9486 9952 9954
addS 9486 0
law 9956
subst 9926 9947 9944 9955 9957
refl 9924
law 9959
subst 9945 9924 9944 9958 9960
= 9288 193
= 9287 1
* 216 1
* 1123 5
= 9965 1
+ 55 9281
+ 717 339
= 9968 9690
refl 9967
law 9970
subst 9969 55 1 6520 9971
spec 6128 1 9665
subst 9966 9967 9486 9972 9973
= 9287 64
refl 9918
law 9976
subst 9975 193 216 8530 9977
subst 9963 9964 9486 9974 9978
refl 9919
law 9980
subst 9962 9918 9486 9979 9981
subst 9923 9944 9924 9961 9982
subst 9923 9924 9756 9943 9983
refl 9920
law 9985
subst 9922 9919 9756 9984 9986
* 1 9288
= 9289 9988
s 193
= 9286 1
+ 216 51
+ 1123 51
= 9993 1
+ 51 1478
+ 51 1151
= 9996 216
refl 9995
law 9998
subst 9997 1478 216 1480 9999
spec 7955 51 8526
subst 9994 9995 9755 10000 10001
s 216
= 1 9993
+ 216 0
s 10005
+ 1123 0
s 10007
= 10008 193
add0 216
law 10010
refl 10006
law 10012
subst 10009 10005 216 10011 10013
addS 216 0
law 10015
subst 9994 10006 10003 10014 10016
refl 9992
law 10018
subst 10004 9992 10003 10017 10019
= 9286 193
refl 9990
law 10022
subst 10021 193 216 8530 10023
subst 9991 10003 9992 10020 10024
subst 9991 9992 9755 10002 10025
* 9990 9919
refl 10027
law 10028
subst 9989 9990 9755 10026 10029
subst 9290 9920 9757 9987 10030
subst 9290 9757 9298 9917 10031
subst 9290 9298 9301 9754 10032
subst 9284 193 5 9285 10033
mp 9277 9278 10034
intro 10035
mp 9274 1062 10036
intro 10037
gen 10038
mp 196 9267 10039
intro 10040
dne 10041
intro 10042
gen 10043
mp 347 9265 10044
intro 10045
spec 198 1 1062
= 0 1
imp 10048 89
imp 229 10049
spec 189 0 1062
spec 10050 1 10051
mp 229 10052 1062
subst 987 1 0 1062 1114
mp 10048 10053 10054
intro 10055
mp 192 10047 10056
intro 10057
gen 10058
mp 338 10046 10059
intro 10060
imp 316 89
all 10062
= 4517 17
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 616 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
* 193 5
spec 300 10074 1062
spec 10073 17 10075
imp 624 89
all 10077
imp 10078 89
spec 10077 1 1062
imp 4524 624
* 381 1
+ 10082 5
= 10083 512
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 3387 10088
imp 10089 89
imp 10090 3801
all 10091
= 309 519
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 307 10097
imp 10098 89
= 519 318
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 307 10104
imp 10105 89
imp 10099 10106
all 10107
all 10108
spec 329 112 1062
spec 10109 17 10110
spec 10092 5 10111
spec 10081 1 10112
mp 316 10113 1062
mp 325 10080 10114
intro 10115
mp 10079 1062 10116
intro 10117
gen 10118
mp 10063 10076 10119
intro 10120
dne 10121
gen 10122
gen 10123
gen 10124
mp 336 10061 10125
intro 10126
mp 315 1062 4663
intro 10128
dne 10129
mp 307 1062 10130
mp 313 1062 1062
intro 10132
intro 10133
mp 315 1062 10134
intro 10135
dne 10136
spec 464 1 1062
= 1 4676
subst 10139 309 127 1062 4684
subst 1298 309 318 4685 10140
mp 319 10138 10141
intro 10142
mp 466 1062 10143
intro 10144
gen 10145
mp 312 10137 10146
intro 10147
dne 10148
mp 322 10131 10149
intro 10150
intro 10151
gen 10152
gen 10153
gen 10154
gen 10155
mp 330 10127 10156
intro 10157
= 289 168
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 287 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 299 10168
all 10169
= 7 168
imp 10171 89
all 10172
imp 10173 89
+ 9268 5
= 10175 0
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10174 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
ind 299
+ 58 0
= 10187 0
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 220 10192
imp 10193 89
spec 10183 0 1062
mp 220 1062 8486
* 193 0
+ 10197 0
= 10198 0
spec 10189 0 1062
* 6 0
+ 10201 0
= 10202 1
mul0 193
law 10204
add0 10197
law 10206
subst 10203 10197 0 10205 10207
mp 10199 10200 10208
intro 10209
mp 10191 10196 10210
intro 10211
mp 10194 10195 10212
intro 10213
mp 10185 10186 10214
+ 571 5
= 10216 283
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 7583 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
mp 293 1062 1062
intro 10227
intro 10228
mp 295 1062 10229
intro 10230
dne 10231
+ 4724 5
= 10233 561
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 827 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
= 6 283
imp 10244 89
s 168
+ 10246 1
= 10247 561
imp 10248 89
all 10249
imp 10250 89
+ 571 168
= 10252 283
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
spec 10241 6 1062
imp 8518 89
+ 763 1
= 10262 5
imp 10263 89
all 10264
imp 10265 89
imp 10261 10266
imp 2802 10267
spec 210 6 1062
spec 10268 283 10269
mp 3769 10270 1062
mp 10245 10271 1062
mp 10251 1062 10272
+ 288 6
= 10274 168
spec 10254 1 1062
+ 568 168
= 10277 1
s 289
s 4707
= 10280 193
refl 10279
law 10282
subst 10281 289 17 1062 10283
addS 288 5
law 10285
subst 10278 10279 168 10284 10286
mp 10275 10276 10287
intro 10288
mp 10256 10273 10289
intro 10290
mp 10259 10260 10291
intro 10292
mp 10243 1062 10293
intro 10294
+ 571 0
= 10296 283
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 5483 10301
imp 10302 89
spec 10241 0 1062
spec 220 112 1062
mp 5483 1062 10305
* 283 193
+ 10307 0
= 10308 168
spec 10298 193 1062
+ 5152 0
= 10311 1
+ 288 283
= 4992 1
+ 64 1
+ 64 168
= 10315 10316
= 1 168
refl 6
law 10319
subst 10318 6 283 1062 10320
subst 1938 283 6 10321 1261
+ 58 6
refl 10323
law 10324
subst 10317 6 283 10322 10325
subst 10314 10274 168 10287 10326
mulS 283 1
law 10328
add0 10307
law 10330
subst 10312 10307 10313 10329 10331
subst 10312 10313 168 10327 10332
mp 10309 10310 10333
intro 10334
mp 10300 10306 10335
intro 10336
mp 10303 10304 10337
intro 10338
mp 10243 1062 10339
intro 10340
mp 10245 10295 10341
intro 10342
dne 10343
mp 10243 1062 10344
intro 10345
gen 10346
mp 292 10232 10347
intro 10348
dne 10349
intro 10350
mp 295 1062 4882
intro 10352
dne 10353
mp 287 10351 10354
mp 10226 1062 10355
intro 10356
gen 10357
mp 298 1062 10358
intro 10359
dne 10360
intro 10361
gen 10362
mp 10170 10215 10363
gen 10364
mp 301 10158 10365
intro 10366
= 8 283
imp 10368 89
all 10369
imp 10370 89
imp 10371 268
imp 229 10372
all 10373
imp 10374 272
imp 10375 89
imp 10376 89
imp 229 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 280 10382
all 10383
= 8 0
imp 10385 89
all 10386
imp 10387 89
imp 10388 268
imp 229 10389
all 10390
imp 10391 200
imp 10392 89
imp 10393 89
imp 229 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
ind 280
= 59 168
imp 10401 89
all 10402
imp 10403 89
imp 10388 10404
imp 229 10405
all 10406
imp 102 89
imp 10407 10408
imp 10409 89
imp 10410 89
imp 220 10411
imp 10412 89
spec 10397 193 1062
= 216 0
imp 10415 89
all 10416
imp 10417 89
spec 181 0 1062
spec 1988 1 1989
spec 1987 0 10420
mp 229 10421 1062
mp 10388 10422 1062
mp 10418 10419 10423
intro 10424
dne 10425
intro 10426
intro 10427
gen 10428
mp 10407 1062 10429
mp 102 10430 4499
intro 10431
mp 10410 10196 10432
intro 10433
mp 10413 10414 10434
intro 10435
mp 10399 10400 10436
= 8 561
imp 10438 89
all 10439
imp 10440 89
imp 10441 268
imp 229 10442
all 10443
imp 635 89
imp 10444 10445
imp 10446 89
imp 10447 89
imp 229 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
* 5 168
= 216 10454
imp 10455 89
all 10456
imp 10457 89
* 17 283
= 59 10459
imp 10460 89
all 10461
imp 10462 89
imp 10371 10463
imp 229 10464
all 10465
= 113 10454
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10466 10471
imp 10472 89
imp 10473 89
imp 10458 10474
imp 10475 89
spec 10451 9732 1062
= 216 168
imp 10478 89
all 10479
imp 10480 89
spec 236 1 1062
spec 235 6 10482
mp 229 10483 1062
spec 220 5 1062
mp 10481 10484 10485
mp 10458 1062 10486
imp 10318 89
= 70 112
imp 10489 89
all 10490
imp 10491 89
= 70 148
imp 10493 89
all 10494
imp 10495 89
imp 10492 10496
spec 249 1 1062
spec 248 5 10498
spec 10497 168 10499
imp 363 416
imp 229 10501
spec 10502 1 1062
mp 229 10503 1062
spec 251 17 7784
spec 209 168 5258
mp 10371 10506 1062
mp 10488 10507 1062
mp 287 10505 10508
mp 264 10504 10509
mp 268 10500 10510
mp 10463 1062 10511
intro 10512
= 64 10454
spec 10461 5 1062
= 7909 10459
subst 987 1 168 1062 1114
* 1 283
= 288 10518
spec 66 168 1062
spec 10519 5 10520
subst 10516 168 1 10517 10521
mp 10514 10515 10522
intro 10523
mp 10463 1062 10524
intro 10525
mp 10488 10513 10526
intro 10527
dne 10528
intro 10529
intro 10530
gen 10531
mp 10466 1062 10532
= 8 10454
imp 10534 89
all 10535
imp 10536 89
spec 3533 1 3534
spec 5423 9732 10538
mp 121 10539 1062
spec 259 1 1062
spec 258 6 10541
mp 10481 10542 10485
mp 10537 10540 10543
mp 10470 10533 10544
intro 10545
mp 10473 10487 10546
intro 10547
mp 10476 10477 10548
intro 10549
intro 10550
mp 121 1062 1062
intro 10552
intro 10553
mp 273 1062 10554
intro 10555
dne 10556
mp 121 10551 10557
intro 10558
mp 271 1062 1062
intro 10560
intro 10561
mp 273 1062 10562
intro 10563
dne 10564
mp 271 10559 10565
intro 10566
mp 274 1062 1062
intro 10568
intro 10569
mp 276 1062 10570
intro 10571
dne 10572
mp 274 10567 10573
intro 10574
mp 276 1062 3726
intro 10576
dne 10577
mp 229 10575 10578
intro 10579
mp 277 10580 1062
mp 10453 1062 10581
intro 10582
gen 10583
mp 279 1062 10584
intro 10585
dne 10586
intro 10587
gen 10588
mp 10384 10437 10589
gen 10590
mp 282 10367 10591
intro 10592
+ 5968 1
= 10594 69
imp 10595 89
all 10596
imp 10597 89
= 25 5968
imp 10599 89
all 10600
imp 10601 89
= 113 6803
imp 10603 89
all 10604
imp 10605 89
+ 6803 1
= 10607 5
imp 10608 89
all 10609
imp 10610 89
imp 10611 121
imp 10606 10612
spec 5424 5965 5425
spec 10613 59 10614
= 5 5965
spec 5265 5965 5266
= 1 5968
refl 5965
law 10619
subst 10618 5965 5 5991 10620
mp 10616 10617 10621
mp 10602 10615 10622
= 10607 148
imp 10624 89
all 10625
imp 10626 89
imp 229 10627
imp 7609 10628
= 147 6814
imp 10630 89
all 10631
imp 10632 89
imp 108 10633
imp 5475 10634
all 10635
= 1017 112
imp 10637 89
all 10638
imp 10639 89
* 364 17
+ 10641 1
= 10642 148
imp 10643 89
all 10644
imp 10645 89
imp 108 10646
imp 10640 10647
all 10648
all 10649
spec 157 5 1062
spec 10650 5 10651
spec 10636 51 10652
spec 10629 1 10653
mp 3761 10654 3763
mp 229 10655 1062
mp 10598 10623 10656
intro 10657
gen 10658
gen 10659
mp 260 10593 10660
intro 10661
+ 1155 1
= 10663 1151
imp 10664 89
all 10665
imp 10666 89
= 6682 18
imp 10668 89
all 10669
imp 10670 89
imp 10671 5421
all 10672
spec 166 5 1062
spec 10673 1 10674
spec 164 51 10675
= 169 1151
imp 10677 89
all 10678
imp 10679 89
= 10663 168
imp 10681 89
all 10682
imp 10683 89
+ 1934 1
= 10685 283
imp 10686 89
all 10687
imp 10688 89
= 10685 5
imp 10690 89
all 10691
imp 10692 89
imp 2802 10693
imp 10689 10694
+ 1935 1
= 10696 17
imp 10697 89
all 10698
imp 10699 89
= 10696 5
imp 10701 89
all 10702
imp 10703 89
imp 108 10704
imp 10700 10705
all 10706
spec 125 1151 1062
spec 10707 6 10708
spec 10695 1478 10709
= 1151 6
imp 1157 10693
spec 110 1151 1062
spec 10712 6 10713
subst 10318 6 1123 8519 10320
subst 1157 1123 6 10715 1154
mp 10711 10714 10716
mp 10684 10710 10717
= 7 1151
imp 10719 89
all 10720
imp 10721 89
= 665 168
imp 10723 89
all 10724
imp 10725 89
imp 186 2802
imp 10726 10727
spec 3835 193 3836
spec 10728 1478 10729
mp 173 10730 1062
= 193 1478
imp 8529 186
spec 110 193 1062
spec 10733 1478 10734
subst 1481 1478 216 1480 1495
subst 8529 216 1478 10736 8530
mp 10732 10735 10737
mp 10722 10731 10738
mp 10680 10718 10739
mp 10667 10676 10740
intro 10741
gen 10742
gen 10743
mp 253 10662 10744
intro 10745
= 6461 348
imp 10747 89
all 10748
imp 10749 89
* 112 64
= 10751 69
spec 10748 64 1062
* 127 6614
= 10754 1
* 238 5
* 6814 17
= 10757 7909
refl 10756
law 10759
subst 10758 238 17 1062 10760
= 1 10757
spec 7303 1 7304
spec 6849 5 10763
subst 10762 10756 10751 10764 10760
subst 10755 10756 69 10761 10765
mp 10752 10753 10766
intro 10767
mp 10750 1062 10768
intro 10769
gen 10770
mp 241 1062 10771
intro 10772
dne 10773
intro 10774
gen 10775
gen 10776
gen 10777
mp 250 10746 10778
intro 10779
+ 8081 1
= 10781 69
imp 10782 89
all 10783
imp 10784 89
= 216 8081
imp 10786 89
all 10787
imp 10788 89
= 10781 5
imp 10790 89
all 10791
imp 10792 89
imp 10793 229
imp 10789 10794
spec 1988 8081 1989
spec 10795 59 10796
= 51 8081
spec 1994 8081 1995
= 1 8081
refl 8081
law 10801
subst 10800 8081 51 8096 10802
mp 10798 10799 10803
mp 10789 10797 10804
= 10781 148
imp 10806 89
all 10807
imp 10808 89
imp 229 10809
imp 493 10810
= 5494 6814
imp 10812 89
all 10813
imp 10814 89
imp 108 10815
imp 359 10816
all 10817
spec 5509 5 5510
spec 10818 51 10819
spec 10811 1 10820
mp 225 10821 1062
mp 229 10822 1062
mp 10785 10805 10823
intro 10824
intro 10825
gen 10826
gen 10827
mp 237 10780 10828
intro 10829
imp 97 220
spec 175 0 1062
spec 10831 1 10832
mp 97 10833 7565
gen 10834
mp 221 10830 10835
intro 10836
spec 3835 1 3836
spec 2804 5 10838
spec 4228 1 4229
mp 108 10840 1062
mp 187 10841 1062
mp 186 10839 10842
mp 204 10843 1062
mp 3817 3818 10844
intro 10845
dne 10846
intro 10847
intro 10848
gen 10849
gen 10850
mp 215 10837 10851
intro 10852
mp 192 10047 1062
spec 954 1 1062
+ 561 5
= 10856 1
= 1 133
refl 135
law 10859
subst 10858 135 17 1062 10860
subst 5787 17 135 10861 5794
= 10856 128
+ 51 1074
+ 112 193
+ 127 6
= 1 10866
= 10866 1
+ 112 216
+ 127 1123
= 10870 1
+ 51 113
+ 51 1932
= 10873 216
spec 1939 1 1940
refl 10872
law 10876
subst 10874 113 1074 10875 10877
+ 127 216
+ 51 128
= 10879 10880
spec 6366 51 6367
spec 10881 1 10882
subst 10871 10872 10864 10878 10883
= 10866 128
refl 10865
law 10886
subst 10885 193 216 8530 10887
subst 10868 10869 10864 10884 10888
subst 10867 10865 10864 10889 10887
+ 1937 1
+ 6107 5
= 10892 1
+ 6107 1
= 10894 10880
spec 7956 112 7957
spec 10895 1 10896
subst 10893 10872 10864 10878 10897
= 10856 13
refl 665
law 10900
subst 10899 283 1937 1959 10901
subst 10857 10891 10864 10898 10902
subst 10857 10864 10865 10890 10903
subst 10863 193 5 9285 10904
subst 10857 135 17 10862 10905
mp 2795 10855 10906
intro 10907
mp 956 1062 10908
intro 10909
gen 10910
mp 196 10854 10911
intro 10912
dne 10913
mp 2798 1062 10914
intro 10915
= 112 113
= 1 1943
refl 1100
law 10919
subst 10918 1100 17 8902 10920
subst 10917 0 1 10054 10921
subst 1930 25 5 1062 10922
mp 37 1062 10923
intro 10924
dne 10925
mp 2798 1062 10926
intro 10927
mp 192 10916 10928
intro 10929
dne 10930
mp 2798 1062 10931
intro 10932
gen 10933
mp 107 1062 10934
intro 10935
dne 10936
intro 10937
intro 10938
gen 10939
gen 10940
mp 211 10853 10941
intro 10942
imp 186 89
= 8 168
imp 10945 89
all 10946
imp 10947 89
imp 10944 10948
all 10949
imp 206 10950
all 10951
imp 97 89
imp 10953 10388
all 10954
ind 206
mp 97 1062 7565
intro 10957
dne 10958
intro 10959
gen 10960
mp 10955 10956 10961
= 25 283
imp 10963 89
all 10964
imp 10965 89
spec 175 1 1062
spec 174 17 10967
imp 10445 363
spec 10969 1 1062
= 562 6
imp 10971 89
all 10972
imp 10973 89
imp 635 10974
spec 175 17 1062
spec 10975 1 10976
mp 121 10977 1062
subst 3832 193 5 9285 10978
mp 2798 1062 10979
intro 10980
mp 272 10970 10981
mp 264 10968 10982
subst 10441 193 5 9285 10983
mp 10966 1062 10984
intro 10985
gen 10986
mp 196 10854 10987
intro 10988
dne 10989
mp 10948 1062 10990
intro 10991
spec 97 6 1062
subst 10371 0 1 10054 10993
mp 10948 1062 10994
intro 10995
mp 192 10992 10996
intro 10997
dne 10998
intro 10999
gen 11000
intro 11001
gen 11002
mp 10952 10962 11003
mp 207 10943 11004
intro 11005
= 193 0
imp 11007 89
= 6 193
imp 11009 89
all 11010
imp 11011 89
imp 11008 11012
imp 198 11013
all 11014
= 0 0
imp 11016 89
= 0 193
imp 11018 89
all 11019
imp 11020 89
imp 11017 11021
ind 198
refl 0
law 11024
mp 11016 1062 11025
intro 11026
dne 11027
intro 11028
mp 11022 11023 11029
= 193 193
spec 11010 1 1062
refl 193
law 11033
mp 11031 11032 11034
intro 11035
intro 11036
intro 11037
gen 11038
mp 11015 11030 11039
mp 199 11006 11040
intro 11041
mp 186 10839 1062
spec 110 1 1062
spec 109 5 11044
subst 1437 5 1 1062 1446
mp 987 11045 11046
mp 204 11043 11047
mp 3817 3818 11048
intro 11049
intro 11050
gen 11051
gen 11052
mp 190 11042 11053
intro 11054
nz 1
law 11056
+ 5 193
= 11058 1097
+ 1 6
= 11060 1483
= 6 0
imp 11061 11062
+ 1 168
= 11064 13
= 168 5
imp 11065 11066
all 11067
spec 46 193 1062
spec 11068 0 11069
spec 11063 5 11070
+ 17 6
= 11072 1
= 1 1100
refl 1097
law 11075
subst 11074 1097 5 1160 11076
subst 8504 5 1097 11077 1062
+ 17 1123
= 11079 1
spec 1183 1 1189
subst 11080 1514 8501 8511 11081
= 11072 25
refl 11058
law 11084
subst 11083 193 216 8530 11085
subst 11073 1513 8501 11082 11086
subst 11073 8501 7 8524 11087
subst 11073 7 1097 11078 11088
mp 11059 11071 11089
mp 11007 11057 11090
mp 89 1062 11091
intro 11092
gen 11093
mp 179 1062 11094
intro 11095
dne 11096
intro 11097
gen 11098
mp 182 11055 11099
intro 11100
spec 10724 1 1062
= 2226 193
= 1 135
refl 25
law 11105
subst 11104 25 5 1062 11106
subst 1437 5 25 11107 1446
= 2226 1
+ 51 42
= 1 2227
= 2227 1
+ 42 51
+ 5 112
+ 11114 51
= 11115 1
+ 1 1125
spec 1515 17 1517
+ 1 1155
+ 5 1934
= 11120 8
refl 11119
law 11122
subst 11121 1155 1125 8897 11123
+ 11114 1
= 11125 1185
spec 22 17 1529
spec 11126 51 11127
subst 11116 11119 11117 11124 11128
subst 11116 11117 11110 11118 11129
s 42
= 1 11115
+ 42 0
s 11133
+ 11114 0
s 11135
= 11136 193
add0 42
law 11138
refl 11134
law 11140
subst 11137 11133 42 11139 11141
addS 42 0
law 11143
subst 11116 11134 11131 11142 11144
refl 11113
law 11146
subst 11132 11113 11131 11145 11147
= 2227 193
spec 3540 1 3541
refl 1103
law 11151
subst 11149 25 42 11150 11152
subst 11112 11131 11113 11148 11153
subst 11112 11113 11110 11130 11154
subst 11111 1103 11110 11155 11152
+ 1937 5
= 11157 1
+ 51 135
= 11159 216
refl 1182
law 11161
subst 11160 25 42 11150 11162
= 10891 10872
spec 7956 17 7957
spec 11164 1 11165
subst 11158 1182 11110 11163 11166
= 2226 13
refl 169
law 11169
subst 11168 168 1125 8912 11170
subst 11109 8512 11110 11167 11171
subst 11109 11110 1103 11156 11172
subst 11103 25 5 11108 11173
mp 170 11102 11174
intro 11175
mp 10726 1062 11176
intro 11177
gen 11178
mp 107 1062 11179
intro 11180
dne 11181
intro 11182
gen 11183
gen 11184
mp 176 11101 11185
intro 11186
spec 130 1 1062
+ 113 5
= 11189 18
= 6682 113
= 1932 112
imp 11191 11192
= 3169 8
= 1071 5
imp 11194 11195
all 11196
spec 40 113 1062
spec 11197 17 11198
spec 11193 5 11199
+ 1932 17
= 11201 1
+ 1 11114
+ 133 5
= 1 11204
= 11204 1
+ 17 127
+ 11207 5
= 11208 1
+ 5 1074
spec 32 112 6225
+ 17 1932
= 11212 25
refl 1185
law 11214
subst 11213 113 1074 10875 11215
+ 11207 1
+ 17 128
= 11217 11218
spec 1204 112 1205
spec 11219 1 11220
subst 11209 1185 11210 11216 11221
subst 11209 11210 11203 11211 11222
= 11204 13
spec 1939 5 1940
refl 159
law 11226
subst 11224 135 11114 11225 11227
subst 11206 11125 11203 11223 11228
subst 11205 159 11203 11229 11227
+ 1074 5
+ 5 127
+ 11232 17
= 11233 1
+ 1 135
+ 5 133
= 11236 8
refl 11235
law 11238
subst 11237 135 11114 11225 11239
+ 11232 1
= 11241 6375
spec 22 112 1529
spec 11242 5 11243
subst 11234 11235 11203 11240 11244
= 11201 42
refl 11189
law 11247
subst 11246 113 1074 10875 11248
subst 11202 11231 11203 11245 11249
subst 11202 11203 159 11230 11250
subst 11202 159 18 1062 11251
mp 11190 11200 11252
mp 114 11188 11253
intro 11254
mp 132 1062 11255
intro 11256
gen 11257
mp 162 1062 11258
intro 11259
dne 11260
intro 11261
gen 11262
gen 11263
gen 11264
mp 167 11187 11265
intro 11266
* 364 112
+ 11268 1
= 11269 146
imp 11270 89
all 11271
imp 11272 89
* 512 127
+ 11274 1
= 11275 11268
imp 11276 89
all 11277
imp 11278 89
+ 6590 6461
+ 11268 11280
= 11281 146
spec 11277 11280 1062
+ 6615 64
+ 11274 11284
= 11285 7087
subst 1237 475 127 1062 1246
subst 1378 127 475 11287 1380
* 748 5
+ 6615 11289
+ 11274 11290
* 748 1
= 11291 11292
= 1 1932
subst 11294 113 17 1062 2094
subst 5787 17 113 11295 5794
= 11291 1
+ 6590 6730
+ 5800 11298
+ 64 11299
* 475 113
* 748 1932
= 1 11302
= 11302 1
* 1119 1074
* 1176 11232
= 11306 1
+ 64 6590
+ 5800 6730
+ 11308 11309
+ 6614 6615
* 127 512
+ 5819 11312
+ 11311 11313
= 11314 1
+ 6590 11309
+ 64 11316
+ 6615 11313
+ 6614 11318
= 11319 6633
+ 6615 5846
+ 5819 7941
= 11321 11322
spec 8956 5800 8957
spec 11323 6730 11324
refl 11317
law 11326
subst 11320 11316 11299 11325 11327
+ 11311 1
+ 6614 7941
= 11329 11330
spec 6750 6590 6751
spec 11331 11309 11332
subst 11315 11317 11300 11328 11333
* 5 1074
* 364 1074
+ 11335 11336
* 17 11232
* 512 11232
+ 11338 11339
= 11340 1
+ 11308 11336
+ 11311 11339
= 11343 11329
= 11339 1
+ 6123 11268
+ 6434 11274
= 11347 1
+ 5800 11268
+ 5819 11274
= 11350 5846
spec 6441 112 6442
refl 11349
law 11353
subst 11351 11268 6730 11352 11354
+ 1 11274
= 11347 11356
refl 11346
law 11358
subst 11357 6123 5800 6443 11359
subst 11348 11349 11309 11355 11360
* 512 8
+ 6434 6440
= 11362 11363
* 519 8
* 519 5
+ 11366 9100
= 11365 11367
all 11368
spec 74 364 1062
spec 11369 1 11370
spec 11364 112 11371
subst 11345 11346 11309 11361 11372
refl 11342
law 11374
subst 11344 11336 11309 11373 11375
+ 1 11339
= 11340 11377
= 11338 1
+ 59 6590
+ 69 6615
= 11381 8776
refl 11380
law 11383
subst 11382 59 64 8001 11384
spec 5982 1 5983
spec 72 112 11386
subst 11379 11380 11308 11385 11387
refl 11337
law 11389
subst 11378 11335 11308 11388 11390
subst 11341 11342 11310 11376 11391
* 1176 1
+ 70 6440
= 11393 11394
* 135 1
+ 238 59
= 11396 11397
all 11398
spec 80 5 1062
spec 11399 364 11400
spec 11395 1074 11401
subst 11307 11337 11310 11392 11402
subst 11307 11310 11300 11334 11403
* 1119 113
* 1176 1932
= 11406 11393
refl 11405
law 11408
subst 11407 113 1074 10875 11409
* 1 1932
= 11302 11411
refl 11301
law 11413
subst 11412 475 1119 1134 11414
subst 11304 11405 11305 11410 11415
subst 11304 11305 11300 11404 11416
subst 11303 11301 11300 11417 11414
+ 5800 6590
+ 64 11419
+ 6730 11420
+ 5819 6615
+ 6614 11422
+ 11312 11423
= 11424 1
+ 6730 11419
+ 64 11426
+ 11312 11422
+ 6614 11428
= 11429 6633
= 11428 1
+ 6730 6590
+ 5800 11432
+ 11312 6615
+ 5819 11434
= 11435 5846
+ 11312 1
+ 1 11312
= 11437 11438
spec 15 6730 1062
spec 11439 6590 11440
refl 11433
law 11442
subst 11436 11432 11298 11441 11443
+ 11312 5846
+ 5819 11437
= 11445 11446
* 364 519
+ 11448 8
+ 11448 1
+ 5 11450
= 11449 11451
all 11452
spec 34 6730 1062
spec 11453 5800 11454
spec 11447 6590 11455
subst 11431 11433 11299 11444 11456
refl 11427
law 11458
subst 11430 11426 11299 11457 11459
+ 11312 6633
+ 6614 11437
= 11461 11462
spec 11453 64 11454
spec 11463 11419 11464
subst 11425 11427 11300 11460 11465
* 475 1
+ 6590 11467
+ 6730 11468
+ 11312 11290
= 11470 11437
= 11290 1
+ 64 5800
+ 6590 11473
+ 6614 5819
+ 6615 11475
= 11476 1
+ 6590 5800
+ 64 11478
+ 6615 5819
+ 6614 11480
= 11481 6633
spec 8777 5800 8778
refl 11479
law 11484
subst 11482 11478 11419 11483 11485
+ 6615 6633
= 11487 11330
spec 8956 64 8957
spec 11488 5800 11489
subst 11477 11479 11420 11486 11490
= 11290 7941
= 11289 1
* 1119 1
* 1176 5
= 11495 1
+ 59 6123
+ 69 6434
= 11498 1
+ 64 6123
+ 6614 6434
= 11501 6633
refl 11500
law 11503
subst 11502 6123 5800 6443 11504
= 11498 6447
refl 11497
law 11507
subst 11506 59 64 8001 11508
subst 11499 11500 11473 11505 11509
spec 11395 1 11401
subst 11496 11497 11473 11510 11511
= 11289 64
refl 11467
law 11514
subst 11513 475 1119 1134 11515
subst 11493 11494 11473 11512 11516
refl 11468
law 11518
subst 11492 11467 11473 11517 11519
subst 11472 11474 11420 11491 11520
refl 11469
law 11522
subst 11471 11468 11420 11521 11523
+ 1 11290
= 11291 11525
+ 11268 11468
refl 11527
law 11528
subst 11526 11268 6730 11352 11529
subst 11297 11469 11421 11524 11530
subst 11297 11421 11300 11466 11531
subst 11297 11300 11301 11418 11532
subst 11293 113 17 11296 11533
subst 11286 475 127 11288 11534
mp 11282 11283 11535
intro 11536
mp 11279 1062 11537
intro 11538
gen 11539
mp 116 1062 11540
intro 11541
dne 11542
mp 11273 1062 11543
intro 11544
gen 11545
mp 131 1062 11546
intro 11547
dne 11548
intro 11549
intro 11550
gen 11551
gen 11552
gen 11553
gen 11554
mp 158 11267 11555
intro 11556
+ 1089 1
= 11558 133
imp 11559 89
all 11560
imp 11561 89
+ 2212 1
= 11563 1089
imp 11564 89
all 11565
imp 11566 89
+ 1089 8
= 11568 133
spec 11565 8 1062
+ 2212 18
= 11571 1074
+ 748 1
= 11571 11573
= 11571 1
+ 112 364
+ 5 11576
+ 1 11577
+ 475 113
+ 748 1932
= 1 11580
= 11580 1
+ 1119 1074
+ 1176 11232
= 11584 1
+ 1 11576
+ 5 11586
spec 32 11576 6225
+ 364 1074
+ 5 11589
+ 512 11232
+ 17 11591
= 11592 25
= 11591 1
+ 1 1089
+ 5 2212
= 11596 8
spec 1132 112 1133
refl 11595
law 11599
subst 11597 1089 11576 11598 11600
+ 512 8
+ 5 1000
= 11602 11603
spec 1144 1 1145
spec 11604 112 11605
subst 11594 11595 11586 11601 11606
refl 11590
law 11608
subst 11593 11589 11586 11607 11609
spec 1202 1074 1206
subst 11585 11590 11587 11610 11611
subst 11585 11587 11578 11588 11612
+ 1119 113
+ 1176 1932
= 11615 1200
refl 11614
law 11617
subst 11616 113 1074 10875 11618
+ 1 1932
= 11580 11620
refl 11579
law 11622
subst 11621 475 1119 1134 11623
subst 11582 11614 11583 11619 11624
subst 11582 11583 11578 11613 11625
subst 11581 11579 11578 11626 11623
+ 11576 13
+ 127 512
+ 11629 5923
= 11630 1
+ 1 1119
+ 112 11632
+ 5 1176
+ 127 11634
= 11635 1
+ 112 1119
+ 1 11637
+ 127 1176
+ 5 11639
= 11640 8
+ 127 25
= 11642 11218
spec 6366 5 6367
spec 11643 364 11644
refl 11638
law 11646
subst 11641 11637 11577 11645 11647
spec 6376 1119 6377
subst 11636 11638 11578 11648 11649
+ 364 13
+ 112 11651
+ 512 5923
+ 127 11653
= 11654 128
= 11653 1
+ 1 475
+ 5 748
= 11658 8
refl 11657
law 11660
subst 11659 475 1119 1134 11661
spec 11604 5 11605
subst 11656 11657 11632 11662 11663
refl 11652
law 11665
subst 11655 11651 11632 11664 11666
+ 11629 1
+ 127 1000
= 11668 11669
+ 475 1
= 11671 6363
all 11672
spec 23 112 1062
spec 11673 364 11674
spec 11670 13 11675
subst 11631 11652 11633 11667 11676
subst 11631 11633 11578 11650 11677
+ 11576 8
+ 11629 18
= 11680 11668
refl 11679
law 11682
subst 11681 8 13 6171 11683
+ 1 18
= 11571 11685
refl 11568
law 11687
subst 11686 1089 11576 11598 11688
subst 11575 11679 11628 11684 11689
subst 11575 11628 11578 11678 11690
subst 11575 11578 11579 11627 11691
subst 11574 113 17 11296 11692
subst 11572 475 127 11288 11693
mp 11569 11570 11694
intro 11695
mp 11567 1062 11696
intro 11697
gen 11698
mp 116 1062 11699
intro 11700
dne 11701
mp 11562 1062 11702
intro 11703
gen 11704
mp 131 1062 11705
intro 11706
dne 11707
intro 11708
intro 11709
gen 11710
gen 11711
gen 11712
gen 11713
mp 145 11557 11714
intro 11715
= 6374 17
spec 10638 8 1062
+ 364 18
= 11719 1
= 11719 13
= 1 1071
subst 11722 1932 112 1062 3338
subst 1367 112 1932 11723 1369
+ 1 11232
+ 1071 5
= 1 11726
= 11726 1
+ 3537 5
= 11729 1
+ 5 1079
spec 32 127 6225
+ 17 475
= 11733 25
spec 6138 1 6139
refl 6375
law 11736
subst 11734 128 1079 11735 11737
+ 3537 1
+ 17 1017
= 11739 11740
spec 1204 127 1205
spec 11741 1 11742
subst 11730 6375 11731 11738 11743
subst 11730 11731 11725 11732 11744
= 11726 13
spec 6138 5 6139
refl 6682
law 11748
subst 11746 1932 11232 11747 11749
subst 11728 11241 11725 11745 11750
subst 11727 6682 11725 11751 11749
+ 127 13
+ 364 5923
= 11754 1
+ 5 1071
= 11756 8
refl 11620
law 11758
subst 11757 1932 11232 11747 11759
all 11604
spec 34 127 1062
spec 11761 1 11762
spec 6365 5 11763
subst 11755 11620 11725 11760 11764
= 11719 1017
refl 6374
law 11767
subst 11766 8 13 6171 11768
subst 11720 11753 11725 11765 11769
subst 11720 11725 6682 11752 11770
subst 11721 1932 112 11724 11771
subst 11720 113 17 11296 11772
mp 11717 11718 11773
intro 11774
mp 10640 1062 11775
intro 11776
gen 11777
mp 116 1062 11778
intro 11779
dne 11780
mp 5421 1062 11781
intro 11782
gen 11783
mp 116 1062 11784
intro 11785
dne 11786
intro 11787
intro 11788
gen 11789
gen 11790
gen 11791
mp 126 11716 11792
intro 11793
= 1097 1
spec 106 0 1062
= 1100 1
subst 11797 5 1 1062 1160
mp 11795 11796 11798
intro 11799
intro 11800
gen 11801
gen 11802
mp 111 11794 11803
intro 11804
= 1478 193
spec 100 51 1062
subst 1688 193 216 8530 11034
subst 1482 216 193 11808 1480
mp 11806 11807 11809
intro 11810
gen 11811
mp 103 11805 11812
intro 11813
spec 95 1 1062
mp 3 11815 1498
intro 11816
gen 11817
mp 98 11814 11818
intro 11819
= 1483 1
spec 90 0 1062
mp 11821 11822 1487
intro 11823
gen 11824
mp 93 11820 11825
intro 11826
* 69 193
* 5 193
* 17 11829
= 11828 11830
imp 84 11831
all 11832
* 59 0
* 1 0
* 5 11835
= 11834 11836
ind 84
* 69 0
= 11839 1
* 5 0
* 17 0
= 11842 70
= 1 11841
mul0 1
law 11845
refl 11835
law 11847
subst 11844 11835 0 11846 11848
refl 11841
law 11850
subst 11843 0 11835 11849 11851
= 1 11842
mul0 5
law 11854
subst 11853 11841 0 11855 11851
subst 10048 11841 11836 11852 11856
mul0 59
law 11858
subst 11840 0 11836 11857 11859
mp 11837 11838 11860
* 348 6
= 11862 1
+ 82 69
* 348 5
+ 11865 348
= 11866 1
+ 83 69
+ 9207 348
= 11869 1
+ 59 5
* 17 11871
+ 69 17
* 112 11873
= 11874 238
* 17 6
= 1 11876
mulS 5 1
law 11878
refl 11829
law 11880
subst 11877 11829 11871 11879 11881
refl 11872
law 11883
subst 11875 11871 11829 11882 11884
= 1 11874
+ 69 1
* 112 11887
+ 9207 238
= 11888 11889
spec 6817 59 6818
spec 11890 5 11891
subst 11886 11872 11868 11892 11884
subst 11870 11872 11830 11885 11893
= 11866 8306
refl 11864
law 11896
subst 11895 82 83 1062 11897
subst 11867 11868 11830 11894 11898
mulS 69 1
law 11900
subst 11863 11864 11830 11899 11901
intro 11902
gen 11903
mp 11833 11861 11904
gen 11905
gen 11906
mp 87 11827 11907
intro 11908
+ 112 17
* 11910 5
= 11911 1
* 1 18
* 5 11910
= 11914 1
+ 7909 64
+ 6590 6614
= 11917 1
+ 70 64
+ 148 6614
+ 148 1
= 11920 11921
spec 66 1 1062
spec 65 5 11923
refl 11919
law 11925
subst 11922 64 59 11924 11926
+ 1 6614
= 11917 11928
spec 65 17 11923
refl 11916
law 11931
subst 11929 7909 70 11930 11932
subst 11918 11919 77 11927 11933
* 5 113
+ 6590 59
= 11935 11936
spec 73 17 6019
spec 11937 5 11938
subst 11915 11916 77 11934 11939
* 11910 1
* 1 11910
= 11941 11942
spec 66 18 1062
spec 11943 1 11944
subst 11912 11913 77 11940 11945
gen 11946
gen 11947
gen 11948
mp 81 11909 11949
intro 11950
* 17 11058
* 17 193
+ 69 11953
= 11952 11954
imp 72 11955
all 11956
* 5 1483
+ 59 11841
= 11958 11959
ind 72
* 17 1097
= 11962 1
= 69 1
+ 59 0
+ 69 0
= 11966 11887
refl 11965
law 11968
subst 11967 0 11841 11856 11969
= 1 11966
add0 59
law 11972
subst 11971 11965 59 11973 11969
subst 11964 11965 11959 11970 11974
= 11962 70
refl 11958
law 11977
subst 11976 1483 1 1487 11978
subst 11963 59 11959 11975 11979
mp 11960 11961 11980
* 112 11072
= 11982 1
* 17 9
* 112 761
= 11985 1
+ 68 17
* 112 18
+ 11988 112
= 11989 1
+ 71 17
+ 348 148
+ 11992 112
= 11993 1
+ 70 17
+ 69 11995
+ 148 112
+ 348 11997
+ 348 1
= 11998 11999
* 112 6
= 1 12001
mulS 17 1
law 12003
refl 11953
law 12005
subst 12002 11953 11995 12004 12006
refl 11996
law 12008
subst 12000 11995 11953 12007 12009
+ 11992 1
+ 348 11921
= 12011 12012
+ 6585 5
+ 12014 1
+ 6585 8
= 12015 12016
all 12017
spec 23 69 1062
spec 12018 70 12019
spec 12013 17 12020
subst 11994 11996 11954 12010 12021
= 11989 1074
refl 11987
law 12024
subst 12023 68 71 1062 12025
subst 11990 11991 11954 12022 12026
mulS 17 8
law 12028
subst 11986 11987 11954 12027 12029
= 11982 238
addS 5 1
law 12032
refl 11952
law 12034
subst 12031 11058 9 12033 12035
subst 11983 11984 11954 12030 12036
intro 12037
gen 12038
mp 11957 11981 12039
gen 12040
gen 12041
mp 75 11951 12042
intro 12043
= 11829 10074
imp 65 12045
all 12046
= 11835 48
ind 65
= 11841 1
* 0 5
= 1 12051
spec 49 1 1062
refl 48
law 12054
subst 12052 48 0 12053 12055
subst 12050 0 48 12056 11846
mp 12048 12049 12057
= 11876 1
= 11873 1
+ 64 5
* 6 17
= 1 12062
spec 62 1 1062
spec 61 5 12064
refl 10074
law 12066
subst 12063 10074 12061 12065 12067
= 11873 42
refl 11871
law 12070
subst 12069 59 64 1062 12071
subst 12060 12061 10074 12068 12072
subst 12059 11871 10074 12073 11879
intro 12074
gen 12075
mp 12047 12058 12076
gen 12077
mp 67 12044 12078
intro 12079
* 6 193
+ 11829 193
= 12081 12082
imp 61 12083
all 12084
+ 11835 0
= 10197 12086
ind 61
= 10201 1
+ 11841 0
= 1 12090
add0 11835
law 12092
refl 12086
law 12094
subst 12091 12086 11835 12093 12095
subst 10048 11835 12086 12096 11849
subst 12089 0 12086 12097 10205
mp 12087 12088 12098
* 168 6
= 12100 1
+ 8741 168
= 12102 1
+ 60 6
+ 69 5
+ 12105 168
= 12106 1
+ 60 5
s 12108
+ 12105 17
s 12110
= 12111 1
+ 11871 1
s 12113
+ 11873 5
s 12115
= 12116 1
+ 11871 193
+ 11873 6
= 12119 11060
refl 12118
law 12121
subst 12120 11871 11829 11882 12122
= 1 12119
addS 11871 1
law 12125
subst 12124 12118 12114 12126 12122
subst 12117 12118 12082 12123 12127
= 12111 193
+ 12105 1
+ 11887 5
= 12130 12131
+ 445 1
+ 11999 5
= 12133 12134
all 12135
spec 29 59 1062
spec 12136 1 12137
spec 12132 5 12138
refl 12109
law 12140
subst 12129 12108 12113 12139 12141
subst 12112 12114 12082 12128 12142
addS 60 5
law 12144
subst 12107 12109 12082 12143 12145
= 12102 11064
subst 12147 58 60 1062 10325
subst 12103 12104 12082 12146 12148
mulS 6 1
law 12150
subst 12101 10323 12082 12149 12151
intro 12152
gen 12153
mp 12085 12099 12154
gen 12155
mp 63 12080 12156
intro 12157
* 51 193
= 12159 193
imp 56 12160
all 12161
* 51 0
= 12163 0
ind 56
mul0 51
law 12166
mp 12164 12165 12167
* 51 6
= 12169 1
+ 55 51
+ 717 51
= 12172 1
+ 55 0
s 12174
+ 717 0
s 12176
= 12177 1
s 55
= 718 193
refl 12179
law 12181
subst 12180 55 1 1062 12182
= 12177 193
add0 55
law 12185
refl 12175
law 12187
subst 12184 12174 55 12186 12188
subst 12178 12179 193 12183 12189
addS 55 0
law 12191
subst 12173 12175 193 12190 12192
mulS 51 1
law 12194
subst 12170 12171 193 12193 12195
intro 12196
gen 12197
mp 12162 12168 12198
mp 57 12158 12199
intro 12200
= 5965 1
+ 11835 1
+ 11841 5
= 12204 1
= 12204 13
refl 12203
law 12207
subst 12206 11835 0 11846 12208
subst 12205 2 1 1498 12209
mulS 1 0
law 12211
subst 12202 12203 1 12210 12212
gen 12213
mp 54 12201 12214
intro 12215
* 0 193
= 12217 0
imp 49 12218
all 12219
* 0 0
= 12221 0
ind 49
mul0 0
law 12224
mp 12222 12223 12225
* 0 6
= 12227 1
+ 48 0
+ 12051 0
= 12230 1
add0 48
law 12232
subst 12231 48 0 1062 12233
mulS 0 1
law 12235
subst 12228 12229 0 12234 12236
intro 12237
gen 12238
mp 12220 12226 12239
mp 50 12216 12240
intro 12241
= 113 25
imp 12243 4706
= 128 8
imp 12245 1081
all 12246
spec 40 17 1062
spec 12247 5 12248
spec 12244 1 12249
= 135 1
= 11114 1
spec 14 5 1479
subst 12252 13 8 12253 1062
subst 12251 42 8 12254 11150
mp 36 12250 12255
intro 12256
gen 12257
gen 12258
gen 12259
mp 47 12242 12260
intro 12261
+ 17 193
= 12263 11058
imp 12264 37
imp 38 12265
all 12266
= 1097 1483
imp 12268 104
ind 38
subst 11797 1483 1 1487 1062
subst 4225 1097 1 12271 11077
intro 12272
mp 12269 12270 12273
= 1103 9
inj 25 8
law 12276
+ 112 6
= 12278 1
subst 12279 11058 9 12033 1062
= 1 12278
addS 17 1
law 12282
refl 12263
law 12284
subst 12281 12263 1103 12283 12285
subst 11112 12263 9 12280 12286
mp 12275 12277 12287
mp 36 1062 12288
intro 12289
intro 12290
gen 12291
mp 12267 12274 12292
gen 12293
gen 12294
mp 41 12262 12295
intro 12296
+ 112 18
= 12298 1
+ 11910 5
= 12300 1
+ 5923 1
+ 17 112
+ 12303 1
= 12304 6660
spec 1204 17 1205
spec 12305 1 12306
= 12300 13
spec 3540 5 3541
refl 19
law 12310
subst 12308 18 5923 12309 12311
subst 12301 12302 31 12307 12312
= 1 12300
+ 11910 1
= 12315 6659
spec 6684 5 6685
spec 12316 1 12317
subst 12314 19 20 12318 12311
subst 12299 19 31 12313 12319
gen 12320
gen 12321
gen 12322
mp 35 12297 12323
intro 12324
+ 17 13
+ 135 17
= 1 12327
spec 6684 1 6685
spec 1203 5 12329
refl 26
law 12331
subst 12328 26 12326 12330 12332
= 12298 113
refl 20
law 12335
subst 12334 8 13 6171 12336
subst 12299 12326 26 12333 12337
subst 12301 20 26 12338 12318
gen 12339
gen 12340
gen 12341
mp 30 12325 12342
intro 12343
+ 18 193
+ 17 11058
= 12345 12346
imp 21 12347
all 12348
+ 8 0
+ 5 1483
= 12350 12351
ind 21
+ 18 0
= 12354 1
= 18 25
= 1 1097
refl 1483
law 12358
subst 12357 1483 1 1487 12359
subst 12356 1 1483 12360 2125
add0 8
law 12362
subst 12355 8 12351 12361 12363
mp 12352 12353 12364
+ 11910 6
= 12366 1
s 19
s 12300
= 12369 1
s 20
s 12298
= 12372 1
+ 17 9
+ 112 761
= 12375 113
= 1 11072
subst 12377 11058 9 12033 11085
refl 12374
law 12379
subst 12376 9 11058 12378 12380
= 1 12375
addS 17 8
law 12383
subst 12382 12374 12371 12384 12380
subst 12373 12374 12346 12381 12385
= 12369 193
refl 12368
law 12388
subst 12387 19 20 1062 12389
subst 12370 12371 12346 12386 12390
addS 18 1
law 12392
subst 12367 12368 12346 12391 12393
intro 12394
gen 12395
mp 12349 12365 12396
gen 12397
gen 12398
mp 24 12344 12399
intro 12400
= 11058 8496
imp 14 12402
all 12403
= 1483 2
ind 14
= 1 1431
refl 2
law 12408
subst 12407 2 1 1498 12409
subst 11795 1 2 12410 1487
mp 12405 12406 12411
= 761 1
= 1 8499
spec 11 1 1062
spec 10 5 12415
subst 12414 8496 1434 12416 8532
= 761 193
refl 9
law 12419
subst 12418 8 13 1062 12420
subst 12413 1434 8496 12417 12421
subst 11073 9 8496 12422 12033
intro 12423
gen 12424
mp 12404 12412 12425
gen 12426
mp 16 12401 12427
intro 12428
+ 6 193
s 11058
= 12430 12431
imp 10 12432
all 12433
+ 193 0
= 12435 1484
ind 10
+ 6 0
= 12438 1
subst 11009 1 1483 12360 11034
add0 193
law 12441
subst 12439 193 1484 12440 12442
mp 12436 12437 12443
+ 168 6
= 12445 1
s 7
s 8502
= 12448 1
s 9
s 761
= 12451 193
refl 12450
law 12453
subst 12452 9 11058 12378 12454
= 12448 193
refl 12447
law 12457
subst 12456 7 9 1062 12458
subst 12449 12450 12431 12455 12459
addS 6 1
law 12461
subst 12446 12447 12431 12460 12462
intro 12463
gen 12464
mp 12434 12444 12465
gen 12466
mp 12 12429 12467
intro 12468
+ 0 193
= 12470 193
imp 3 12471
all 12472
= 1969 0
ind 3
mp 12474 12475 2000
+ 0 6
= 12477 1
subst 1497 2 1 1062 1500
addS 0 1
law 12480
subst 12478 1429 193 12479 12481
intro 12482
gen 12483
mp 12473 12476 12484
mp 4 12469 12485"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((((n0 + n5) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n5)) → False)) → False) → (n7 = (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n1)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n3 = n0)) → False)) → False) → ((((((∀ n7 : Nat, (((n2 + n7) = (Nat.succ n3)) → False)) → False) → ((n2 + n4) = (Nat.succ n3))) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → ((n0 + n6) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → (n4 = (Nat.succ (n5 + n6))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ (((((n0 + n5) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n5))) → (n7 = (Nat.succ 0)))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (n2 = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n0 + n7) = n1)) → (n2 = n0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n2 = n1))) → ((((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n3 = n0))) → ((((∃ n7 : Nat, ((n2 + n7) = (Nat.succ n3))) → ((n2 + n4) = (Nat.succ n3))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → (n4 = 0))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n5 = 0))) → ((((∃ n7 : Nat, ((n0 + n7) = n1)) → ((n0 + n6) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n6 = 0))) → (n4 = (Nat.succ (n5 + n6))))))))))))))))) :=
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
