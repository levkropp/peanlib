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
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
all 140
+ 31 2
= 142 12
imp 143 8
all 144
imp 145 8
+ 38 2
= 147 4
imp 148 8
all 149
imp 150 8
imp 137 151
imp 146 152
all 153
all 154
imp 155 8
all 156
imp 157 8
all 158
s 24
= 23 160
imp 161 8
all 162
imp 163 8
imp 164 104
all 165
all 166
s 110
* 168 4
s 169
= 109 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 31
= 12 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 183 8
imp 167 184
imp 185 8
imp 186 8
imp 21 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
all 193
imp 194 8
imp 195 151
imp 146 196
all 197
all 198
imp 199 8
all 200
imp 201 8
all 202
imp 203 8
imp 159 204
imp 205 8
imp 206 8
imp 141 207
imp 208 8"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 6
+ 285 1
s 183
* 287 127
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 6
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 284 302
imp 284 89
= 7 289
imp 305 89
all 306
imp 307 89
+ 294 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 304 316
imp 317 89
imp 303 318
imp 319 89
imp 265 320
imp 250 321
all 322
all 323
imp 246 89
imp 324 325
imp 326 89
imp 327 89
imp 246 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 231 6
imp 337 89
all 338
imp 339 89
all 340
= 231 17
imp 342 89
all 343
imp 344 89
= 231 5
imp 346 89
all 347
imp 348 89
= 231 69
imp 350 89
all 351
imp 352 89
imp 349 353
imp 345 354
all 355
all 356
* 127 1
= 358 17
imp 359 89
all 360
imp 361 89
= 358 69
imp 363 89
all 364
imp 365 89
imp 362 366
all 367
all 368
all 369
imp 188 123
all 371
all 372
= 25 69
imp 374 89
all 375
imp 376 89
imp 349 377
all 378
all 379
= 8 127
imp 381 89
all 382
imp 383 89
= 59 17
imp 385 89
all 386
imp 387 89
imp 384 388
imp 349 389
all 390
imp 136 89
imp 391 392
imp 393 89
imp 394 89
imp 349 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
s 127
= 7 403
imp 404 89
all 405
imp 406 89
* 403 1
+ 408 5
= 409 17
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 416 89
all 417
imp 418 89
all 419
all 420
* 252 1
+ 422 5
= 423 142
imp 424 89
all 425
imp 426 89
imp 427 89
imp 256 428
imp 429 89
imp 430 265
all 431
all 432
all 433
all 434
imp 265 89
all 436
imp 437 89
all 438
all 439
all 440
imp 349 212
all 442
* 5 5
* 5 444
s 445
= 58 446
imp 447 89
all 448
imp 449 89
imp 349 450
all 451
* 127 17
* 453 59
* 163 70
= 454 455
all 456
all 457
all 458
all 459
= 231 142
imp 461 89
all 462
imp 463 89
= 8 142
imp 465 89
all 466
imp 467 89
v n5
= 59 469
imp 470 89
all 471
imp 472 89
imp 468 473
imp 349 474
all 475
= 25 127
imp 477 89
all 478
imp 479 89
= 7 17
imp 481 89
all 482
imp 483 89
* 183 469
s 485
* 486 5
* 403 469
s 488
* 489 1
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 484 498
imp 480 499
imp 476 500
imp 464 501
all 502
all 503
all 504
all 505
s 70
* 5 507
+ 508 1
* 17 509
s 510
s 69
* 512 507
= 511 513
all 514
all 515
all 516
imp 219 275
imp 349 518
all 519
= 7 127
imp 521 89
all 522
imp 523 89
* 6 142
s 525
* 526 1
* 403 142
s 528
* 529 17
s 530
= 527 531
imp 532 89
all 533
imp 534 89
imp 524 535
all 536
imp 537 89
all 538
imp 539 89
imp 520 540
imp 345 541
all 542
all 543
s 408
+ 453 5
* 545 546
+ 17 547
* 1 546
+ 549 17
* 550 403
+ 551 5
= 548 552
all 553
all 554
all 555
all 556
= 184 529
imp 558 89
all 559
imp 560 89
* 1 529
+ 562 17
= 469 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 529 1
= 571 5
imp 572 89
all 573
imp 574 89
+ 469 5
= 576 563
imp 577 89
all 578
imp 579 89
imp 580 89
imp 561 581
imp 582 89
imp 575 583
imp 570 584
all 585
all 586
all 587
all 588
all 589
= 231 127
imp 591 89
all 592
imp 593 89
= 59 142
imp 595 89
all 596
imp 597 89
imp 384 598
imp 349 599
all 600
= 5 563
imp 602 89
all 603
imp 604 89
imp 605 89
imp 561 606
imp 607 89
= 184 469
imp 609 89
all 610
imp 611 89
v n6
* 183 613
s 614
= 7 615
imp 616 89
all 617
imp 618 89
v n7
* 1 615
+ 621 5
= 620 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 619 627
imp 628 89
= 127 622
imp 630 89
all 631
imp 632 89
imp 633 89
imp 619 634
imp 635 89
imp 629 636
imp 612 637
all 638
all 639
imp 640 89
imp 608 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 384 646
imp 601 647
imp 594 648
all 649
all 650
all 651
all 652
imp 265 468
all 654
all 655
all 656
all 657
imp 215 484
all 659
all 660
s 142
+ 662 1
s 469
= 663 664
imp 665 89
all 666
imp 667 89
* 662 5
+ 669 127
= 670 469
* 662 1
+ 672 17
= 673 469
imp 674 219
imp 671 675
imp 668 676
all 677
all 678
all 679
all 680
all 681
all 682
= 184 403
imp 684 89
all 685
imp 686 89
+ 408 17
= 688 142
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
= 409 142
imp 696 89
all 697
imp 698 89
imp 699 89
imp 407 700
imp 701 89
imp 702 119
imp 695 703
all 704
all 705
all 706
all 707
imp 265 430
all 709
all 710
all 711
all 712
= 7 529
imp 714 89
all 715
imp 716 89
+ 562 5
= 469 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 725 119
imp 570 726
all 727
all 728
all 729
all 730
all 731
= 143 5
imp 733 89
all 734
imp 735 89
* 183 142
s 737
= 7 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 5
= 127 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 629 751
imp 612 752
all 753
all 754
imp 755 89
all 756
imp 757 89
imp 736 758
imp 391 759
imp 349 760
all 761
all 762
all 763
all 764
+ 403 1
s 669
= 766 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 127
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 184 613
imp 781 89
all 782
imp 783 89
* 183 620
s 785
= 7 786
imp 787 89
all 788
imp 789 89
v n8
* 1 786
+ 792 5
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
imp 800 265
imp 784 801
all 802
all 803
imp 804 89
imp 780 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
all 815
all 816
* 183 791
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n9
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 629
imp 612 834
all 835
all 836
= 184 127
imp 838 89
all 839
imp 840 89
= 469 744
imp 842 89
all 843
imp 844 89
imp 845 89
imp 742 846
imp 847 89
imp 848 629
imp 841 849
imp 837 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
imp 784 321
all 859
all 860
imp 780 89
imp 861 862
imp 863 89
imp 864 89
imp 246 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
s 613
= 184 874
imp 875 89
all 876
imp 877 89
imp 878 321
all 879
all 880
s 662
* 882 5
s 883
= 766 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 127
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 246 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 304 909
imp 873 910
all 911
all 912
s 403
+ 914 1
= 915 884
imp 916 89
all 917
imp 918 89
+ 889 403
= 17 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 919 925
imp 926 89
imp 927 89
imp 881 928
imp 929 89
imp 930 89
imp 246 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 284 939
imp 873 940
all 941
all 942
imp 873 89
all 944
imp 945 89
all 946
= 267 233
imp 948 89
all 949
imp 950 89
+ 238 51
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 951 957
imp 958 89
* 183 5
s 960
+ 961 1
= 962 289
imp 963 89
all 964
imp 965 89
+ 294 960
= 142 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 265 974
imp 250 975
all 976
all 977
imp 959 89
imp 978 979
imp 980 89
imp 981 89
imp 959 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 784 975
all 991
all 992
imp 993 862
imp 994 89
imp 995 89
imp 959 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 878 975
all 1005
all 1006
* 662 127
s 1008
+ 1009 1
= 1010 884
imp 1011 89
all 1012
imp 1013 89
+ 889 1008
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 959 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1004 1034
all 1035
all 1036
imp 1004 89
all 1038
imp 1039 89
all 1040
= 267 5
imp 1042 89
all 1043
imp 1044 89
= 1 5
imp 277 1046
imp 388 1047
all 1048
imp 1049 89
imp 1045 1050
imp 1051 89
imp 1052 89
imp 1046 89
imp 1054 89
imp 277 1055
imp 1056 89
imp 1057 89
imp 388 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1053 1063
imp 1045 1064
all 1065
= 48 5
imp 1067 89
all 1068
imp 1069 89
imp 1070 206
all 1071
= 70 5
imp 1073 89
all 1074
imp 1075 89
= 5 0
imp 1077 89
imp 207 1078
imp 1076 1079
all 1080
all 1081
imp 207 123
imp 1076 1083
all 1084
all 1085
imp 484 89
imp 1045 1087
imp 1088 89
imp 1089 89
imp 388 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1053 1095
imp 1045 1096
all 1097
= 358 5
imp 1099 89
all 1100
imp 1101 89
imp 1076 1102
imp 362 1103
all 1104
all 1105
all 1106
* 0 0
+ 1108 1
= 1109 0
imp 1110 89
all 1111
imp 1112 89
* 51 51
= 231 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1113 1119
imp 1120 89
imp 201 89
imp 1122 219
all 1123
all 1124
s 444
+ 1126 1
* 6 6
= 1127 1128
imp 1129 89
all 1130
imp 1131 89
all 1132
+ 444 1
= 1134 444
imp 1135 89
all 1136
imp 1137 89
imp 1132 89
imp 1138 1139
imp 1140 89
all 1141
= 1134 17
imp 1143 89
all 1144
imp 1145 89
= 184 1128
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1146 1151
imp 1152 89
= 1134 403
imp 1154 89
all 1155
imp 1156 89
= 915 1128
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1157 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1153 1167
all 1168
all 1169
imp 1153 89
all 1171
imp 1172 89
all 1173
= 5 51
imp 1175 89
imp 202 1053
imp 1176 1177
imp 1076 1178
all 1179
all 1180
imp 201 1053
imp 271 1182
imp 1076 1183
all 1184
all 1185
= 663 127
imp 1187 89
all 1188
imp 1189 89
s 161
+ 1191 1
= 1192 163
imp 1193 89
all 1194
imp 1195 89
imp 123 1196
imp 345 1197
imp 1190 1198
all 1199
all 1200
all 1201
all 1202
= 7 444
imp 1204 89
all 1205
imp 1206 89
imp 1045 1207
all 1208
imp 1153 484
imp 271 1210
all 1211
all 1212
all 1210
imp 1045 1214
all 1215
* 17 17
+ 1217 1
= 1218 127
imp 1219 89
all 1220
imp 1221 89
= 1134 127
imp 1223 89
all 1224
imp 1225 89
= 766 1128
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1226 1231
imp 1232 89
imp 1233 123
imp 1222 1234
all 1235
all 1236
all 1237
all 1234
imp 388 89
imp 1239 1240
imp 1045 1241
all 1242
imp 1243 89
imp 1045 1244
imp 1245 89
imp 1052 1246
imp 1246 1052
imp 1248 89
imp 1247 1249
imp 1250 89
all 1251
imp 275 89
imp 219 1253
imp 1045 1254
all 1255
imp 1256 284
imp 1150 1257
imp 271 1258
all 1259
all 1260
= 267 266
imp 1262 89
all 1263
imp 1264 89
= 59 266
imp 1266 89
all 1267
imp 1268 89
= 1 266
imp 277 1270
imp 1269 1271
all 1272
imp 1273 89
imp 1265 1274
imp 1275 89
imp 1052 1240
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 277 1281
all 1282
= 766 233
imp 1284 89
all 1285
imp 1286 89
+ 238 127
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 978 1296
imp 1297 89
imp 1298 89
imp 959 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 276
all 1308
imp 1007 898
imp 1310 89
imp 1311 89
imp 959 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 184 620
imp 1321 89
all 1322
imp 1323 89
imp 1324 975
all 1325
all 1326
* 664 5
s 1328
= 766 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 127
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1327 1343
imp 1344 89
imp 1345 89
imp 959 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
* 183 1
= 5 1355
imp 1356 89
imp 1354 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1320 1362
all 1363
all 1364
imp 1004 349
all 1366
all 1367
imp 388 119
imp 1076 1369
all 1370
all 1371
= 59 51
imp 1373 89
all 1374
imp 1375 89
imp 1376 276
all 1377
imp 1376 89
imp 1052 1379
all 1380
= 8 0
imp 1382 89
all 1383
imp 1384 89
imp 1385 206
all 1386
= 358 18
imp 1388 89
all 1389
imp 1390 89
imp 1391 1102
imp 362 1392
all 1393
all 1394
all 1395
imp 1004 1076
imp 345 1397
all 1398
all 1399
imp 119 1076
all 1401
all 1402
= 663 1329
imp 1404 89
all 1405
imp 1406 89
+ 1334 142
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 1327 1416
imp 1417 89
imp 1418 89
imp 959 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1354 119
imp 1427 1428
all 1429
all 1430
all 1431
+ 791 613
= 184 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 975
all 1438
all 1439
+ 613 142
s 1441
* 1442 5
s 1443
= 766 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 127
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1440 1458
imp 1459 89
imp 1460 89
imp 959 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 1102
all 1470
all 1471
imp 1004 1472
all 1473
all 1474
= 184 791
imp 1476 89
all 1477
imp 1478 89
imp 1479 975
all 1480
all 1481
* 874 5
s 1483
= 663 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 142
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 959 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1354 1076
imp 1509 1510
all 1511
all 1512
imp 123 1513
all 1514
all 1515
imp 1004 1102
all 1517
imp 123 1518
imp 345 1519
all 1520
all 1521
imp 123 1053
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
all 1527
imp 324 1296
imp 1529 89
imp 1530 89
imp 246 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 206
all 1540
imp 1324 321
all 1542
all 1543
imp 1544 1343
imp 1545 89
imp 1546 89
imp 246 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 267 127
imp 1556 89
all 1557
imp 1558 89
= 1 127
imp 277 1560
imp 598 1561
all 1562
imp 1563 89
imp 1559 1564
imp 1565 89
imp 1566 209
imp 1566 89
imp 1568 119
imp 1569 89
imp 1567 1570
imp 1571 89
imp 1572 89
imp 1555 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 909 1578
all 1579
all 1580
imp 1544 1416
imp 1582 89
imp 1583 89
imp 246 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1555 119
imp 1592 1593
all 1594
all 1595
all 1596
s 620
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 321
all 1603
all 1604
s 664
* 1606 5
s 1607
= 766 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 127
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1605 1622
imp 1623 89
imp 1624 89
imp 246 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 1 6
imp 1566 1634
imp 1568 1046
imp 1636 89
imp 1635 1637
imp 1638 89
imp 1633 1639
imp 1592 1640
all 1641
all 1642
all 1643
imp 612 321
all 1645
all 1646
* 403 5
s 1648
= 663 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 142
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1647 1663
imp 1664 89
imp 1665 89
imp 246 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 468 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 219 1680
imp 1592 1681
all 1682
all 1683
all 1684
imp 1633 123
imp 1592 1686
all 1687
all 1688
all 1689
imp 1479 321
all 1691
all 1692
imp 1693 1498
imp 1694 89
imp 1695 89
imp 246 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 791 620
= 184 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 321
all 1710
all 1711
+ 613 469
s 1713
* 1714 5
s 1715
= 766 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 127
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1712 1730
imp 1731 89
imp 1732 89
imp 246 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 123
imp 1704 1742
all 1743
all 1744
all 1745
all 1746
imp 1555 123
imp 1704 1748
all 1749
all 1750
imp 123 1751
all 1752
all 1753
all 1675
imp 1755 89
all 1756
imp 873 736
imp 132 1758
all 1759
all 1760
imp 1761 89
all 1762
imp 1763 89
all 1764
imp 909 736
imp 132 1766
all 1767
all 1768
imp 1769 89
all 1770
imp 1771 89
all 1772
imp 1773 89
imp 1765 1774
imp 1775 89
hyp
mp 947 1777 1777
mp 1765 1777 1777
mp 1773 1779 1777
intro 1780
mp 1776 1778 1781
intro 1782
intro 1783
spec 1756 1 1777
+ 469 1
= 1786 5
imp 1787 89
all 1788
imp 1789 89
imp 909 1790
imp 132 1791
all 1792
all 1793
imp 1794 89
all 1795
imp 1796 89
spec 1795 1 1777
+ 874 1
= 1799 1329
imp 1800 89
all 1801
imp 1802 89
+ 1334 613
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 1811 89
imp 1544 1812
imp 1813 89
imp 1814 89
imp 246 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
+ 1598 1
= 1824 1484
imp 1825 89
all 1826
imp 1827 89
+ 1489 620
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1693 1837
imp 1838 89
imp 1839 89
imp 246 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1633 1790
imp 1848 1849
= 184 824
imp 1851 89
all 1852
imp 1853 89
imp 1854 321
all 1855
all 1856
* 1598 5
s 1858
= 663 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 142
= 17 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1872 89
imp 1857 1873
imp 1874 89
imp 1875 89
imp 246 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
s 791
= 184 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 321
all 1890
all 1891
s 874
* 1893 5
s 1894
= 766 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1892 1909
imp 1910 89
imp 1911 89
imp 246 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 123
imp 1884 1921
all 1922
= 128 183
imp 1924 89
all 1925
imp 1926 89
v n10
= 184 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 321
all 1933
all 1934
* 1885 5
s 1936
= 663 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1935 1951
imp 1952 89
imp 1953 89
imp 246 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1748
all 1963
all 1964
imp 736 1965
spec 1753 17 1777
spec 1966 6 1967
= 25 183
imp 1969 89
all 1970
imp 1971 89
imp 136 736
imp 147 1973
= 1786 17
imp 1975 89
all 1976
imp 1977 89
imp 123 1790
imp 1978 1979
all 1980
spec 140 17 1777
spec 1981 5 1982
spec 1974 6 1983
mp 132 1984 1777
spec 117 5 1777
mp 1972 1985 1986
mp 1927 1968 1987
spec 1923 127 1988
spec 1850 1 1989
mp 1823 1990 1777
mp 909 1991 1777
intro 1992
intro 1993
gen 1994
gen 1995
mp 1769 1798 1996
intro 1997
mp 1797 1777 1998
intro 1999
gen 2000
mp 1755 1785 2001
intro 2002
dne 2003
gen 2004
mp 1773 1784 2005
intro 2006
imp 873 1790
imp 132 2008
all 2009
all 2010
imp 2011 89
all 2012
imp 2013 89
spec 2012 1 1777
imp 1555 1790
imp 1848 2016
= 766 1484
imp 2018 89
all 2019
imp 2020 89
+ 1489 127
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 2029 89
imp 1693 2030
imp 2031 89
imp 2032 89
imp 246 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 123
imp 1884 2042
all 2043
spec 1966 5 1967
mp 132 2045 1777
spec 2044 127 2046
spec 2017 1 2047
mp 1823 2048 1777
mp 873 2049 1777
intro 2050
intro 2051
gen 2052
gen 2053
mp 1761 2015 2054
intro 2055
mp 2014 1777 2056
intro 2057
gen 2058
mp 1755 1785 2059
intro 2060
dne 2061
gen 2062
mp 1765 2007 2063
intro 2064
+ 882 1
= 2066 1649
imp 2067 89
all 2068
imp 2069 89
+ 1654 662
= 17 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2070 2076
imp 2077 89
imp 2078 89
imp 1647 2079
imp 2080 89
imp 2081 89
imp 246 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1756 2093
all 2094
= 231 1649
imp 2096 89
all 2097
imp 2098 89
+ 1654 0
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 1647 2108
imp 2109 89
imp 2110 89
imp 246 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
ind 1756
spec 2120 0 1777
mp 336 2124 1777
intro 2125
mp 2122 2123 2126
+ 1606 1
= 2128 1649
imp 2129 89
all 2130
imp 2131 89
+ 1654 664
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 2140 89
imp 1647 2141
imp 2142 89
imp 2143 89
imp 246 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
spec 1527 1 1777
+ 1893 1
= 2157 1649
imp 2158 89
all 2159
imp 2160 89
+ 1654 874
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2161 2167
imp 2168 89
imp 2169 89
imp 1647 2170
imp 2171 89
imp 2172 89
imp 246 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
spec 946 1 1777
s 1598
+ 2186 1
= 2187 1649
imp 2188 89
all 2189
imp 2190 89
+ 1654 1598
= 17 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 89
imp 1647 2200
imp 2201 89
imp 2202 89
imp 246 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 8 403
imp 2215 89
all 2216
imp 2217 89
imp 2218 2212
imp 2219 89
imp 2220 89
all 2221
= 663 6
imp 2223 89
all 2224
imp 2225 89
= 2066 1608
imp 2227 89
all 2228
imp 2229 89
+ 1613 662
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 1605 2239
imp 2240 89
imp 2241 89
imp 246 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 8 183
imp 2251 89
all 2252
imp 2253 89
= 8 662
imp 2255 89
all 2256
imp 2257 89
imp 2258 1675
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2254 2263
imp 2250 2264
= 663 1895
imp 2266 89
all 2267
imp 2268 89
+ 1900 142
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 1892 2278
imp 2279 89
imp 2280 89
imp 246 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
= 8 664
imp 2290 89
all 2291
imp 2292 89
imp 2293 1675
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 219 2298
imp 2289 2299
all 2300
spec 1684 6 1777
spec 2301 208 2302
spec 2265 403 2303
= 915 1608
imp 2305 89
all 2306
imp 2307 89
+ 1613 403
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 89
imp 1605 2317
imp 2318 89
imp 2319 89
imp 246 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 1566 2328
imp 1555 2329
spec 942 5 1777
spec 2330 1 2331
mp 873 2332 1777
mp 284 2333 1777
mp 939 2304 2334
+ 664 1
= 2336 6
imp 2337 89
all 2338
imp 2339 89
imp 1790 2340
spec 190 127 1777
spec 2341 1 2342
mp 736 2343 2050
mp 2226 2335 2344
s 1885
+ 2346 1
= 2347 1649
imp 2348 89
all 2349
imp 2350 89
+ 1654 1885
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 1647 2360
imp 2361 89
imp 2362 89
imp 246 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
spec 2372 1 1777
mp 2211 1777 1777
intro 2376
intro 2377
mp 2219 1777 2378
intro 2379
dne 2380
mp 2211 2375 2381
intro 2382
mp 2374 1777 2383
intro 2384
gen 2385
mp 2222 2345 2386
intro 2387
dne 2388
mp 2214 1777 2389
intro 2390
gen 2391
mp 945 2185 2392
intro 2393
dne 2394
intro 2395
mp 1052 1777 1777
intro 2397
intro 2398
mp 1523 1777 2399
intro 2400
dne 2401
mp 1052 2396 2402
intro 2403
mp 123 1777 1777
intro 2405
intro 2406
mp 1523 1777 2407
intro 2408
dne 2409
mp 123 2404 2410
intro 2411
mp 1524 2412 1777
mp 2184 1777 2413
intro 2414
gen 2415
mp 1526 2156 2416
intro 2417
dne 2418
mp 2155 1777 2419
intro 2420
gen 2421
mp 1755 1777 2422
intro 2423
dne 2424
intro 2425
gen 2426
mp 2095 2127 2427
mp 1757 2065 2428
intro 2429
+ 824 469
= 184 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 321
all 2436
all 2437
+ 620 127
s 2439
* 2440 5
s 2441
= 663 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 142
= 17 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
imp 2455 89
imp 2438 2456
imp 2457 89
imp 2458 89
imp 246 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
= 2336 1859
imp 2468 89
all 2469
imp 2470 89
+ 1864 469
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
imp 2479 89
imp 1857 2480
imp 2481 89
imp 2482 89
imp 246 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
= 1799 1937
imp 2492 89
all 2493
imp 2494 89
+ 1942 613
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1935 2504
imp 2505 89
imp 2506 89
imp 246 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
+ 1928 613
= 184 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 321
all 2521
all 2522
+ 791 142
s 2524
* 2525 5
s 2526
= 766 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 127
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
imp 2540 89
imp 2523 2541
imp 2542 89
imp 2543 89
imp 246 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 736
imp 2515 2553
v n11
= 184 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 321
all 2560
all 2561
s 824
* 2563 5
s 2564
= 663 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 142
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2562 2579
imp 2580 89
imp 2581 89
imp 246 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
+ 2555 620
= 184 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 321
all 2596
all 2597
s 2431
* 2599 5
s 2600
= 766 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 127
= 17 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
imp 2614 89
imp 2598 2615
imp 2616 89
imp 2617 89
imp 246 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 123
imp 2590 2627
all 2628
v n12
= 184 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 321
all 2635
all 2636
s 1928
* 2638 5
s 2639
= 663 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 142
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 2637 2654
imp 2655 89
imp 2656 89
imp 246 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
+ 2630 620
= 184 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 321
all 2671
all 2672
+ 1928 469
s 2674
* 2675 5
s 2676
= 766 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 127
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2673 2691
imp 2692 89
imp 2693 89
imp 246 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 123
imp 2665 2703
all 2704
all 2705
spec 1746 142 1777
spec 2706 1 2707
spec 2629 17 2708
spec 2554 5 2709
mp 2491 2710 1777
= 2336 1649
imp 2712 89
all 2713
imp 2714 89
+ 1654 469
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
imp 2723 89
imp 1647 2724
imp 2725 89
imp 2726 89
imp 246 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
= 1 576
refl 143
law 2737
subst 2736 143 127 1777 2738
subst 2735 127 143 2739 1777
mp 2467 2711 2740
mp 132 1777 2741
intro 2742
gen 2743
mp 146 1777 2744
intro 2745
dne 2746
intro 2747
intro 2748
gen 2749
gen 2750
intro 2751
gen 2752
gen 2753
mp 1754 2430 2754
intro 2755
+ 791 1598
= 184 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 321
all 2762
all 2763
+ 613 664
s 2765
* 2766 5
s 2767
= 766 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 127
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2764 2782
imp 2783 89
imp 2784 89
imp 246 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 123
imp 1704 2794
all 2795
all 2796
imp 1745 2797
all 2798
+ 620 0
= 184 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 321
all 2805
all 2806
+ 469 0
s 2808
* 2809 5
s 2810
= 766 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 127
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2807 2825
imp 2826 89
imp 2827 89
imp 246 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 123
imp 1592 2837
all 2838
all 2839
ind 1745
= 17 1
imp 2842 136
spec 125 5 1777
spec 2843 1 2844
= 2336 1484
imp 2846 89
all 2847
imp 2848 89
+ 1489 469
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 1693 2858
imp 2859 89
imp 2860 89
imp 246 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2041 2842
imp 2869 2870
= 766 1859
imp 2872 89
all 2873
imp 2874 89
+ 1864 127
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 1857 2884
imp 2885 89
imp 2886 89
imp 246 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 119
imp 1884 2896
all 2897
spec 1596 17 1777
spec 2898 5 2899
spec 2871 1 2900
mp 1592 2901 1777
+ 17 0
add0 17
law 2904
subst 1674 2903 17 2905 1777
mp 1555 2902 2906
mp 119 2845 2907
intro 2908
intro 2909
gen 2910
gen 2911
mp 2840 2841 2912
+ 824 791
= 184 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 321
all 2919
all 2920
+ 620 613
s 2922
* 2923 5
s 2924
= 766 2925
imp 2926 89
all 2927
imp 2928 89
* 1 2925
+ 2930 127
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2929 2936
imp 2937 89
imp 2938 89
imp 2921 2939
imp 2940 89
imp 2941 89
imp 246 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
+ 127 17
spec 946 2953 1777
= 143 17
imp 2955 89
all 2956
imp 2957 89
imp 123 736
imp 2958 2959
spec 1981 1 1982
spec 2960 5 2961
+ 1928 824
= 184 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 321
all 2968
all 2969
s 1705
* 2971 5
s 2972
= 766 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 127
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2970 2987
imp 2988 89
imp 2989 89
imp 246 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 736
imp 2515 2999
+ 2555 1928
= 184 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 321
all 3006
all 3007
s 2914
* 3009 5
s 3010
= 766 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 127
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3008 3025
imp 3026 89
imp 3027 89
imp 246 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 123
imp 2590 3037
all 3038
spec 3039 17 1777
spec 3000 1 3040
mp 2491 3041 1777
mp 2950 3042 1777
mp 136 2962 3043
= 184 3009
imp 3045 89
all 3046
imp 3047 89
imp 3048 321
all 3049
all 3050
s 2923
* 3052 5
s 3053
= 663 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 142
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3051 3068
imp 3069 89
imp 3070 89
imp 246 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 663 2973
imp 3080 89
all 3081
imp 3082 89
+ 2978 142
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 2970 3092
imp 3093 89
imp 3094 89
imp 246 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
s 2963
= 184 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 321
all 3109
all 3110
s 2971
* 3112 5
s 3113
= 766 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 3127 89
imp 3111 3128
imp 3129 89
imp 3130 89
imp 246 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 123
imp 3103 3140
= 663 3011
imp 3142 89
all 3143
imp 3144 89
+ 3016 142
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 3008 3154
imp 3155 89
imp 3156 89
imp 246 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
s 3001
= 184 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 321
all 3171
all 3172
s 3009
* 3174 5
s 3175
= 766 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 246 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 123
imp 3165 3202
all 3203
+ 142 127
spec 1689 3205 1777
spec 3204 1 3206
spec 3141 5 3207
mp 2950 3208 1777
+ 142 403
s 3205
+ 469 662
= 3212 1
+ 127 142
+ 51 3214
+ 469 142
s 3216
= 1 3217
= 3217 1
+ 3214 51
+ 142 469
+ 3221 51
= 3222 1
+ 51 142
+ 127 3224
+ 142 231
+ 51 143
= 3226 3227
+ 469 8
+ 5 1786
= 3229 3230
all 3231
spec 34 127 1777
spec 3232 51 3233
spec 3228 142 3234
+ 142 51
+ 127 3236
+ 469 51
+ 142 3238
= 3239 143
+ 1 469
= 1786 3241
spec 15 142 1777
spec 3242 51 3243
refl 3237
law 3245
subst 3240 3236 3224 3244 3246
+ 3221 1
+ 142 1786
= 3248 3249
+ 576 1
= 3251 3229
all 3252
spec 23 127 1777
spec 3253 142 3254
spec 3250 51 3255
subst 3223 3237 3225 3247 3256
subst 3223 3225 3215 3235 3257
s 3214
= 1 3222
+ 3214 0
s 3261
+ 3221 0
s 3263
= 3264 208
add0 3214
law 3266
refl 3262
law 3268
subst 3265 3261 3214 3267 3269
addS 3214 0
law 3271
subst 3223 3262 3259 3270 3272
refl 3220
law 3274
subst 3260 3220 3259 3273 3275
= 3217 208
spec 3242 127 3243
refl 3211
law 3279
subst 3277 3205 3214 3278 3280
subst 3219 3259 3220 3276 3281
subst 3219 3220 3215 3258 3282
subst 3218 3211 3215 3283 3280
+ 51 127
+ 142 3285
+ 469 3224
= 3287 1
+ 51 3205
+ 51 3216
= 3290 231
refl 3289
law 3292
subst 3291 3205 3214 3278 3293
+ 469 231
+ 51 1786
= 3295 3296
+ 613 8
+ 613 1
+ 5 3299
= 3298 3300
all 3301
spec 34 142 1777
spec 3302 51 3303
spec 3297 127 3304
subst 3288 3289 3215 3294 3305
= 3212 1786
= 662 1
+ 127 51
+ 1 142
= 143 3310
spec 15 127 1777
spec 3311 51 3312
= 1 3236
= 3236 1
+ 127 0
s 3316
+ 142 0
s 3318
= 3319 208
add0 127
law 3321
refl 3317
law 3323
subst 3320 3316 127 3322 3324
addS 127 0
law 3326
subst 3315 3317 403 3325 3327
refl 3309
law 3329
subst 3314 3309 403 3328 3330
subst 3308 3309 3285 3313 3331
refl 3210
law 3333
subst 3307 403 3285 3332 3334
subst 3213 3286 3215 3306 3335
subst 3213 3215 3211 3284 3336
subst 2735 3210 3211 3337 1777
mp 3079 3209 3338
mp 219 3044 3339
mp 132 1777 3340
intro 3341
gen 3342
mp 2952 2954 3343
intro 3344
dne 3345
intro 3346
intro 3347
gen 3348
gen 3349
intro 3350
gen 3351
mp 2799 2913 3352
gen 3353
mp 1747 2756 3354
intro 3355
= 267 142
imp 3357 89
all 3358
imp 3359 89
= 1 142
imp 277 3361
imp 473 3362
all 3363
imp 3364 89
imp 3360 3365
imp 3366 89
= 1 183
imp 3367 3368
imp 3367 89
imp 3370 278
imp 3371 89
imp 3369 3372
imp 3373 89
imp 1920 3374
imp 2869 3375
= 184 2563
imp 3377 89
all 3378
imp 3379 89
imp 3380 321
all 3381
all 3382
* 2186 5
s 3384
= 766 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 127
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
imp 3383 3399
imp 3400 89
imp 3401 89
imp 246 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
= 267 469
imp 3411 89
all 3412
imp 3413 89
= 59 613
imp 3415 89
all 3416
imp 3417 89
= 1 469
imp 277 3419
imp 3418 3420
all 3421
imp 3422 89
imp 3414 3423
imp 3424 89
imp 3425 1634
imp 3425 89
imp 3427 1046
imp 3428 89
imp 3426 3429
imp 3430 89
imp 3410 3431
imp 1884 3432
all 3433
spec 1643 17 1777
spec 3434 5 3435
spec 3376 1 3436
mp 1592 3437 1777
mp 1633 3438 1777
mp 1636 1777 1777
intro 3440
intro 3441
mp 1638 3439 3442
intro 3443
dne 3444
mp 1568 3445 1777
refl 1
law 3447
subst 1046 1 5 3446 3448
mp 119 2845 3449
mp 123 1777 3450
intro 3451
= 128 403
imp 3453 89
all 3454
imp 3455 89
= 766 5
imp 3457 89
all 3458
imp 3459 89
imp 3460 136
imp 3456 3461
all 2960
spec 140 5 1777
spec 3463 6 3464
spec 3462 1 3465
mp 1972 3466 1986
= 6 1
= 183 1
imp 3469 3460
spec 125 6 1777
spec 3470 1 3471
mp 1635 1777 1777
intro 3473
intro 3474
mp 1638 3439 3475
intro 3476
dne 3477
mp 1566 3478 1777
subst 1046 1 6 3479 3448
mp 3468 3472 3480
mp 201 3467 3481
mp 123 1777 3482
intro 3483
mp 1568 3452 3484
intro 3485
dne 3486
intro 3487
intro 3488
gen 3489
gen 3490
gen 3491
mp 1690 3356 3492
intro 3493
= 663 1608
imp 3495 89
all 3496
imp 3497 89
+ 1613 142
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 3506 89
imp 1605 3507
imp 3508 89
imp 3509 89
imp 246 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 219 2263
imp 3518 3519
all 3520
all 3521
imp 1684 3522
all 3523
= 663 233
imp 3525 89
all 3526
imp 3527 89
+ 238 142
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 324 3537
imp 3538 89
imp 3539 89
imp 246 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 1385 1675
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 219 3553
imp 3548 3554
all 3555
all 3556
ind 1684
= 2 0
imp 3559 89
all 3560
imp 3561 89
imp 1539 89
imp 3562 3563
imp 3564 89
spec 3551 0 1777
spec 107 0 1777
mp 3562 1777 3567
spec 229 1 1777
spec 228 0 3569
spec 1540 5 1777
mp 3548 3571 1777
subst 123 5 0 3572 1777
mp 1385 3570 3573
spec 112 1 1777
mp 112 3574 3575
subst 1046 1 0 3576 3448
subst 1539 0 1 3577 1777
mp 1539 3568 3578
intro 3579
mp 3565 3566 3580
intro 3581
intro 3582
intro 3583
gen 3584
gen 3585
mp 3557 3558 3586
imp 2041 89
all 3588
spec 946 17 1777
imp 2735 89
imp 2293 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
= 17 208
imp 3367 3597
imp 3370 2842
imp 3599 89
imp 3598 3600
= 2336 1895
imp 3602 89
all 3603
imp 3604 89
+ 1900 469
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 89
imp 1892 3614
imp 3615 89
imp 3616 89
imp 246 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 184 2638
imp 3626 89
all 3627
imp 3628 89
imp 3629 321
all 3630
all 3631
* 2346 5
s 3633
= 766 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 127
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 89
imp 3632 3648
imp 3649 89
imp 3650 89
imp 246 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 267 613
imp 3660 89
all 3661
imp 3662 89
= 59 620
imp 3664 89
all 3665
imp 3666 89
= 1 613
imp 277 3668
imp 3667 3669
all 3670
imp 3671 89
imp 3663 3672
imp 3673 89
imp 3674 1634
imp 3674 89
imp 3676 1046
imp 3677 89
imp 3675 3678
imp 3679 89
imp 3659 3680
imp 1962 3681
all 3682
spec 1643 127 1777
spec 3683 1 3684
spec 3433 17 3685
mp 2041 3686 1777
mp 3625 3687 1777
mp 3599 1777 1777
intro 3689
intro 3690
mp 3601 3688 3691
intro 3692
dne 3693
mp 3370 3694 1777
subst 136 17 1 3695 1777
mp 123 1777 3696
intro 3697
dne 3698
mp 3596 1777 3699
intro 3700
= 663 662
imp 3702 89
all 3703
imp 3704 89
imp 2289 89
imp 3705 3706
imp 3707 89
spec 3594 403 1777
spec 107 403 1777
mp 3705 1777 3710
= 127 1
= 25 6
imp 3713 89
all 3714
imp 3715 89
imp 384 2842
imp 136 3717
spec 229 5 1777
spec 3718 208 3719
mp 3598 1777 1777
intro 3721
intro 3722
mp 3601 3688 3723
intro 3724
dne 3725
mp 3367 3726 1777
subst 136 17 208 3727 1777
mp 3716 3720 3728
imp 392 524
spec 660 5 1777
spec 3730 1 3731
mp 215 3732 1777
mp 484 3729 3733
refl 5
law 3735
subst 278 5 208 3734 3736
subst 3712 208 5 3737 3727
subst 3410 17 5 3738 1777
mp 2289 3711 3739
intro 3740
mp 3708 3709 3741
intro 3742
mp 3596 1777 3743
intro 3744
mp 3370 3701 3745
intro 3746
dne 3747
mp 3596 1777 3748
intro 3749
= 8 469
imp 3751 89
all 3752
imp 3753 89
imp 3754 3591
imp 3755 89
imp 3756 89
all 3757
= 8 613
imp 3759 89
all 3760
imp 3761 89
imp 3762 1675
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 219 3767
imp 1884 3768
= 8 620
imp 3770 89
all 3771
imp 3772 89
imp 3773 1675
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 219 3778
imp 1962 3779
all 3780
spec 3781 1 1777
spec 3769 5 3782
mp 2041 3783 1777
mp 123 3784 1777
= 8 874
imp 3786 89
all 3787
imp 3788 89
= 1799 1649
imp 3790 89
all 3791
imp 3792 89
+ 1654 613
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3801 89
imp 1647 3802
imp 3803 89
imp 3804 89
imp 246 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3789 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
spec 3817 1 1777
= 1786 664
imp 3821 89
all 3822
imp 3823 89
= 25 613
imp 3825 89
all 3826
imp 3827 89
= 3299 5
imp 3829 89
all 3830
imp 3831 89
imp 3832 123
imp 3828 3833
spec 140 1 1777
spec 139 142 3835
spec 3834 662 3836
mp 3754 3837 1777
spec 117 142 1777
mp 3824 3838 3839
mp 2293 1777 3840
mp 2735 3841 1777
intro 3842
mp 3593 3820 3843
intro 3844
intro 3845
mp 2735 1777 1777
intro 3847
intro 3848
mp 3755 1777 3849
intro 3850
dne 3851
mp 2735 3846 3852
intro 3853
mp 3754 1777 1777
intro 3855
intro 3856
mp 3755 1777 3857
intro 3858
dne 3859
mp 3754 3854 3860
intro 3861
mp 3756 3862 1777
mp 3819 1777 3863
intro 3864
gen 3865
mp 3758 3785 3866
intro 3867
dne 3868
mp 3596 1777 3869
intro 3870
mp 215 3750 3871
intro 3872
dne 3873
mp 3596 1777 3874
intro 3875
gen 3876
mp 3589 3590 3877
intro 3878
dne 3879
intro 3880
intro 3881
gen 3882
gen 3883
intro 3884
gen 3885
mp 3524 3587 3886
mp 1685 3494 3887
intro 3888
imp 1920 119
imp 2289 3890
= 663 3385
imp 3892 89
all 3893
imp 3894 89
+ 3390 142
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 89
imp 3383 3904
imp 3905 89
imp 3906 89
imp 246 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3410 119
imp 3915 3916
all 3917
spec 1596 183 1777
spec 3918 1 3919
spec 3891 6 3920
mp 1633 3921 1777
= 915 1895
imp 3923 89
all 3924
imp 3925 89
+ 1900 403
= 17 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3926 3932
imp 3933 89
imp 3934 89
imp 1892 3935
imp 3936 89
imp 3937 89
imp 246 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3367 3946
imp 2041 3947
spec 942 17 1777
spec 3948 5 3949
mp 1592 3950 1777
mp 1566 3951 1777
mp 2250 3922 3952
intro 3953
mp 1635 1777 3954
spec 3891 5 3920
mp 1633 3956 1777
imp 3370 1920
imp 2041 3958
spec 912 17 1777
spec 3959 5 3960
mp 1592 3961 1777
mp 1568 3962 1777
mp 3518 3957 3963
intro 3964
mp 1636 3955 3965
intro 3966
intro 3967
intro 3968
gen 3969
gen 3970
gen 3971
mp 1644 3889 3972
intro 3973
imp 1633 119
imp 3518 3975
all 3976
all 3977
imp 1596 3978
all 3979
imp 1539 119
imp 3548 3981
all 3982
all 3983
ind 1596
spec 1540 1 1777
mp 1539 3986 1777
subst 1046 1 0 3987 3448
subst 2842 0 1 3988 3572
intro 3989
intro 3990
gen 3991
gen 3992
mp 3984 3985 3993
imp 3601 89
imp 3995 89
imp 2041 3996
imp 3997 89
imp 3998 89
all 3999
imp 3425 209
imp 3427 119
imp 4002 89
imp 4001 4003
imp 4004 89
imp 4005 89
imp 2895 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 1920 4011
spec 1580 17 1777
spec 4012 5 4013
mp 3518 4014 1777
imp 3425 3597
imp 3427 2842
imp 4017 89
imp 4016 4018
imp 4019 89
imp 4020 89
imp 2895 4021
imp 4022 89
imp 4023 89
all 4024
= 766 1937
imp 4026 89
all 4027
imp 4028 89
+ 1942 127
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4029 4035
imp 4036 89
imp 4037 89
imp 1935 4038
imp 4039 89
imp 4040 89
imp 246 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3674 209
imp 3676 119
imp 4051 89
imp 4050 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 3410 4060
spec 1580 127 1777
spec 4061 5 4062
mp 2289 4063 1777
= 127 17
= 142 1
mp 4017 1777 1777
intro 4067
intro 4068
mp 4019 1777 4069
intro 4070
dne 4071
mp 3427 4072 1777
refl 17
law 4074
subst 1560 17 1 4073 4075
= 2336 1937
imp 4077 89
all 4078
imp 4079 89
+ 1942 469
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 1935 4089
imp 4090 89
imp 4091 89
imp 246 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4049 2842
imp 4100 4101
= 766 2565
imp 4103 89
all 4104
imp 4105 89
+ 2570 127
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 2562 4115
imp 4116 89
imp 4117 89
imp 246 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 119
imp 2590 4127
all 4128
spec 4129 5 1777
spec 4102 1 4130
mp 1884 4131 1777
mp 2895 4132 1777
subst 2842 1 17 4076 4133
= 127 6
imp 3425 4135
= 127 5
imp 3427 4137
imp 4138 89
imp 4136 4139
mp 4138 1777 1777
intro 4141
intro 4142
mp 4140 1777 4143
intro 4144
dne 4145
mp 3427 4146 1777
subst 4066 5 17 4134 4147
mp 4065 1777 4148
intro 4149
mp 4016 1777 1777
intro 4151
intro 4152
mp 4019 1777 4153
intro 4154
dne 4155
mp 3425 4156 1777
subst 1560 17 208 4157 4075
= 183 208
refl 6
law 4160
subst 4159 5 1 4133 4161
subst 3469 208 17 4158 4162
mp 4136 1777 1777
intro 4164
intro 4165
mp 4140 1777 4166
intro 4167
dne 4168
mp 3425 4169 1777
subst 4066 6 17 4163 4170
mp 4065 1777 4171
intro 4172
mp 3427 4150 4173
intro 4174
dne 4175
intro 4176
mp 4020 1777 1777
intro 4178
intro 4179
mp 4022 1777 4180
intro 4181
dne 4182
mp 4020 4177 4183
intro 4184
mp 2895 1777 1777
intro 4186
intro 4187
mp 4022 1777 4188
intro 4189
dne 4190
mp 2895 4185 4191
intro 4192
mp 4023 4193 1777
mp 4065 1777 4194
intro 4195
gen 4196
mp 4025 4064 4197
intro 4198
dne 4199
intro 4200
mp 3995 1777 1777
intro 4202
intro 4203
mp 3997 1777 4204
intro 4205
dne 4206
mp 3995 4201 4207
intro 4208
mp 2041 1777 1777
intro 4210
intro 4211
mp 3997 1777 4212
intro 4213
dne 4214
mp 2041 4209 4215
intro 4216
mp 3998 4217 1777
mp 37 1777 4218
intro 4219
gen 4220
mp 4000 4015 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
intro 4228
gen 4229
mp 3980 3994 4230
mp 1597 3974 4231
intro 4232
imp 4000 89
= 127 208
imp 3425 4235
imp 3427 3712
imp 4237 89
imp 4236 4238
imp 4239 89
imp 4240 89
imp 2895 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
* 664 17
s 4247
= 7 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 5
= 127 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
all 4262
= 469 258
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 256 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
all 4273
spec 440 5 1777
spec 4274 1 4275
spec 438 127 4276
= 142 208
imp 3674 4278
imp 3676 4066
imp 4280 89
imp 4279 4281
imp 4282 89
imp 4283 89
imp 4049 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
spec 4287 1 1777
= 142 239
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 237 4295
imp 4296 89
= 613 258
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 256 4302
imp 4303 89
= 613 295
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 293 4309
imp 4310 89
imp 284 4311
= 613 309
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 308 4317
imp 4318 89
imp 304 4319
imp 4320 89
imp 4312 4321
imp 4322 89
imp 4304 4323
imp 1479 4324
all 4325
all 4326
= 184 1484
imp 4328 89
all 4329
imp 4330 89
+ 1489 17
= 142 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 89
imp 4327 4340
imp 4341 89
imp 4342 89
imp 4297 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
spec 2893 17 1777
* 51 17
s 4350
= 231 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 0
= 127 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
* 287 142
s 4365
= 286 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 6
= 469 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 284 4379
= 7 4366
imp 4381 89
all 4382
imp 4383 89
+ 4371 5
= 469 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 304 4392
imp 4393 89
imp 4380 4394
imp 4395 89
imp 848 4396
imp 1324 4397
all 4398
all 4399
imp 4400 4262
imp 4401 89
imp 4402 89
imp 4364 4403
imp 4404 89
spec 4346 5 1777
mp 4364 1777 1777
= 766 1885
imp 4408 89
all 4409
imp 4410 89
= 7 489
imp 4412 89
all 4413
imp 4414 89
* 1 489
+ 4416 5
= 613 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
* 914 469
s 4425
= 286 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 6
= 613 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
imp 1566 4439
= 7 4426
imp 4441 89
all 4442
imp 4443 89
+ 4431 5
= 613 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 1568 4452
imp 4453 89
imp 4440 4454
imp 4455 89
imp 4424 4456
imp 4411 4457
* 287 613
s 4459
= 286 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 6
= 620 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 284 4473
= 7 4460
imp 4475 89
all 4476
imp 4477 89
+ 4465 5
= 620 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 304 4486
imp 4487 89
imp 4474 4488
imp 4489 89
imp 629 4490
imp 3380 4491
all 4492
spec 4493 5 1777
spec 4458 1 4494
+ 620 1
= 4496 1598
imp 4497 89
all 4498
imp 4499 89
= 766 791
imp 4501 89
all 4502
imp 4503 89
+ 791 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 3460
imp 4504 4510
= 663 17
imp 4512 89
all 4513
imp 4514 89
= 663 5
imp 4516 89
all 4517
imp 4518 89
imp 123 4519
imp 4515 4520
all 4521
spec 140 6 1777
spec 4522 613 4523
spec 4511 874 4524
mp 1324 4525 1777
spec 117 613 1777
mp 4500 4526 4527
mp 1602 4495 4528
mp 848 4529 1777
intro 4530
intro 4531
gen 4532
gen 4533
mp 4400 1777 4534
mp 4261 4535 1777
intro 4536
mp 4402 4407 4537
intro 4538
mp 4405 4406 4539
intro 4540
mp 4348 4349 4541
intro 4542
mp 2895 1777 4543
* 1606 17
s 4545
= 286 4546
imp 4547 89
all 4548
imp 4549 89
* 1 4546
+ 4551 6
= 127 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
= 663 4546
imp 4560 89
all 4561
imp 4562 89
+ 4551 142
= 127 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
* 1893 127
s 4572
= 2336 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 469
= 142 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
= 7 4573
imp 4587 89
all 4588
imp 4589 89
+ 4578 5
= 142 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 4066
imp 4586 4599
* 2186 142
s 4601
= 184 4602
imp 4603 89
all 4604
imp 4605 89
* 1 4602
+ 4607 17
= 469 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4606 4613
imp 4614 89
= 7 4602
imp 4616 89
all 4617
imp 4618 89
+ 4607 5
= 469 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 119
imp 4615 4628
all 4629
= 184 489
imp 4631 89
all 4632
imp 4633 89
+ 4416 17
= 613 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4424 119
imp 4642 4643
all 4644
all 4645
= 620 563
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 561 4651
imp 4652 89
= 620 718
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 717 4658
imp 4659 89
imp 4660 119
imp 4653 4661
all 4662
all 4663
all 4664
spec 731 17 1777
spec 4665 5 4666
spec 4646 662 4667
spec 4630 127 4668
spec 4600 208 4669
mp 4571 4670 1777
imp 3425 4559
= 7 4546
imp 4673 89
all 4674
imp 4675 89
+ 4551 5
= 127 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4676 4682
imp 4683 89
imp 3427 4684
imp 4685 89
imp 4672 4686
= 2336 664
imp 4688 89
all 4689
imp 4690 89
= 1799 874
imp 4692 89
all 4693
imp 4694 89
* 874 127
s 4696
= 7 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 5
= 142 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
= 286 4573
imp 4711 89
all 4712
imp 4713 89
+ 4578 6
= 142 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 3674 4722
imp 3676 4598
imp 4724 89
imp 4723 4725
imp 4726 89
imp 4710 4727
imp 4695 4728
imp 1602 4397
all 4730
spec 4731 142 1777
spec 4729 1 4732
spec 107 662 1777
mp 4691 4733 4734
mp 4261 4735 1777
mp 4672 1777 1777
intro 4737
intro 4738
mp 4687 4736 4739
intro 4740
dne 4741
mp 3425 4742 1777
mp 4559 4671 4743
intro 4744
mp 4236 1777 4745
spec 4600 1 4669
mp 4571 4747 1777
mp 4685 1777 1777
intro 4749
intro 4750
mp 4687 4736 4751
intro 4752
dne 4753
mp 3427 4754 1777
mp 4684 4748 4755
intro 4756
mp 4237 4746 4757
intro 4758
mp 4240 4544 4759
intro 4760
mp 4243 4290 4761
intro 4762
mp 4289 1777 4763
intro 4764
gen 4765
mp 4263 4277 4766
intro 4767
dne 4768
intro 4769
mp 897 1777 1777
intro 4771
intro 4772
mp 899 1777 4773
intro 4774
dne 4775
mp 897 4770 4776
intro 4777
mp 881 1777 1777
intro 4779
intro 4780
mp 899 1777 4781
intro 4782
dne 4783
mp 881 4778 4784
intro 4785
mp 900 1777 1777
intro 4787
intro 4788
mp 902 1777 4789
intro 4790
dne 4791
mp 900 4786 4792
intro 4793
mp 246 1777 1777
intro 4795
intro 4796
mp 902 1777 4797
intro 4798
dne 4799
mp 246 4794 4800
intro 4801
mp 903 4802 1777
mp 4246 1777 4803
intro 4804
gen 4805
mp 905 1777 4806
intro 4807
dne 4808
mp 4234 1777 4809
intro 4810
gen 4811
mp 908 1777 4812
intro 4813
dne 4814
intro 4815
gen 4816
gen 4817
mp 1581 4233 4818
intro 4819
= 17 0
= 663 4351
imp 4822 89
all 4823
imp 4824 89
+ 4356 142
= 127 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
= 7 4351
imp 4834 89
all 4835
imp 4836 89
+ 4356 5
= 127 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 3712
imp 4833 4846
* 51 127
s 4848
= 184 4849
imp 4850 89
all 4851
imp 4852 89
* 1 4849
+ 4854 17
= 142 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4853 4860
imp 4861 89
= 7 4849
imp 4863 89
all 4864
imp 4865 89
+ 4854 5
= 142 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 119
imp 4862 4875
all 4876
= 613 563
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 561 4882
imp 4883 89
= 613 718
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 717 4889
imp 4890 89
imp 4891 119
imp 4884 4892
all 4893
all 4894
all 4895
spec 731 5 1777
spec 4896 1 4897
spec 729 0 4898
spec 4877 17 4899
spec 4847 0 4900
mp 1295 4901 1777
mp 246 4902 1777
intro 4903
mp 1295 1777 1777
intro 4905
intro 4906
mp 1529 1777 4907
intro 4908
dne 4909
mp 1295 4904 4910
intro 4911
mp 324 1777 1777
intro 4913
intro 4914
mp 1529 1777 4915
intro 4916
dne 4917
mp 324 4912 4918
intro 4919
mp 1530 1777 1777
intro 4921
intro 4922
mp 1532 1777 4923
intro 4924
dne 4925
mp 1530 4920 4926
intro 4927
mp 1532 1777 4797
intro 4929
dne 4930
mp 246 4928 4931
intro 4932
mp 1533 4933 1777
mp 4821 1777 4934
intro 4935
gen 4936
mp 1535 1777 4937
intro 4938
dne 4939
mp 1077 1777 4940
intro 4941
gen 4942
mp 1538 1777 4943
intro 4944
dne 4945
intro 4946
gen 4947
mp 1541 4820 4948
intro 4949
spec 1040 1 1777
imp 136 1053
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
+ 17 51
= 59 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 1052 4962
imp 4963 89
imp 4964 89
all 4965
+ 1 51
= 4967 51
imp 4968 89
spec 1282 4967 1777
= 0 1
imp 4971 89
imp 349 4972
spec 204 0 1777
spec 4973 1 4974
imp 1354 349
spec 1367 5 1777
spec 4976 1 4977
mp 1004 4978 1777
mp 349 4975 4979
subst 1046 1 0 1777 3448
mp 4971 4980 4981
intro 4982
+ 0 51
= 4967 4984
= 8 2
imp 4986 1077
spec 40 1 1777
spec 39 0 4988
spec 4987 51 4989
+ 5 51
= 4991 1
= 1 4984
spec 3 51 1777
refl 4984
law 4995
subst 4993 4984 51 4994 4996
subst 4992 51 4984 4997 1777
mp 4985 4990 4998
mp 206 4983 4999
intro 5000
mp 4969 4970 5001
imp 736 1053
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
spec 5005 1 1777
imp 384 89
spec 221 1 1777
spec 220 17 5010
spec 1380 1 1777
mp 1052 5012 1777
= 70 127
imp 5014 89
all 5015
imp 5016 89
= 70 150
imp 5018 89
all 5019
imp 5020 89
imp 5021 1076
imp 5017 5022
spec 1395 1 1777
spec 1394 5 5024
spec 5023 51 5025
imp 1482 2030
imp 5027 89
imp 5028 89
imp 959 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 1076
spec 1521 1 1777
spec 1520 17 5039
= 231 266
imp 5041 89
all 5042
imp 5043 89
imp 1045 349
imp 5044 5045
imp 123 349
imp 345 5047
all 5048
spec 140 51 1777
spec 5049 266 5050
spec 5046 1 5051
spec 117 51 1777
mp 5044 5052 5053
mp 1045 1777 1777
intro 5055
intro 5056
mp 1051 1777 5057
intro 5058
dne 5059
mp 1045 5054 5060
mp 349 5040 5061
mp 384 5062 1777
spec 5038 5 5063
mp 1427 5064 1777
mp 388 5026 5065
mp 4961 5066 1777
mp 1376 5013 5067
intro 5068
mp 5009 5011 5069
mp 136 1777 5070
mp 1052 5071 1777
intro 5072
mp 4953 5008 5073
intro 5074
intro 5075
mp 4961 1777 1777
intro 5077
intro 5078
mp 4963 1777 5079
intro 5080
dne 5081
mp 4961 5076 5082
intro 5083
mp 4963 1777 2399
intro 5085
dne 5086
mp 1052 5084 5087
intro 5088
mp 4964 5089 1777
mp 5007 1777 5090
intro 5091
gen 5092
mp 4966 5002 5093
intro 5094
dne 5095
mp 4956 1777 5096
intro 5097
gen 5098
mp 1039 4951 5099
intro 5100
dne 5101
gen 5102
mp 1528 4950 5103
intro 5104
imp 5037 89
all 5106
spec 1040 17 1777
* 142 1
= 5109 17
imp 5110 89
all 5111
imp 5112 89
= 5109 5
imp 5114 89
all 5115
imp 5116 89
* 469 1
= 5118 17
imp 5119 89
all 5120
imp 5121 89
= 5118 5
imp 5123 89
all 5124
imp 5125 89
imp 1076 5126
imp 5122 5127
* 613 1
= 5129 17
imp 5130 89
all 5131
imp 5132 89
= 5129 5
imp 5134 89
all 5135
imp 5136 89
imp 1076 5137
imp 5133 5138
all 5139
spec 1106 127 1777
spec 5140 1 5141
spec 5128 5 5142
= 231 469
imp 5144 89
all 5145
imp 5146 89
imp 1854 975
all 5148
all 5149
imp 5150 2884
imp 5151 89
imp 5152 89
imp 959 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 5126
imp 5147 5162
spec 1399 127 1777
spec 5163 1 5164
mp 464 5165 1777
mp 5037 5166 1777
mp 5117 5143 5167
imp 5150 1873
imp 5169 89
imp 5170 89
imp 959 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 5038
imp 1932 975
all 5181
all 5182
imp 5183 1951
imp 5184 89
imp 5185 89
imp 959 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5161 1076
imp 5194 5195
all 5196
imp 2559 975
all 5198
all 5199
imp 5200 2579
imp 5201 89
imp 5202 89
imp 959 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 1510
all 5212
all 5213
imp 1790 5214
spec 1515 127 1777
spec 5215 17 5216
mp 147 5217 1777
spec 5197 1 5218
spec 5180 5 5219
mp 5037 5220 1777
mp 1427 5221 1777
mp 388 5168 5222
mp 5113 1777 5223
intro 5224
gen 5225
mp 5107 5108 5226
intro 5227
dne 5228
intro 5229
gen 5230
intro 5231
intro 5232
gen 5233
gen 5234
mp 1522 5105 5235
intro 5236
imp 2435 975
all 5238
all 5239
imp 5240 2456
imp 5241 89
imp 5242 89
imp 959 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 2520 975
all 5252
all 5253
imp 5254 2541
imp 5255 89
imp 5256 89
imp 959 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 5117
+ 2555 613
= 184 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 975
all 5272
all 5273
+ 824 142
s 5275
* 5276 5
s 5277
= 766 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 127
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 5274 5292
imp 5293 89
imp 5294 89
imp 959 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 5126
all 5304
imp 5150 2480
imp 5306 89
imp 5307 89
imp 959 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5183 4038
imp 5317 89
imp 5318 89
imp 959 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
+ 2630 613
= 184 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 975
all 5333
all 5334
+ 1928 142
s 5336
* 5337 5
s 5338
= 766 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 127
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5335 5353
imp 5354 89
imp 5355 89
imp 959 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 1102
all 5365
all 5366
imp 5327 5367
spec 1474 142 1777
spec 5368 17 5369
mp 5316 5370 1777
spec 5305 1 5371
spec 5266 5 5372
imp 612 975
all 5374
all 5375
imp 5376 2724
imp 5377 89
imp 5378 89
imp 959 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
subst 5387 127 143 2739 1777
mp 5251 5373 5388
mp 362 1777 5389
intro 5390
gen 5391
mp 146 1777 5392
intro 5393
dne 5394
intro 5395
intro 5396
gen 5397
gen 5398
intro 5399
gen 5400
gen 5401
mp 1516 5237 5402
intro 5403
+ 791 874
= 184 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 975
all 5410
all 5411
+ 613 662
s 5413
* 5414 5
s 5415
= 766 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 127
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5429 89
imp 5412 5430
imp 5431 89
imp 5432 89
imp 959 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 1102
all 5442
imp 1471 5443
all 5444
imp 2804 975
all 5446
all 5447
imp 5448 2825
imp 5449 89
imp 5450 89
imp 959 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1076
all 5460
ind 1471
imp 2842 1102
spec 1402 5 1777
spec 5463 1 5464
imp 1482 2858
imp 5466 89
imp 5467 89
imp 959 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5037 2842
imp 5476 5477
imp 5161 119
imp 5179 5479
all 5480
spec 1431 17 1777
spec 5481 5 5482
spec 5478 1 5483
mp 1427 5484 1777
imp 5376 1663
imp 5486 89
imp 5487 89
imp 959 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
subst 5496 2903 17 2905 1777
mp 1354 5485 5497
mp 119 5465 5498
intro 5499
gen 5500
mp 5461 5462 5501
+ 824 620
= 184 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 975
all 5508
all 5509
+ 620 469
s 5511
* 5512 5
s 5513
= 766 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 127
= 17 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
imp 5527 89
imp 5510 5528
imp 5529 89
imp 5530 89
imp 959 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
s 148
* 5540 1
= 5 5541
imp 5542 89
imp 5539 5543
imp 5544 89
imp 5545 89
all 5546
s 1433
= 184 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 975
all 5553
all 5554
s 1442
* 5556 5
s 5557
= 766 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 127
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 5555 5572
imp 5573 89
imp 5574 89
imp 959 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
s 5503
= 184 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 975
all 5589
all 5590
s 5512
* 5592 5
s 5593
= 766 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 127
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 5591 5608
imp 5609 89
imp 5610 89
imp 959 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
+ 1928 791
= 184 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 975
all 5625
all 5626
* 5548 5
s 5628
= 766 5629
imp 5630 89
all 5631
imp 5632 89
* 1 5629
+ 5634 127
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5633 5640
imp 5641 89
imp 5642 89
imp 5627 5643
imp 5644 89
imp 5645 89
imp 959 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
+ 469 127
s 5655
* 5656 1
= 5 5657
imp 5658 89
imp 5654 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5619 5664
spec 1364 150 1777
spec 5665 1 5666
+ 127 6
s 150
+ 142 183
= 5670 1
+ 5 127
+ 51 5672
= 1 5540
= 5540 1
+ 5672 51
+ 17 142
+ 5677 51
= 5678 1
+ 5 3285
+ 17 231
+ 51 25
= 5681 5682
+ 127 8
+ 5 128
= 5684 5685
all 5686
spec 34 5 1777
spec 5687 51 5688
spec 5683 127 5689
+ 5 3309
+ 17 3236
= 5692 25
refl 5691
law 5694
subst 5693 3309 3285 3313 5695
+ 5677 1
+ 17 143
= 5697 5698
= 174 5684
all 5700
spec 23 5 1777
spec 5701 127 5702
spec 5699 51 5703
subst 5679 5691 5680 5696 5704
subst 5679 5680 5673 5690 5705
s 5672
= 1 5678
+ 5672 0
s 5709
+ 5677 0
s 5711
= 5712 208
add0 5672
law 5714
refl 5710
law 5716
subst 5713 5709 5672 5715 5717
addS 5672 0
law 5719
subst 5679 5710 5707 5718 5720
refl 5676
law 5722
subst 5708 5676 5707 5721 5723
= 5540 208
spec 3311 5 3312
refl 5669
law 5727
subst 5725 150 5672 5726 5728
subst 5675 5707 5676 5724 5729
subst 5675 5676 5673 5706 5730
subst 5674 5669 5673 5731 5728
+ 51 5
+ 127 5733
+ 51 17
+ 142 5735
= 5736 1
+ 51 150
+ 51 148
= 5739 231
refl 5738
law 5741
subst 5740 150 5672 5726 5742
spec 3228 5 3234
subst 5737 5738 5673 5743 5744
= 5670 143
= 25 42
spec 15 5 1777
spec 5747 51 5748
= 1 4957
= 4957 1
+ 5 0
s 5752
s 2903
= 5754 208
add0 5
law 5756
refl 5753
law 5758
subst 5755 5752 5 5757 5759
addS 5 0
law 5761
subst 5751 5753 6 5760 5762
refl 4991
law 5764
subst 5750 4991 6 5763 5765
subst 3469 4991 5733 5749 5766
refl 5668
law 5768
subst 5746 6 5733 5767 5769
subst 5671 5734 5673 5745 5770
subst 5671 5673 5669 5732 5771
subst 5496 5668 5669 5772 1777
mp 5583 5667 5773
subst 278 5 5541 1777 3736
* 1 5540
* 5 5656
= 5777 1
* 1 17
* 1 142
+ 5779 5780
+ 1 5781
* 5656 5
= 1 5783
= 5783 1
+ 51 5677
* 5786 1
+ 127 469
+ 51 5788
* 5789 5
= 5790 1
* 5677 1
+ 55 5792
* 5788 5
+ 232 5794
= 5795 1
+ 1 5792
+ 5 5794
= 5798 8
= 5794 1
+ 70 5109
* 469 5
+ 163 5802
= 5803 1
+ 5779 5109
* 5 127
+ 5806 5802
+ 5806 1
= 5807 5808
* 1 469
= 5118 5810
spec 66 142 1777
spec 5811 1 5812
refl 5805
law 5814
subst 5809 5109 5780 5813 5815
+ 1 5802
= 5803 5817
* 1 127
= 358 5819
spec 66 17 1777
spec 5820 1 5821
refl 5801
law 5823
subst 5818 70 5779 5822 5824
subst 5804 5805 5781 5816 5825
* 5788 1
+ 358 5118
= 5827 5828
+ 142 5
* 5830 1
+ 5109 59
= 5831 5832
all 5833
spec 80 17 1777
spec 5834 142 5835
spec 5829 1 5836
subst 5800 5801 5781 5826 5837
refl 5797
law 5839
subst 5799 5792 5781 5838 5840
+ 1 5794
= 5795 5842
spec 56 1 1777
refl 5793
law 5845
subst 5843 55 1 5844 5846
subst 5796 5797 5782 5841 5847
* 5789 1
+ 55 5827
= 5849 5850
* 5733 1
+ 55 59
= 5852 5853
all 5854
spec 80 51 1777
spec 5855 5677 5856
spec 5851 1 5857
subst 5791 5793 5782 5848 5858
= 5783 64
= 5656 1
+ 5788 51
= 5862 1
+ 17 3224
+ 127 231
+ 51 128
= 5865 5866
+ 142 8
+ 5 143
= 5868 5869
all 5870
spec 34 17 1777
spec 5871 51 5872
spec 5867 142 5873
+ 127 3238
= 5875 128
refl 5692
law 5877
subst 5876 3236 3224 3244 5878
+ 5788 1
+ 127 1786
= 5880 5881
+ 5830 1
= 5883 5868
all 5884
spec 23 17 1777
spec 5885 142 5886
spec 5882 51 5887
subst 5863 5692 5864 5879 5888
subst 5863 5864 5786 5874 5889
s 5677
= 1 5862
+ 5788 0
s 5893
= 5894 208
add0 5677
law 5896
refl 5712
law 5898
subst 5895 5711 5677 5897 5899
addS 5677 0
law 5901
subst 5863 5712 5891 5900 5902
refl 5678
law 5904
subst 5892 5678 5891 5903 5905
= 5656 208
spec 3242 17 3243
refl 5540
law 5909
subst 5907 148 5677 5908 5910
subst 5861 5891 5678 5906 5911
subst 5861 5678 5786 5890 5912
refl 5541
law 5914
subst 5860 5540 5786 5913 5915
subst 5785 5787 5782 5859 5916
subst 5784 5541 5782 5917 5915
* 1 5786
* 5 5789
= 5920 1
* 1 5677
+ 52 5922
* 5 51
* 5 5788
+ 5924 5925
= 5926 1
+ 1 5922
+ 5 5925
= 5929 8
* 5 128
+ 5806 59
= 5931 5932
spec 74 1 1777
spec 73 17 5934
spec 5933 142 5935
refl 5928
law 5937
subst 5930 5922 5781 5936 5938
+ 1 5925
= 5926 5940
spec 53 1 1777
refl 5923
law 5943
subst 5941 52 1 5942 5944
subst 5927 5928 5782 5939 5945
* 5 231
+ 5924 59
= 5947 5948
spec 73 51 5934
spec 5949 5677 5950
subst 5921 5923 5782 5946 5951
= 5777 59
refl 5776
law 5954
subst 5953 5540 5786 5913 5955
subst 5778 5919 5782 5952 5956
subst 5778 5782 5541 5918 5957
= 5118 69
imp 5959 89
all 5960
imp 5961 89
imp 5122 5962
= 5129 69
imp 5964 89
all 5965
imp 5966 89
imp 5133 5967
all 5968
spec 369 127 1777
spec 5969 1 5970
spec 5963 5540 5971
imp 5654 5126
spec 5973 1 1777
mp 5539 5974 1777
mp 5117 5972 5975
subst 5126 5776 5541 5958 5976
subst 5126 5541 5 5775 5977
intro 5978
mp 5542 1777 1777
intro 5980
intro 5981
mp 5544 1777 5982
intro 5983
dne 5984
mp 5542 5979 5985
intro 5986
mp 5539 1777 1777
intro 5988
intro 5989
mp 5544 1777 5990
intro 5991
dne 5992
mp 5539 5987 5993
intro 5994
mp 5545 5995 1777
mp 5113 1777 5996
intro 5997
gen 5998
mp 5547 5774 5999
intro 6000
dne 6001
intro 6002
gen 6003
intro 6004
gen 6005
mp 5445 5502 6006
intro 6007
gen 6008
gen 6009
mp 1475 5404 6010
intro 6011
imp 1602 975
all 6013
all 6014
imp 6015 3507
imp 6016 89
imp 6017 89
imp 959 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6015 1622
imp 6027 89
imp 6028 89
imp 959 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 119
imp 6026 6038
all 6039
all 6040
imp 1431 6041
all 6042
imp 978 3537
imp 6044 89
imp 6045 89
imp 959 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 1307 119
imp 6054 6055
all 6056
all 6057
ind 1431
spec 1308 1 1777
mp 1307 6060 1777
subst 1046 1 51 6061 3448
spec 1308 5 1777
mp 6054 6063 1777
subst 2842 51 1 6062 6064
intro 6065
intro 6066
gen 6067
gen 6068
mp 6058 6059 6069
= 17 408
imp 6071 89
imp 5037 6072
imp 6073 89
imp 6074 89
all 6075
imp 1889 975
all 6077
all 6078
imp 6079 1909
imp 6080 89
imp 6081 89
imp 959 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
= 5 672
imp 6091 89
imp 5161 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6090 6097
spec 1364 17 1777
spec 6098 5 6099
mp 6026 6100 1777
= 17 672
imp 6102 89
imp 5161 6103
imp 6104 89
imp 6105 89
all 6106
imp 6079 2278
imp 6108 89
imp 6109 89
imp 959 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 3380 975
all 6119
all 6120
imp 6121 3399
imp 6122 89
imp 6123 89
imp 959 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
* 664 1
= 5 6133
imp 6134 89
imp 5327 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6132 6140
spec 1364 127 1777
spec 6141 5 6142
mp 6118 6143 1777
= 4247 1
mp 6102 1777 1777
intro 6146
intro 6147
mp 6104 1777 6148
intro 6149
dne 6150
subst 1560 17 672 6151 4075
= 4247 6133
imp 5183 4089
imp 6154 89
imp 6155 89
imp 959 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 5327 2842
imp 6164 6165
imp 5200 4115
imp 6167 89
imp 6168 89
imp 959 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 119
imp 5211 6178
all 6179
spec 6180 5 1777
spec 6166 1 6181
= 127 669
imp 6183 89
imp 5179 6184
mp 5179 1777 1777
intro 6186
intro 6187
mp 6185 1777 6188
intro 6189
dne 6190
mp 5179 6182 6191
mp 5161 1777 1777
intro 6193
intro 6194
mp 6104 1777 6195
intro 6196
dne 6197
mp 5161 6192 6198
refl 669
law 6200
subst 6153 5 1 6199 6201
subst 6145 672 17 6152 6202
mp 6183 1777 1777
intro 6204
intro 6205
mp 6185 1777 6206
intro 6207
dne 6208
subst 4066 669 17 6203 6209
mp 4065 1777 6210
intro 6211
gen 6212
mp 6107 6144 6213
intro 6214
dne 6215
mp 37 1777 6216
intro 6217
gen 6218
mp 6076 6101 6219
intro 6220
dne 6221
intro 6222
intro 6223
gen 6224
gen 6225
intro 6226
gen 6227
mp 6043 6070 6228
mp 1432 6012 6229
intro 6230
spec 92 5 1777
subst 1102 5 1 1777 6232
intro 6233
gen 6234
gen 6235
mp 1403 6231 6236
intro 6237
imp 3597 89
all 6239
spec 442 5 1777
mp 345 6241 1777
= 17 58
imp 6243 89
imp 1004 6244
imp 6245 89
imp 6246 89
all 6247
= 184 664
imp 6249 89
all 6250
imp 6251 89
imp 6252 975
all 6253
all 6254
* 914 5
s 6256
= 663 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 142
= 17 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
imp 6270 89
imp 6255 6271
imp 6272 89
imp 6273 89
imp 959 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
spec 1364 1 1777
spec 1363 5 6283
subst 5387 17 208 1777 1777
mp 6282 6284 6285
= 5109 127
imp 6287 89
all 6288
imp 6289 89
spec 6288 1 1777
* 142 5
= 6292 1
subst 1560 17 58 1777 4075
= 6292 64
refl 358
law 6296
subst 6295 127 6 1777 6297
subst 6293 58 17 6294 6298
mp 359 6291 6299
intro 6300
intro 6301
mp 6243 1777 1777
intro 6303
intro 6304
mp 6245 1777 6305
intro 6306
dne 6307
mp 6243 6302 6308
intro 6309
mp 1004 1777 1777
intro 6311
intro 6312
mp 6245 1777 6313
intro 6314
dne 6315
mp 1004 6310 6316
intro 6317
mp 6246 6318 1777
mp 6290 1777 6319
intro 6320
gen 6321
mp 6248 6286 6322
intro 6323
dne 6324
mp 362 1777 6325
intro 6326
gen 6327
mp 6240 6242 6328
intro 6329
dne 6330
intro 6331
intro 6332
gen 6333
gen 6334
mp 1400 6238 6335
intro 6336
= 5109 2953
imp 6338 89
all 6339
= 5118 127
imp 6341 89
all 6342
imp 6343 89
+ 3205 1
= 6345 142
imp 6346 89
all 6347
imp 6348 89
subst 1560 17 0 1777 4075
spec 102 142 1777
subst 5137 0 17 6350 6351
intro 6352
= 128 0
imp 6354 89
all 6355
imp 6356 89
spec 1386 17 1777
+ 3214 1
+ 0 142
= 6359 6360
imp 6361 89
all 6362
imp 6363 89
+ 0 5
= 5883 6365
imp 6366 89
all 6367
imp 6368 89
= 143 0
imp 6370 89
all 6371
imp 6372 89
imp 6369 6373
= 3251 18
imp 6375 89
all 6376
imp 6377 89
imp 6378 1978
all 6379
spec 181 17 1777
spec 6380 0 6381
spec 6374 127 6382
= 6345 6360
imp 6384 89
all 6385
imp 6386 89
= 6359 3205
imp 6388 89
all 6389
imp 6390 89
= 3248 3216
imp 6392 89
all 6393
imp 6394 89
+ 3216 1
= 6396 5
imp 6397 89
all 6398
imp 6399 89
= 3248 5
imp 6401 89
all 6402
imp 6403 89
imp 6400 6404
imp 6395 6405
+ 0 127
+ 469 613
+ 6408 1
= 6409 17
imp 6410 89
all 6411
imp 6412 89
= 6409 5
imp 6414 89
all 6415
imp 6416 89
imp 123 6417
imp 6413 6418
all 6419
+ 17 127
spec 140 6421 1777
spec 6420 2953 6422
spec 6406 6407 6423
= 6421 2953
= 3214 1
imp 6426 6404
spec 125 6421 1777
spec 6427 2953 6428
= 1 3205
spec 3311 17 3312
refl 2953
law 6432
subst 6430 2953 6421 6431 6433
mp 6425 6429 6434
mp 6391 6424 6435
= 143 6360
imp 6437 89
all 6438
imp 6439 89
= 6396 469
imp 6441 89
all 6442
imp 6443 89
imp 1790 6400
imp 6444 6445
+ 1713 1
= 6447 17
imp 6448 89
all 6449
imp 6450 89
= 6447 5
imp 6452 89
all 6453
imp 6454 89
imp 123 6455
imp 6451 6456
all 6457
spec 140 2953 1777
spec 6458 127 6459
spec 6446 6407 6460
mp 6349 6461 1777
= 127 6407
imp 4066 1790
spec 125 127 1777
spec 6464 6407 6465
= 1 6360
spec 3 127 1777
refl 6407
law 6469
subst 6467 6407 127 6468 6470
mp 6463 6466 6471
mp 6440 6462 6472
mp 6387 6436 6473
mp 6364 6383 6474
mp 6357 6358 6475
mp 4821 6353 6476
intro 6477
+ 5802 1
= 6479 142
imp 6480 89
all 6481
imp 6482 89
= 6345 5802
imp 6484 89
all 6485
imp 6486 89
* 613 17
= 6396 6488
imp 6489 89
all 6490
imp 6491 89
+ 6488 1
= 6493 5
imp 6494 89
all 6495
imp 6496 89
imp 6497 6400
imp 6492 6498
spec 6458 5109 6459
spec 6499 127 6500
= 2953 5109
= 3205 1
imp 6503 6400
spec 125 2953 1777
spec 6504 5109 6505
= 1 5802
refl 5109
law 6508
subst 6507 5109 2953 1777 6509
mp 6502 6506 6510
mp 6487 6501 6511
* 469 17
+ 6513 1
= 6514 142
imp 6515 89
all 6516
imp 6517 89
= 6479 6513
imp 6519 89
all 6520
imp 6521 89
* 613 127
= 6493 6523
imp 6524 89
all 6525
imp 6526 89
+ 6523 1
= 6528 5
imp 6529 89
all 6530
imp 6531 89
imp 6532 6497
imp 6527 6533
* 620 127
+ 6535 1
= 6536 17
imp 6537 89
all 6538
imp 6539 89
= 6536 5
imp 6541 89
all 6542
imp 6543 89
imp 123 6544
imp 6540 6545
all 6546
spec 140 5109 1777
spec 6547 6292 6548
spec 6534 127 6549
= 1786 469
imp 6551 89
all 6552
imp 6553 89
= 3299 613
imp 6555 89
all 6556
imp 6557 89
* 613 5
= 6493 6559
imp 6560 89
all 6561
imp 6562 89
imp 123 6563
imp 6558 6564
= 4496 620
imp 6566 89
all 6567
imp 6568 89
* 620 17
+ 6570 1
* 620 5
= 6571 6572
imp 6573 89
all 6574
imp 6575 89
imp 123 6576
imp 6569 6577
all 6578
= 4505 127
imp 6580 89
all 6581
imp 6582 89
* 791 17
+ 6584 1
= 6585 163
imp 6586 89
all 6587
imp 6588 89
imp 123 6589
imp 6583 6590
all 6591
all 6592
spec 172 142 1777
spec 6593 142 6594
spec 6579 1 6595
spec 6565 5 6596
spec 107 142 1777
mp 6554 6597 6598
imp 392 384
spec 221 5 1777
spec 6600 1 6601
mp 215 6602 1777
mp 219 6599 6603
mp 6522 6550 6604
= 6292 127
= 6513 1
imp 6607 6532
spec 125 6292 1777
spec 6608 127 6609
mp 6606 6610 1777
mp 6518 6605 6611
mp 6483 6512 6612
mp 6349 6478 6613
mp 6344 1777 6614
intro 6615
= 5129 142
imp 6617 89
all 6618
imp 6619 89
spec 6618 1 1777
+ 142 5118
= 6622 3205
+ 1 6559
= 6624 3310
= 6559 142
imp 6625 6626
+ 1 6570
= 6628 13
= 6570 5
imp 6629 6630
all 6631
spec 46 5118 1777
spec 6632 127 6633
spec 6627 142 6634
+ 469 6559
= 6636 1
+ 6513 5118
+ 6523 6559
= 6639 1
* 469 25
* 613 150
= 6642 1
= 6642 5129
refl 6641
law 6645
subst 6644 25 5 1777 6646
subst 6643 5802 3205 1777 6647
= 1 6642
* 613 128
+ 6523 5129
= 6650 6651
* 620 8
* 620 1
+ 6572 6654
= 6653 6655
all 6656
spec 74 469 1777
spec 6657 17 6658
spec 6652 1 6659
subst 6649 6641 6638 6660 6646
subst 6640 6641 3205 6648 6661
= 6636 6624
= 1 6523
refl 6513
law 6665
subst 6664 6513 142 1777 6666
refl 6622
law 6668
subst 6663 142 6513 6667 6669
subst 6637 6638 3205 6662 6670
mp 6623 6635 6671
mp 6341 6621 6672
intro 6673
mp 6620 1777 6674
intro 6675
gen 6676
mp 122 1777 6677
intro 6678
dne 6679
mp 6344 1777 6680
intro 6681
mp 215 6616 6682
intro 6683
dne 6684
mp 6344 1777 6685
intro 6686
gen 6687
mp 6340 1777 6688
intro 6689
dne 6690
mp 5113 1777 6691
intro 6692
gen 6693
mp 361 1777 6694
intro 6695
dne 6696
intro 6697
intro 6698
gen 6699
gen 6700
gen 6701
mp 1396 6337 6702
intro 6703
mp 1385 3570 1777
mp 112 6705 3575
intro 6706
gen 6707
mp 1387 6704 6708
intro 6709
= 51 1
imp 6711 89
imp 1045 6712
spec 204 51 1777
spec 6713 1 6714
mp 1045 6715 5060
subst 1046 1 51 1777 3448
mp 6711 6716 6717
intro 6718
spec 1377 1 1777
mp 1376 6720 1777
mp 276 6719 6721
intro 6722
intro 6723
gen 6724
mp 1381 6710 6725
intro 6726
spec 1371 1 1777
spec 1370 51 6728
mp 1376 6729 1777
spec 97 1 1777
mp 97 6730 6731
intro 6732
gen 6733
mp 1378 6727 6734
intro 6735
spec 3718 1 3719
imp 207 136
imp 1102 6738
spec 1085 5 1777
spec 6739 1 6740
mp 1076 6741 1777
mp 207 6742 1777
mp 123 6737 6743
spec 1085 1 1777
spec 1084 5 6745
mp 388 6746 1777
mp 1078 6747 1777
mp 219 6744 6748
mp 119 1777 6749
intro 6750
subst 278 5 0 1777 3736
subst 119 0 5 6752 1777
intro 6753
= 48 17
imp 6755 89
all 6756
imp 6757 89
spec 1071 5 1777
subst 275 1 0 1777 1777
mp 6758 6759 6760
mp 1077 6754 6761
subst 1046 1 5 6762 3448
mp 119 1777 6763
intro 6764
mp 207 6751 6765
intro 6766
dne 6767
mp 119 1777 6768
intro 6769
subst 2842 0 1 4981 1777
intro 6771
spec 1071 1 1777
subst 388 5 0 1777 1777
mp 1070 6773 6774
mp 206 6772 6775
mp 119 1777 6776
intro 6777
mp 1078 6770 6778
intro 6779
dne 6780
intro 6781
intro 6782
gen 6783
gen 6784
mp 1372 6736 6785
intro 6786
imp 1320 349
all 6788
imp 1367 6789
all 6790
imp 1307 349
all 6792
ind 1367
spec 340 0 1777
subst 349 51 1 6062 6795
intro 6796
gen 6797
mp 6793 6794 6798
= 5 408
imp 6800 89
imp 5037 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6037 6806
spec 1364 5 1777
spec 6807 1 6808
mp 1320 6809 1777
subst 278 5 1355 1777 3736
= 231 403
imp 6812 89
all 6813
imp 6814 89
= 231 662
imp 6816 89
all 6817
imp 6818 89
= 231 669
imp 6820 89
all 6821
imp 6822 89
imp 349 6823
imp 6819 6824
spec 356 183 1777
spec 6825 1 6826
spec 340 17 1777
mp 6815 6827 6828
imp 5037 349
spec 6830 1 1777
mp 1354 6831 1777
mp 349 6829 6832
subst 349 1355 5 6811 6833
intro 6834
mp 1356 1777 1777
intro 6836
intro 6837
mp 1358 1777 6838
intro 6839
dne 6840
mp 1356 6835 6841
intro 6842
mp 1354 1777 1777
intro 6844
intro 6845
mp 1358 1777 6846
intro 6847
dne 6848
mp 1354 6843 6849
intro 6850
mp 1359 6851 1777
mp 345 1777 6852
intro 6853
gen 6854
mp 1361 6810 6855
intro 6856
dne 6857
intro 6858
gen 6859
intro 6860
gen 6861
mp 6791 6799 6862
mp 1368 6787 6863
intro 6864
imp 6076 89
= 127 672
imp 6867 89
imp 5161 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
= 142 6133
imp 6874 89
imp 5327 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
spec 6878 1 1777
= 142 952
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 951 6886
imp 6887 89
= 613 967
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 966 6893
imp 6894 89
imp 4304 6895
imp 1479 6896
all 6897
all 6898
imp 6899 4340
imp 6900 89
imp 6901 89
imp 6888 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
spec 5159 17 1777
= 267 4351
imp 6909 89
all 6910
imp 6911 89
+ 4356 51
= 127 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6912 6918
imp 6919 89
= 962 4366
imp 6921 89
all 6922
imp 6923 89
+ 4371 960
= 469 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 848 6932
imp 1324 6933
all 6934
all 6935
imp 6936 4262
imp 6937 89
imp 6938 89
imp 6920 6939
imp 6940 89
spec 6905 5 1777
mp 6920 1777 1777
+ 1649 1
= 6944 4426
imp 6945 89
all 6946
imp 6947 89
+ 4431 1648
= 613 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 4424 6956
imp 4411 6957
= 962 4460
imp 6959 89
all 6960
imp 6961 89
+ 4465 960
= 620 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 629 6970
imp 3380 6971
all 6972
spec 6973 5 1777
spec 6958 1 6974
mp 1602 6975 4528
mp 848 6976 1777
intro 6977
intro 6978
gen 6979
gen 6980
mp 6936 1777 6981
mp 4261 6982 1777
intro 6983
mp 6938 6943 6984
intro 6985
mp 6941 6942 6986
intro 6987
mp 6907 6908 6988
intro 6989
mp 5161 1777 6990
+ 1329 1
= 6992 4546
imp 6993 89
all 6994
imp 6995 89
+ 4551 1328
= 127 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
spec 4600 672 4669
mp 4571 7005 1777
+ 1484 1
= 7007 4573
imp 7008 89
all 7009
imp 7010 89
+ 4578 1483
= 142 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
imp 4710 7019
imp 4695 7020
imp 1602 6933
all 7022
spec 7023 142 1777
spec 7021 1 7024
mp 4691 7025 4734
mp 4261 7026 1777
mp 7004 7006 7027
mp 6867 6991 7028
intro 7029
mp 6870 6881 7030
intro 7031
mp 6880 1777 7032
intro 7033
gen 7034
mp 4263 4277 7035
intro 7036
dne 7037
intro 7038
mp 1310 1777 4773
intro 7040
dne 7041
mp 897 7039 7042
intro 7043
mp 1007 1777 1777
intro 7045
intro 7046
mp 1310 1777 7047
intro 7048
dne 7049
mp 1007 7044 7050
intro 7051
mp 1311 1777 1777
intro 7053
intro 7054
mp 1313 1777 7055
intro 7056
dne 7057
mp 1311 7052 7058
intro 7059
mp 959 1777 1777
intro 7061
intro 7062
mp 1313 1777 7063
intro 7064
dne 7065
mp 959 7060 7066
intro 7067
mp 1314 7068 1777
mp 6873 1777 7069
intro 7070
gen 7071
mp 1316 1777 7072
intro 7073
dne 7074
mp 6866 1777 7075
intro 7076
gen 7077
mp 1319 1777 7078
intro 7079
dne 7080
intro 7081
gen 7082
gen 7083
mp 1365 6865 7084
intro 7085
= 17 51
spec 4847 51 4900
mp 1295 7088 1777
mp 959 7089 1777
intro 7090
mp 1297 1777 4907
intro 7092
dne 7093
mp 1295 7091 7094
intro 7095
mp 978 1777 1777
intro 7097
intro 7098
mp 1297 1777 7099
intro 7100
dne 7101
mp 978 7096 7102
intro 7103
mp 1298 1777 1777
intro 7105
intro 7106
mp 1300 1777 7107
intro 7108
dne 7109
mp 1298 7104 7110
intro 7111
mp 1300 1777 7063
intro 7113
dne 7114
mp 959 7112 7115
intro 7116
mp 1301 7117 1777
mp 7087 1777 7118
intro 7119
gen 7120
mp 1303 1777 7121
intro 7122
dne 7123
mp 1175 1777 7124
intro 7125
gen 7126
mp 1306 1777 7127
intro 7128
dne 7129
intro 7130
gen 7131
mp 1309 7086 7132
intro 7133
imp 484 1282
all 7135
all 7136
= 7 6
imp 7138 89
all 7139
imp 7140 89
= 7 183
imp 7142 89
all 7143
imp 7144 89
imp 7145 1282
spec 7136 208 1777
spec 7146 1 7147
spec 107 208 1777
mp 7141 7148 7149
gen 7150
intro 7151
all 7146
imp 7136 7153
all 7154
= 7 0
imp 7156 89
all 7157
imp 7158 89
imp 7159 1282
all 7160
ind 7136
spec 196 1 1777
imp 112 201
imp 250 7164
= 766 17
imp 7166 89
all 7167
imp 7168 89
imp 123 3460
imp 7169 7170
all 7171
spec 140 208 1777
spec 7172 0 7173
spec 7165 1 7174
mp 7159 7175 1777
mp 112 7176 3575
mp 195 7163 7177
intro 7178
dne 7179
intro 7180
gen 7181
mp 7161 7162 7182
spec 1097 1 1777
imp 6712 1045
imp 349 7185
spec 225 51 1777
spec 7186 1 7187
imp 4972 349
imp 112 7189
spec 225 0 1777
spec 7190 1 7191
mp 112 7192 3575
refl 0
law 7194
subst 206 0 1 1777 7195
mp 206 1777 7196
intro 7197
mp 4972 7193 7198
mp 349 7188 7199
refl 51
law 7201
subst 276 51 1 1777 7202
mp 276 1777 7203
intro 7204
mp 6712 7200 7205
mp 1045 7184 7206
mp 1053 7207 1777
imp 1052 1253
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 524 1282
spec 7214 1 1777
mp 484 7215 1777
mp 1045 6715 1777
mp 6711 7217 6717
intro 7218
mp 277 7216 7219
imp 598 89
imp 1052 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
spec 7224 1 1777
imp 1102 1076
imp 5017 7228
spec 1106 1 1777
spec 1105 5 7230
spec 7229 17 7231
mp 388 7232 1777
mp 5017 7233 1777
mp 275 2397 7234
intro 7235
mp 7210 7227 7236
intro 7237
intro 7238
mp 388 1777 1777
intro 7240
intro 7241
mp 1277 1777 7242
intro 7243
dne 7244
mp 388 7239 7245
intro 7246
mp 1277 1777 2399
intro 7248
dne 7249
mp 1052 7247 7250
intro 7251
mp 1278 7252 1777
mp 7226 1777 7253
intro 7254
gen 7255
mp 1280 7220 7256
intro 7257
dne 7258
intro 7259
mp 484 1777 1777
intro 7261
intro 7262
mp 1088 1777 7263
intro 7264
dne 7265
mp 484 7260 7266
intro 7267
mp 1088 1777 5057
intro 7269
dne 7270
mp 1045 7268 7271
intro 7272
mp 1089 1777 1777
intro 7274
intro 7275
mp 1091 1777 7276
intro 7277
dne 7278
mp 1089 7273 7279
intro 7280
mp 1091 1777 7242
intro 7282
dne 7283
mp 388 7281 7284
intro 7285
mp 1092 7286 1777
mp 7213 1777 7287
intro 7288
gen 7289
mp 1094 7208 7290
intro 7291
dne 7292
mp 1281 1777 7293
intro 7294
imp 92 89
imp 1052 7296
imp 7297 89
spec 1279 1 1777
spec 92 1 1777
mp 92 2397 7300
intro 7301
mp 7298 7299 7302
intro 7303
mp 1281 1777 7304
intro 7305
mp 1053 7295 7306
intro 7307
dne 7308
mp 1281 1777 7309
intro 7310
* 266 1
= 7312 5
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 1276 7317
imp 7318 89
spec 1279 266 1777
mp 1276 1777 1777
spec 102 266 1777
subst 7316 0 1 4981 7322
mp 7316 7321 7323
intro 7324
mp 7319 7320 7325
intro 7326
mp 1281 1777 7327
intro 7328
mp 207 7311 7329
intro 7330
dne 7331
intro 7332
intro 7333
= 7 142
imp 7335 89
all 7336
imp 7337 89
imp 7338 1282
spec 7339 1 1777
imp 136 201
imp 841 7341
spec 7172 5 7173
spec 7342 17 7343
mp 484 7344 1777
= 766 6
imp 7346 89
all 7347
imp 7348 89
imp 7349 136
spec 372 5 1777
spec 7350 17 7351
mp 687 7352 1777
mp 480 7345 7353
mp 524 7340 7354
intro 7355
gen 7356
mp 7136 7334 7357
intro 7358
gen 7359
intro 7360
gen 7361
mp 7155 7183 7362
mp 7137 7152 7363
mp 1283 7134 7364
intro 7365
= 8 51
imp 7367 89
all 7368
imp 7369 89
imp 1269 89
imp 7370 7371
imp 1045 7372
all 7373
s 266
+ 7375 1
* 266 266
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
= 7376 1128
imp 7382 89
all 7383
imp 7384 89
imp 219 7371
imp 1045 7386
all 7387
imp 7388 1276
imp 7385 7389
imp 1265 7390
spec 1260 266 1777
spec 7391 51 7392
+ 266 0
= 7394 266
spec 1263 0 1777
= 7394 1
+ 51 51
= 1 7398
= 7398 1
+ 51 0
s 7401
= 7402 208
add0 51
law 7404
refl 7402
law 7406
subst 7403 7401 51 7405 7407
addS 51 0
law 7409
subst 7400 7402 266 7408 7410
refl 7398
law 7412
subst 7399 7398 266 7411 7413
refl 266
law 7415
subst 1270 266 7398 7414 7416
+ 7398 0
add0 7398
law 7419
+ 1 0
= 7394 7421
refl 7394
law 7423
subst 7422 266 7398 7414 7424
subst 7397 7418 7398 7420 7425
subst 7397 7398 266 7417 7426
mp 7395 7396 7427
intro 7428
mp 1265 7393 7429
+ 7375 51
= 7431 7377
spec 7379 51 1777
= 7431 1
+ 51 7398
+ 51 7435
= 1 7377
= 7377 1
* 7398 7398
= 7439 1
+ 7398 7398
+ 7398 1
+ 51 231
= 7442 7443
+ 5733 1
+ 51 8
= 7445 7446
all 7447
spec 23 51 1777
spec 7448 51 7449
spec 7444 7398 7450
* 51 7398
+ 7452 7452
= 7453 1
+ 7398 7452
= 7455 7442
= 7452 1
+ 1114 1114
= 7458 1
+ 51 1114
= 7460 231
spec 56 51 1777
refl 7460
law 7463
subst 7461 1114 51 7462 7464
+ 1 1114
= 7458 7466
refl 7458
law 7468
subst 7467 1114 51 7462 7469
subst 7459 7460 7398 7465 7470
* 51 231
+ 1114 55
= 7472 7473
* 51 8
+ 232 55
= 7475 7476
all 7477
spec 74 51 1777
spec 7478 51 7479
spec 7474 51 7480
subst 7457 7458 7398 7471 7481
refl 7455
law 7483
subst 7456 7452 7398 7482 7484
+ 1 7452
= 7453 7486
refl 7453
law 7488
subst 7487 7452 7398 7482 7489
subst 7454 7455 7441 7485 7490
* 7398 1
+ 55 55
= 7492 7493
spec 5855 51 5856
spec 7494 7398 7495
subst 7440 7453 7441 7491 7496
subst 7440 7441 7436 7451 7497
* 7398 266
= 7499 7492
refl 7499
law 7501
subst 7500 266 7398 7414 7502
* 1 266
= 7377 7504
refl 7377
law 7506
subst 7505 266 7398 7414 7507
subst 7438 7499 7439 7503 7508
subst 7438 7439 7436 7498 7509
subst 7437 7377 7436 7510 7507
+ 7435 51
= 7512 1
+ 7398 51
+ 51 7514
= 7515 231
spec 7444 51 7450
refl 7515
law 7518
subst 7516 7514 7435 7517 7519
+ 7435 1
+ 51 7442
= 7521 7522
spec 7448 7398 7449
spec 7523 51 7524
subst 7513 7515 7436 7520 7525
= 7431 4967
= 7375 1
s 7398
= 1 7514
= 7514 1
s 7418
= 7532 208
refl 7532
law 7534
subst 7533 7418 7398 7420 7535
addS 7398 0
law 7537
subst 7531 7532 7529 7536 7538
refl 7514
law 7540
subst 7530 7514 7529 7539 7541
= 7375 208
refl 7375
law 7544
subst 7543 266 7398 7414 7545
subst 7528 7529 7514 7542 7546
subst 7528 7514 7435 7517 7547
refl 7431
law 7549
subst 7527 7375 7435 7548 7550
subst 7434 7512 7436 7526 7551
subst 7434 7436 7377 7511 7552
mp 7432 7433 7553
intro 7554
mp 7381 7430 7555
= 267 51
imp 7557 89
all 7558
imp 7559 89
spec 196 51 1777
imp 123 1045
imp 271 7562
all 7563
spec 140 266 1777
spec 7564 1 7565
spec 7563 51 7566
mp 1045 7567 1777
mp 7370 7568 1777
mp 7560 7561 7569
intro 7570
intro 7571
intro 7572
gen 7573
mp 7374 7556 7574
mp 1276 7366 7575
intro 7576
= 1134 142
imp 7578 89
all 7579
imp 7580 89
= 663 1128
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7581 7586
imp 7587 89
imp 7588 123
all 7589
imp 7590 1253
imp 1045 7591
all 7592
imp 7593 89
imp 271 7594
imp 7595 89
imp 284 7596
imp 7596 284
imp 7598 89
imp 7597 7599
spec 1251 5 1777
mp 7598 1777 1777
intro 7602
intro 7603
mp 7600 7601 7604
intro 7605
dne 7606
mp 271 1777 1777
imp 384 7221
imp 1045 7609
spec 7610 1 1777
mp 1045 7611 1777
imp 3460 89
imp 7613 384
spec 1124 5 1777
spec 7614 1 7615
imp 7588 89
all 7617
spec 1173 17 1777
= 663 142
imp 7620 89
all 7621
imp 7622 89
spec 196 127 1777
* 403 403
+ 7625 1
= 7626 142
imp 7627 89
all 7628
imp 7629 89
= 663 7625
imp 7631 89
all 7632
imp 7633 89
* 662 662
= 2336 7635
imp 7636 89
all 7637
imp 7638 89
+ 7635 1
= 7640 5
imp 7641 89
all 7642
imp 7643 89
= 2336 5
imp 7645 89
all 7646
imp 7647 89
imp 7644 7648
imp 7639 7649
= 1799 17
imp 7651 89
all 7652
imp 7653 89
= 1799 5
imp 7655 89
all 7656
imp 7657 89
imp 123 7658
imp 7654 7659
all 7660
* 183 183
spec 140 403 1777
spec 7661 7662 7663
spec 7650 127 7664
mp 7634 7665 1777
= 7626 444
imp 7667 89
all 7668
imp 7669 89
= 7640 1217
imp 7671 89
all 7672
imp 7673 89
= 1218 5
imp 7675 89
all 7676
imp 7677 89
imp 7678 7644
imp 7674 7679
* 664 664
+ 7681 1
= 7682 17
imp 7683 89
all 7684
imp 7685 89
= 7682 5
imp 7687 89
all 7688
imp 7689 89
imp 123 7690
imp 7686 7691
all 7692
* 1 1
spec 140 7662 1777
spec 7693 7694 7695
spec 7680 127 7696
= 7640 69
imp 7698 89
all 7699
imp 7700 89
imp 4519 7701
imp 4515 7702
= 2336 127
imp 7704 89
all 7705
imp 7706 89
+ 4247 1
= 7708 163
imp 7709 89
all 7710
imp 7711 89
imp 123 7712
imp 7707 7713
all 7714
= 1799 127
imp 7716 89
all 7717
imp 7718 89
* 874 17
+ 7720 1
= 7721 163
imp 7722 89
all 7723
imp 7724 89
imp 123 7725
imp 7719 7726
all 7727
all 7728
spec 172 183 1777
spec 7729 1 7730
spec 7715 183 7731
spec 7703 1 7732
imp 136 4519
imp 1190 7734
= 2336 17
imp 7736 89
all 7737
imp 7738 89
imp 123 7648
imp 7739 7740
all 7741
spec 140 183 1777
spec 7742 5 7743
spec 7735 1 7744
mp 7169 7745 1777
= 1134 469
imp 7747 89
all 7748
imp 7749 89
= 2336 1128
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7750 7755
imp 7756 89
imp 7757 136
spec 7758 1 1777
mp 7588 7759 1777
mp 123 7746 7760
mp 3460 7733 7761
mp 3460 7762 7761
mp 7670 7697 7763
mp 7581 1777 1777
intro 7765
intro 7766
mp 7587 1777 7767
intro 7768
dne 7769
mp 7581 7764 7770
mp 7630 7666 7771
mp 7623 7624 7772
mp 89 1777 7773
intro 7774
gen 7775
mp 7618 7619 7776
intro 7777
dne 7778
intro 7779
mp 1122 7616 7780
mp 219 7612 7781
mp 275 7782 1777
intro 7783
intro 7784
intro 7785
gen 7786
mp 7593 7608 7787
intro 7788
mp 7596 7607 7789
intro 7790
intro 7791
intro 7792
gen 7793
gen 7794
mp 1261 7577 7795
intro 7796
mp 1045 1777 5060
imp 1233 89
all 7799
spec 1173 5 1777
imp 3460 1053
imp 1559 7802
imp 1102 7803
spec 1185 5 1777
spec 7804 17 7805
mp 5017 7806 1777
mp 271 7807 1777
= 766 183
imp 7809 89
all 7810
imp 7811 89
imp 201 3460
imp 7812 7813
spec 4522 208 4523
spec 7814 17 7815
imp 136 7349
spec 190 5 1777
spec 7817 1 7818
imp 7588 136
spec 7820 1 1777
mp 1233 7821 1777
mp 123 7819 7822
mp 188 7816 7823
imp 7588 7338
spec 1215 17 1777
mp 1559 1777 1777
intro 7827
intro 7828
mp 1565 1777 7829
intro 7830
dne 7831
mp 1559 7826 7832
spec 7825 1 7833
mp 1233 7834 1777
mp 524 7824 7835
mp 841 7808 7836
mp 1566 7837 1777
mp 89 1777 7838
intro 7839
gen 7840
mp 7800 7801 7841
intro 7842
dne 7843
intro 7844
intro 7845
intro 7846
gen 7847
mp 1243 7798 7848
intro 7849
intro 7850
mp 1247 1777 7851
mp 1045 7184 1777
mp 1053 7853 1777
imp 7757 123
all 7855
imp 7856 7221
imp 1045 7857
spec 7858 1 1777
imp 4821 89
spec 1081 1 1777
spec 1080 17 7861
= 64 17
spec 273 5 1777
* 5 17
= 7865 1
= 1 69
= 70 5779
spec 66 5 1777
spec 7868 1 7869
refl 59
law 7871
subst 7867 59 64 7870 7872
subst 7866 59 17 1777 7873
mp 7863 7864 7874
intro 7875
mp 275 7862 7876
= 0 17
spec 4973 17 4974
spec 5046 17 5051
mp 5044 7880 5053
mp 1559 7881 1777
mp 594 7879 7882
mp 7878 7883 6350
intro 7884
mp 7860 7877 7885
mp 206 7886 7196
intro 7887
mp 4972 7193 7888
mp 349 7188 7889
= 5 17
imp 2842 89
imp 3460 7892
spec 204 5 1777
spec 7893 17 7894
mp 841 7895 1777
= 70 17
spec 53 5 1777
subst 7897 51 1 6717 7898
subst 7867 59 5 7899 7872
subst 2842 59 17 1777 7900
mp 7891 7896 7901
intro 7902
mp 276 7903 7203
intro 7904
mp 6712 7890 7905
mp 1045 7859 7906
= 1218 142
imp 7908 89
all 7909
imp 7910 89
* 127 127
+ 7912 1
= 7913 469
imp 7914 89
all 7915
imp 7916 89
imp 7917 7758
= 1218 613
imp 7919 89
all 7920
imp 7921 89
= 1134 613
imp 7923 89
all 7924
imp 7925 89
= 1799 1128
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7926 7931
imp 7932 89
imp 7933 123
imp 7922 7934
all 7935
spec 1237 127 1777
spec 7936 5 7937
spec 7918 1 7938
+ 453 1
= 7940 142
imp 7941 89
all 7942
imp 7943 89
= 1218 453
imp 7945 89
all 7946
imp 7947 89
* 142 127
= 7913 7949
imp 7950 89
all 7951
imp 7952 89
+ 7949 1
= 7954 5
imp 7955 89
all 7956
imp 7957 89
= 7913 5
imp 7959 89
all 7960
imp 7961 89
imp 7958 7962
imp 7953 7963
* 142 142
+ 7965 1
= 7966 17
imp 7967 89
all 7968
imp 7969 89
= 7966 5
imp 7971 89
all 7972
imp 7973 89
imp 123 7974
imp 7970 7975
all 7976
spec 140 444 1777
spec 7977 69 7978
spec 7964 127 7979
= 25 17
imp 7981 89
all 7982
imp 7983 89
= 128 142
imp 7985 89
all 7986
imp 7987 89
= 7913 6292
imp 7989 89
all 7990
imp 7991 89
imp 136 7992
imp 7988 7993
= 143 469
imp 7995 89
all 7996
imp 7997 89
= 162 5802
imp 7999 89
all 8000
imp 8001 89
imp 123 8002
imp 7998 8003
all 8004
= 1786 127
imp 8006 89
all 8007
imp 8008 89
= 6514 163
imp 8010 89
all 8011
imp 8012 89
imp 123 8013
imp 8009 8014
all 8015
all 8016
spec 172 5 1777
spec 8017 17 8018
spec 8005 5 8019
spec 7994 5 8020
imp 132 89
imp 736 89
imp 8023 468
spec 221 17 1777
spec 8024 5 8025
mp 8022 8026 1777
mp 480 8021 8027
spec 107 5 1777
mp 7984 8028 8029
mp 7948 7980 8030
= 69 127
= 453 1
imp 8033 7958
spec 125 69 1777
spec 8034 127 8035
mp 8032 8036 1777
mp 7944 8031 8037
mp 7911 7939 8038
mp 7588 8039 1777
intro 8040
gen 8041
mp 7590 7907 8042
mp 275 8043 7876
mp 89 1777 8044
intro 8045
all 7820
spec 7858 5 1777
mp 271 8048 1777
= 7913 142
imp 8050 89
all 8051
imp 8052 89
= 7966 469
imp 8054 89
all 8055
imp 8056 89
imp 7757 736
imp 8057 8058
spec 7936 17 7937
spec 8059 1 8060
= 7913 453
imp 8062 89
all 8063
imp 8064 89
= 7966 7949
imp 8066 89
all 8067
imp 8068 89
imp 7958 7974
imp 8069 8070
* 469 469
+ 8072 1
= 8073 17
imp 8074 89
all 8075
imp 8076 89
= 8073 5
imp 8078 89
all 8079
imp 8080 89
imp 123 8081
imp 8077 8082
all 8083
spec 140 1217 1777
spec 8084 69 8085
spec 8071 127 8086
= 128 127
imp 8088 89
all 8089
imp 8090 89
= 143 142
imp 8092 89
all 8093
imp 8094 89
= 7966 6292
imp 8096 89
all 8097
imp 8098 89
imp 736 8099
imp 8095 8100
= 6514 5802
imp 8102 89
all 8103
imp 8104 89
imp 123 8105
imp 6554 8106
all 8107
= 3299 127
imp 8109 89
all 8110
imp 8111 89
= 6493 163
imp 8113 89
all 8114
imp 8115 89
imp 123 8116
imp 8112 8117
all 8118
all 8119
spec 172 17 1777
spec 8120 17 8121
spec 8108 17 8122
spec 8101 5 8123
spec 107 17 1777
mp 8091 8124 8125
mp 132 8126 1777
mp 8065 8087 8127
mp 7944 8128 8037
mp 8053 8061 8129
mp 7588 8130 1777
intro 8131
gen 8132
mp 8047 8049 8133
mp 5017 8134 1777
mp 89 1777 8135
intro 8136
mp 215 8046 8137
intro 8138
dne 8139
mp 89 1777 8140
intro 8141
gen 8142
mp 387 1777 8143
intro 8144
dne 8145
intro 8146
mp 484 8147 7266
intro 8148
mp 1045 8149 7271
intro 8150
mp 1089 8151 7279
intro 8152
mp 388 8153 7284
intro 8154
mp 1092 8155 1777
mp 89 1777 8156
intro 8157
gen 8158
mp 1094 7854 8159
intro 8160
dne 8161
intro 8162
dne 8163
intro 8164
mp 1243 1777 1777
intro 8166
intro 8167
mp 1245 1777 8168
intro 8169
dne 8170
mp 1243 8165 8171
intro 8172
mp 1245 1777 5057
intro 8174
dne 8175
mp 1045 8173 8176
intro 8177
mp 1246 8178 1777
intro 8179
mp 1248 7852 8180
intro 8181
gen 8182
mp 1252 7797 8183
intro 8184
spec 1124 1 1777
spec 1123 5 8186
= 766 127
imp 8188 89
all 8189
imp 8190 89
spec 196 17 1777
+ 1128 1
= 8193 127
imp 8194 89
all 8195
imp 8196 89
= 663 7662
imp 8198 89
all 8199
imp 8200 89
+ 7662 1
= 8202 5
imp 8203 89
all 8204
imp 8205 89
imp 8206 4519
imp 8201 8207
* 208 208
spec 7742 8209 7743
spec 8208 17 8210
mp 1230 1777 1777
intro 8212
intro 8213
mp 1232 1777 8214
intro 8215
dne 8216
mp 1230 8211 8217
= 8193 1217
imp 8219 89
all 8220
imp 8221 89
= 8202 7912
imp 8223 89
all 8224
imp 8225 89
imp 7962 8206
imp 8226 8227
= 7626 17
imp 8229 89
all 8230
imp 8231 89
= 7626 5
imp 8233 89
all 8234
imp 8235 89
imp 123 8236
imp 8232 8237
all 8238
spec 140 8209 1777
spec 8239 444 8240
spec 8228 17 8241
= 8202 163
imp 8243 89
all 8244
imp 8245 89
imp 201 8246
imp 841 8247
= 766 142
imp 8249 89
all 8250
imp 8251 89
* 403 17
+ 8253 1
= 8254 6292
imp 8255 89
all 8256
imp 8257 89
imp 123 8258
imp 8252 8259
all 8260
* 662 17
+ 8262 1
= 8263 163
imp 8264 89
all 8265
imp 8266 89
imp 123 8267
imp 1190 8268
all 8269
all 8270
spec 172 208 1777
spec 8271 5 8272
spec 8261 208 8273
spec 8248 5 8274
mp 484 8275 1777
mp 484 8276 1777
mp 8222 8242 8277
mp 1222 8278 1777
mp 8197 8218 8279
mp 8191 8192 8280
intro 8281
mp 1087 8187 8282
intro 8283
intro 8284
gen 8285
gen 8286
gen 8287
mp 1238 8185 8288
intro 8289
imp 1233 524
imp 1559 8291
spec 1212 5 1777
spec 8292 1 8293
mp 271 8294 1777
mp 1153 8295 1777
intro 8296
gen 8297
intro 8298
gen 8299
mp 1216 8290 8300
intro 8301
= 184 17
imp 8303 89
all 8304
imp 8305 89
spec 196 5 1777
= 1218 17
imp 8308 89
all 8309
imp 8310 89
= 184 1217
imp 8312 89
all 8313
imp 8314 89
= 766 7912
imp 8316 89
all 8317
imp 8318 89
imp 7962 3460
imp 8319 8320
spec 4522 444 4523
spec 8321 5 8322
spec 1208 5 1777
mp 271 8324 1777
mp 8315 8323 8325
= 1218 444
imp 8327 89
all 8328
imp 8329 89
= 7913 1217
imp 8331 89
all 8332
imp 8333 89
imp 7678 7962
imp 8334 8335
spec 7977 7694 7978
spec 8336 5 8337
= 7913 69
imp 8339 89
all 8340
imp 8341 89
imp 136 8342
imp 132 8343
spec 8017 1 8018
spec 170 5 8345
spec 8344 1 8346
mp 123 8347 1777
mp 123 8348 1777
mp 8330 8338 8349
mp 1146 1777 1777
intro 8351
intro 8352
mp 1152 1777 8353
intro 8354
dne 8355
mp 1146 8350 8356
mp 8311 8326 8357
mp 8306 8307 8358
intro 8359
mp 215 3732 8360
intro 8361
intro 8362
gen 8363
gen 8364
mp 1213 8302 8365
intro 8366
+ 233 1
= 8368 444
imp 8369 89
all 8370
imp 8371 89
= 7 233
imp 8373 89
all 8374
imp 8375 89
= 184 4351
imp 8377 89
all 8378
imp 8379 89
+ 4351 1
= 8381 5
imp 8382 89
all 8383
imp 8384 89
imp 8385 201
imp 8380 8386
s 55
spec 7172 8388 7173
spec 8387 7694 8389
= 208 8388
imp 3468 201
spec 125 208 1777
spec 8392 8388 8393
= 1 233
= 233 1
spec 15 1 1777
spec 14 51 8397
= 1 4991
s 7421
= 5753 208
add0 1
law 8402
refl 8400
law 8404
subst 8401 7421 1 8403 8405
addS 1 0
law 8407
subst 4992 8400 208 8406 8408
refl 4967
law 8410
subst 8399 4967 208 8409 8411
= 233 208
refl 8388
law 8414
subst 8413 55 1 5844 8415
subst 8396 208 4967 8412 8416
subst 8396 4967 231 8398 8417
subst 8395 8388 231 8418 8415
subst 3468 4967 231 8398 8412
subst 3468 231 8388 8419 8420
mp 8391 8394 8421
mp 8376 8390 8422
= 8381 1217
imp 8424 89
all 8425
imp 8426 89
imp 7678 8385
imp 8427 8428
+ 4849 1
= 8430 17
imp 8431 89
all 8432
imp 8433 89
= 8430 5
imp 8435 89
all 8436
imp 8437 89
imp 123 8438
imp 8434 8439
all 8440
spec 140 8388 1777
spec 8441 7694 8442
spec 8429 7694 8443
= 8381 69
imp 8445 89
all 8446
imp 8447 89
imp 123 8448
imp 345 8449
imp 271 8450
= 8381 163
imp 8452 89
all 8453
imp 8454 89
imp 123 8455
imp 345 8456
imp 1559 8457
all 8458
all 8459
spec 1202 51 1777
spec 8460 1 8461
spec 8459 1 8462
spec 8451 1 8463
mp 1045 8464 1777
mp 1045 5054 1777
mp 349 8465 8466
spec 107 1 1777
mp 107 8467 8468
mp 8372 8444 8469
= 7694 7694
= 444 1
imp 8472 7678
spec 125 7694 1777
spec 8473 7694 8474
refl 7694
law 8476
mp 8471 8475 8477
mp 1138 8470 8478
mp 8372 8423 8479
intro 8480
gen 8481
mp 1209 8367 8482
intro 8483
= 1192 8262
imp 8485 89
all 8486
imp 8487 89
* 469 127
s 8489
+ 8490 1
* 664 127
= 8491 8492
imp 8493 89
all 8494
imp 8495 89
+ 8492 1
= 8497 5
imp 8498 89
all 8499
imp 8500 89
= 8491 5
imp 8502 89
all 8503
imp 8504 89
imp 8501 8505
imp 8496 8506
* 613 142
s 8508
+ 8509 1
= 8510 17
imp 8511 89
all 8512
imp 8513 89
= 8510 5
imp 8515 89
all 8516
imp 8517 89
imp 123 8518
imp 8514 8519
all 8520
s 163
spec 140 8522 1777
spec 8521 1648 8523
spec 8507 70 8524
+ 161 51
+ 8526 1
= 8527 8262
imp 8528 89
all 8529
imp 8530 89
= 1192 8526
imp 8532 89
all 8533
imp 8534 89
+ 8489 51
= 8491 8536
imp 8537 89
all 8538
imp 8539 89
+ 8536 1
= 8541 5
imp 8542 89
all 8543
imp 8544 89
imp 8545 8505
imp 8540 8546
+ 163 51
spec 8521 8548 8523
spec 8547 1648 8549
= 8522 8548
= 1191 1
imp 8552 8505
spec 125 8522 1777
spec 8553 8548 8554
+ 51 5806
= 1 8526
= 8526 1
+ 5806 51
* 17 142
+ 8560 1
+ 1 8560
= 8561 8562
spec 15 5806 1777
spec 8563 51 8564
= 8526 4967
= 5109 5780
spec 66 127 1777
spec 8567 5 8568
refl 8548
law 8570
subst 8566 163 5806 8569 8571
subst 8558 8559 8556 8565 8572
subst 8557 8548 8556 8573 8571
s 5806
+ 8560 51
= 1 8576
= 8576 1
+ 5806 0
s 8579
+ 8560 0
s 8581
= 8582 208
add0 5806
law 8584
refl 8580
law 8586
subst 8583 8579 5806 8585 8587
addS 5806 0
law 8589
subst 8578 8580 8575 8588 8590
refl 8559
law 8592
subst 8577 8559 8575 8591 8593
= 1191 208
refl 8522
law 8596
subst 8595 163 5806 8569 8597
subst 8552 8575 8559 8594 8598
subst 8552 8559 8556 8565 8599
subst 8552 8556 8548 8574 8600
mp 8551 8555 8601
mp 8535 8550 8602
+ 161 17
+ 8604 1
= 8605 8262
imp 8606 89
all 8607
imp 8608 89
= 8527 8604
imp 8610 89
all 8611
imp 8612 89
+ 8489 127
= 8541 8614
imp 8615 89
all 8616
imp 8617 89
+ 8614 1
= 8619 5
imp 8620 89
all 8621
imp 8622 89
imp 8623 8545
imp 8618 8624
+ 8508 51
+ 8626 1
= 8627 17
imp 8628 89
all 8629
imp 8630 89
= 8627 5
imp 8632 89
all 8633
imp 8634 89
imp 123 8635
imp 8631 8636
all 8637
+ 163 5
spec 140 8548 1777
spec 8638 8639 8640
spec 8625 1648 8641
= 162 161
imp 8643 89
all 8644
imp 8645 89
+ 8489 1
= 8647 8489
imp 8648 89
all 8649
imp 8650 89
+ 8489 5
= 8541 8652
imp 8653 89
all 8654
imp 8655 89
imp 349 8656
imp 8651 8657
+ 8508 1
= 8659 8508
imp 8660 89
all 8661
imp 8662 89
+ 8508 17
+ 8664 1
+ 8508 5
= 8665 8666
imp 8667 89
all 8668
imp 8669 89
imp 123 8670
imp 8663 8671
all 8672
* 620 469
+ 8674 1
= 8675 127
imp 8676 89
all 8677
imp 8678 89
+ 8674 17
+ 8680 1
= 8681 150
imp 8682 89
all 8683
imp 8684 89
imp 123 8685
imp 8679 8686
all 8687
all 8688
spec 159 163 1777
spec 8689 163 8690
spec 8673 51 8691
spec 8658 5 8692
spec 107 163 1777
mp 8646 8693 8694
mp 345 8695 1777
mp 8613 8642 8696
= 8639 1648
= 8604 1
imp 8699 8623
spec 125 8639 1777
spec 8700 1648 8701
+ 5 5806
= 1 8262
= 8262 1
* 3285 5
* 3224 17
= 8707 1
+ 232 163
+ 4350 161
= 8710 1
+ 5 163
+ 17 161
= 8713 25
refl 8712
law 8715
subst 8714 163 5806 8569 8716
+ 1 161
= 8710 8718
spec 56 5 1777
refl 8709
law 8721
subst 8719 232 5 8720 8722
subst 8711 8712 8703 8717 8723
* 3224 1
+ 55 5109
= 8725 8726
spec 5855 127 5856
spec 8727 5 8728
subst 8708 8709 8703 8724 8729
= 8262 5779
refl 1648
law 8732
subst 8731 403 3285 3332 8733
subst 8705 8706 8703 8730 8734
subst 8704 1648 8703 8735 8733
+ 5806 5
spec 8563 5 8564
= 8604 42
refl 8639
law 8740
subst 8739 163 5806 8569 8741
subst 8699 8737 8703 8738 8742
subst 8699 8703 1648 8736 8743
mp 8698 8702 8744
mp 8609 8697 8745
mp 8531 8603 8746
mp 8488 8525 8747
= 2336 142
imp 8749 89
all 8750
imp 8751 89
= 8497 6292
imp 8753 89
all 8754
imp 8755 89
imp 136 8756
imp 8752 8757
= 1799 469
imp 8759 89
all 8760
imp 8761 89
= 7721 5802
imp 8763 89
all 8764
imp 8765 89
imp 123 8766
imp 8762 8767
all 8768
= 1824 127
imp 8770 89
all 8771
imp 8772 89
* 1598 17
+ 8774 1
= 8775 163
imp 8776 89
all 8777
imp 8778 89
imp 123 8779
imp 8773 8780
all 8781
all 8782
spec 172 403 1777
spec 8783 17 8784
spec 8769 5 8785
spec 8758 1 8786
mp 1190 8787 1777
mp 123 8788 1777
mp 8267 8748 8789
intro 8790
intro 8791
intro 8792
gen 8793
gen 8794
gen 8795
gen 8796
mp 1203 8484 8797
intro 8798
imp 7087 89
imp 7892 1053
imp 8800 8801
imp 1102 8802
spec 1180 5 1777
spec 8803 1 8804
mp 1076 8805 1777
= 51 5
spec 6713 5 6714
mp 271 8808 1777
subst 278 5 51 1777 3736
mp 8807 8809 8810
intro 8811
mp 1176 8806 8812
spec 7893 1 7894
mp 201 8814 1777
mp 202 8813 8815
intro 8816
intro 8817
intro 8818
gen 8819
gen 8820
mp 1186 8799 8821
intro 8822
mp 1049 1777 1777
intro 8824
intro 8825
mp 1051 1777 8826
intro 8827
dne 8828
spec 1048 5 8829
mp 1076 8830 1777
mp 1176 8831 1777
mp 119 1777 8832
intro 8833
intro 8834
intro 8835
intro 8836
gen 8837
gen 8838
mp 1181 8823 8839
intro 8840
= 1134 183
imp 8842 89
all 8843
imp 8844 89
+ 287 1
= 8846 1128
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 1173 8856
all 8857
= 1134 0
imp 8859 89
all 8860
imp 8861 89
= 231 1128
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 8862 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
ind 1173
spec 8870 0 1777
mp 1121 8874 1777
intro 8875
mp 8872 8873 8876
= 1134 662
imp 8878 89
all 8879
imp 8880 89
= 2066 1128
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8881 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 1233 8891
spec 1169 5 1777
spec 8892 1 8893
mp 1153 8894 1777
mp 1167 1777 8895
intro 8896
gen 8897
mp 1172 1777 8898
intro 8899
dne 8900
intro 8901
gen 8902
mp 8858 8877 8903
mp 1174 8841 8904
intro 8905
= 8193 183
imp 8907 89
all 8908
imp 8909 89
* 285 285
= 8846 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
spec 1165 208 1777
* 287 287
= 7 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 8206 8925
imp 8926 89
= 8 7662
imp 8928 89
all 8929
imp 8930 89
= 1128 1
imp 8931 8932
imp 8206 8933
spec 229 8209 1777
spec 8934 6 8935
= 915 5
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8941 2218
spec 1124 6 1777
spec 8942 8209 8943
mp 8851 8944 1777
mp 8910 8936 8945
mp 1150 1777 1777
intro 8947
intro 8948
mp 1152 1777 8949
intro 8950
dne 8951
mp 1150 8946 8952
spec 1141 208 1777
subst 8927 8209 6 8953 8954
mp 8918 8919 8955
intro 8956
mp 1167 1777 8957
intro 8958
spec 1165 1 1777
imp 136 7678
imp 1222 8961
= 7913 17
imp 8963 89
all 8964
imp 8965 89
imp 123 7962
imp 8966 8967
all 8968
spec 140 7694 1777
spec 8969 5 8970
spec 8962 6 8971
mp 1146 8972 8356
mp 1972 8973 1986
mp 8845 1777 8974
mp 8850 8975 1777
intro 8976
mp 8853 8960 8977
intro 8978
mp 1167 1777 8979
intro 8980
mp 8851 8959 8981
intro 8982
dne 8983
intro 8984
gen 8985
gen 8986
mp 1170 8906 8987
intro 8988
spec 107 7694 1777
mp 1138 1777 8990
spec 1132 1 1777
mp 1132 8991 8992
intro 8993
gen 8994
mp 1142 8989 8995
intro 8996
s 7694
+ 1 1
+ 8998 8999
= 9000 8209
spec 1130 8999 1777
+ 5 5
+ 1126 9003
= 9004 1
+ 1 7694
+ 1 9006
+ 51 9007
= 1 1128
* 231 231
* 5733 5733
= 9011 1
+ 231 9006
spec 7448 1 7449
spec 7447 9006 9014
* 1 231
+ 7472 9016
* 51 5733
* 5 5733
+ 9018 9019
= 9020 1
+ 231 9016
+ 5733 9019
= 9023 7445
= 9019 1
+ 52 7694
+ 5924 444
+ 1 444
= 9027 9028
refl 9026
law 9030
subst 9029 52 1 5942 9031
spec 5949 1 5950
subst 9025 9026 9006 9032 9033
refl 9022
law 9035
subst 9024 9016 9006 9034 9036
+ 1 9019
= 9020 9038
= 9018 1
+ 1114 232
= 9041 1
+ 51 55
+ 51 232
= 9044 231
refl 9043
law 9046
subst 9045 55 1 5844 9047
+ 1 232
= 9041 9049
refl 7473
law 9051
subst 9050 1114 51 7462 9052
subst 9042 9043 231 9048 9053
spec 7474 1 7480
subst 9040 7473 231 9054 9055
refl 9017
law 9057
subst 9039 7472 231 9056 9058
subst 9021 9022 9013 9037 9059
spec 5855 1 5856
spec 5854 231 9061
subst 9012 9017 9013 9060 9062
subst 9012 9013 9008 9015 9063
* 231 208
* 5733 6
= 9066 5852
refl 9065
law 9068
subst 9067 208 231 8420 9069
* 1 6
= 1128 9071
refl 8209
law 9073
subst 9072 208 231 8420 9074
subst 8932 9065 9010 9070 9075
subst 8932 9010 9008 9064 9076
subst 9009 8209 9008 9077 9074
+ 51 7694
+ 9079 8999
+ 51 444
+ 9081 9003
= 9082 1
+ 7694 8999
+ 51 9084
+ 444 9003
+ 51 9086
= 9087 231
= 9086 1
+ 7694 1
+ 1 9090
+ 444 5
+ 5 9092
= 9093 8
= 1134 9028
spec 15 7694 1777
spec 9095 1 9096
refl 9091
law 9098
subst 9094 9090 9006 9097 9099
+ 444 8
+ 5 1134
= 9101 9102
+ 1217 8
+ 5 1218
= 9104 9105
all 9106
spec 34 7694 1777
spec 9107 1 9108
spec 9103 1 9109
subst 9089 9091 9007 9100 9110
refl 9085
law 9112
subst 9088 9084 9007 9111 9113
+ 9081 1
+ 51 1134
= 9115 9116
spec 7448 7694 7449
spec 9117 8999 9118
subst 9083 9085 9008 9114 9119
+ 1 9003
= 9004 9121
= 1126 1
+ 7694 51
spec 9095 51 9096
+ 444 51
= 1 9126
= 9126 1
+ 7694 0
s 9129
+ 444 0
s 9131
= 9132 208
add0 7694
law 9134
refl 9130
law 9136
subst 9133 9129 7694 9135 9137
addS 7694 0
law 9139
subst 9128 9130 8998 9138 9140
refl 9124
law 9142
subst 9127 9124 8998 9141 9143
subst 9123 9124 9079 9125 9144
refl 9000
law 9146
subst 9122 8998 9079 9145 9147
subst 9005 9080 9008 9120 9148
subst 9005 9008 8209 9078 9149
mp 9001 9002 9150
intro 9151
gen 9152
mp 1133 8997 9153
intro 9154
imp 219 89
spec 660 1 1777
spec 659 5 9157
mp 9156 9158 1777
mp 201 1777 9159
intro 9160
dne 9161
intro 9162
gen 9163
gen 9164
mp 1125 9155 9165
intro 9166
+ 1108 0
= 9168 0
spec 1111 0 1777
= 9168 1
+ 0 0
add0 0
law 9173
= 9168 7421
mul0 0
law 9176
refl 9168
law 9178
subst 9175 1108 0 9177 9179
subst 9171 9172 0 9174 9180
mp 9169 9170 9181
intro 9182
mp 1113 1777 9183
= 7401 1114
spec 1116 0 1777
= 7401 1
= 1 1114
refl 1114
law 9189
subst 9188 1114 51 7462 9190
subst 9187 51 1114 9191 7405
mp 9185 9186 9192
intro 9193
mp 1118 9184 9194
intro 9195
mp 1121 9167 9196
intro 9197
* 142 59
= 9199 17
spec 6342 59 1777
* 469 69
= 9202 1
* 6292 1
* 6513 5
= 9205 1
= 9205 64
refl 9204
law 9208
subst 9207 6292 127 1777 9209
subst 9206 358 17 1777 9210
= 1 9205
* 6513 1
* 469 70
= 9213 9214
* 6559 1
* 613 59
= 9216 9217
all 9218
spec 86 142 1777
spec 9219 5 9220
spec 9215 1 9221
subst 9212 9204 9199 9222 9209
subst 9203 9204 17 9211 9223
mp 9200 9201 9224
intro 9225
mp 6344 1777 9226
intro 9227
gen 9228
mp 361 1777 9229
intro 9230
dne 9231
mp 5113 1777 9232
intro 9233
gen 9234
mp 361 1777 9235
intro 9236
dne 9237
intro 9238
intro 9239
gen 9240
gen 9241
gen 9242
mp 1107 9198 9243
intro 9244
spec 1065 1 1777
mp 1045 9246 1777
mp 1053 9247 1777
imp 524 89
imp 1045 9249
imp 9250 89
imp 9251 89
imp 275 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
spec 9255 1 1777
spec 1080 5 7861
mp 388 9259 1777
= 0 5
spec 4973 5 4974
spec 5046 5 5051
mp 5044 9263 5053
mp 271 9264 1777
mp 345 9262 9265
mp 9261 9266 6752
intro 9267
mp 1078 9260 9268
mp 206 9269 7196
intro 9270
mp 4972 7193 9271
mp 349 7188 9272
mp 6712 9273 7205
mp 1045 1777 9274
spec 225 1 1777
spec 224 5 9276
mp 1078 6747 9268
mp 219 9277 9278
mp 1054 9279 1777
mp 484 9275 9280
intro 9281
mp 1089 7240 9282
intro 9283
mp 1092 9258 9284
intro 9285
intro 9286
mp 1054 1777 1777
intro 9288
intro 9289
mp 1056 1777 9290
intro 9291
dne 9292
mp 1054 9287 9293
intro 9294
mp 277 1777 1777
intro 9296
intro 9297
mp 1056 1777 9298
intro 9299
dne 9300
mp 277 9295 9301
intro 9302
mp 1057 1777 1777
intro 9304
intro 9305
mp 1059 1777 9306
intro 9307
dne 9308
mp 1057 9303 9309
intro 9310
mp 1059 1777 7242
intro 9312
dne 9313
mp 388 9311 9314
intro 9315
mp 1060 9316 1777
mp 9257 1777 9317
intro 9318
gen 9319
mp 1062 9248 9320
intro 9321
dne 9322
intro 9323
intro 9324
gen 9325
mp 1098 9245 9326
intro 9327
+ 163 1
= 9329 17
imp 9330 89
all 9331
imp 9332 89
= 128 163
imp 9334 89
all 9335
imp 9336 89
= 143 161
imp 9338 89
all 9339
imp 9340 89
= 162 5
imp 9342 89
all 9343
imp 9344 89
imp 9345 736
imp 9341 9346
spec 1981 70 1982
spec 9347 5 9348
= 143 6292
imp 9350 89
all 9351
imp 9352 89
imp 349 9353
spec 379 17 1777
spec 9354 1 9355
mp 349 9356 7199
mp 9337 9349 9357
= 163 1
imp 9359 9345
spec 125 70 1777
spec 9360 5 9361
mp 1073 9362 1777
mp 9333 9358 9363
intro 9364
* 17 0
mul0 17
law 9367
= 163 358
refl 70
law 9370
subst 9369 1 0 1777 9371
subst 9359 9366 0 9368 9372
= 1 163
subst 9374 70 5 1777 9371
subst 2842 70 0 9373 9375
mp 1077 1777 9376
intro 9377
mp 207 9365 9378
mp 132 1777 9379
intro 9380
gen 9381
mp 1075 1777 9382
intro 9383
dne 9384
intro 9385
intro 9386
gen 9387
gen 9388
mp 1086 9328 9389
intro 9390
mp 206 1777 6775
intro 9392
intro 9393
intro 9394
gen 9395
gen 9396
mp 1082 9391 9397
intro 9398
spec 49 1 1777
* 0 5
= 1 9401
refl 48
law 9403
subst 9402 48 5 1777 9404
subst 2842 48 0 9400 9405
mp 1077 1777 9406
intro 9407
gen 9408
mp 1069 1777 9409
intro 9410
dne 9411
intro 9412
gen 9413
mp 1072 9399 9414
intro 9415
imp 278 89
imp 9417 89
imp 277 9418
imp 9419 89
imp 9420 89
imp 275 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
spec 9424 1 1777
mp 1054 9296 1777
intro 9428
mp 1057 7240 9429
intro 9430
mp 1060 9427 9431
intro 9432
mp 9426 1777 9433
intro 9434
dne 9435
intro 9436
intro 9437
gen 9438
mp 1049 5055 9439
intro 9440
mp 1052 1777 9441
intro 9442
dne 9443
intro 9444
intro 9445
gen 9446
mp 1066 9416 9447
intro 9448
imp 1320 89
all 9450
imp 9451 89
imp 1040 9452
all 9453
imp 1307 89
all 9455
imp 9456 89
ind 1040
spec 9455 51 1777
mp 990 9459 1777
intro 9460
mp 9457 9458 9461
imp 6037 89
all 9463
imp 9464 89
spec 9463 58 1777
s 8492
+ 9467 1
= 9468 1608
imp 9469 89
all 9470
imp 9471 89
+ 1613 8492
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
imp 6015 9481
imp 9482 89
imp 9483 89
imp 959 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 1354 9492
spec 1036 5 1777
spec 9493 1 9494
mp 1004 9495 1777
mp 1034 9466 9496
intro 9497
mp 9465 1777 9498
intro 9499
gen 9500
mp 1039 1777 9501
intro 9502
dne 9503
intro 9504
gen 9505
mp 9454 9462 9506
mp 1041 9449 9507
intro 9508
* 664 142
s 9510
+ 9511 1
= 9512 1608
imp 9513 89
all 9514
imp 9515 89
+ 1613 9510
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9516 9522
imp 9523 89
imp 9524 89
imp 6015 9525
imp 9526 89
imp 9527 89
imp 959 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
* 874 469
s 9537
+ 9538 1
= 9539 1895
imp 9540 89
all 9541
imp 9542 89
+ 1900 9537
= 17 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9543 9549
imp 9550 89
imp 9551 89
imp 6079 9552
imp 9553 89
imp 9554 89
imp 959 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
= 7 486
imp 9564 89
all 9565
imp 9566 89
* 1 486
+ 9568 5
= 613 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
imp 9576 265
imp 1889 9577
all 9578
all 9579
imp 9580 89
imp 9551 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 629 265
imp 3380 9589
all 9590
all 9591
imp 9592 89
imp 3398 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
= 824 793
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 790 9606
imp 9607 89
imp 9608 265
imp 784 9609
all 9610
all 9611
imp 9612 89
imp 780 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
all 9621
all 9622
spec 816 5 1777
spec 9623 1 9624
spec 814 403 9625
spec 9601 8253 9626
* 1598 613
s 9628
+ 9629 1
= 9630 3385
imp 9631 89
all 9632
imp 9633 89
+ 3390 9628
= 17 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 89
imp 6121 9643
imp 9644 89
imp 9645 89
imp 959 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 3629 975
all 9655
all 9656
* 1885 620
s 9658
+ 9659 1
= 9660 3634
imp 9661 89
all 9662
imp 9663 89
+ 3639 9658
= 17 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 89
imp 9657 9673
imp 9674 89
imp 9675 89
imp 959 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
= 127 952
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 951 9689
imp 9690 89
= 469 967
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 966 9696
imp 9697 89
imp 4270 9698
imp 3380 9699
all 9700
all 9701
= 127 9635
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9634 9707
imp 9708 89
imp 9709 89
imp 9702 9710
imp 9711 89
imp 9712 89
imp 9691 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
spec 9682 5 1777
spec 9716 1 1777
= 267 4849
imp 9721 89
all 9722
imp 9723 89
+ 4854 51
= 142 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
= 231 874
imp 9733 89
all 9734
imp 9735 89
= 231 1598
imp 9737 89
all 9738
imp 9739 89
* 51 142
s 9741
= 7 9742
imp 9743 89
all 9744
imp 9745 89
* 1 9742
+ 9747 5
= 469 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9746 9753
imp 9754 89
imp 9755 4845
imp 9740 9756
spec 9579 0 1777
spec 9757 51 9758
spec 340 469 1777
mp 9736 9759 9760
mp 9732 9761 1777
mp 959 1777 9762
= 5 620
imp 9764 89
* 287 469
s 9766
= 962 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 960
= 613 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
= 8846 1885
imp 9781 89
all 9782
imp 9783 89
= 915 2563
imp 9785 89
all 9786
imp 9787 89
* 914 613
s 9789
= 7 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 5
= 620 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
* 914 142
s 9804
= 7 9805
imp 9806 89
all 9807
imp 9808 89
* 1 9805
+ 9810 5
= 469 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9809 9816
imp 9817 89
imp 9803 9818
imp 9788 9819
imp 800 9576
imp 3629 9821
all 9822
spec 9823 6 1777
spec 9820 58 9824
= 915 6
imp 9826 89
all 9827
imp 9828 89
imp 3460 9829
spec 190 6 1777
spec 9830 620 9831
mp 1479 9832 1777
mp 9784 9825 9833
= 766 824
imp 9835 89
all 9836
imp 9837 89
* 403 613
s 9839
= 7 9840
imp 9841 89
all 9842
imp 9843 89
* 1 9840
+ 9845 5
= 620 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9844 9851
imp 9852 89
= 6944 9790
imp 9854 89
all 9855
imp 9856 89
+ 9795 1648
= 620 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9853 9865
imp 9838 9866
* 287 620
s 9868
= 962 9869
imp 9870 89
all 9871
imp 9872 89
* 1 9869
+ 9874 960
= 791 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9873 9880
imp 9881 89
imp 800 9882
imp 1932 9883
all 9884
spec 9885 5 1777
spec 9867 1 9886
mp 1479 9887 1777
all 9823
s 2555
= 184 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 834
all 9895
all 9896
= 766 2563
imp 9898 89
all 9899
imp 9900 89
imp 725 9853
imp 9901 9902
imp 9897 9903
s 2630
= 184 9905
imp 9906 89
all 9907
imp 9908 89
* 183 824
s 9910
= 7 9911
imp 9912 89
all 9913
imp 9914 89
* 1 9911
+ 9916 5
= 1928 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9915 9922
imp 9923 89
imp 9924 800
imp 9909 9925
all 9926
all 9927
imp 9576 800
imp 3629 9929
imp 9928 9930
all 9931
* 183 1928
s 9933
= 7 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 5
= 2555 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
imp 9947 833
imp 612 9948
all 9949
all 9950
imp 629 833
imp 841 9952
imp 9951 9953
all 9954
all 9955
* 183 2555
s 9957
= 7 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 5
= 2630 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
= 1928 622
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 619 9976
imp 9977 89
imp 9971 9978
imp 612 9979
all 9980
all 9981
= 791 744
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 742 9987
imp 9988 89
imp 9989 9924
imp 841 9990
imp 9982 9991
all 9992
all 9993
all 9994
* 183 2630
s 9996
= 7 9997
imp 9998 89
all 9999
imp 10000 89
v n13
* 1 9997
+ 10003 5
= 10002 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10001 10009
imp 10010 89
imp 10011 629
imp 612 10012
all 10013
all 10014
imp 848 9947
imp 841 10016
imp 10015 10017
all 10018
all 10019
all 10020
all 10021
v n14
= 10023 826
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 823 10028
imp 10029 89
imp 10030 629
imp 612 10031
all 10032
all 10033
= 2630 622
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 619 10039
imp 10040 89
imp 848 10041
imp 841 10042
imp 10034 10043
all 10044
all 10045
all 10046
all 10047
all 10048
spec 857 469 1777
spec 10049 142 10050
spec 10022 127 10051
spec 9995 17 10052
spec 9956 1598 10053
spec 9932 5 10054
spec 9904 1 10055
mp 9889 10056 1777
mp 1889 10057 1777
mp 265 10058 1777
mp 9576 9888 10059
mp 9780 9834 10060
intro 10061
= 25 791
imp 10063 89
all 10064
imp 10065 89
imp 7892 3460
imp 136 10067
spec 225 5 1777
spec 10068 620 10069
spec 7350 620 7351
mp 1889 10071 1777
mp 10066 10070 10072
mp 9765 10073 1777
mp 1479 10062 10074
mp 974 1777 10075
intro 10076
* 6 17
s 10078
+ 10079 1
* 285 142
s 10081
= 10080 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 10078
= 469 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
subst 278 5 620 1777 3736
+ 2565 1
s 2563
* 10098 142
s 10099
= 10097 10100
imp 10101 89
all 10102
imp 10103 89
* 1 10100
+ 10105 2564
= 469 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10104 10111
imp 10112 89
* 1885 127
s 10114
= 7 10115
imp 10116 89
all 10117
imp 10118 89
* 1 10115
+ 10120 5
= 142 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10119 10126
imp 10127 89
= 1824 10115
imp 10129 89
all 10130
imp 10131 89
+ 10120 620
= 142 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
+ 1885 1
* 2563 142
s 10142
= 10141 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 791
= 469 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
= 7 10143
imp 10157 89
all 10158
imp 10159 89
+ 10148 5
= 469 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
= 620 1
imp 10168 10169
imp 10156 10170
* 2638 469
s 10172
= 184 10173
imp 10174 89
all 10175
imp 10176 89
* 1 10173
+ 10178 17
= 613 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10177 10184
imp 10185 89
= 7 10173
imp 10187 89
all 10188
imp 10189 89
+ 10178 5
= 613 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
imp 10198 119
imp 10186 10199
all 10200
= 184 9840
imp 10202 89
all 10203
imp 10204 89
+ 9845 17
= 620 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10205 10211
imp 10212 89
imp 9853 119
imp 10213 10214
all 10215
all 10216
= 791 563
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 561 10222
imp 10223 89
= 791 718
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 717 10229
imp 10230 89
imp 10231 119
imp 10224 10232
all 10233
all 10234
all 10235
spec 731 127 1777
spec 10236 17 10237
spec 10217 620 10238
spec 10201 613 10239
spec 10171 1 10240
* 1885 469
s 10242
= 1824 10243
imp 10244 89
all 10245
imp 10246 89
* 1 10243
+ 10248 620
= 613 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10247 10254
imp 10255 89
= 10141 1885
imp 10257 89
all 10258
imp 10259 89
+ 2563 1
= 10261 2563
imp 10262 89
all 10263
imp 10264 89
* 2563 613
s 10266
= 7 10267
imp 10268 89
all 10269
imp 10270 89
* 1 10267
+ 10272 5
= 620 10273
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
imp 10271 10278
imp 10279 89
imp 10280 10168
imp 10265 10281
spec 9823 620 1777
spec 10282 613 10283
spec 107 1598 1777
mp 10260 10284 10285
mp 10256 10286 1777
mp 10140 10241 10287
= 184 526
imp 10289 89
all 10290
imp 10291 89
* 1 526
+ 10293 17
= 469 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10292 10299
imp 10300 89
subst 10301 5 620 1777 1777
mp 10128 10288 10302
subst 10113 613 1 10303 1777
subst 10095 620 5 10096 10304
mp 974 1777 10305
intro 10306
mp 9765 10077 10307
intro 10308
dne 10309
intro 10310
intro 10311
gen 10312
gen 10313
mp 6079 1777 10314
mp 9551 10315 1777
intro 10316
mp 9554 9763 10317
intro 10318
mp 9557 9720 10319
intro 10320
mp 9718 9719 10321
intro 10322
intro 10323
mp 9580 1777 1777
intro 10325
intro 10326
mp 9582 1777 10327
intro 10328
dne 10329
mp 9580 10324 10330
intro 10331
mp 9551 1777 1777
intro 10333
intro 10334
mp 9582 1777 10335
intro 10336
dne 10337
mp 9551 10332 10338
intro 10339
mp 9583 10340 1777
mp 9684 1777 10341
intro 10342
gen 10343
mp 9585 1777 10344
intro 10345
dne 10346
mp 9654 1777 10347
intro 10348
gen 10349
mp 9588 9627 10350
intro 10351
dne 10352
intro 10353
mp 780 1777 1777
intro 10355
intro 10356
mp 994 1777 10357
intro 10358
dne 10359
mp 780 10354 10360
intro 10361
mp 993 1777 1777
intro 10363
intro 10364
mp 994 1777 10365
intro 10366
dne 10367
mp 993 10362 10368
intro 10369
mp 995 1777 1777
intro 10371
intro 10372
mp 997 1777 10373
intro 10374
dne 10375
mp 995 10370 10376
intro 10377
mp 997 1777 7063
intro 10379
dne 10380
mp 959 10378 10381
intro 10382
mp 998 10383 1777
mp 9563 1777 10384
intro 10385
gen 10386
mp 1000 1777 10387
intro 10388
dne 10389
mp 9536 1777 10390
intro 10391
gen 10392
mp 1003 1777 10393
intro 10394
dne 10395
intro 10396
gen 10397
gen 10398
mp 1037 9509 10399
intro 10400
= 51 952
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 951 10406
imp 10407 89
= 51 258
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 256 10413
imp 10414 89
= 51 967
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 966 10420
imp 10421 89
imp 10415 10422
imp 250 10423
all 10424
all 10425
imp 10408 89
imp 10426 10427
imp 10428 89
imp 10429 89
imp 10408 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
spec 988 51 1777
s 1114
= 267 10437
imp 10438 89
all 10439
imp 10440 89
* 1 10437
+ 10442 51
= 51 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 10441 10448
imp 10449 89
* 183 51
s 10451
= 7 10452
imp 10453 89
all 10454
imp 10455 89
* 1 10452
+ 10457 5
= 51 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 10456 10463
imp 10464 89
* 287 51
s 10466
= 962 10467
imp 10468 89
all 10469
imp 10470 89
* 1 10467
+ 10472 960
= 51 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10471 10478
imp 10479 89
imp 10465 10480
imp 250 10481
all 10482
all 10483
imp 10450 89
imp 10484 10485
imp 10486 89
imp 10487 89
imp 10450 10488
imp 10489 89
spec 10433 51 1777
= 7394 10437
spec 10439 0 1777
= 1 10437
= 10437 1
= 10437 208
refl 10437
law 10497
subst 10496 1114 51 7462 10498
subst 10495 266 7398 7414 10499
subst 10494 10437 7398 10500 10498
subst 7397 7398 10437 10501 7426
mp 10492 10493 10502
intro 10503
mp 10441 1777 10504
* 0 10437
+ 10506 51
= 51 10507
spec 10445 0 1777
= 1 10507
= 10507 1
= 10507 4967
= 10506 1
* 0 7398
spec 49 7398 1777
= 10506 48
refl 10506
law 10517
subst 10516 10437 7398 10500 10518
subst 10513 10514 0 10515 10519
refl 10507
law 10521
subst 10512 10506 0 10520 10522
subst 10511 4984 51 4994 10523
subst 10510 10507 51 10524 10522
mp 10508 10509 10525
intro 10526
mp 10447 10505 10527
intro 10528
mp 10450 1777 10529
= 2 17
imp 10531 89
all 10532
imp 10533 89
= 766 0
imp 10535 89
all 10536
imp 10537 89
imp 112 3460
imp 10538 10539
spec 4522 0 4523
spec 10540 5 10541
mp 250 10542 1777
spec 112 5 1777
mp 10534 10543 10544
mp 8306 8307 10545
intro 10546
dne 10547
intro 10548
intro 10549
gen 10550
gen 10551
mp 10484 1777 10552
mp 10450 10553 10529
intro 10554
mp 10487 10530 10555
intro 10556
mp 10490 10491 10557
intro 10558
mp 10435 10436 10559
intro 10560
mp 990 10401 10561
intro 10562
imp 909 89
all 10564
imp 10565 89
imp 946 10566
all 10567
all 3563
imp 10569 89
ind 946
spec 3563 0 1777
mp 336 10572 1777
intro 10573
mp 10570 10571 10574
imp 1633 89
all 10576
imp 10577 89
spec 10576 1 1777
imp 1568 1633
imp 1555 10580
spec 912 5 1777
spec 10581 1 10582
mp 873 10583 1777
mp 304 10584 1777
mp 909 10579 10585
intro 10586
mp 10578 1777 10587
intro 10588
spec 10576 208 1777
mp 939 10590 2334
intro 10591
mp 10578 1777 10592
intro 10593
mp 304 10589 10594
intro 10595
dne 10596
mp 10578 1777 10597
intro 10598
gen 10599
mp 945 1777 10600
intro 10601
dne 10602
intro 10603
gen 10604
mp 10568 10575 10605
mp 947 10563 10606
intro 10607
= 2128 1895
imp 10609 89
all 10610
imp 10611 89
+ 1900 664
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
imp 10620 89
imp 1892 10621
imp 10622 89
imp 10623 89
imp 246 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10620 9581
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
spec 9601 183 9626
= 2157 3385
imp 10641 89
all 10642
imp 10643 89
+ 3390 874
= 17 10645
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 10644 10650
imp 10651 89
imp 10652 89
imp 3383 10653
imp 10654 89
imp 10655 89
imp 246 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
= 2187 3634
imp 10665 89
all 10666
imp 10667 89
+ 3639 1598
= 17 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10668 10674
imp 10675 89
imp 10676 89
imp 3632 10677
imp 10678 89
imp 10679 89
imp 246 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 3674 10620
imp 3676 3613
imp 10690 89
imp 10689 10691
imp 10692 89
= 127 239
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 237 10698
imp 10699 89
= 469 295
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 293 10705
imp 10706 89
imp 284 10707
= 469 309
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 308 10713
imp 10714 89
imp 304 10715
imp 10716 89
imp 10708 10717
imp 10718 89
imp 4270 10719
imp 3380 10720
all 10721
all 10722
= 127 10645
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10644 10728
imp 10729 89
imp 10730 89
imp 10723 10731
imp 10732 89
imp 10733 89
imp 10700 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
spec 10686 5 1777
spec 10737 1 1777
= 231 4849
imp 10742 89
all 10743
imp 10744 89
+ 4854 0
= 142 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
spec 9757 0 9758
mp 9736 10754 9760
mp 10753 10755 1777
mp 246 1777 10756
= 286 9767
imp 10758 89
all 10759
imp 10760 89
+ 9772 6
= 613 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10761 10767
imp 10768 89
spec 9820 208 9824
mp 9784 10770 9833
imp 284 10769
= 7 9767
imp 10773 89
all 10774
imp 10775 89
+ 9772 5
= 613 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10776 10782
imp 10783 89
imp 304 10784
imp 10785 89
imp 10772 10786
= 286 9790
imp 10788 89
all 10789
imp 10790 89
+ 9795 6
= 620 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10791 10797
imp 10798 89
imp 1566 10799
imp 1568 9803
imp 10801 89
imp 10800 10802
imp 10803 89
imp 9853 10804
imp 9838 10805
= 286 9869
imp 10807 89
all 10808
imp 10809 89
+ 9874 6
= 791 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10810 10816
imp 10817 89
imp 284 10818
= 7 9869
imp 10820 89
all 10821
imp 10822 89
+ 9874 5
= 791 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10823 10829
imp 10830 89
imp 304 10831
imp 10832 89
imp 10819 10833
imp 10834 89
imp 800 10835
imp 1932 10836
all 10837
spec 10838 5 1777
spec 10806 1 10839
mp 1479 10840 1777
mp 9576 10841 10059
mp 10772 1777 1777
intro 10843
intro 10844
mp 10787 10842 10845
intro 10846
dne 10847
mp 284 10848 1777
mp 10769 10771 10849
intro 10850
mp 303 1777 10851
spec 9820 1 9824
mp 9784 10853 9833
mp 10785 1777 1777
intro 10855
intro 10856
mp 10787 10842 10857
intro 10858
dne 10859
mp 304 10860 1777
mp 10784 10854 10861
intro 10862
mp 317 10852 10863
intro 10864
intro 10865
mp 1479 10866 10074
mp 320 1777 10867
intro 10868
= 8846 10082
imp 10870 89
all 10871
imp 10872 89
+ 10087 183
= 469 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
imp 1052 10881
= 184 10082
imp 10883 89
all 10884
imp 10885 89
+ 10087 17
= 469 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10886 10892
imp 10893 89
imp 1053 10894
imp 10895 89
imp 10882 10896
imp 10897 89
= 267 824
imp 10899 89
all 10900
imp 10901 89
= 59 1928
imp 10903 89
all 10904
imp 10905 89
= 1 824
imp 277 10907
imp 10906 10908
all 10909
imp 10910 89
imp 10902 10911
imp 10912 89
= 286 10100
imp 10914 89
all 10915
imp 10916 89
+ 10105 6
= 469 10918
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
imp 10917 10923
imp 10924 89
imp 10913 10925
imp 10913 89
= 7 10100
imp 10928 89
all 10929
imp 10930 89
+ 10105 5
= 469 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10931 10937
imp 10938 89
imp 10927 10939
imp 10940 89
imp 10926 10941
imp 10942 89
subst 10943 613 1 10303 1777
subst 10898 620 5 10096 10944
mp 320 1777 10945
intro 10946
mp 9765 10869 10947
intro 10948
dne 10949
intro 10950
intro 10951
gen 10952
gen 10953
mp 1892 1777 10954
mp 10620 10955 1777
intro 10956
mp 10623 10757 10957
intro 10958
mp 10626 10741 10959
intro 10960
mp 10739 10740 10961
intro 10962
intro 10963
intro 1777
mp 10689 1777 10965
mp 3674 1777 1777
intro 10967
dne 10968
intro 10969
mp 10690 10966 10970
intro 10971
mp 10693 10964 10972
intro 10973
mp 10633 1777 10327
intro 10975
dne 10976
mp 9580 10974 10977
intro 10978
mp 10620 1777 1777
intro 10980
intro 10981
mp 10633 1777 10982
intro 10983
dne 10984
mp 10620 10979 10985
intro 10986
mp 10634 10987 1777
mp 10688 1777 10988
intro 10989
gen 10990
mp 10636 1777 10991
intro 10992
dne 10993
mp 10664 1777 10994
intro 10995
gen 10996
mp 10639 10640 10997
intro 10998
dne 10999
intro 11000
mp 863 1777 10357
intro 11002
dne 11003
mp 780 11001 11004
intro 11005
mp 861 1777 1777
intro 11007
intro 11008
mp 863 1777 11009
intro 11010
dne 11011
mp 861 11006 11012
intro 11013
mp 864 1777 1777
intro 11015
intro 11016
mp 866 1777 11017
intro 11018
dne 11019
mp 864 11014 11020
intro 11021
mp 866 1777 4797
intro 11023
dne 11024
mp 246 11022 11025
intro 11026
mp 867 11027 1777
mp 10632 1777 11028
intro 11029
gen 11030
mp 869 1777 11031
intro 11032
dne 11033
mp 2250 1777 11034
intro 11035
gen 11036
mp 872 1777 11037
intro 11038
dne 11039
intro 11040
intro 11041
gen 11042
gen 11043
mp 943 10608 11044
intro 11045
imp 3613 9581
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
spec 9601 17 9626
= 1799 3385
imp 11055 89
all 11056
imp 11057 89
+ 3390 613
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11058 11064
imp 11065 89
imp 11066 89
imp 3383 11067
imp 11068 89
imp 11069 89
imp 246 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 1824 3634
imp 11079 89
all 11080
imp 11081 89
+ 3639 620
= 17 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 89
imp 3632 11091
imp 11092 89
imp 11093 89
imp 246 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
= 127 11059
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11058 11107
imp 11108 89
imp 11109 89
imp 10723 11110
imp 11111 89
imp 11112 89
imp 10700 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
spec 11100 5 1777
spec 11116 1 1777
mp 3613 10955 1777
intro 11121
mp 3616 10757 11122
intro 11123
mp 3619 11120 11124
intro 11125
mp 11118 11119 11126
intro 11127
intro 11128
mp 10689 1777 10970
mp 10690 11130 10965
intro 11131
mp 10693 11129 11132
intro 11133
mp 11047 1777 10327
intro 11135
dne 11136
mp 9580 11134 11137
intro 11138
mp 3613 1777 1777
intro 11140
intro 11141
mp 11047 1777 11142
intro 11143
dne 11144
mp 3613 11139 11145
intro 11146
mp 11048 11147 1777
mp 11102 1777 11148
intro 11149
gen 11150
mp 11050 1777 11151
intro 11152
dne 11153
mp 11078 1777 11154
intro 11155
gen 11156
mp 11053 11054 11157
intro 11158
dne 11159
intro 11160
mp 780 11161 11004
intro 11162
mp 861 11163 11012
intro 11164
mp 864 11165 11020
intro 11166
mp 246 11167 11025
intro 11168
mp 867 11169 1777
mp 3625 1777 11170
intro 11171
gen 11172
mp 869 1777 11173
intro 11174
dne 11175
mp 3518 1777 11176
intro 11177
gen 11178
mp 872 1777 11179
intro 11180
dne 11181
intro 11182
intro 11183
gen 11184
gen 11185
mp 913 11046 11186
intro 11187
* 403 620
s 11189
= 7 11190
imp 11191 89
all 11192
imp 11193 89
* 1 11190
+ 11195 5
= 791 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11194 11201
imp 11202 89
imp 11203 89
all 11204
imp 833 89
all 11206
imp 11207 89
= 1928 258
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 256 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
all 11218
spec 440 613 1777
spec 11219 469 11220
spec 11208 5 11221
= 184 11190
imp 11223 89
all 11224
imp 11225 89
+ 11195 17
= 791 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
* 662 791
s 11235
= 7 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 5
= 824 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
* 662 613
s 11250
= 184 11251
imp 11252 89
all 11253
imp 11254 89
* 1 11251
+ 11256 17
= 620 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11255 11262
imp 11263 89
= 7 11251
imp 11265 89
all 11266
imp 11267 89
+ 11256 5
= 620 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11268 11274
imp 11275 89
imp 11276 119
imp 11264 11277
* 664 620
s 11279
= 184 11280
imp 11281 89
all 11282
imp 11283 89
* 1 11280
+ 11285 17
= 791 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11284 11291
imp 11292 89
= 7 11280
imp 11294 89
all 11295
imp 11296 89
+ 11285 5
= 791 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11297 11303
imp 11304 89
imp 11305 119
imp 11293 11306
all 11307
* 403 791
s 11309
= 184 11310
imp 11311 89
all 11312
imp 11313 89
* 1 11310
+ 11315 17
= 824 11316
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11314 11321
imp 11322 89
= 7 11310
imp 11324 89
all 11325
imp 11326 89
+ 11315 5
= 824 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11327 11333
imp 11334 89
imp 11335 119
imp 11323 11336
all 11337
all 11338
= 1928 563
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 561 11344
imp 11345 89
= 1928 718
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 717 11351
imp 11352 89
imp 11353 119
imp 11346 11354
all 11355
all 11356
all 11357
spec 731 469 1777
spec 11358 142 11359
spec 11339 17 11360
spec 11308 1 11361
spec 11278 5 11362
= 663 469
imp 11364 89
all 11365
imp 11366 89
imp 11249 11276
imp 11367 11368
imp 784 9925
all 11370
spec 11371 17 1777
spec 11369 1 11372
mp 8252 11373 1777
mp 11203 11374 1777
mp 4424 11363 11375
mp 4642 11376 1777
subst 11249 1 5 11377 1777
mp 11234 1777 11378
intro 11379
gen 11380
mp 11205 11222 11381
intro 11382
dne 11383
intro 11384
intro 11385
intro 11386
gen 11387
gen 11388
gen 11389
gen 11390
gen 11391
gen 11392
gen 11393
mp 858 11188 11394
intro 11395
imp 468 388
imp 349 11397
all 11398
+ 469 17
+ 11400 1
= 11401 5
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
imp 11408 89
imp 349 11409
imp 11410 89
imp 11411 89
all 11412
+ 613 127
+ 11414 1
= 11415 5
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 391 11420
imp 11421 89
imp 11422 89
imp 349 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
spec 401 128 1777
spec 11428 5 11429
imp 833 265
imp 1324 11431
all 11432
all 11433
imp 11434 89
imp 1415 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 800 751
imp 784 11444
all 11445
all 11446
imp 11447 89
all 11448
imp 3754 388
imp 349 11450
all 11451
imp 833 751
imp 1324 11453
all 11454
all 11455
imp 11456 89
all 11457
imp 11458 89
imp 3832 11459
imp 11452 11460
imp 349 11461
= 4496 5
imp 11463 89
all 11464
imp 11465 89
imp 9924 751
imp 612 11467
all 11468
all 11469
imp 11470 89
all 11471
imp 11472 89
imp 11466 11473
imp 391 11474
imp 349 11475
all 11476
= 2555 622
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 619 11482
imp 11483 89
imp 11484 751
imp 612 11485
all 11486
all 11487
imp 11488 89
all 11489
imp 11490 89
imp 4509 11491
imp 391 11492
imp 349 11493
all 11494
all 11495
spec 764 142 1777
spec 11496 127 11497
spec 11477 17 11498
spec 11462 1 11499
mp 349 11500 1777
mp 11399 11501 1777
= 1786 11400
imp 11503 89
all 11504
imp 11505 89
= 3299 11414
imp 11507 89
all 11508
imp 11509 89
imp 11419 3832
imp 11510 11511
= 4496 17
imp 11513 89
all 11514
imp 11515 89
imp 123 11466
imp 11516 11517
all 11518
spec 140 142 1777
spec 11519 5830 11520
spec 11512 1 11521
= 5830 5830
spec 11504 5 1777
refl 5830
law 11525
mp 11523 11524 11526
intro 11527
mp 11506 11522 11528
mp 11405 11529 1777
mp 1790 11502 11530
imp 9924 265
imp 1479 11532
all 11533
all 11534
imp 11535 89
imp 2857 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
= 663 9467
imp 11545 89
all 11546
imp 11547 89
* 1 9467
+ 11549 142
= 5 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11548 11555
imp 11556 89
= 142 9569
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 9567 11562
imp 11563 89
= 127 9569
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 9567 11569
imp 11570 89
imp 11564 11571
imp 1324 11572
all 11573
all 11574
imp 11575 89
imp 11557 11576
imp 11577 89
imp 11578 89
all 11579
imp 3754 275
imp 349 11581
all 11582
imp 3762 598
imp 349 11584
all 11585
* 874 142
s 11587
= 184 11588
imp 11589 89
all 11590
imp 11591 89
* 1 11588
+ 11593 17
= 5 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 11592 11599
imp 11600 89
= 469 622
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 619 11606
imp 11607 89
imp 11608 636
imp 1479 11609
all 11610
all 11611
imp 11612 89
imp 11601 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 384 11618
imp 11586 11619
imp 594 11620
imp 384 473
imp 349 11622
all 11623
= 5 4635
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 4634 11629
imp 11630 89
= 613 793
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 790 11636
imp 11637 89
= 127 793
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 790 11643
imp 11644 89
imp 11638 11645
imp 612 11646
all 11647
all 11648
imp 11649 89
imp 11631 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 468 11655
imp 11624 11656
imp 464 11657
all 11658
spec 652 1 1777
spec 651 5 11660
spec 11659 127 11661
spec 11621 17 11662
mp 345 11663 1777
mp 11583 11664 1777
= 11415 17
imp 11666 89
all 11667
imp 11668 89
= 128 11414
imp 11670 89
all 11671
imp 11672 89
+ 620 142
= 143 11674
imp 11675 89
all 11676
imp 11677 89
+ 11674 1
= 11679 5
imp 11680 89
all 11681
imp 11682 89
imp 11683 736
imp 11678 11684
spec 1981 11400 1982
spec 11685 5 11686
+ 17 469
= 11688 11400
spec 11671 469 1777
+ 1 127
= 128 11691
spec 15 17 1777
spec 11692 469 11693
mp 11689 11690 11694
intro 11695
mp 11673 11687 11696
mp 11669 11697 1777
mp 132 11665 11698
= 1799 1859
imp 11700 89
all 11701
imp 11702 89
+ 1864 613
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 9947 265
imp 1854 11712
all 11713
all 11714
imp 11715 89
imp 11711 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
spec 11722 1 1777
imp 833 11571
imp 1324 11726
all 11727
all 11728
imp 11729 89
imp 11557 11730
imp 11731 89
spec 11539 17 1777
mp 11557 1777 1777
= 469 9846
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 9844 11739
imp 11740 89
= 142 9846
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 9844 11746
imp 11747 89
imp 11741 11748
imp 4504 11749
= 469 793
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 790 11755
imp 11756 89
imp 11638 11757
imp 1854 11758
all 11759
spec 11760 5 1777
spec 11750 1 11761
mp 1324 11762 1777
* 403 824
s 11764
= 7 11765
imp 11766 89
all 11767
imp 11768 89
* 1 11765
+ 11770 5
= 1928 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11769 11776
imp 11777 89
imp 11778 11741
imp 4504 11779
imp 9947 11638
imp 1854 11781
all 11782
spec 11783 5 1777
spec 11780 1 11784
mp 1324 11785 1777
mp 833 11786 1777
mp 11564 11763 11787
intro 11788
intro 11789
gen 11790
gen 11791
mp 11729 11734 11792
intro 11793
mp 11732 11733 11794
intro 11795
mp 11541 11725 11796
intro 11797
intro 11798
mp 11575 1777 1777
intro 11800
intro 11801
mp 11577 1777 11802
intro 11803
dne 11804
mp 11575 11799 11805
intro 11806
intro 11734
intro 11808
mp 11577 1777 11809
intro 11810
dne 11811
mp 11557 11807 11812
intro 11813
mp 11578 11814 1777
mp 11724 1777 11815
intro 11816
gen 11817
mp 11580 11699 11818
intro 11819
dne 11820
mp 11544 1777 11821
intro 11822
gen 11823
mp 11449 11531 11824
intro 11825
dne 11826
intro 11827
mp 11405 1777 1777
intro 11829
intro 11830
mp 11407 1777 11831
intro 11832
dne 11833
mp 11405 11828 11834
intro 11835
mp 11399 1777 1777
intro 11837
intro 11838
mp 11407 1777 11839
intro 11840
dne 11841
mp 11399 11836 11842
intro 11843
mp 11408 1777 1777
intro 11845
intro 11846
mp 11410 1777 11847
intro 11848
dne 11849
mp 11408 11844 11850
intro 11851
mp 349 1777 1777
intro 11853
intro 11854
mp 11410 1777 11855
intro 11856
dne 11857
mp 349 11852 11858
intro 11859
mp 11411 11860 1777
mp 11443 1777 11861
intro 11862
gen 11863
mp 11413 11430 11864
intro 11865
dne 11866
gen 11867
gen 11868
gen 11869
gen 11870
mp 817 11396 11871
intro 11872
= 184 142
imp 11874 89
all 11875
imp 11876 89
imp 800 11571
imp 11877 11878
all 11879
all 11880
imp 11881 89
all 11882
imp 11883 89
imp 384 11884
all 11885
spec 11885 5 1777
mp 7984 11887 8029
intro 11888
= 184 662
imp 11890 89
all 11891
imp 11892 89
imp 11893 11878
all 11894
all 11895
imp 11896 89
all 11897
imp 11898 89
imp 524 11899
imp 11885 11900
all 11901
imp 250 752
all 11903
all 11904
imp 11905 89
all 11906
imp 11907 89
imp 10534 11908
ind 11885
= 0 258
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 256 11915
imp 11916 89
imp 9576 11917
imp 250 11918
all 11919
all 11920
spec 11906 0 1777
mp 11921 11922 10552
intro 11923
intro 11924
mp 11909 11910 11925
mp 384 1777 1777
imp 833 636
imp 6252 11928
all 11929
all 11930
imp 11931 89
all 11932
imp 11933 89
imp 9853 89
all 11935
imp 800 89
all 11937
imp 11938 89
= 824 258
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 256 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
all 11949
spec 440 469 1777
spec 11950 142 11951
spec 11939 5 11952
imp 9924 11645
imp 878 11954
all 11955
all 11956
imp 11957 89
all 11958
imp 11959 89
* 662 469
s 11961
= 184 11962
imp 11963 89
all 11964
imp 11965 89
* 1 11962
+ 11967 17
= 5 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 11966 11973
imp 11974 89
imp 11757 11645
imp 784 11976
all 11977
all 11978
imp 11979 89
imp 11975 11980
imp 11981 89
imp 11982 89
all 11983
imp 3754 3418
imp 349 11985
all 11986
* 664 613
s 11988
= 184 11989
imp 11990 89
all 11991
imp 11992 89
* 1 11989
+ 11994 17
= 5 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
= 613 826
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 823 12007
imp 12008 89
= 127 826
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 823 12014
imp 12015 89
imp 12009 12016
imp 1324 12017
all 12018
all 12019
imp 12020 89
imp 12002 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 3754 12026
imp 11987 12027
imp 5147 12028
= 231 613
imp 12030 89
all 12031
imp 12032 89
imp 384 3667
imp 349 12034
all 12035
= 5 11227
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 11226 12041
imp 12042 89
= 620 9917
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 9915 12048
imp 12049 89
= 127 9917
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 9915 12055
imp 12056 89
imp 12050 12057
imp 612 12058
all 12059
all 12060
imp 12061 89
imp 12043 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 3762 12067
imp 12036 12068
imp 12033 12069
all 12070
= 791 622
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 619 12076
imp 12077 89
imp 12078 636
imp 612 12079
all 12080
all 12081
imp 12082 89
imp 608 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 384 12088
imp 601 12089
imp 594 12090
all 12091
all 12092
spec 652 5 1777
spec 12093 127 12094
spec 12071 17 12095
spec 12029 1 12096
mp 464 12097 1777
imp 3773 3418
imp 349 12099
spec 12100 1 1777
mp 349 12101 1777
= 143 613
imp 12103 89
all 12104
imp 12105 89
= 25 469
imp 12107 89
all 12108
imp 12109 89
imp 1790 123
imp 12110 12111
spec 139 127 3835
spec 12112 469 12113
mp 468 12114 1777
mp 12106 12115 1777
mp 3762 12102 12116
intro 12117
intro 12118
gen 12119
mp 476 12098 12120
= 4496 142
imp 12122 89
all 12123
imp 12124 89
imp 4509 123
imp 10066 12126
spec 139 613 3835
spec 12127 127 12128
* 662 620
s 12130
= 7 12131
imp 12132 89
all 12133
imp 12134 89
* 1 12131
+ 12136 5
= 791 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12135 12142
imp 12143 89
= 8 791
imp 12145 89
all 12146
imp 12147 89
imp 12144 12148
= 8 824
imp 12150 89
all 12151
imp 12152 89
imp 833 12153
all 12154
= 8 1928
imp 12156 89
all 12157
imp 12158 89
imp 11215 12159
all 12160
all 12161
spec 657 613 1777
spec 12162 469 12163
spec 12155 17 12164
spec 12149 1 12165
mp 9853 12166 1777
mp 3773 12129 12167
mp 12125 12168 1777
mp 468 12121 12169
imp 9947 12016
imp 1602 12171
all 12172
all 12173
imp 12174 89
all 12175
imp 12176 89
spec 12175 1 1777
= 5 469
imp 12179 89
= 766 620
imp 12181 89
all 12182
imp 12183 89
= 613 11328
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 11327 12189
imp 12190 89
= 142 11328
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 11327 12196
imp 12197 89
imp 12191 12198
imp 12184 12199
= 469 9917
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 9915 12205
imp 12206 89
imp 12050 12207
imp 1479 12208
all 12209
spec 12210 5 1777
spec 12200 1 12211
mp 784 12212 1777
* 403 1928
s 12214
= 7 12215
imp 12216 89
all 12217
imp 12218 89
* 1 12215
+ 12220 5
= 2555 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12219 12226
imp 12227 89
imp 12228 12191
imp 12184 12229
imp 9971 12050
imp 1479 12231
all 12232
spec 12233 5 1777
spec 12230 1 12234
mp 784 12235 1777
mp 9924 12236 1777
mp 11757 12213 12237
intro 12238
spec 10068 469 10069
spec 7350 469 7351
mp 878 12241 1777
mp 3828 12240 12242
mp 12180 12243 1777
mp 784 12239 12244
mp 11645 1777 12245
intro 12246
* 6 791
s 12248
= 184 12249
imp 12250 89
all 12251
imp 12252 89
* 1 12249
+ 12254 17
= 142 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12253 12260
imp 12261 89
subst 278 5 469 1777 3736
* 874 824
s 12264
= 7 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 5
= 1928 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
* 1598 791
s 12279
= 7 12280
imp 12281 89
all 12282
imp 12283 89
* 1 12280
+ 12285 5
= 142 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
= 663 12265
imp 12294 89
all 12295
imp 12296 89
+ 12270 142
= 1928 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12297 12303
imp 12304 89
* 1598 1928
s 12306
= 2336 12307
imp 12308 89
all 12309
imp 12310 89
* 1 12307
+ 12312 469
= 2555 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12311 12318
imp 12319 89
= 7 12307
imp 12321 89
all 12322
imp 12323 89
+ 12312 5
= 2555 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 4066
imp 12320 12333
* 1885 2555
s 12335
= 184 12336
imp 12337 89
all 12338
imp 12339 89
* 1 12336
+ 12341 17
= 2630 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12340 12347
imp 12348 89
= 7 12336
imp 12350 89
all 12351
imp 12352 89
+ 12341 5
= 2630 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12353 12359
imp 12360 89
imp 12361 119
imp 12349 12362
all 12363
* 403 2630
s 12365
= 184 12366
imp 12367 89
all 12368
imp 12369 89
* 1 12366
+ 12371 17
= 10002 12372
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
imp 12370 12377
imp 12378 89
= 7 12366
imp 12380 89
all 12381
imp 12382 89
+ 12371 5
= 10002 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12383 12389
imp 12390 89
imp 12391 119
imp 12379 12392
all 12393
all 12394
= 10023 563
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 561 12400
imp 12401 89
= 10023 718
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 717 12407
imp 12408 89
imp 12409 119
imp 12402 12410
all 12411
all 12412
all 12413
spec 731 824 1777
spec 12414 791 12415
spec 12395 469 12416
spec 12364 127 12417
spec 12334 1 12418
mp 12305 12419 1777
mp 12278 12420 1777
subst 12293 127 1 12421 1777
intro 12422
* 6 1928
s 12424
= 184 12425
imp 12426 89
all 12427
imp 12428 89
* 1 12425
+ 12430 17
= 2555 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
refl 469
law 12439
subst 3668 469 5 12263 12440
subst 12438 5 469 12441 1777
mp 12278 12423 12442
subst 12262 469 5 12263 12443
mp 11645 1777 12444
intro 12445
mp 12180 12247 12446
intro 12447
dne 12448
intro 12449
intro 12450
gen 12451
gen 12452
mp 11957 12178 12453
intro 12454
intro 12455
mp 11979 1777 1777
intro 12457
intro 12458
mp 11981 1777 12459
intro 12460
dne 12461
mp 11979 12456 12462
intro 12463
mp 11975 1777 1777
intro 12465
intro 12466
mp 11981 1777 12467
intro 12468
dne 12469
mp 11975 12464 12470
intro 12471
mp 11982 12472 1777
mp 12177 1777 12473
intro 12474
gen 12475
mp 11984 12170 12476
intro 12477
dne 12478
mp 11960 1777 12479
intro 12480
gen 12481
mp 11936 11953 12482
intro 12483
dne 12484
mp 11934 1777 12485
intro 12486
gen 12487
mp 11883 11927 12488
intro 12489
dne 12490
intro 12491
imp 201 123
imp 1972 12493
spec 139 208 3835
spec 12494 17 12495
spec 117 1 1777
mp 117 12496 12497
mp 524 12498 1777
mp 384 12492 12499
intro 12500
intro 12501
gen 12502
mp 11902 11926 12503
mp 11886 11889 12504
intro 12505
intro 12506
intro 12507
gen 12508
gen 12509
gen 12510
gen 12511
mp 765 11873 12512
intro 12513
+ 571 5
= 12515 469
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 717 12520
imp 12521 89
+ 571 17
= 12523 469
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 561 12528
imp 12529 89
= 766 11962
imp 12531 89
all 12532
imp 12533 89
* 11962 1
+ 12535 127
= 12536 613
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12534 12541
imp 12542 89
= 7 11962
imp 12544 89
all 12545
imp 12546 89
+ 12535 5
= 12548 613
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12547 12553
imp 12554 89
imp 12555 2842
imp 12543 12556
* 11989 1
+ 12558 17
= 12559 620
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 11993 12564
imp 12565 89
= 7 11989
imp 12567 89
all 12568
imp 12569 89
+ 12558 5
= 12571 620
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12570 12576
imp 12577 89
imp 12578 119
imp 12566 12579
all 12580
= 688 791
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 687 12586
imp 12587 89
= 409 791
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 407 12593
imp 12594 89
imp 12595 119
imp 12588 12596
all 12597
all 12598
spec 707 142 1777
spec 12599 251 12600
spec 12581 5 12601
spec 12557 1 12602
+ 11967 5
= 613 12604
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 12547 12609
imp 12610 89
imp 12611 12555
* 615 1
+ 12613 5
= 12614 620
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 619 12619
imp 12620 89
imp 629 12621
all 12622
= 791 258
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 256 12628
imp 12629 89
= 423 791
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 256 12635
imp 12636 89
imp 12630 12637
all 12638
all 12639
spec 712 142 1777
spec 12640 127 12641
spec 12623 17 12642
spec 12612 5 12643
mp 570 12644 1777
mp 12530 12603 12645
spec 12612 1 12643
mp 725 12647 1777
mp 12522 12646 12648
intro 12649
intro 12650
gen 12651
gen 12652
gen 12653
gen 12654
gen 12655
mp 732 12514 12656
intro 12657
mp 256 1777 1777
intro 12659
intro 12660
mp 264 1777 12661
intro 12662
dne 12663
mp 256 1777 12664
mp 262 1777 1777
intro 12666
intro 12667
mp 264 1777 12668
intro 12669
dne 12670
spec 12525 1 1777
* 529 5
+ 12673 17
= 12674 1
refl 142
law 12676
subst 3419 142 258 1777 12677
= 12674 42
= 571 562
spec 66 252 1777
spec 12680 1 12681
refl 423
law 12683
subst 12679 422 257 12682 12684
subst 12675 258 142 12678 12685
mp 424 12672 12686
intro 12687
mp 12527 1777 12688
intro 12689
gen 12690
mp 261 12671 12691
intro 12692
dne 12693
mp 427 12665 12694
intro 12695
intro 12696
gen 12697
gen 12698
gen 12699
gen 12700
mp 713 12658 12701
intro 12702
imp 674 89
all 12704
+ 669 17
= 670 12706
= 3310 11691
= 142 127
imp 12708 12709
= 3241 13
= 469 5
imp 12711 12712
all 12713
spec 46 127 1777
spec 12714 17 12715
spec 12710 669 12716
+ 4247 142
= 12718 1
= 613 1
+ 6133 127
+ 4247 127
= 12721 12722
= 766 664
imp 12724 89
all 12725
imp 12726 89
= 663 874
imp 12728 89
all 12729
imp 12730 89
+ 1328 127
= 12732 613
+ 6133 142
= 12734 613
imp 12735 219
imp 12733 12736
imp 12731 12737
= 2336 1598
imp 12739 89
all 12740
imp 12741 89
+ 1483 142
= 12743 620
* 874 1
+ 12745 469
= 12746 620
imp 12747 219
imp 12744 12748
imp 12742 12749
all 12750
= 1799 1885
imp 12752 89
all 12753
imp 12754 89
+ 1858 469
= 12756 791
* 1598 1
+ 12758 17
= 12759 791
imp 12760 219
imp 12757 12761
imp 12755 12762
all 12763
all 12764
= 663 2563
imp 12766 89
all 12767
imp 12768 89
+ 1936 127
= 12770 824
* 1885 1
+ 12772 17
= 12773 824
imp 12774 219
imp 12771 12775
imp 12769 12776
all 12777
all 12778
all 12779
= 670 1928
= 673 1928
imp 12782 219
imp 12781 12783
imp 668 12784
all 12785
all 12786
all 12787
all 12788
spec 682 469 1777
spec 12789 142 12790
spec 12780 17 12791
spec 12765 127 12792
spec 12751 1 12793
spec 12738 5 12794
mp 12727 12795 1777
mp 674 12796 1777
mp 671 12797 1777
mp 123 6737 12798
= 2336 874
imp 12800 89
all 12801
imp 12802 89
= 12718 613
= 12721 613
imp 12805 384
imp 12804 12806
imp 12803 12807
= 1799 1598
imp 12809 89
all 12810
imp 12811 89
+ 1483 469
= 12813 620
+ 12745 142
= 12815 620
imp 12816 219
imp 12814 12817
imp 12812 12818
all 12819
= 1824 1885
imp 12821 89
all 12822
imp 12823 89
+ 1858 613
= 12825 791
imp 12826 12761
imp 12824 12827
all 12828
all 12829
spec 12780 127 12791
spec 12830 17 12831
spec 12820 5 12832
spec 12808 1 12833
mp 668 12834 1777
mp 671 12835 1777
mp 674 12836 1777
mp 219 12799 12837
subst 278 5 1 12838 3736
subst 1046 1 5 12839 3448
refl 12706
law 12841
subst 12723 5 1 12840 12842
= 1 12732
refl 673
law 12845
subst 12844 673 469 1777 12846
subst 12720 673 12706 12843 12847
subst 12719 469 12706 12848 1777
mp 12707 12717 12849
mp 4065 1777 12850
intro 12851
gen 12852
mp 12705 1777 12853
intro 12854
dne 12855
mp 37 1777 12856
intro 12857
gen 12858
mp 691 1777 12859
intro 12860
dne 12861
intro 12862
mp 699 1777 1777
intro 12864
intro 12865
mp 701 1777 12866
intro 12867
dne 12868
mp 699 12863 12869
intro 12870
mp 407 1777 1777
intro 12872
intro 12873
mp 701 1777 12874
intro 12875
dne 12876
mp 407 12871 12877
intro 12878
mp 702 12879 1777
intro 12880
mp 692 1777 1777
intro 12882
intro 12883
mp 694 1777 12884
intro 12885
dne 12886
mp 692 12881 12887
intro 12888
mp 687 1777 1777
intro 12890
intro 12891
mp 694 1777 12892
intro 12893
dne 12894
mp 687 12889 12895
intro 12896
mp 695 12897 1777
intro 12898
intro 12899
gen 12900
gen 12901
gen 12902
gen 12903
mp 708 12703 12904
intro 12905
s 12718
+ 12907 1
= 12908 12718
imp 12909 89
all 12910
imp 12911 89
spec 196 670 1777
+ 12732 1
= 12914 12718
imp 12915 89
all 12916
imp 12917 89
= 12908 12732
imp 12919 89
all 12920
imp 12921 89
+ 4696 469
s 12923
+ 12924 1
+ 7720 142
= 12925 12926
imp 12927 89
all 12928
imp 12929 89
+ 12926 1
= 12931 5
imp 12932 89
all 12933
imp 12934 89
= 12925 5
imp 12936 89
all 12937
imp 12938 89
imp 12935 12939
imp 12930 12940
* 1598 142
+ 12942 613
s 12943
+ 12944 1
= 12945 17
imp 12946 89
all 12947
imp 12948 89
= 12945 5
imp 12950 89
all 12951
imp 12952 89
imp 123 12953
imp 12949 12954
all 12955
s 670
spec 140 12957 1777
spec 12956 673 12958
spec 12941 670 12959
+ 4247 664
+ 12961 1
= 12962 12732
imp 12963 89
all 12964
imp 12965 89
= 12908 12961
imp 12967 89
all 12968
imp 12969 89
+ 4696 874
= 12925 12971
imp 12972 89
all 12973
imp 12974 89
+ 12971 1
= 12976 5
imp 12977 89
all 12978
imp 12979 89
imp 12980 12939
imp 12975 12981
+ 669 662
spec 12956 12983 12958
spec 12982 673 12984
+ 4247 662
+ 12986 1
= 12987 12961
imp 12988 89
all 12989
imp 12990 89
= 12908 12986
imp 12992 89
all 12993
imp 12994 89
+ 4696 664
= 12925 12996
imp 12997 89
all 12998
imp 12999 89
+ 12996 1
= 13001 5
imp 13002 89
all 13003
imp 13004 89
imp 13005 12939
imp 13000 13006
+ 669 403
spec 12956 13008 12958
spec 13007 12983 13009
= 12957 13008
= 12907 1
imp 13012 12939
spec 125 12957 1777
spec 13013 13008 13014
= 1 12986
addS 669 127
law 13017
refl 13008
law 13019
subst 13016 13008 12957 13018 13020
mp 13011 13015 13021
mp 12995 13010 13022
= 7708 4247
imp 13024 89
all 13025
imp 13026 89
+ 4696 1
= 13028 4696
imp 13029 89
all 13030
imp 13031 89
+ 4696 5
= 13001 13033
imp 13034 89
all 13035
imp 13036 89
imp 7648 13037
imp 13032 13038
+ 12942 1
= 13040 12942
imp 13041 89
all 13042
imp 13043 89
+ 12942 17
+ 13045 1
+ 12942 5
= 13046 13047
imp 13048 89
all 13049
imp 13050 89
imp 123 13051
imp 13044 13052
all 13053
+ 10242 1
= 13055 127
imp 13056 89
all 13057
imp 13058 89
+ 10242 17
+ 13060 1
= 13061 150
imp 13062 89
all 13063
imp 13064 89
imp 123 13065
imp 13059 13066
all 13067
all 13068
spec 159 669 1777
spec 13069 669 13070
spec 13054 403 13071
spec 13039 662 13072
spec 107 669 1777
mp 13027 13073 13074
mp 668 13075 1777
mp 12991 13023 13076
mp 12970 12985 13077
+ 1328 1
= 13079 12732
imp 13080 89
all 13081
imp 13082 89
= 12962 1328
imp 13084 89
all 13085
imp 13086 89
= 12976 7720
imp 13088 89
all 13089
imp 13090 89
= 7721 5
imp 13092 89
all 13093
imp 13094 89
imp 13095 12980
imp 13091 13096
+ 12942 1598
+ 13098 1
= 13099 17
imp 13100 89
all 13101
imp 13102 89
= 13099 5
imp 13104 89
all 13105
imp 13106 89
imp 123 13107
imp 13103 13108
all 13109
spec 140 12983 1777
spec 13110 672 13111
spec 13097 673 13112
* 664 183
+ 13114 1
= 13115 1328
imp 13116 89
all 13117
imp 13118 89
= 12962 13114
imp 13120 89
all 13121
imp 13122 89
* 874 403
= 12976 13124
imp 13125 89
all 13126
imp 13127 89
+ 13124 1
= 13129 5
imp 13130 89
all 13131
imp 13132 89
imp 13133 12980
imp 13128 13134
* 662 6
spec 13110 13136 13111
spec 13135 672 13137
= 12983 13136
= 12961 1
imp 13140 12980
spec 125 12983 1777
spec 13141 13136 13142
= 1 13114
mulS 662 5
law 13145
refl 13136
law 13147
subst 13144 13136 12983 13146 13148
mp 13139 13143 13149
mp 13123 13138 13150
= 13129 1483
imp 13152 89
all 13153
imp 13154 89
imp 3460 13155
imp 4695 13156
= 1824 1598
imp 13158 89
all 13159
imp 13160 89
= 8775 1858
imp 13162 89
all 13163
imp 13164 89
imp 123 13165
imp 13161 13166
all 13167
= 10141 127
imp 13169 89
all 13170
imp 13171 89
* 1885 17
+ 13173 1
= 13174 163
imp 13175 89
all 13176
imp 13177 89
imp 123 13178
imp 13172 13179
all 13180
all 13181
spec 172 662 1777
spec 13182 662 13183
spec 13168 6 13184
spec 13157 1 13185
mp 4691 13186 4734
mp 201 13187 1777
mp 13119 13151 13188
mp 13087 13113 13189
= 673 673
spec 13081 17 1777
mp 13191 13192 12846
intro 13193
mp 13083 13190 13194
mp 12966 13078 13195
mp 12922 12960 13196
= 673 670
= 12732 1
imp 13199 12935
spec 125 673 1777
spec 13200 670 13201
= 1 12718
refl 670
law 13204
subst 13203 670 469 1777 13205
subst 13199 469 670 13206 1777
mp 13198 13202 13207
mp 12918 13197 13208
mp 12912 12913 13209
intro 13210
mp 201 13211 9159
intro 13212
dne 13213
intro 13214
intro 13215
intro 13216
gen 13217
gen 13218
gen 13219
gen 13220
gen 13221
gen 13222
mp 683 12906 13223
intro 13224
mp 219 9277 6603
subst 1046 1 5 1777 3448
mp 119 2845 13227
mp 123 1777 13228
intro 13229
mp 1054 13226 13230
intro 13231
gen 13232
gen 13233
mp 661 13225 13234
intro 13235
+ 5 257
= 13237 142
spec 12108 257 1777
* 5 529
+ 17 13240
= 13241 1
spec 5747 257 5748
subst 13242 258 142 12678 13243
mp 13238 13239 13244
intro 13245
mp 12110 1777 13246
intro 13247
gen 13248
mp 261 12671 13249
intro 13250
dne 13251
intro 13252
gen 13253
gen 13254
gen 13255
gen 13256
mp 658 13236 13257
intro 13258
* 6 469
s 13260
* 13261 1
* 11962 17
s 13263
= 13262 13264
imp 13265 89
all 13266
imp 13267 89
imp 7338 13268
all 13269
imp 13270 89
all 13271
imp 219 473
imp 349 13273
all 13274
* 6 613
s 13276
* 13277 1
* 9840 17
s 13279
= 13278 13280
imp 13281 89
all 13282
imp 13283 89
imp 524 13284
all 13285
imp 13286 89
all 13287
imp 13288 89
imp 13275 13289
imp 464 13290
spec 543 17 1777
spec 13291 5 13292
mp 594 13293 1777
mp 601 13294 1777
+ 11967 127
= 5 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 12534 13301
imp 13302 89
imp 800 11645
imp 784 13304
all 13305
all 13306
imp 13307 89
imp 13303 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
s 12673
* 528 469
+ 13315 17
* 13314 13316
+ 469 13317
= 13318 563
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 561 13323
imp 13324 89
* 11989 127
s 13326
* 11988 620
+ 13328 142
* 13327 13329
+ 620 13330
= 13331 622
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 619 13336
imp 13337 89
imp 629 13338
imp 612 13339
all 13340
all 13341
imp 13342 89
imp 13325 13343
imp 13344 89
s 422
* 251 142
+ 13347 5
* 13346 13348
+ 142 13349
spec 13311 13350 1777
= 25 528
imp 13352 89
all 13353
imp 13354 89
spec 7817 251 7818
= 143 528
imp 13357 89
all 13358
imp 13359 89
= 25 142
imp 13361 89
all 13362
imp 13363 89
= 128 469
imp 13365 89
all 13366
imp 13367 89
imp 1790 136
imp 13368 13369
spec 3463 127 3464
spec 13370 251 13371
mp 13364 13372 1777
+ 9741 1
= 13374 528
imp 13375 89
all 13376
imp 13377 89
= 143 9741
imp 13379 89
all 13380
imp 13381 89
* 51 469
= 1786 13383
imp 13384 89
all 13385
imp 13386 89
+ 13383 1
= 13388 5
imp 13389 89
all 13390
imp 13391 89
imp 13392 1790
imp 13387 13393
= 3299 17
imp 13395 89
all 13396
imp 13397 89
imp 123 3832
imp 13398 13399
all 13400
spec 140 127 1777
spec 13401 4848 13402
spec 13394 251 13403
= 127 4848
spec 6464 4848 6465
= 1 9741
spec 56 127 1777
refl 4848
law 13409
subst 13407 4848 127 13408 13410
mp 13405 13406 13411
mp 13382 13404 13412
= 13388 669
imp 13414 89
all 13415
imp 13416 89
imp 1790 13417
imp 6819 13418
= 231 664
imp 13420 89
all 13421
imp 13422 89
+ 4350 1
= 13424 1328
imp 13425 89
all 13426
imp 13427 89
imp 123 13428
imp 13423 13429
all 13430
= 13424 163
imp 13432 89
all 13433
imp 13434 89
imp 123 13435
imp 594 13436
all 13437
all 13438
spec 172 51 1777
spec 13439 183 13440
spec 13431 127 13441
spec 13419 127 13442
mp 6815 13443 6828
spec 107 127 1777
mp 8095 13444 13445
mp 13378 13413 13446
mp 13360 13373 13447
mp 13355 13356 13448
mp 561 1777 13449
* 1 13348
+ 13451 142
* 13452 252
+ 13453 5
= 13350 13454
spec 13320 13452 1777
s 571
* 13457 13316
+ 469 13458
* 1 13316
+ 13460 469
* 13461 529
+ 13462 17
= 13459 13463
s 12535
* 11961 613
+ 13466 5
* 13465 13467
+ 613 13468
* 1 13467
+ 13470 613
* 13471 11962
+ 13472 5
= 13469 13473
all 13474
s 12558
* 11988 17
+ 13477 5
* 13476 13478
+ 17 13479
* 1 13478
+ 13481 17
* 13482 11989
+ 13483 5
= 13480 13484
all 13485
all 13486
spec 556 251 1777
spec 13487 142 13488
spec 13475 5 13489
spec 13464 1 13490
mp 13455 13456 13491
intro 13492
mp 13322 13450 13493
intro 13494
mp 13325 1777 13495
= 12613 13330
imp 13497 89
all 13498
imp 13499 89
* 11190 1
= 13501 5
imp 13502 89
all 13503
imp 13504 89
+ 791 5
= 13506 11227
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 11226 13511
imp 13512 89
imp 13505 13513
imp 11234 13514
+ 13466 127
* 13264 13516
= 184 11236
imp 13518 89
all 13519
imp 13520 89
+ 11241 17
= 824 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
* 11236 1
= 13530 5
imp 13531 89
all 13532
imp 13533 89
+ 824 5
= 13535 13522
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13521 13540
imp 13541 89
imp 13534 13542
imp 13529 13543
all 13544
= 184 11765
imp 13546 89
all 13547
imp 13548 89
+ 11770 17
= 1928 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13549 13555
imp 13556 89
* 11765 1
= 13558 5
imp 13559 89
all 13560
imp 13561 89
+ 1928 5
= 13563 13550
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13549 13568
imp 13569 89
imp 13562 13570
imp 13557 13571
all 13572
all 13573
= 2555 563
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 561 13579
imp 13580 89
+ 2555 5
= 13582 563
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 561 13587
imp 13588 89
imp 575 13589
imp 13581 13590
all 13591
all 13592
all 13593
spec 589 613 1777
spec 13594 469 13595
spec 13574 5 13596
spec 13545 1 13597
spec 13515 13517 13598
mp 629 13599 1777
= 12613 13327
imp 13601 89
all 13602
imp 13603 89
* 874 620
s 13605
* 13606 142
s 13607
= 13501 13608
imp 13609 89
all 13610
imp 13611 89
* 13608 5
= 13501 13613
imp 13614 89
all 13615
imp 13616 89
imp 13612 13617
= 13530 17
imp 13619 89
all 13620
imp 13621 89
= 13530 69
imp 13623 89
all 13624
imp 13625 89
imp 13622 13626
all 13627
spec 369 13261 1777
spec 13628 13264 13629
spec 13618 13516 13630
= 7 613
imp 13632 89
all 13633
imp 13634 89
* 6 620
s 13636
* 13637 1
= 13638 13608
imp 13639 89
all 13640
imp 13641 89
imp 13635 13642
spec 13643 5 1777
mp 612 13644 1777
mp 13604 13631 13645
mp 13500 13600 13646
intro 13647
intro 13648
gen 13649
gen 13650
mp 13342 13496 13651
intro 13652
mp 13345 13351 13653
intro 13654
mp 13313 1777 13655
intro 13656
gen 13657
mp 13272 13295 13658
intro 13659
dne 13660
intro 13661
intro 13662
intro 13663
gen 13664
gen 13665
gen 13666
gen 13667
mp 653 13259 13668
intro 13669
mp 561 1777 1777
intro 13671
intro 13672
mp 569 1777 13673
intro 13674
dne 13675
mp 561 1777 13676
mp 567 1777 1777
intro 13678
intro 13679
mp 569 1777 13680
intro 13681
dne 13682
+ 613 17
= 13684 13296
imp 13685 89
all 13686
imp 13687 89
= 12535 17
imp 13689 89
all 13690
+ 11994 142
= 2439 13692
imp 13693 89
all 13694
imp 13695 89
* 8 11962
+ 13697 127
= 13684 13698
spec 13694 8 1777
* 18 11989
+ 13701 142
= 11691 13702
* 5 11962
+ 13704 127
= 1 620
refl 613
law 13707
subst 13706 613 13705 1777 13708
* 17 11989
+ 13710 142
+ 13711 1
= 13712 13702
* 11989 5
= 1 13714
refl 12535
law 13716
subst 13715 12535 17 1777 13717
subst 1560 17 12535 13718 4075
+ 13711 13714
= 13720 1
* 142 469
* 1 13722
* 5 13722
* 5 469
+ 13725 127
+ 13724 13726
+ 5 13727
+ 5810 13728
+ 13723 13729
+ 1 13730
= 1 13702
= 13702 1
+ 13724 13725
+ 5 13734
+ 5810 13735
+ 13723 13736
+ 1 13737
+ 13738 127
* 469 613
* 5 13740
* 5 613
* 17 13740
* 17 613
+ 13743 13744
+ 17 13745
+ 13742 13746
+ 13741 13747
+ 5 13748
+ 13749 142
= 13750 1
+ 13737 127
+ 1 13752
+ 13748 142
+ 5 13754
= 13755 8
= 13754 1
+ 13736 127
+ 13723 13758
+ 13747 142
+ 13741 13760
+ 13741 1
= 13761 13762
= 13760 1
+ 13735 127
+ 5810 13765
+ 13746 142
+ 13742 13767
+ 13742 1
= 13768 13769
= 13767 1
+ 13734 127
+ 5 13772
+ 13745 142
+ 17 13774
= 13775 25
+ 13745 1
+ 13744 1
+ 13743 13778
= 13777 13779
* 613 620
* 127 13781
+ 13782 5
+ 13783 1
+ 13782 8
= 13784 13785
all 13786
spec 23 13724 1777
spec 13787 13725 13788
spec 13780 127 13789
refl 13773
law 13791
subst 13776 13772 13727 13790 13792
+ 13746 1
+ 17 13777
= 13794 13795
spec 5701 13734 5702
spec 13796 127 13797
subst 13771 13773 13728 13793 13798
refl 13766
law 13800
subst 13770 13765 13728 13799 13801
+ 13747 1
+ 13742 13794
= 13803 13804
* 17 620
+ 13806 5
+ 13807 1
+ 13806 8
= 13808 13809
all 13810
spec 23 5810 1777
spec 13811 13735 13812
spec 13805 127 13813
subst 13764 13766 13729 13802 13814
refl 13759
law 13816
subst 13763 13758 13729 13815 13817
+ 13748 1
+ 13741 13803
= 13819 13820
* 17 13781
+ 13822 5
+ 13823 1
+ 13822 8
= 13824 13825
all 13826
spec 23 13723 1777
spec 13827 13736 13828
spec 13821 127 13829
subst 13757 13759 13730 13818 13830
refl 13753
law 13832
subst 13756 13752 13730 13831 13833
+ 13749 1
+ 5 13819
= 13835 13836
spec 23 1 1777
spec 22 13737 13838
spec 13837 127 13839
subst 13751 13753 13731 13834 13840
= 13702 3310
= 13701 1
+ 13722 469
+ 51 13844
* 13 13845
+ 5 17
+ 13740 613
+ 51 13848
* 13847 13849
= 13850 1
+ 13723 5810
+ 1 13852
+ 13853 13735
+ 13741 13742
+ 5 13855
+ 13856 13746
= 13857 1
+ 13852 13735
+ 1 13859
+ 13855 13746
+ 5 13861
= 13862 8
+ 13855 1
+ 13741 13769
= 13864 13865
spec 13827 5810 13828
spec 13866 13735 13867
refl 13860
law 13869
subst 13863 13859 13737 13868 13870
+ 13856 1
+ 5 13864
= 13872 13873
spec 22 13852 13838
spec 13874 13735 13875
subst 13858 13860 13738 13871 13876
* 1 13845
* 5 13845
+ 13878 13879
* 5 13849
* 17 13849
+ 13881 13882
= 13883 1
+ 13853 13879
+ 13856 13882
= 13886 13872
= 13882 1
* 5 13844
+ 5924 13889
* 17 51
* 17 13848
+ 13891 13892
= 13893 1
+ 5 13889
+ 17 13892
= 13896 25
+ 13740 1
* 17 13898
+ 13743 70
= 13899 13900
* 127 8
+ 163 358
= 13902 13903
all 13904
spec 74 5 1777
spec 13905 13722 13906
spec 13901 469 13907
refl 13895
law 13909
subst 13897 13889 13734 13908 13910
+ 1 13892
= 13893 13912
refl 13890
law 13914
subst 13913 5924 5 7898 13915
subst 13894 13895 13735 13911 13916
* 17 231
+ 13891 70
= 13918 13919
spec 13905 51 13906
spec 13920 13844 13921
subst 13888 13890 13735 13917 13922
refl 13885
law 13924
subst 13887 13879 13735 13923 13925
+ 1 13882
= 13883 13927
= 13881 1
* 1 13844
+ 52 13930
* 5 13848
+ 5924 13932
= 13933 1
+ 1 13930
+ 5 13932
= 13936 8
* 5 13898
+ 13741 59
= 13938 13939
spec 73 13722 5934
spec 13940 469 13941
refl 13935
law 13943
subst 13937 13930 13852 13942 13944
+ 1 13932
= 13933 13946
refl 13931
law 13948
subst 13947 52 1 5942 13949
subst 13934 13935 13853 13945 13950
spec 5949 13844 5950
subst 13929 13931 13853 13951 13952
refl 13880
law 13954
subst 13928 13878 13853 13953 13955
subst 13884 13885 13854 13926 13956
* 13847 1
+ 59 70
= 13958 13959
spec 80 1 1777
spec 79 5 13961
spec 13960 13845 13962
subst 13851 13880 13854 13957 13963
subst 13851 13854 13738 13877 13964
* 13 11962
* 13847 11989
= 13967 13958
= 11989 1
+ 13844 51
+ 13848 51
= 13971 1
+ 51 469
+ 13722 13973
+ 13740 231
+ 51 13898
= 13975 13976
+ 13781 8
+ 13781 1
+ 5 13979
= 13978 13980
all 13981
spec 34 13722 1777
spec 13982 51 13983
spec 13977 469 13984
+ 13722 3238
+ 613 51
+ 13740 13987
= 13988 13898
+ 1 613
= 3299 13990
spec 15 469 1777
spec 13991 51 13992
refl 13986
law 13994
subst 13989 3238 13973 13993 13995
+ 13848 1
+ 13740 3299
= 13997 13998
+ 13781 5
+ 14000 1
= 14001 13978
all 14002
spec 23 13722 1777
spec 14003 469 14004
spec 13999 51 14005
subst 13972 13986 13974 13996 14006
subst 13972 13974 13845 13985 14007
s 13844
= 1 13971
+ 13844 0
s 14011
+ 13848 0
s 14013
= 14014 208
add0 13844
law 14016
refl 14012
law 14018
subst 14015 14011 13844 14017 14019
addS 13844 0
law 14021
subst 13972 14012 14009 14020 14022
refl 13970
law 14024
subst 14010 13970 14009 14023 14025
= 11989 208
= 11988 1
* 3224 469
* 13973 613
= 14030 1
+ 469 13722
spec 13991 13722 13992
+ 13383 13722
* 51 613
+ 14035 13740
+ 1 13740
= 14036 14037
spec 56 469 1777
refl 14034
law 14040
subst 14038 13383 469 14039 14041
* 13973 1
+ 55 5118
= 14043 14044
spec 5855 142 5856
spec 14045 469 14046
subst 14031 14034 14032 14042 14047
subst 14031 14032 13844 14033 14048
* 1 613
= 11988 14050
= 664 1
= 1 3238
= 3238 1
= 2809 208
add0 142
law 14056
refl 3319
law 14058
subst 14055 3318 142 14057 14059
addS 142 0
law 14061
subst 14054 3319 662 14060 14062
refl 3236
law 14064
subst 14053 3236 662 14063 14065
subst 14052 3236 3224 3244 14066
refl 11961
law 14068
subst 14051 662 3224 14067 14069
subst 14028 14029 13844 14049 14070
refl 11962
law 14072
subst 14027 11961 13844 14071 14073
subst 13969 14009 13970 14026 14074
subst 13969 13970 13845 14008 14075
refl 13966
law 14077
subst 13968 11962 13845 14076 14078
= 13701 11994
spec 5747 1 5748
refl 13697
law 14082
subst 14080 8 13 14081 14083
subst 13843 13966 13846 14079 14084
subst 13843 13846 13738 13965 14085
refl 13698
law 14087
subst 13842 13697 13738 14086 14088
subst 13733 13739 13731 13841 14089
subst 13732 13698 13731 14090 14088
+ 13728 13853
+ 13744 142
+ 13743 14093
+ 17 14094
+ 14095 13856
= 14096 1
+ 5810 13727
+ 13723 14098
+ 1 14099
+ 5 14100
+ 13742 14094
+ 13741 14102
+ 5 14103
+ 17 14104
= 14105 1
+ 5 14099
+ 1 14107
+ 17 14103
+ 5 14109
= 14110 8
= 14109 1
+ 5 14098
+ 13723 14113
+ 17 14102
+ 13741 14115
= 14116 13762
+ 17 13769
+ 13742 25
= 14118 14119
spec 5687 5810 5688
spec 14120 13727 14121
refl 14114
law 14123
subst 14117 14113 13729 14122 14124
+ 17 13762
+ 13741 25
= 14126 14127
spec 5687 13723 5688
spec 14128 14098 14129
subst 14112 14114 13730 14125 14130
refl 14108
law 14132
subst 14111 14107 13730 14131 14133
spec 5687 1 5688
spec 32 14099 14135
subst 14106 14108 13731 14134 14136
+ 13727 13853
+ 5 14138
+ 14094 13856
+ 17 14140
= 14141 25
= 14140 1
+ 5810 13726
+ 13723 14144
+ 1 14145
+ 13724 14146
+ 13742 14093
+ 13741 14148
+ 5 14149
+ 13743 14150
= 14151 1
+ 13724 14145
+ 1 14153
+ 13743 14149
+ 5 14155
= 14156 8
= 14155 1
+ 13724 14144
+ 13723 14159
+ 13743 14148
+ 13741 14161
= 14162 13762
+ 13743 13769
+ 13743 1
+ 13742 14165
= 14164 14166
+ 13782 1
+ 5 14168
= 13785 14169
all 14170
spec 34 13724 1777
spec 14171 5810 14172
spec 14167 13726 14173
refl 14160
law 14175
subst 14163 14159 14098 14174 14176
+ 13743 13762
+ 13741 14165
= 14178 14179
spec 14171 13723 14172
spec 14180 14144 14181
subst 14158 14160 14099 14177 14182
refl 14154
law 14184
subst 14157 14153 14099 14183 14185
+ 13743 8
+ 5 14165
= 14187 14188
spec 14171 1 14172
spec 14189 14145 14190
subst 14152 14154 14100 14186 14191
+ 13726 13853
+ 13724 14193
+ 14093 13856
+ 13743 14195
= 14196 14165
= 14195 1
+ 5810 127
+ 13723 14199
+ 1 14200
+ 13725 14201
+ 13742 142
+ 13741 14203
+ 5 14204
+ 13744 14205
= 14206 1
+ 13725 14200
+ 1 14208
+ 13744 14204
+ 5 14210
= 14211 8
= 14210 1
+ 13725 14199
+ 13723 14214
+ 13744 14203
+ 13741 14216
= 14217 13762
+ 13744 13769
+ 13742 13778
= 14219 14220
* 127 620
+ 14222 8
+ 14222 1
+ 5 14224
= 14223 14225
all 14226
spec 34 13725 1777
spec 14227 5810 14228
spec 14221 127 14229
refl 14215
law 14231
subst 14218 14214 14144 14230 14232
+ 13744 13762
+ 13741 13778
= 14234 14235
spec 14227 13723 14228
spec 14236 14199 14237
subst 14213 14215 14145 14233 14238
refl 14209
law 14240
subst 14212 14208 14145 14239 14241
+ 13744 8
+ 5 13778
= 14243 14244
spec 14227 1 14228
spec 14245 14200 14246
subst 14207 14209 14146 14242 14247
+ 127 13853
+ 13725 14249
+ 142 13856
+ 13744 14251
= 14252 13778
= 14251 1
+ 127 13852
+ 1 14255
+ 142 13855
+ 5 14257
= 14258 8
= 14257 1
+ 127 5810
+ 13723 14261
+ 142 13742
+ 13741 14263
= 14264 13762
spec 3311 5810 3312
refl 14262
law 14267
subst 14265 14261 14199 14266 14268
+ 142 13762
+ 13741 143
= 14270 14271
spec 3232 13723 3233
spec 14272 5810 14273
subst 14260 14262 14200 14269 14274
refl 14256
law 14276
subst 14259 14255 14200 14275 14277
spec 3232 1 3233
spec 5870 13852 14279
subst 14254 14256 14201 14278 14280
refl 14250
law 14282
subst 14253 14249 14201 14281 14283
+ 14093 1
+ 13744 143
= 14285 14286
+ 14222 5
+ 14288 1
= 14289 14223
all 14290
spec 23 13725 1777
spec 14291 127 14292
spec 14287 13853 14293
subst 14198 14250 14202 14284 14294
subst 14198 14202 14146 14248 14295
refl 14194
law 14297
subst 14197 14193 14146 14296 14298
+ 14094 1
+ 13743 14285
= 14300 14301
spec 13787 13726 13788
spec 14302 13853 14303
subst 14143 14194 14147 14299 14304
subst 14143 14147 14100 14192 14305
refl 14139
law 14307
subst 14142 14138 14100 14306 14308
+ 14095 1
+ 17 14300
= 14310 14311
spec 5701 13727 5702
spec 14312 13853 14313
subst 14097 14139 14101 14309 14314
subst 14097 14101 13731 14137 14315
+ 13728 12535
+ 14095 13714
= 14318 14310
= 13714 1
* 13845 1
* 13849 5
= 14322 1
* 13844 1
+ 55 14324
* 13848 5
+ 232 14326
= 14327 1
+ 1 14324
+ 5 14326
= 14330 8
= 14326 1
* 13722 1
+ 14333 5118
* 13740 5
+ 14335 6559
= 14336 1
+ 13723 5118
+ 13741 6559
= 14339 13762
= 5129 14050
spec 66 469 1777
spec 14341 1 14342
refl 14338
law 14344
subst 14340 5118 5810 14343 14345
= 14336 6624
= 14335 1
* 142 5810
* 469 13742
= 14350 1
* 5780 469
* 13725 1
* 5 5118
= 14353 14354
spec 86 1 1777
spec 85 142 14356
spec 14355 469 14357
* 5109 469
* 5802 613
= 14360 14050
refl 14359
law 14362
subst 14361 5109 5780 5813 14363
= 1 14360
* 5802 1
* 469 59
= 14366 14367
spec 9219 1 9220
spec 14368 469 14369
subst 14365 14359 14349 14370 14363
subst 14351 14359 14352 14364 14371
subst 14351 14352 13723 14358 14372
* 142 5118
* 469 6559
= 14375 5118
refl 14374
law 14377
subst 14376 5118 5810 14343 14378
* 13740 1
* 469 5129
= 14380 14381
spec 9219 469 9220
spec 14382 1 14383
subst 14348 14374 14349 14379 14384
subst 14348 14349 13723 14373 14385
refl 14334
law 14387
subst 14347 14333 13723 14386 14388
subst 14337 14338 13852 14346 14389
* 13848 1
+ 14380 5129
= 14391 14392
* 14000 1
* 13781 1
+ 14395 59
= 14394 14396
all 14397
spec 80 13722 1777
spec 14398 469 14399
spec 14393 1 14400
subst 14332 14334 13852 14390 14401
refl 14329
law 14403
subst 14331 14324 13852 14402 14404
+ 1 14326
= 14327 14406
refl 14325
law 14408
subst 14407 55 1 5844 14409
subst 14328 14329 13853 14405 14410
* 13849 1
+ 55 14391
= 14412 14413
spec 5855 13844 5856
spec 14414 1 14415
subst 14323 14325 13853 14411 14416
= 13714 64
subst 14418 11962 13845 14076 13717
subst 14320 14321 13853 14417 14419
refl 14317
law 14421
subst 14319 12535 13853 14420 14422
+ 1 13714
= 13720 14424
= 13711 1
= 13711 3310
= 13710 1
= 13710 70
refl 13704
law 14430
subst 14429 11962 13845 14076 14431
subst 14428 13879 13735 13923 14432
refl 13705
law 14434
subst 14427 13704 13735 14433 14435
subst 14426 13765 13728 13799 14436
+ 13705 12535
refl 14438
law 14439
subst 14425 13705 13728 14437 14440
subst 13721 14317 14092 14423 14441
subst 13721 14092 13731 14316 14442
subst 13721 13731 13698 14091 14443
subst 13713 12535 17 13719 14444
subst 13703 13705 613 13709 14445
mp 13699 13700 14446
intro 14447
mp 13696 1777 14448
intro 14449
gen 14450
mp 13691 1777 14451
intro 14452
dne 14453
mp 13688 1777 14454
intro 14455
gen 14456
mp 566 13683 14457
intro 14458
dne 14459
mp 580 13677 14460
intro 14461
intro 14462
intro 14463
gen 14464
gen 14465
gen 14466
gen 14467
gen 14468
mp 590 13670 14469
intro 14470
+ 7949 17
* 767 14472
+ 127 14473
= 14474 1
* 1 5806
* 17 127
* 1 14477
* 17 7912
* 1 14479
+ 17 14477
+ 5 14481
+ 14480 14482
+ 14478 14483
+ 14476 14484
+ 64 14485
* 5 14472
+ 14487 127
* 14488 662
+ 14489 17
= 1 14490
= 14490 1
+ 14480 14481
+ 14478 14493
+ 14476 14494
+ 64 14495
+ 14496 5
* 5 8560
* 127 142
* 5 14499
* 127 7965
* 5 14501
+ 127 14499
+ 14502 14503
+ 14500 14504
+ 14498 14505
+ 7865 14506
+ 14507 17
= 14508 1
+ 14495 5
+ 64 14510
+ 14506 17
+ 7865 14512
+ 7865 1
= 14513 14514
= 14512 1
+ 14494 5
+ 14476 14517
+ 14505 17
+ 14498 14519
+ 14498 1
= 14520 14521
= 14519 1
+ 14493 5
+ 14478 14524
+ 14504 17
+ 14500 14526
+ 14500 1
= 14527 14528
= 14526 1
+ 14481 5
+ 14480 14531
+ 14503 17
+ 14502 14533
+ 14502 1
= 14534 14535
= 14533 1
+ 5 14477
+ 17 14538
+ 127 25
+ 17 128
= 14540 14541
spec 5871 5 5872
spec 14542 14477 14543
+ 14477 5
+ 17 14545
+ 14499 17
+ 127 14547
= 14548 128
+ 14499 1
+ 1 14499
= 14550 14551
spec 15 14477 1777
spec 14552 5 14553
refl 14546
law 14555
subst 14549 14545 14538 14554 14556
+ 14503 1
+ 127 14550
= 14558 14559
spec 5885 14477 5886
spec 14560 5 14561
subst 14537 14546 14539 14557 14562
subst 14537 14539 14482 14544 14563
refl 14532
law 14565
subst 14536 14531 14482 14564 14566
+ 14504 1
+ 14502 14558
= 14568 14569
* 142 8072
* 17 14571
+ 14572 5
+ 14573 1
+ 14572 8
= 14574 14575
all 14576
spec 23 14480 1777
spec 14577 14481 14578
spec 14570 5 14579
subst 14530 14532 14483 14567 14580
refl 14525
law 14582
subst 14529 14524 14483 14581 14583
+ 14505 1
+ 14500 14568
= 14585 14586
* 17 13722
+ 14588 5
+ 14589 1
+ 14588 8
= 14590 14591
all 14592
spec 23 14478 1777
spec 14593 14493 14594
spec 14587 5 14595
subst 14523 14525 14484 14584 14596
refl 14518
law 14598
subst 14522 14517 14484 14597 14599
+ 14506 1
+ 14498 14585
= 14601 14602
* 127 469
* 17 14604
+ 14605 5
+ 14606 1
+ 14605 8
= 14607 14608
all 14609
spec 23 14476 1777
spec 14610 14494 14611
spec 14603 5 14612
subst 14516 14518 14485 14600 14613
refl 14511
law 14615
subst 14515 14510 14485 14614 14616
+ 14507 1
+ 7865 14601
= 14618 14619
+ 14545 1
+ 14477 8
= 14621 14622
all 14623
spec 23 64 1777
spec 14624 14495 14625
spec 14620 5 14626
subst 14509 14511 14486 14617 14627
= 14490 42
= 14489 1
+ 14478 17
+ 64 14631
* 14632 3285
+ 14500 127
+ 7865 14634
* 14635 3224
= 14636 1
+ 64 14476
+ 14638 14494
+ 7865 14498
+ 14640 1
+ 7865 14521
= 14641 14642
spec 14624 14476 14625
spec 14643 14494 14644
* 64 3285
* 14631 3285
+ 14646 14647
* 7865 3224
* 14634 3224
+ 14649 14650
= 14651 1
+ 14638 14647
+ 14640 14650
= 14654 14641
= 14650 1
+ 14478 14480
+ 14657 14481
+ 14500 14502
+ 14659 1
+ 14500 14535
= 14660 14661
spec 14593 14480 14594
spec 14662 14481 14663
* 14478 3285
* 17 3285
+ 14665 14666
* 14500 3224
* 127 3224
+ 14668 14669
= 14670 1
+ 14657 14666
+ 14659 14669
= 14673 14660
= 14669 1
+ 13891 14477
* 127 51
+ 14677 14499
= 14678 14551
spec 53 17 1777
refl 14676
law 14681
subst 14679 13891 17 14680 14682
* 127 231
+ 14677 358
= 14684 14685
* 142 8
+ 6292 5109
= 14687 14688
all 14689
spec 74 17 1777
spec 14690 51 14691
spec 14686 127 14692
subst 14675 14676 14481 14683 14693
refl 14672
law 14695
subst 14674 14666 14481 14694 14696
+ 1 14669
= 14670 14698
= 14668 1
* 14478 51
* 14478 127
+ 14701 14702
* 14500 51
* 14500 142
+ 14704 14705
= 14706 1
+ 14478 14702
+ 14500 14705
= 14709 14528
= 14705 1
* 14477 127
* 1 14712
* 14499 142
* 5 14714
= 14715 59
* 14499 1
* 127 5109
= 14717 14718
= 9204 9199
all 14720
spec 86 17 1777
spec 14721 127 14722
spec 14719 127 14723
refl 14713
law 14725
subst 14716 14712 14479 14724 14726
* 14500 1
* 5 14717
= 14728 14729
spec 85 14477 14356
spec 14730 127 14731
subst 14711 14713 14480 14727 14732
refl 14708
law 14734
subst 14710 14702 14480 14733 14735
+ 1 14705
= 14706 14737
spec 53 14478 1777
refl 14703
law 14740
subst 14738 14701 14478 14739 14741
subst 14707 14708 14657 14736 14742
* 14500 231
+ 14704 14728
= 14744 14745
* 14588 8
* 14588 5
* 14588 1
+ 14748 14749
= 14747 14750
all 14751
spec 74 14478 1777
spec 14752 51 14753
spec 14746 127 14754
subst 14700 14703 14657 14743 14755
refl 14667
law 14757
subst 14699 14665 14657 14756 14758
subst 14671 14672 14658 14697 14759
* 14634 1
+ 14728 358
= 14761 14762
* 14589 1
+ 14749 59
= 14764 14765
all 14766
spec 80 14478 1777
spec 14767 17 14768
spec 14763 3285 14769
subst 14656 14667 14658 14760 14770
subst 14656 14658 14494 14664 14771
refl 14653
law 14773
subst 14655 14647 14494 14772 14774
+ 1 14650
= 14651 14776
= 14649 1
* 64 51
* 64 127
+ 14779 14780
* 7865 51
* 7865 142
+ 14782 14783
= 14784 1
+ 64 14780
+ 7865 14783
= 14787 14514
* 7865 1
* 5 70
= 14789 14790
spec 85 5 14356
spec 14791 127 14792
refl 14786
law 14794
subst 14788 14780 14476 14793 14795
+ 1 14783
= 14784 14797
spec 53 64 1777
refl 14781
law 14800
subst 14798 14779 64 14799 14801
subst 14785 14786 14638 14796 14802
* 7865 231
+ 14782 14789
= 14804 14805
* 14477 8
* 14477 5
* 14477 1
+ 14808 14809
= 14807 14810
all 14811
spec 74 64 1777
spec 14812 51 14813
spec 14806 127 14814
subst 14778 14781 14638 14803 14815
refl 14648
law 14817
subst 14777 14646 14638 14816 14818
subst 14652 14653 14639 14775 14819
* 14635 1
+ 14789 14761
= 14821 14822
* 14545 1
+ 14809 59
= 14824 14825
all 14826
spec 80 64 1777
spec 14827 14631 14828
spec 14823 3285 14829
subst 14637 14648 14639 14820 14830
subst 14637 14639 14496 14645 14831
* 14632 403
* 14635 662
= 14834 14821
refl 14833
law 14836
subst 14835 403 3285 3332 14837
* 1 662
= 14489 14839
= 14488 1
+ 64 14478
+ 14842 17
+ 7865 14500
+ 14844 1
+ 7865 14528
= 14845 14846
spec 14624 14478 14625
spec 14847 17 14848
= 14488 11691
= 14487 1
* 1 14538
* 5 25
+ 7865 59
= 14853 14854
spec 73 5 5934
spec 14855 14477 14856
= 14487 59
= 14472 1
= 14472 42
spec 8567 17 8568
refl 546
law 14862
subst 14860 453 14477 14861 14863
subst 14859 14545 14538 14554 14864
refl 549
law 14866
subst 14858 546 14538 14865 14867
subst 14851 14852 14842 14857 14868
refl 550
law 14870
subst 14850 549 14842 14869 14871
subst 14841 14843 14632 14849 14872
refl 551
law 14874
subst 14840 550 14632 14873 14875
subst 14630 14833 14633 14838 14876
subst 14630 14633 14496 14832 14877
refl 552
law 14879
subst 14629 551 14496 14878 14880
subst 14492 14497 14486 14628 14881
subst 14491 552 14486 14882 14880
+ 14480 14538
+ 14478 14884
+ 14476 14885
+ 64 14886
+ 17 14887
+ 17 14499
+ 14502 14889
+ 14500 14890
+ 14498 14891
+ 7865 14892
+ 127 14893
= 14894 1
+ 17 14886
+ 64 14896
+ 127 14892
+ 7865 14898
= 14899 14514
= 14898 1
+ 17 14885
+ 14476 14902
+ 127 14891
+ 14498 14904
= 14905 14521
= 14904 1
+ 17 14884
+ 14478 14908
+ 127 14890
+ 14500 14910
= 14911 14528
= 14910 1
+ 14480 14539
+ 127 14889
+ 14502 14915
= 14916 14535
refl 14914
law 14918
subst 14917 14539 14482 14544 14919
+ 127 14535
+ 14502 128
= 14921 14922
spec 5871 14480 5872
spec 14923 14538 14924
subst 14913 14914 14483 14920 14925
refl 14909
law 14927
subst 14912 14908 14483 14926 14928
+ 127 14528
+ 14500 128
= 14930 14931
spec 5871 14478 5872
spec 14932 14884 14933
subst 14907 14909 14484 14929 14934
refl 14903
law 14936
subst 14906 14902 14484 14935 14937
+ 127 14521
+ 14498 128
= 14939 14940
spec 5871 14476 5872
spec 14941 14885 14942
subst 14901 14903 14485 14938 14943
refl 14897
law 14945
subst 14900 14896 14485 14944 14946
+ 127 14514
+ 7865 128
= 14948 14949
spec 5871 64 5872
spec 14950 14886 14951
subst 14895 14897 14486 14947 14952
= 14474 128
= 14473 1
+ 1 5819
+ 51 14956
* 14957 14538
* 5 142
+ 5 14959
+ 51 14960
* 14961 14889
= 14962 1
+ 14476 14657
+ 64 14964
+ 14538 14965
+ 14498 14659
+ 7865 14967
+ 14889 14968
= 14969 1
+ 14480 14477
+ 14478 14971
+ 14476 14972
+ 64 14973
+ 5 14974
+ 14502 14499
+ 14500 14976
+ 14498 14977
+ 7865 14978
+ 17 14979
= 14980 1
+ 5 14973
+ 64 14982
+ 17 14978
+ 7865 14984
= 14985 14514
= 14984 1
+ 5 14972
+ 14476 14988
+ 17 14977
+ 14498 14990
= 14991 14521
= 14990 1
+ 5 14971
+ 14478 14994
+ 17 14976
+ 14500 14996
= 14997 14528
+ 17 14535
+ 14502 25
= 14999 15000
spec 5687 14480 5688
spec 15001 14477 15002
refl 14995
law 15004
subst 14998 14994 14884 15003 15005
+ 17 14528
+ 14500 25
= 15007 15008
spec 5687 14478 5688
spec 15009 14971 15010
subst 14993 14995 14885 15006 15011
refl 14989
law 15013
subst 14992 14988 14885 15012 15014
+ 17 14521
+ 14498 25
= 15016 15017
spec 5687 14476 5688
spec 15018 14972 15019
subst 14987 14989 14886 15015 15020
refl 14983
law 15022
subst 14986 14982 14886 15021 15023
+ 17 14514
+ 7865 25
= 15025 15026
spec 5687 64 5688
spec 15027 14973 15028
subst 14981 14983 14887 15024 15029
+ 14477 14965
+ 5 15031
+ 14499 14968
+ 17 15033
= 15034 25
= 15033 1
+ 14477 14964
+ 64 15037
+ 14499 14967
+ 7865 15039
= 15040 14514
= 15039 1
+ 14477 14657
+ 14476 15043
+ 14499 14659
+ 14498 15045
= 15046 14521
= 15045 1
+ 14477 14480
+ 14478 15049
+ 14499 14502
+ 14500 15051
= 15052 14528
spec 14552 14480 14553
refl 15050
law 15055
subst 15053 15049 14971 15054 15056
+ 14499 14528
+ 14500 14550
= 15058 15059
+ 13722 8
+ 13722 1
+ 5 15062
= 15061 15063
all 15064
spec 34 14477 1777
spec 15065 14478 15066
spec 15060 14480 15067
subst 15048 15050 14972 15057 15068
refl 15044
law 15070
subst 15047 15043 14972 15069 15071
+ 14499 14521
+ 14498 14550
= 15073 15074
spec 15065 14476 15066
spec 15075 14657 15076
subst 15042 15044 14973 15072 15077
refl 15038
law 15079
subst 15041 15037 14973 15078 15080
+ 14499 14514
+ 7865 14550
= 15082 15083
spec 15065 64 15066
spec 15084 14964 15085
subst 15036 15038 14974 15081 15086
refl 15032
law 15088
subst 15035 15031 14974 15087 15089
+ 14889 1
+ 17 14550
= 15091 15092
spec 5701 14477 5702
spec 15093 14965 15094
subst 14970 15032 14975 15090 15095
subst 14970 14975 14887 15030 15096
* 51 14538
* 14956 14538
+ 15098 15099
* 51 14889
* 14960 14889
+ 15101 15102
= 15103 1
+ 14538 15099
+ 14889 15102
= 15106 15091
= 15102 1
+ 14476 14480
+ 14842 15109
+ 14498 14502
+ 14844 15111
= 15112 1
+ 14478 15109
+ 64 15114
+ 14500 15111
+ 7865 15116
= 15117 14514
+ 14500 14521
+ 14498 14528
= 15119 15120
+ 14588 1
+ 5 15122
= 14591 15123
all 15124
spec 34 14478 1777
spec 15125 14476 15126
spec 15121 14480 15127
refl 15115
law 15129
subst 15118 15114 14964 15128 15130
spec 14847 15109 14848
subst 15113 15115 14965 15131 15132
* 5819 14538
+ 14852 15134
* 5 14889
* 14959 14889
+ 15136 15137
= 15138 1
+ 14842 15134
+ 14844 15137
= 15141 14845
= 15137 1
* 5819 5
* 5819 14477
+ 15144 15145
* 14959 17
* 14959 14499
+ 15147 15148
= 15149 1
+ 14476 15145
+ 14498 15148
= 15152 14521
= 15148 1
* 127 14477
* 1 15155
* 142 14499
* 5 15157
= 15158 59
= 15157 1
* 453 127
* 7949 142
= 15162 5780
refl 15161
law 15164
subst 15163 453 14477 14861 15165
= 1 15162
* 7949 1
* 142 358
= 15168 15169
all 14368
spec 86 127 1777
spec 15171 17 15172
spec 15170 127 15173
subst 15167 15161 15155 15174 15165
subst 15160 15161 14712 15166 15175
subst 15160 14712 14479 14724 15176
refl 15156
law 15178
subst 15159 15155 14479 15177 15179
* 14959 1
* 5 5109
= 15181 15182
spec 85 127 14356
spec 15183 14477 15184
subst 15154 15156 14480 15180 15185
refl 15151
law 15187
subst 15153 15145 14480 15186 15188
+ 1 15148
= 15149 15190
= 15147 1
* 1 163
* 5 161
= 15194 59
refl 15193
law 15196
subst 15195 163 5806 8569 15197
spec 15183 5 15184
subst 15192 15193 14476 15198 15199
refl 15146
law 15201
subst 15191 15144 14476 15200 15202
subst 15150 15151 15109 15189 15203
* 14959 25
+ 15147 15181
= 15205 15206
* 17 469
* 15208 8
* 15208 5
* 15208 1
+ 15210 15211
= 15209 15212
all 15213
spec 74 5819 1777
spec 15214 5 15215
spec 15207 14477 15216
subst 15143 15146 15109 15204 15217
refl 15140
law 15219
subst 15142 15134 15109 15218 15220
+ 1 15137
= 15138 15222
refl 15135
law 15224
subst 15223 14852 14842 14857 15225
subst 15139 15140 15110 15221 15226
* 14960 1
+ 59 15181
= 15228 15229
spec 79 5819 13961
spec 15230 14538 15231
subst 15108 15135 15110 15227 15232
subst 15108 15110 14965 15133 15233
refl 15105
law 15235
subst 15107 15099 14965 15234 15236
+ 1 15102
= 15103 15238
= 15101 1
* 51 14477
+ 232 15241
* 51 14499
+ 4350 15243
= 15244 1
+ 5 15241
+ 17 15243
= 15247 25
spec 56 14477 1777
refl 15246
law 15250
subst 15248 15241 14477 15249 15251
+ 1 15243
= 15244 15253
refl 15242
law 15255
subst 15254 232 5 8720 15256
subst 15245 15246 14538 15252 15257
* 51 25
+ 4350 55
= 15259 15260
spec 7478 5 7479
spec 15261 14477 15262
subst 15240 15242 14538 15258 15263
refl 15100
law 15265
subst 15239 15098 14538 15264 15266
subst 15104 15105 14966 15237 15267
* 14961 1
+ 55 15228
= 15269 15270
spec 5855 14956 5856
spec 15271 14538 15272
subst 14963 15100 14966 15268 15273
subst 14963 14966 14887 15097 15274
* 14957 546
* 14961 14472
= 15277 15269
refl 15276
law 15279
subst 15278 546 14538 14865 15280
* 1 14472
= 14473 15282
= 767 1
+ 14956 51
+ 14960 51
= 15286 1
+ 51 5819
+ 1 15288
+ 5 231
= 15290 7446
spec 34 1 1777
spec 33 51 15292
spec 15291 5819 15293
+ 5819 51
+ 1 15295
+ 14959 51
+ 5 15297
= 15298 8
+ 14959 1
+ 1 14959
= 15300 15301
spec 15 5819 1777
spec 15302 51 15303
refl 15296
law 15305
subst 15299 15295 15288 15304 15306
+ 14960 1
+ 5 15300
= 15308 15309
spec 22 5819 13838
spec 15310 51 15311
subst 15287 15296 15289 15307 15312
subst 15287 15289 14957 15294 15313
s 14956
= 1 15286
+ 14956 0
s 15317
+ 14960 0
s 15319
= 15320 208
add0 14956
law 15322
refl 15318
law 15324
subst 15321 15317 14956 15323 15325
addS 14956 0
law 15327
subst 15287 15318 15315 15326 15328
refl 15285
law 15330
subst 15316 15285 15315 15329 15331
= 767 208
= 669 1
* 3285 1
* 3224 5
= 15336 1
+ 55 358
+ 232 6292
= 15339 1
+ 1 358
+ 5 6292
= 15342 8
spec 8567 1 8568
refl 15341
law 15345
subst 15343 358 5819 15344 15346
+ 1 6292
= 15339 15348
refl 15338
law 15350
subst 15349 55 1 5844 15351
subst 15340 15341 14956 15347 15352
spec 8727 1 8728
subst 15337 15338 14956 15353 15354
= 669 64
refl 408
law 15357
subst 15356 403 3285 3332 15358
subst 15334 15335 14956 15355 15359
refl 545
law 15361
subst 15333 408 14956 15360 15362
subst 15284 15315 15285 15332 15363
subst 15284 15285 14957 15314 15364
refl 547
law 15366
subst 15283 545 14957 15365 15367
subst 14955 15276 14958 15281 15368
subst 14955 14958 14887 15275 15369
refl 548
law 15371
subst 14954 547 14887 15370 15372
subst 14475 14888 14486 14953 15373
subst 14475 14486 552 14883 15374
gen 15375
gen 15376
gen 15377
gen 15378
mp 557 14471 15379
intro 15380
imp 524 13268
all 15382
imp 15383 89
all 15384
imp 15385 89
imp 219 15386
all 15387
spec 15387 1 1777
mp 107 15389 8468
intro 15390
imp 407 13268
all 15392
imp 15393 89
all 15394
imp 15395 89
imp 484 15396
imp 15387 15397
all 15398
imp 7159 535
all 15400
imp 15401 89
all 15402
imp 15403 89
imp 112 15404
ind 15387
* 6 127
s 15407
* 15408 1
* 252 0
s 15410
= 15409 15411
imp 15412 89
all 15413
imp 15414 89
imp 7159 15415
all 15416
spec 15402 0 1777
mp 15417 15418 7182
intro 15419
intro 15420
mp 15405 15406 15421
spec 12494 5 12495
mp 117 15423 12497
mp 484 15424 1777
mp 219 1777 15425
= 7 662
imp 15427 89
all 15428
imp 15429 89
* 11989 17
s 15431
= 13278 15432
imp 15433 89
all 15434
imp 15435 89
imp 15430 15436
all 15437
imp 15438 89
all 15439
imp 15440 89
* 489 5
= 15442 13465
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
* 615 5
= 15449 13476
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 7338 15456
imp 8095 15457
imp 11987 15458
imp 5147 15459
imp 3762 3667
imp 349 15461
all 15462
* 786 5
s 13501
= 15464 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 484 15472
imp 12110 15473
imp 15463 15474
imp 12033 15475
all 15476
= 231 620
imp 15478 89
all 15479
imp 15480 89
= 59 791
imp 15482 89
all 15483
imp 15484 89
imp 468 15485
imp 349 15486
all 15487
* 819 5
* 11310 1
s 15490
= 15489 15491
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 484 15498
imp 480 15499
imp 15488 15500
imp 15481 15501
all 15502
all 15503
spec 505 127 1777
spec 15504 17 15505
spec 15477 17 15506
spec 15460 5 15507
mp 464 15508 1777
mp 476 15509 1777
mp 8091 15510 8125
mp 841 15511 1777
= 7 664
imp 15513 89
all 15514
imp 15515 89
* 13606 17
s 15517
= 13638 15518
imp 15519 89
all 15520
imp 15521 89
imp 15516 15522
all 15523
imp 15524 89
all 15525
imp 15526 89
= 7 874
imp 15528 89
all 15529
imp 15530 89
* 12249 1
* 12280 17
s 15533
= 15532 15534
imp 15535 89
all 15536
imp 15537 89
imp 15531 15538
all 15539
imp 15540 89
all 15541
imp 15542 89
* 142 15518
+ 15544 17
* 13606 15545
s 15546
= 13638 15547
imp 15548 89
all 15549
imp 15550 89
imp 15516 15551
all 15552
* 17 13465
+ 15554 1
spec 15541 15555 1777
* 819 1
= 15557 5
imp 15558 89
all 15559
imp 15560 89
s 13714
* 13327 15562
* 127 15562
+ 15564 5
* 11989 15565
s 15566
= 1 15547
* 13606 1
s 15569
* 142 15570
+ 15571 1
* 13606 15572
s 15573
* 13608 15570
= 15574 15575
* 12280 1
s 15577
* 5 15578
+ 15579 1
* 12280 15580
s 15581
* 12280 5
s 15583
* 15584 15578
= 15582 15585
all 15586
spec 516 11989 1777
spec 15587 127 15588
spec 15576 5 15589
refl 15567
law 15591
subst 15568 15567 15563 15590 15592
imp 3361 89
* 13608 15518
= 13638 15595
imp 15596 89
all 15597
imp 15598 89
* 12280 469
s 15600
= 15557 15601
imp 15602 89
all 15603
imp 15604 89
* 15601 5
= 15557 15606
imp 15607 89
all 15608
imp 15609 89
imp 15605 15610
= 13558 17
imp 15612 89
all 15613
imp 15614 89
= 13558 69
imp 15616 89
all 15617
imp 15618 89
imp 15615 15619
all 15620
* 208 613
s 15622
spec 369 15623 1777
spec 15621 13327 15624
spec 15611 15562 15625
= 7 469
imp 15627 89
all 15628
imp 15629 89
= 15532 15601
imp 15631 89
all 15632
imp 15633 89
imp 13635 15634
spec 15635 1 1777
spec 224 142 9276
spec 372 1 1777
spec 371 142 15638
mp 15516 15639 1777
mp 3754 15637 15640
mp 15594 15641 1777
mp 15630 15636 15642
mp 13642 15626 15643
mp 15599 1777 15644
intro 15645
* 12280 127
s 15647
* 15601 15648
= 15532 15649
imp 15650 89
all 15651
imp 15652 89
subst 1046 1 142 1777 3448
* 874 791
s 15655
* 15656 1
= 15657 5
imp 15658 89
all 15659
imp 15660 89
* 15562 13327
= 1 15595
* 13608 1
* 1 13608
= 15664 15665
spec 66 13327 1777
spec 15666 15562 15667
refl 15563
law 15669
subst 15663 15563 15662 15668 15670
* 11280 1
= 15672 15518
imp 15673 89
all 15674
imp 15675 89
= 15657 15648
imp 15677 89
all 15678
imp 15679 89
* 15648 5
= 15657 15681
imp 15682 89
all 15683
imp 15684 89
imp 15680 15685
* 1598 824
s 15687
* 15688 1
= 15689 17
imp 15690 89
all 15691
imp 15692 89
= 15689 69
imp 15694 89
all 15695
imp 15696 89
imp 15693 15697
all 15698
spec 369 11251 1777
spec 15699 15562 15700
spec 15686 13327 15701
* 11251 17
= 15703 15562
spec 15674 17 1777
mp 15704 15705 1777
intro 15706
mp 15676 15702 15707
subst 15661 15662 15563 15671 15708
subst 15653 142 1 15654 15709
mp 15599 1777 15710
intro 15711
mp 15594 15646 15712
intro 15713
dne 15714
subst 15561 15563 15567 15593 15715
intro 15716
gen 15717
mp 15553 15556 15718
intro 15719
mp 15543 1777 15720
intro 15721
gen 15722
mp 15445 1777 15723
intro 15724
dne 15725
mp 15527 1777 15726
intro 15727
gen 15728
mp 15448 15512 15729
intro 15730
dne 15731
mp 15441 1777 15732
intro 15733
gen 15734
mp 15385 15426 15735
intro 15736
dne 15737
intro 15738
intro 15739
gen 15740
mp 15399 15422 15741
mp 15388 15391 15742
intro 15743
intro 15744
gen 15745
gen 15746
mp 544 15381 15747
intro 15748
* 17 8522
+ 15750 5
* 127 15751
s 15752
= 15753 1
* 5 1217
* 1 15755
+ 5779 7865
+ 15756 15757
+ 51 15758
s 453
* 15760 8522
= 1 15761
= 15761 1
+ 51 7865
+ 51 5779
* 15764 15765
+ 51 14477
* 15767 8556
= 15768 1
+ 15756 7865
+ 15765 15770
* 5 14479
+ 15772 14477
+ 8556 15773
= 15774 1
+ 5779 15770
+ 51 15776
+ 5806 15773
+ 51 15778
= 15779 231
+ 15772 1
+ 5806 15781
+ 15772 5808
= 15782 15783
+ 8560 8
+ 5 8561
= 15785 15786
all 15787
spec 34 5779 1777
spec 15788 15756 15789
spec 15784 7865 15790
refl 15777
law 15792
subst 15780 15776 15758 15791 15793
+ 8556 1
+ 51 5808
= 15795 15796
spec 7448 5779 7449
spec 15797 15770 15798
subst 15775 15777 15759 15794 15799
* 51 15765
* 7865 15765
+ 15801 15802
* 51 8556
* 14477 8556
+ 15804 15805
= 15806 1
+ 15765 15802
+ 8556 15805
= 15809 15795
= 15805 1
+ 7865 15756
+ 14477 1
+ 1 14477
= 15813 15814
spec 15 7865 1777
spec 15815 15756 15816
* 7865 5779
+ 14782 15818
* 14477 51
* 14477 5806
+ 15820 15821
= 15822 1
+ 7865 15818
+ 14477 15821
= 15825 15813
= 15821 1
* 1 1217
* 5 15828
* 5 7912
* 17 15830
= 15831 1
* 64 1217
spec 14791 1217 14792
* 59 1217
* 69 7912
* 1 7912
= 15836 15837
refl 15835
law 15839
subst 15838 59 64 7870 15840
= 1 15836
* 163 1
* 127 59
= 15843 15844
all 15845
spec 86 5 1777
spec 15846 1 15847
spec 84 1217 15848
subst 15842 15835 15829 15849 15840
subst 15832 15835 15833 15841 15850
subst 15832 15833 15756 15834 15851
* 17 5779
* 5 15853
* 127 5806
* 17 15855
= 15856 70
= 15855 1
* 5779 17
* 5806 1
* 5 358
= 15860 15861
spec 85 17 14356
spec 15862 17 15863
* 70 17
* 163 127
= 15866 5819
refl 15865
law 15868
subst 15867 70 5779 5822 15869
= 1 15866
spec 14721 1 14722
spec 15845 17 15872
subst 15871 15865 15853 15873 15869
subst 15858 15865 15859 15870 15874
subst 15858 15859 15828 15864 15875
refl 15854
law 15877
subst 15857 15853 15828 15876 15878
* 17 358
= 14809 15880
spec 15846 17 15847
spec 15881 5779 15882
subst 15827 15854 15829 15879 15883
subst 15827 15829 15756 15852 15884
refl 15824
law 15886
subst 15826 15818 15756 15885 15887
+ 1 15821
= 15822 15889
spec 53 7865 1777
refl 15819
law 15892
subst 15890 14782 7865 15891 15893
subst 15823 15824 15812 15888 15894
* 14477 231
+ 15820 14809
= 15896 15897
* 14499 8
* 14499 5
+ 15900 14717
= 15899 15901
all 15902
spec 74 7865 1777
spec 15903 51 15904
spec 15898 5779 15905
subst 15811 15819 15812 15895 15906
subst 15811 15812 15770 15817 15907
refl 15808
law 15909
subst 15810 15802 15770 15908 15910
+ 1 15805
= 15806 15912
= 15804 1
* 51 5779
+ 1114 15915
* 51 5806
+ 1114 15917
= 15918 1
+ 51 15915
+ 51 15917
= 15921 231
spec 56 5779 1777
refl 15920
law 15924
subst 15922 15915 5779 15923 15925
+ 1 15917
= 15918 15927
refl 15916
law 15929
subst 15928 1114 51 7462 15930
subst 15919 15920 15765 15926 15931
spec 7474 5779 7480
subst 15914 15916 15765 15932 15933
refl 15803
law 15935
subst 15913 15801 15765 15934 15936
subst 15807 15808 15771 15911 15937
* 15767 1
+ 55 14809
= 15939 15940
spec 5855 7865 5856
spec 15941 15765 15942
subst 15769 15803 15771 15938 15943
subst 15769 15771 15759 15800 15944
* 15764 507
* 15767 8522
= 15947 15939
= 8522 1
+ 5779 51
+ 1 5806
= 5808 15951
spec 15 5779 1777
spec 15952 51 15953
s 5779
= 1 8559
= 8559 1
+ 5779 0
s 15958
= 8580 208
add0 5779
law 15961
refl 15959
law 15963
subst 15960 15958 5779 15962 15964
addS 5779 0
law 15966
subst 15957 15959 15955 15965 15967
refl 15950
law 15969
subst 15956 15950 15955 15968 15970
= 8522 208
refl 507
law 15973
subst 15972 70 5779 5822 15974
subst 15949 15955 15950 15971 15975
subst 15949 15950 15765 15954 15976
refl 15946
law 15978
subst 15948 507 15765 15977 15979
* 1 8522
= 15761 15981
= 15760 1
+ 7865 51
spec 15815 51 15816
s 7865
+ 14477 51
= 1 15987
= 15987 1
+ 7865 0
s 15990
+ 14477 0
s 15992
= 15993 208
add0 7865
law 15995
refl 15991
law 15997
subst 15994 15990 7865 15996 15998
addS 7865 0
law 16000
subst 15989 15991 15986 15999 16001
refl 15984
law 16003
subst 15988 15984 15986 16002 16004
= 15760 208
spec 5820 5 5821
refl 512
law 16008
subst 16006 69 7865 16007 16009
subst 15983 15986 15984 16005 16010
subst 15983 15984 15764 15985 16011
refl 513
law 16013
subst 15982 512 15764 16012 16014
subst 15763 15946 15766 15980 16015
subst 15763 15766 15759 15945 16016
subst 15762 513 15759 16017 16014
+ 15758 51
+ 5806 14477
+ 15772 16020
+ 16021 51
= 16022 1
+ 51 15757
+ 15756 16024
+ 15772 231
+ 51 15781
= 16026 16027
* 17 14501
+ 16029 8
+ 16029 1
+ 5 16031
= 16030 16032
all 16033
spec 34 15756 1777
spec 16034 51 16035
spec 16028 15757 16036
+ 15757 51
+ 15756 16038
+ 16020 51
+ 15772 16040
= 16041 15781
= 16040 1
+ 5779 15764
+ 5806 231
= 16045 15796
spec 15788 51 15789
spec 16046 7865 16047
+ 5779 15984
+ 5806 15987
= 16050 5808
refl 16049
law 16052
subst 16051 15984 15764 15985 16053
+ 16020 1
+ 5806 15813
= 16055 16056
+ 8560 5
+ 16058 1
= 16059 15785
all 16060
spec 23 5779 1777
spec 16061 7865 16062
spec 16057 51 16063
subst 16043 16049 16044 16054 16064
subst 16043 16044 16024 16048 16065
refl 16039
law 16067
subst 16042 16038 16024 16066 16068
+ 16021 1
+ 15772 16055
= 16070 16071
+ 16029 5
+ 16073 1
= 16074 16030
all 16075
spec 23 15756 1777
spec 16076 15757 16077
spec 16072 51 16078
subst 16023 16039 16025 16069 16079
subst 16023 16025 15759 16037 16080
s 15758
= 1 16022
+ 15758 0
s 16084
+ 16021 0
s 16086
= 16087 208
add0 15758
law 16089
refl 16085
law 16091
subst 16088 16084 15758 16090 16092
addS 15758 0
law 16094
subst 16023 16085 16082 16093 16095
refl 16019
law 16097
subst 16083 16019 16082 16096 16098
= 15753 208
= 15752 1
* 1 7865
+ 16102 5
+ 1 16103
* 17 16104
* 5 14477
+ 16106 17
+ 5 16107
* 127 16108
= 16109 1
* 17 16103
+ 70 16111
* 127 16107
+ 163 16113
= 16114 1
+ 5779 16111
+ 5806 16113
= 16117 5808
= 16113 1
* 17 16102
+ 16120 69
* 127 16106
+ 16122 453
= 16123 1
+ 15756 69
+ 15772 453
= 16126 15781
refl 16125
law 16128
subst 16127 69 7865 16007 16129
+ 1 453
= 16123 16131
= 16122 1
* 17 7865
* 1 16134
* 5 15155
= 16136 59
= 15155 1
* 7865 17
spec 15881 17 15882
* 69 17
= 15161 5819
refl 16141
law 16143
subst 16142 69 7865 16007 16144
= 1 15161
* 453 1
* 127 70
= 16147 16148
spec 14721 5 14722
spec 16149 17 16150
subst 16146 16141 16134 16151 16144
subst 16138 16141 16139 16145 16152
subst 16138 16139 15755 16140 16153
refl 16135
law 16155
subst 16137 16134 15755 16154 16156
* 5779 7865
spec 15862 7865 15863
* 70 7865
* 163 14477
= 16161 14478
refl 16160
law 16163
subst 16162 70 5779 5822 16164
= 1 16161
spec 15845 7865 15872
subst 16166 16160 16120 16167 16164
subst 16133 16160 16158 16165 16168
subst 16133 16158 16135 16159 16169
subst 16133 16135 15756 16157 16170
refl 16121
law 16172
subst 16132 16120 15756 16171 16173
subst 16124 16125 15770 16130 16174
+ 16106 1
* 127 16176
+ 16122 358
= 16177 16178
spec 14690 16102 14691
spec 16179 5 16180
subst 16119 16121 15770 16175 16181
refl 16116
law 16183
subst 16118 16111 15770 16182 16184
+ 1 16113
= 16114 16186
refl 16112
law 16188
subst 16187 70 5779 5822 16189
subst 16115 16116 15776 16185 16190
spec 14690 1 14691
spec 13904 16103 16192
subst 16110 16112 15776 16191 16193
subst 16110 15776 15758 15791 16194
= 15752 358
= 15751 1
+ 16103 1
+ 16107 5
= 16199 1
+ 16102 13
+ 16106 8
+ 5 16176
= 16202 16203
* 17 14499
+ 16205 8
+ 16205 1
+ 5 16207
= 16206 16208
all 16209
spec 34 16102 1777
spec 16210 1 16211
spec 16204 5 16212
+ 16102 8
+ 16106 18
= 16215 16176
refl 16214
law 16217
subst 16216 8 13 14081 16218
+ 16107 1
+ 16106 25
= 16220 16221
+ 16205 5
+ 16223 1
= 16224 16206
all 16225
spec 23 16102 1777
spec 16226 5 16227
spec 16222 1 16228
subst 16200 16214 16201 16219 16229
subst 16200 16201 16104 16213 16230
= 15751 13
= 15750 1
* 5 15765
* 17 8556
= 16235 1
+ 5 16102
spec 5747 16102 5748
* 5 5779
+ 5924 16239
* 17 5806
+ 13891 16241
= 16242 1
+ 5 16239
+ 17 16241
= 16245 25
= 16241 1
* 64 17
spec 14791 17 14792
* 59 17
* 69 127
= 16251 5819
refl 16250
law 16253
subst 16252 59 64 7870 16254
= 1 16251
spec 84 17 15848
subst 16256 16250 16239 16257 16254
subst 16247 16250 16248 16255 16258
subst 16247 16248 16102 16249 16259
refl 16244
law 16261
subst 16246 16239 16102 16260 16262
+ 1 16241
= 16242 16264
refl 16240
law 16266
subst 16265 5924 5 7898 16267
subst 16243 16244 16237 16263 16268
spec 13920 5779 13921
subst 16236 16240 16237 16269 16270
subst 16236 16237 16103 16238 16271
= 15750 70
refl 508
law 16274
subst 16273 507 15765 15977 16275
subst 16233 16234 16103 16272 16276
refl 509
law 16278
subst 16232 508 16103 16277 16279
subst 16197 16198 16104 16231 16280
refl 510
law 16282
subst 16196 509 16104 16281 16283
subst 16101 16105 15758 16195 16284
refl 511
law 16286
subst 16100 510 15758 16285 16287
subst 15754 16082 16019 16099 16288
subst 15754 16019 15759 16081 16289
subst 15754 15759 513 16018 16290
gen 16291
gen 16292
gen 16293
mp 517 15749 16294
intro 16295
* 9840 5
* 11251 1
s 16298
= 16297 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
= 58 469
imp 16307 89
all 16308
spec 11986 208 1777
spec 340 1 1777
mp 340 16310 16311
imp 736 201
imp 11877 16313
spec 7172 17 7173
spec 16314 127 16315
+ 208 5
= 16317 17
spec 522 5 1777
+ 6 17
= 16320 1
+ 51 13
+ 183 5
= 1 16323
= 16323 1
+ 5735 5
= 16326 1
+ 51 18
= 16328 231
refl 7446
law 16330
subst 16329 8 13 14081 16331
+ 5735 1
= 16333 5682
spec 7448 5 7449
spec 16334 1 16335
subst 16327 7446 16322 16332 16336
= 16323 13
refl 7
law 16339
subst 16338 6 5733 5767 16340
subst 16325 7445 16322 16337 16341
subst 16324 7 16322 16342 16340
+ 231 5
spec 7447 5 9014
= 16320 42
refl 16317
law 16347
subst 16346 208 231 8420 16348
subst 16321 16344 16322 16345 16349
subst 16321 16322 7 16343 16350
subst 16321 7 17 1777 16351
mp 16318 16319 16352
intro 16353
mp 524 16316 16354
mp 7988 16355 1777
mp 7338 16312 16356
* 12131 5
s 15672
= 16358 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
* 9840 1
* 9839 9839
* 9839 16368
s 16369
= 16367 16370
imp 16371 89
all 16372
= 231 9839
imp 16374 89
all 16375
imp 16376 89
spec 451 485 1777
spec 6825 469 6826
mp 6815 16379 6828
mp 12033 16380 1777
mp 16377 16378 16381
* 664 791
s 16383
* 16384 5
s 15657
= 16385 16386
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
* 662 12130
* 8262 16394
+ 16395 5
* 12131 16396
= 16397 16359
imp 16398 89
all 16399
imp 16400 89
* 403 9839
* 1648 16402
+ 16403 1
spec 16391 16404 1777
* 9840 16404
* 11251 16403
s 16407
= 16406 16408
spec 16399 16403 1777
= 16397 1
* 9840 16403
+ 16412 16367
* 12131 16395
+ 16414 16358
= 16415 1
+ 16412 16370
* 12130 12130
* 12130 16418
s 16419
+ 16414 16420
= 16421 1
* 614 16403
s 16423
+ 16412 16424
* 11189 16395
s 16426
+ 16414 16427
= 16428 1
+ 9840 614
* 16430 16403
s 16431
+ 12131 11189
* 16433 16395
s 16434
* 1 16395
s 16436
= 16435 16437
= 1 11280
= 11280 1
+ 403 183
* 16441 613
s 16442
+ 662 403
* 16444 620
s 16445
= 16446 1
+ 9839 614
s 16448
= 1 16433
+ 12131 1
+ 12130 1
s 16452
= 16451 16453
spec 11 9839 1777
spec 16454 614 16455
refl 16430
law 16457
subst 16450 16430 16449 16456 16458
= 16446 208
* 16444 1
+ 672 408
= 16461 16462
+ 664 5
* 16464 1
+ 6133 59
= 16465 16466
all 16467
spec 80 403 1777
spec 16468 183 16469
spec 16463 613 16470
refl 16443
law 16472
subst 16460 16442 16448 16471 16473
subst 16447 16449 16430 16459 16474
* 1 620
s 16476
= 11280 16477
+ 403 17
s 16479
= 1 16444
addS 403 17
law 16482
refl 16441
law 16484
subst 16481 16441 16480 16483 16485
= 664 208
+ 662 127
= 1 16488
refl 16479
law 16490
subst 16489 16479 142 1777 16491
refl 662
law 16493
subst 16487 142 16479 16492 16494
subst 14052 16480 16441 16486 16495
refl 11251
law 16497
subst 16478 662 16441 16496 16498
subst 16440 16443 16430 16475 16499
subst 16439 11251 16430 16500 16498
refl 16432
law 16502
subst 16438 16430 11251 16501 16503
+ 16412 16423
s 16505
+ 16414 16426
s 16507
= 16508 208
= 1 16434
* 16433 1
* 12131 1
* 11189 1
+ 16512 16513
= 16511 16514
+ 16384 5
* 16516 1
* 16384 1
+ 16518 59
= 16517 16519
all 16520
spec 80 9840 1777
spec 16521 614 16522
spec 16515 16403 16523
refl 16431
law 16525
subst 16510 16431 16505 16524 16526
refl 16506
law 16528
subst 16509 16505 16431 16527 16529
addS 16412 16423
law 16531
subst 16429 16506 16432 16530 16532
subst 16429 16432 16408 16504 16533
+ 16414 208
= 16421 16535
= 1 16426
= 16426 1
* 183 1648
* 613 16402
* 16539 16540
* 620 16394
* 1 16542
= 16543 16419
* 403 8262
= 1 16545
= 16545 1
* 403 960
* 662 8253
= 16549 672
refl 16548
law 16551
subst 16550 960 613 1777 16552
+ 16106 5806
+ 7865 16554
+ 5 16555
= 1 16549
= 16549 1
+ 5 7865
* 3285 16559
* 3224 14481
= 16561 1
+ 16559 16554
+ 14481 1
+ 17 15813
= 16564 16565
spec 5701 7865 5702
spec 16566 16554 16567
* 51 16559
* 127 16559
+ 16569 16570
* 51 14481
* 142 14481
+ 16572 16573
= 16574 1
+ 16559 16570
+ 14481 16573
= 16577 16564
= 16573 1
+ 5806 16106
spec 8563 16106 8564
* 127 7865
+ 163 16582
* 142 14477
+ 161 16584
= 16585 1
+ 5806 16582
+ 8560 16584
= 16588 8561
= 16584 1
* 5 453
* 17 7949
= 16592 70
refl 16591
law 16594
subst 16593 453 14477 14861 16595
* 5806 17
* 8560 1
* 17 5109
= 16598 16599
spec 15846 127 15847
spec 16600 17 16601
* 163 17
* 161 127
= 16604 5819
refl 16603
law 16606
subst 16605 163 5806 8569 16607
= 1 16604
* 161 1
* 142 70
= 16610 16611
spec 15171 5 15172
spec 16612 17 16613
subst 16609 16603 16582 16614 16607
subst 16590 16603 16597 16608 16615
subst 16590 16597 16591 16602 16616
subst 16590 16591 16106 16596 16617
refl 16587
law 16619
subst 16589 16582 16106 16618 16620
+ 1 16584
= 16585 16622
refl 16583
law 16624
subst 16623 163 5806 8569 16625
subst 16586 16587 16580 16621 16626
* 142 25
+ 161 5109
= 16628 16629
* 469 8
+ 5802 5118
= 16631 16632
all 16633
spec 74 127 1777
spec 16634 5 16635
spec 16630 7865 16636
subst 16579 16583 16580 16627 16637
subst 16579 16580 16554 16581 16638
refl 16576
law 16640
subst 16578 16570 16554 16639 16641
+ 1 16573
= 16574 16643
= 16572 1
* 51 7865
+ 232 16646
+ 4350 15241
= 16648 1
+ 5 16646
+ 17 15241
= 16651 25
spec 56 7865 1777
refl 16650
law 16654
subst 16652 16646 7865 16653 16655
+ 1 15241
= 16648 16657
refl 16647
law 16659
subst 16658 232 5 8720 16660
subst 16649 16650 16559 16656 16661
spec 15261 7865 15262
subst 16645 16647 16559 16662 16663
refl 16571
law 16665
subst 16644 16569 16559 16664 16666
subst 16575 16576 16563 16642 16667
spec 8727 16559 8728
subst 16562 16571 16563 16668 16669
subst 16562 16563 16556 16568 16670
* 3285 960
* 3224 8253
= 16673 8725
= 8253 1
* 5735 5
* 3285 17
= 16677 1
+ 232 69
+ 4350 453
= 16680 1
+ 5 69
+ 17 453
= 16683 25
refl 16682
law 16685
subst 16684 69 7865 16007 16686
= 16680 16131
refl 16679
law 16689
subst 16688 232 5 8720 16690
subst 16681 16682 16559 16687 16691
= 15335 15338
spec 5855 17 5856
spec 16693 5 16694
subst 16678 16679 16559 16692 16695
= 8253 5779
= 403 1
spec 11692 51 11693
= 1 3309
= 3309 1
= 3317 208
refl 5754
law 16703
subst 16702 2903 17 2905 16704
addS 17 0
law 16706
subst 16701 5754 183 16705 16707
refl 4957
law 16709
subst 16700 4957 183 16708 16710
subst 16698 4957 5735 16699 16711
refl 960
law 16713
subst 16697 183 5735 16712 16714
subst 16675 16676 16559 16696 16715
refl 16672
law 16717
subst 16674 960 16559 16716 16718
* 1 8253
= 16549 16720
subst 16721 403 3285 3332 16552
subst 16558 16672 16560 16719 16722
subst 16558 16560 16556 16671 16723
subst 16557 16548 16556 16724 16552
* 5735 8703
+ 17 8560
* 3285 16727
= 16728 1
+ 7865 16106
+ 8703 16730
+ 14477 16205
+ 16727 16732
= 16733 1
+ 5806 16730
+ 5 16735
+ 8560 16732
+ 17 16737
= 16738 25
= 16737 1
+ 7865 16580
+ 8560 16205
+ 14477 16742
= 16743 15813
refl 16741
law 16745
subst 16744 16580 16554 16581 16746
+ 8560 15813
+ 14477 8561
= 16748 16749
+ 14604 8
+ 14604 1
+ 5 16752
= 16751 16753
all 16754
spec 34 5806 1777
spec 16755 7865 16756
spec 16750 16106 16757
subst 16740 16741 16555 16747 16758
refl 16736
law 16760
subst 16739 16735 16555 16759 16761
+ 16727 1
+ 17 8561
= 16763 16764
spec 5701 5806 5702
spec 16765 16730 16766
subst 16734 16736 16556 16762 16767
* 51 8703
* 17 8703
+ 16769 16770
* 51 16727
* 127 16727
+ 16772 16773
= 16774 1
+ 8703 16770
+ 16727 16773
= 16777 16763
= 16773 1
+ 69 16241
* 127 8560
+ 453 16781
= 16782 1
+ 7865 16241
+ 14477 16781
= 16785 15813
= 16781 1
* 7865 127
spec 15881 127 15882
* 453 142
= 16790 5780
refl 16251
law 16792
subst 16791 69 7865 16007 16793
= 1 16790
spec 16149 127 16150
subst 16795 16251 16241 16796 16793
subst 16787 16251 16788 16794 16797
subst 16787 16788 16106 16789 16798
refl 16784
law 16800
subst 16786 16241 16106 16799 16801
+ 1 16781
= 16782 16803
refl 16780
law 16805
subst 16804 69 7865 16007 16806
subst 16783 16784 16730 16802 16807
* 127 25
+ 453 358
= 16809 16810
spec 14690 5 14691
spec 16811 5806 16812
subst 16779 16780 16730 16808 16813
refl 16776
law 16815
subst 16778 16770 16730 16814 16816
+ 1 16773
= 16774 16818
= 16772 1
+ 232 15917
* 51 8560
+ 4350 16822
= 16823 1
+ 5 15917
+ 17 16822
= 16826 25
spec 56 5806 1777
refl 16825
law 16829
subst 16827 15917 5806 16828 16830
+ 1 16822
= 16823 16832
refl 16821
law 16834
subst 16833 232 5 8720 16835
subst 16824 16825 8703 16831 16836
spec 15261 5806 15262
subst 16820 16821 8703 16837 16838
refl 16771
law 16840
subst 16819 16769 8703 16839 16841
subst 16775 16776 16731 16817 16842
spec 16693 8703 16694
subst 16729 16771 16731 16843 16844
subst 16729 16731 16556 16768 16845
* 5735 1648
* 3285 8262
= 16848 15335
refl 16847
law 16850
subst 16849 1648 8703 8735 16851
* 1 8262
= 16545 16853
refl 16539
law 16855
subst 16854 183 5735 16712 16856
subst 16547 16847 16726 16852 16857
subst 16547 16726 16556 16846 16858
subst 16547 16556 16548 16725 16859
subst 16547 16548 9839 16553 16860
subst 16546 16539 9839 16861 16856
* 12130 1
= 16863 16419
= 1 16542
= 16542 1
* 613 403
* 16867 9839
* 620 662
* 16869 12130
* 1 12130
= 16870 16871
= 6654 16476
spec 66 613 1777
spec 16873 403 16874
refl 16868
law 16876
subst 16872 16867 9839 16875 16877
= 1 16870
* 16869 1
* 620 672
= 16880 16881
* 791 5
* 16883 1
* 791 59
= 16884 16885
all 16886
spec 86 613 1777
spec 16887 403 16888
spec 16882 9839 16889
subst 16879 16868 16540 16890 16877
subst 16866 16868 16368 16878 16891
refl 16540
law 16893
subst 16865 16540 16368 16892 16894
refl 16369
law 16896
subst 16864 16368 16540 16895 16897
subst 16544 9839 16539 16862 16898
* 8262 1
* 11189 16900
* 16545 6654
= 16901 16902
* 11235 59
* 791 1
* 669 16905
= 16904 16906
all 16907
* 4247 59
* 1328 70
= 16909 16910
all 16911
all 16912
spec 459 183 1777
spec 16913 613 16914
spec 16908 1648 16915
spec 16903 16402 16916
subst 16538 16541 16369 16899 16917
refl 16423
law 16919
subst 16537 16423 16369 16918 16920
refl 16417
law 16922
subst 16536 16369 16423 16921 16923
subst 16422 16425 16408 16534 16924
+ 16414 1
= 16415 16926
refl 16413
law 16928
subst 16927 16367 16370 1777 16929
subst 16416 16417 16408 16925 16930
+ 16395 1
* 12131 16932
+ 16414 16512
= 16933 16934
* 16384 8
+ 16385 16518
= 16936 16937
all 16938
spec 74 9840 1777
spec 16939 16403 16940
spec 16935 1 16941
subst 16411 16413 16408 16931 16942
mp 16409 16410 16943
intro 16944
mp 16401 16405 16945
intro 16946
mp 16393 1777 16947
intro 16948
gen 16949
mp 16373 16382 16950
intro 16951
dne 16952
mp 16366 1777 16953
intro 16954
gen 16955
mp 16309 16357 16956
intro 16957
dne 16958
mp 16306 1777 16959
intro 16960
gen 16961
mp 483 1777 16962
intro 16963
dne 16964
intro 16965
intro 16966
intro 16967
intro 16968
gen 16969
gen 16970
gen 16971
gen 16972
mp 506 16296 16973
intro 16974
* 7949 69
= 16976 1
* 127 83
* 127 69
* 142 16979
= 16980 1
* 127 14790
* 161 163
= 1 16983
spec 16612 70 16613
refl 455
law 16986
subst 16984 455 16982 16985 16987
= 16980 5109
= 16979 1
* 17 163
= 1 16991
= 16991 1
= 16991 70
refl 14790
law 16995
subst 16994 70 5779 5822 16996
subst 16993 16239 16102 16260 16997
subst 16992 14790 16102 16998 16996
* 17 64
= 16582 1
* 1 69
= 16591 59
refl 17002
law 17004
subst 17003 69 7865 16007 17005
* 5779 5
spec 15862 5 15863
* 70 5
= 16603 5779
refl 17009
law 17011
subst 17010 70 5779 5822 17012
= 1 16603
spec 15845 5 15872
subst 17014 17009 17000 17015 17012
subst 17001 17009 17007 17013 17016
subst 17001 17007 17002 17008 17017
subst 17001 17002 16102 17006 17018
= 16979 358
refl 83
law 17021
subst 17020 59 64 7870 17022
subst 16990 17000 16102 17019 17023
subst 16990 16102 14790 16999 17024
refl 16978
law 17026
subst 16989 83 14790 17025 17027
subst 16981 16982 455 16988 17028
spec 15170 59 15173
subst 16977 16978 455 17029 17030
gen 17031
gen 17032
gen 17033
gen 17034
mp 460 16975 17035
intro 17036
spec 442 1 1777
mp 349 17038 1777
* 17 1217
s 17040
= 1355 17041
imp 17042 89
all 17043
imp 17044 89
s 59
* 6 17046
= 17047 446
spec 17043 17046 1777
s 64
* 208 17050
* 1 7694
s 17052
= 17051 17053
subst 278 5 208 1777 3736
* 6 5
s 17056
* 285 17057
= 17058 1
+ 7694 17052
+ 7694 17060
+ 7694 17061
+ 1 17062
+ 1 17063
+ 1 17064
+ 51 17065
+ 51 17066
* 208 8209
s 17068
* 6 1128
s 17070
= 1 17071
= 17071 1
+ 17066 51
+ 444 445
+ 444 17075
+ 444 17076
+ 5 17077
+ 5 17078
+ 5 17079
+ 51 17080
+ 17081 51
= 17082 1
+ 17065 51
+ 51 17084
+ 17080 51
+ 51 17086
= 17087 231
= 17086 1
+ 51 17064
+ 1 17090
spec 15291 17064 15293
+ 17064 51
+ 1 17093
+ 17079 51
+ 5 17095
= 17096 8
= 17095 1
+ 51 17063
+ 1 17099
spec 15291 17063 15293
+ 17063 51
+ 1 17102
+ 17078 51
+ 5 17104
= 17105 8
= 17104 1
+ 51 17062
+ 1 17108
spec 15291 17062 15293
+ 17062 51
+ 1 17111
+ 17077 51
+ 5 17113
= 17114 8
= 17113 1
+ 51 17061
+ 7694 17117
+ 444 231
= 17119 9116
spec 9107 51 9108
spec 17120 17061 17121
+ 17061 51
+ 7694 17123
+ 17076 51
+ 444 17125
= 17126 1134
= 17125 1
+ 51 17060
+ 7694 17129
spec 17120 17060 17121
+ 17060 51
+ 7694 17132
+ 17075 51
+ 444 17134
= 17135 1134
= 17134 1
+ 51 17052
+ 7694 17138
spec 17120 17052 17121
+ 17052 51
+ 7694 17141
+ 445 51
+ 444 17143
= 17144 1134
+ 445 1
+ 1 445
= 17146 17147
spec 15 17052 1777
spec 17148 51 17149
refl 17142
law 17151
subst 17145 17141 17138 17150 17152
+ 17075 1
+ 444 17146
= 17154 17155
+ 1217 5
+ 17157 1
= 17158 9104
all 17159
spec 23 7694 1777
spec 17160 17052 17161
spec 17156 51 17162
subst 17137 17142 17139 17153 17163
subst 17137 17139 17129 17140 17164
refl 17133
law 17166
subst 17136 17132 17129 17165 17167
+ 17076 1
+ 444 17154
= 17169 17170
spec 17160 17060 17161
spec 17171 51 17172
subst 17128 17133 17130 17168 17173
subst 17128 17130 17117 17131 17174
refl 17124
law 17176
subst 17127 17123 17117 17175 17177
+ 17077 1
+ 444 17169
= 17179 17180
spec 17160 17061 17161
spec 17181 51 17182
subst 17116 17124 17118 17178 17183
subst 17116 17118 17108 17122 17184
refl 17112
law 17186
subst 17115 17111 17108 17185 17187
+ 17078 1
+ 5 17179
= 17189 17190
spec 22 17062 13838
spec 17191 51 17192
subst 17107 17112 17109 17188 17193
subst 17107 17109 17099 17110 17194
refl 17103
law 17196
subst 17106 17102 17099 17195 17197
+ 17079 1
+ 5 17189
= 17199 17200
spec 22 17063 13838
spec 17201 51 17202
subst 17098 17103 17100 17198 17203
subst 17098 17100 17090 17101 17204
refl 17094
law 17206
subst 17097 17093 17090 17205 17207
+ 17080 1
+ 5 17199
= 17209 17210
spec 22 17064 13838
spec 17211 51 17212
subst 17089 17094 17091 17208 17213
subst 17089 17091 17066 17092 17214
refl 17085
law 17216
subst 17088 17084 17066 17215 17217
+ 17081 1
+ 51 17209
= 17219 17220
spec 7448 17065 7449
spec 17221 51 17222
subst 17083 17085 17067 17218 17223
s 17066
= 1 17082
+ 17066 0
s 17227
+ 17081 0
s 17229
= 17230 208
add0 17066
law 17232
refl 17228
law 17234
subst 17231 17227 17066 17233 17235
addS 17066 0
law 17237
subst 17083 17228 17225 17236 17238
refl 17074
law 17240
subst 17226 17074 17225 17239 17241
= 17071 208
= 17070 1
* 231 9008
+ 5 444
+ 5 17246
+ 51 17247
* 5733 17248
= 17249 1
+ 1 17061
+ 9008 17251
+ 5 17076
+ 17248 17253
= 17254 1
+ 9007 17251
+ 51 17256
+ 17247 17253
+ 51 17258
= 17259 231
= 17258 1
+ 9006 17251
+ 1 17262
+ 17246 17253
+ 5 17264
= 17265 8
= 17264 1
+ 7694 17251
+ 1 17268
+ 444 17253
+ 5 17270
= 17271 8
spec 9103 17061 9109
refl 17269
law 17274
subst 17272 17268 17063 17273 17275
+ 17246 1
= 17277 9102
spec 22 7694 13838
spec 17278 17251 17279
subst 17267 17269 17064 17276 17280
refl 17263
law 17282
subst 17266 17262 17064 17281 17283
+ 17247 1
+ 5 17277
= 17285 17286
spec 22 9006 13838
spec 17287 17251 17288
subst 17261 17263 17065 17284 17289
refl 17257
law 17291
subst 17260 17256 17065 17290 17292
+ 17248 1
+ 51 17285
= 17294 17295
spec 7448 9007 7449
spec 17296 17251 17297
subst 17255 17257 17066 17293 17298
* 51 9008
* 1 9008
+ 17300 17301
* 51 17248
* 5 17248
+ 17303 17304
= 17305 1
+ 9008 17301
+ 17248 17304
= 17308 17294
= 17304 1
* 1 9007
+ 52 17311
* 5 17247
+ 5924 17313
= 17314 1
+ 1 17311
+ 5 17313
= 17317 8
= 17313 1
* 1 9006
+ 7694 17320
* 5 17246
+ 444 17322
= 17323 1134
* 5 8
+ 444 59
= 17325 17326
spec 73 1 5934
spec 17327 7694 17328
refl 17321
law 17330
subst 17324 17320 17060 17329 17331
spec 17327 9006 17328
subst 17319 17321 17061 17332 17333
refl 17316
law 17335
subst 17318 17311 17061 17334 17336
+ 1 17313
= 17314 17338
refl 17312
law 17340
subst 17339 52 1 5942 17341
subst 17315 17316 17251 17337 17342
spec 5949 9007 5950
subst 17310 17312 17251 17343 17344
refl 17307
law 17346
subst 17309 17301 17251 17345 17347
+ 1 17304
= 17305 17349
= 17303 1
* 51 9007
+ 1114 17352
* 51 17247
+ 1114 17354
= 17355 1
+ 51 17352
+ 51 17354
= 17358 231
= 17354 1
* 51 9006
+ 55 17361
* 51 17246
+ 232 17363
= 17364 1
+ 1 17361
+ 5 17363
= 17367 8
= 17363 1
* 51 7694
+ 55 17370
* 51 444
+ 232 17372
= 17373 1
+ 1 17370
+ 5 17372
= 17376 8
spec 56 7694 1777
refl 17375
law 17379
subst 17377 17370 7694 17378 17380
+ 1 17372
= 17373 17382
refl 17371
law 17384
subst 17383 55 1 5844 17385
subst 17374 17375 9006 17381 17386
spec 7478 1 7479
spec 7477 7694 17388
subst 17369 17371 9006 17387 17389
refl 17366
law 17391
subst 17368 17361 9006 17390 17392
+ 1 17363
= 17364 17394
refl 17362
law 17396
subst 17395 55 1 5844 17397
subst 17365 17366 9007 17393 17398
spec 7477 9006 17388
subst 17360 17362 9007 17399 17400
refl 17357
law 17402
subst 17359 17352 9007 17401 17403
+ 1 17354
= 17355 17405
refl 17353
law 17407
subst 17406 1114 51 7462 17408
subst 17356 17357 9008 17404 17409
spec 7474 9007 7480
subst 17351 17353 9008 17410 17411
refl 17302
law 17413
subst 17350 17300 9008 17412 17414
subst 17306 17307 17252 17348 17415
spec 5854 9008 9061
subst 17250 17302 17252 17416 17417
subst 17250 17252 17066 17299 17418
* 231 8209
* 5733 1128
= 17421 5852
refl 17420
law 17423
subst 17422 8209 9008 9077 17424
* 1 1128
= 17070 17426
refl 17068
law 17428
subst 17427 208 231 8420 17429
subst 17244 17420 17245 17425 17430
subst 17244 17245 17066 17419 17431
refl 17069
law 17433
subst 17243 17068 17066 17432 17434
subst 17073 17225 17074 17242 17435
subst 17073 17074 17067 17224 17436
subst 17072 17069 17067 17437 17434
+ 51 9006
* 7443 17439
+ 51 5733
+ 51 17246
* 17441 17442
= 17443 1
+ 1 17251
+ 51 17445
+ 17439 17446
+ 5 17253
+ 51 17448
+ 17442 17449
= 17450 1
+ 9006 17446
+ 51 17452
+ 17246 17449
+ 51 17454
= 17455 231
= 17454 1
+ 7694 17446
+ 1 17458
+ 444 17449
+ 5 17460
= 17461 8
= 17460 1
+ 7694 17445
+ 51 17464
+ 444 17448
+ 51 17466
= 17467 231
= 17466 1
spec 9103 17251 9109
subst 17469 17269 17064 17276 17470
refl 17465
law 17472
subst 17468 17464 17064 17471 17473
spec 17120 17445 17121
subst 17463 17465 17090 17474 17475
refl 17459
law 17477
subst 17462 17458 17090 17476 17478
spec 17278 17446 17279
subst 17457 17459 17091 17479 17480
subst 17457 17091 17066 17092 17481
refl 17453
law 17483
subst 17456 17452 17066 17482 17484
+ 17442 1
+ 51 17277
= 17486 17487
spec 7448 9006 7449
spec 17488 17446 17489
subst 17451 17453 17067 17485 17490
* 51 17439
* 231 17439
+ 17492 17493
* 51 17442
* 5733 17442
+ 17495 17496
= 17497 1
+ 17439 17493
+ 17442 17496
= 17500 17486
= 17496 1
+ 1 17060
+ 17439 17503
+ 5 17075
+ 17442 17505
= 17506 1
+ 9006 17503
+ 51 17508
+ 17246 17505
+ 51 17510
= 17511 231
= 17510 1
+ 7694 17503
+ 1 17514
+ 444 17505
+ 5 17516
= 17517 8
spec 9103 17060 9109
refl 17515
law 17520
subst 17518 17514 17251 17519 17521
spec 17278 17503 17279
subst 17513 17515 17445 17522 17523
refl 17509
law 17525
subst 17512 17508 17445 17524 17526
spec 17488 17503 17489
subst 17507 17509 17446 17527 17528
* 1 17439
+ 17492 17530
* 5 17442
+ 17495 17532
= 17533 1
+ 17439 17530
+ 17442 17532
= 17536 17486
= 17532 1
+ 52 17320
+ 5924 17322
= 17540 1
+ 1 17320
+ 5 17322
= 17543 8
refl 17542
law 17545
subst 17544 17320 17060 17329 17546
+ 1 17322
= 17540 17548
refl 17539
law 17550
subst 17549 52 1 5942 17551
subst 17541 17542 17503 17547 17552
spec 5949 9006 5950
subst 17538 17539 17503 17553 17554
refl 17535
law 17556
subst 17537 17530 17503 17555 17557
+ 1 17532
= 17533 17559
= 17495 1
+ 1114 17361
+ 1114 17363
= 17563 1
+ 51 17361
+ 51 17363
= 17566 231
refl 17565
law 17568
subst 17567 17361 9006 17390 17569
= 17563 17394
refl 17562
law 17572
subst 17571 1114 51 7462 17573
subst 17564 17565 17439 17570 17574
spec 7474 9006 7480
subst 17561 17562 17439 17575 17576
refl 17531
law 17578
subst 17560 17492 17439 17577 17579
subst 17534 17535 17504 17558 17580
spec 5854 17439 9061
subst 17502 17531 17504 17581 17582
subst 17502 17504 17446 17529 17583
refl 17499
law 17585
subst 17501 17493 17446 17584 17586
+ 1 17496
= 17497 17588
refl 17494
law 17590
subst 17589 17492 17439 17577 17591
subst 17498 17499 17447 17587 17592
* 17441 1
+ 55 5852
= 17594 17595
spec 5855 231 5856
spec 17596 17439 17597
subst 17444 17494 17447 17593 17598
subst 17444 17447 17067 17491 17599
* 208 1
s 17601
* 7443 17602
* 17441 17057
= 17604 17594
= 17057 1
+ 9006 51
+ 17246 51
= 17608 1
+ 1 9079
spec 15291 7694 15293
+ 1 9124
+ 5 9126
= 17613 8
refl 17612
law 17615
subst 17614 9124 9079 9125 17616
spec 17278 51 17279
subst 17609 17612 17610 17617 17618
subst 17609 17610 17439 17611 17619
s 9006
= 1 17608
+ 9006 0
s 17623
+ 17246 0
s 17625
= 17626 208
add0 9006
law 17628
refl 17624
law 17630
subst 17627 17623 9006 17629 17631
addS 9006 0
law 17633
subst 17609 17624 17621 17632 17634
refl 17607
law 17636
subst 17622 17607 17621 17635 17637
= 17057 208
= 17056 1
* 231 1
* 5733 5
= 17642 1
+ 55 7694
+ 232 444
= 17645 9028
refl 17644
law 17647
subst 17646 55 1 5844 17648
spec 5854 1 9061
subst 17643 17644 9006 17649 17650
= 17056 64
refl 17601
law 17653
subst 17652 208 231 8420 17654
subst 17640 17641 9006 17651 17655
refl 17602
law 17657
subst 17639 17601 9006 17656 17658
subst 17606 17621 17607 17638 17659
subst 17606 17607 17439 17620 17660
refl 17603
law 17662
subst 17605 17602 17439 17661 17663
* 1 17057
= 17058 17665
s 208
= 285 1
+ 231 51
+ 5733 51
= 17670 1
+ 51 4967
+ 51 4991
= 17673 231
refl 17672
law 17675
subst 17674 4967 231 8398 17676
spec 7447 51 9014
subst 17671 17672 7443 17677 17678
s 231
= 1 17670
+ 231 0
s 17682
+ 5733 0
s 17684
= 17685 208
add0 231
law 17687
refl 17683
law 17689
subst 17686 17682 231 17688 17690
addS 231 0
law 17692
subst 17671 17683 17680 17691 17693
refl 17669
law 17695
subst 17681 17669 17680 17694 17696
= 285 208
refl 17667
law 17699
subst 17698 208 231 8420 17700
subst 17668 17680 17669 17697 17701
subst 17668 17669 7443 17679 17702
* 17667 17602
refl 17704
law 17705
subst 17666 17667 7443 17703 17706
subst 17059 17603 17440 17664 17707
subst 17059 17440 17067 17600 17708
subst 17059 17067 17069 17438 17709
subst 17054 208 5 17055 17710
mp 17048 17049 17711
intro 17712
mp 17045 1777 17713
intro 17714
gen 17715
mp 211 17039 17716
intro 17717
dne 17718
intro 17719
gen 17720
mp 452 17037 17721
intro 17722
spec 213 1 1777
mp 349 4975 1777
mp 4971 17725 4981
intro 17726
mp 207 17724 17727
intro 17728
gen 17729
mp 443 17723 17730
intro 17731
imp 430 89
all 17733
= 12515 17
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 717 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
* 208 5
spec 420 17745 1777
spec 17744 17 17746
imp 725 89
all 17748
imp 17749 89
spec 17748 1 1777
imp 12522 725
* 486 1
+ 17753 5
= 17754 613
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 9567 17759
imp 17760 89
imp 17761 9576
all 17762
= 423 620
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
imp 256 17768
imp 17769 89
= 620 258
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
imp 256 17775
imp 17776 89
imp 17770 17777
all 17778
all 17779
spec 434 127 1777
spec 17780 17 17781
spec 17763 5 17782
spec 17752 1 17783
mp 430 17784 1777
mp 265 17751 17785
intro 17786
mp 17750 1777 17787
intro 17788
gen 17789
mp 17734 17747 17790
intro 17791
dne 17792
gen 17793
gen 17794
gen 17795
mp 441 17732 17796
intro 17797
mp 429 1777 12661
intro 17799
dne 17800
mp 256 1777 17801
mp 427 1777 1777
intro 17803
intro 17804
mp 429 1777 17805
intro 17806
dne 17807
spec 565 1 1777
= 469 1
= 1 12674
subst 17811 423 142 1777 12684
subst 17810 423 258 12685 17812
mp 259 17809 17813
intro 17814
mp 567 1777 17815
intro 17816
gen 17817
mp 426 17808 17818
intro 17819
dne 17820
mp 262 17802 17821
intro 17822
intro 17823
gen 17824
gen 17825
gen 17826
gen 17827
mp 435 17798 17828
intro 17829
= 409 183
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 407 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 419 17840
all 17841
+ 1355 5
= 17843 0
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 7145 17848
imp 17849 89
imp 17850 89
all 17851
imp 17852 89
ind 419
+ 58 0
= 17855 0
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 340 17860
imp 17861 89
spec 17851 0 1777
mp 340 1777 16311
* 208 0
+ 17865 0
= 17866 0
spec 17857 0 1777
* 6 0
+ 17869 0
= 17870 1
mul0 208
law 17872
add0 17865
law 17874
subst 17871 17865 0 17873 17875
mp 17867 17868 17876
intro 17877
mp 17859 17864 17878
intro 17879
mp 17862 17863 17880
intro 17881
mp 17853 17854 17882
+ 672 5
= 17884 403
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 15430 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
mp 413 1777 1777
intro 17895
intro 17896
mp 415 1777 17897
intro 17898
dne 17899
+ 6133 5
= 17901 662
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 15516 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
= 6 403
imp 17912 89
= 8846 662
imp 17914 89
all 17915
imp 17916 89
+ 672 183
= 17918 403
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 17917 17923
imp 17924 89
spec 17909 6 1777
imp 3469 89
imp 17927 8940
imp 3460 17928
spec 225 6 1777
spec 17929 403 17930
mp 11893 17931 1777
mp 17913 17932 1777
mp 17917 1777 17933
+ 408 6
= 17935 183
spec 17920 1 1777
+ 669 183
= 17938 1
s 409
s 12706
= 17941 208
refl 17940
law 17943
subst 17942 409 17 1777 17944
addS 408 5
law 17946
subst 17939 17940 183 17945 17947
mp 17936 17937 17948
intro 17949
mp 17922 17934 17950
intro 17951
mp 17925 17926 17952
intro 17953
mp 17911 1777 17954
intro 17955
+ 672 0
= 17957 403
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 6819 17962
imp 17963 89
spec 17909 0 1777
spec 340 127 1777
mp 6819 1777 17966
* 403 208
+ 17968 0
= 17969 183
spec 17959 208 1777
+ 13136 0
= 17972 1
+ 408 403
= 12983 1
+ 64 1
+ 64 183
= 17976 17977
= 1 662
subst 3368 6 403 1777 4161
refl 403
law 17981
subst 17979 403 6 17980 17982
+ 58 6
refl 17984
law 17985
subst 17978 6 403 17983 17986
subst 17975 17935 183 17948 17987
mulS 403 1
law 17989
add0 17968
law 17991
subst 17973 17968 17974 17990 17992
subst 17973 17974 183 17988 17993
mp 17970 17971 17994
intro 17995
mp 17961 17967 17996
intro 17997
mp 17964 17965 17998
intro 17999
mp 17911 1777 18000
intro 18001
mp 17913 17956 18002
intro 18003
dne 18004
mp 17911 1777 18005
intro 18006
gen 18007
mp 412 17900 18008
intro 18009
dne 18010
intro 18011
mp 415 1777 12874
intro 18013
dne 18014
mp 407 18012 18015
mp 17894 1777 18016
intro 18017
gen 18018
mp 418 1777 18019
intro 18020
dne 18021
intro 18022
gen 18023
mp 17842 17883 18024
gen 18025
mp 421 17830 18026
intro 18027
imp 2218 388
imp 349 18029
all 18030
imp 18031 392
imp 18032 89
imp 18033 89
imp 349 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 400 18039
all 18040
imp 1385 388
imp 349 18042
all 18043
imp 18044 215
imp 18045 89
imp 18046 89
imp 349 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
ind 400
= 59 183
imp 18054 89
all 18055
imp 18056 89
imp 1385 18057
imp 349 18058
all 18059
imp 117 89
imp 18060 18061
imp 18062 89
imp 18063 89
imp 340 18064
imp 18065 89
spec 18050 208 1777
= 231 0
imp 18068 89
all 18069
imp 18070 89
spec 196 0 1777
spec 5049 1 5050
spec 5048 0 18073
mp 349 18074 1777
mp 1385 18075 1777
mp 18071 18072 18076
intro 18077
dne 18078
intro 18079
intro 18080
gen 18081
mp 18060 1777 18082
mp 117 18083 12497
intro 18084
mp 18063 17864 18085
intro 18086
mp 18066 18067 18087
intro 18088
mp 18052 18053 18089
imp 2258 388
imp 349 18091
all 18092
imp 18093 8023
imp 18094 89
imp 18095 89
imp 349 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
* 5 183
= 231 18102
imp 18103 89
all 18104
imp 18105 89
* 17 403
= 59 18107
imp 18108 89
all 18109
imp 18110 89
imp 2218 18111
imp 349 18112
all 18113
= 128 18102
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18114 18119
imp 18120 89
imp 18121 89
imp 18106 18122
imp 18123 89
spec 18099 9071 1777
= 231 183
imp 18126 89
all 18127
imp 18128 89
spec 356 1 1777
spec 355 6 18130
mp 349 18131 1777
spec 340 5 1777
mp 18129 18132 18133
mp 18106 1777 18134
imp 3368 89
= 70 163
imp 18137 89
all 18138
imp 18139 89
imp 5017 18140
spec 369 1 1777
spec 368 5 18142
spec 18141 183 18143
imp 468 275
imp 349 18145
spec 18146 1 1777
mp 349 18147 1777
spec 371 17 15638
spec 224 183 9276
mp 2218 18150 1777
mp 18136 18151 1777
mp 407 18149 18152
mp 384 18148 18153
mp 388 18144 18154
mp 18111 1777 18155
intro 18156
= 64 18102
spec 18109 5 1777
= 5779 18107
subst 1046 1 183 1777 3448
* 1 403
= 408 18162
spec 66 183 1777
spec 18163 5 18164
subst 18160 183 1 18161 18165
mp 18158 18159 18166
intro 18167
mp 18111 1777 18168
intro 18169
mp 18136 18157 18170
intro 18171
dne 18172
intro 18173
intro 18174
gen 18175
mp 18114 1777 18176
= 8 18102
imp 18178 89
all 18179
imp 18180 89
spec 2960 9071 2961
mp 136 18182 1777
spec 379 1 1777
spec 378 6 18184
mp 18129 18185 18133
mp 18181 18183 18186
mp 18118 18177 18187
intro 18188
mp 18121 18135 18189
intro 18190
mp 18124 18125 18191
intro 18192
intro 18193
mp 136 1777 1777
intro 18195
intro 18196
mp 393 1777 18197
intro 18198
dne 18199
mp 136 18194 18200
intro 18201
mp 391 1777 1777
intro 18203
intro 18204
mp 393 1777 18205
intro 18206
dne 18207
mp 391 18202 18208
intro 18209
mp 394 1777 1777
intro 18211
intro 18212
mp 396 1777 18213
intro 18214
dne 18215
mp 394 18210 18216
intro 18217
mp 396 1777 11855
intro 18219
dne 18220
mp 349 18218 18221
intro 18222
mp 397 18223 1777
mp 18101 1777 18224
intro 18225
gen 18226
mp 399 1777 18227
intro 18228
dne 18229
intro 18230
gen 18231
mp 18041 18090 18232
gen 18233
mp 402 18028 18234
intro 18235
+ 13891 1
= 18237 69
imp 18238 89
all 18239
imp 18240 89
= 25 13891
imp 18242 89
all 18243
imp 18244 89
= 128 14677
imp 18246 89
all 18247
imp 18248 89
+ 14677 1
= 18250 5
imp 18251 89
all 18252
imp 18253 89
imp 18254 136
imp 18249 18255
spec 3463 5924 3464
spec 18256 59 18257
= 5 5924
spec 2843 5924 2844
= 1 13891
refl 5924
law 18262
subst 18261 5924 5 7898 18263
mp 18259 18260 18264
mp 18245 18258 18265
= 18250 163
imp 18267 89
all 18268
imp 18269 89
imp 349 18270
imp 8091 18271
= 162 6292
imp 18273 89
all 18274
imp 18275 89
imp 123 18276
imp 8095 18277
all 18278
spec 8017 5 8018
spec 18279 51 18280
spec 18272 1 18281
mp 7984 18282 8029
mp 349 18283 1777
mp 18241 18266 18284
intro 18285
gen 18286
gen 18287
mp 380 18236 18288
intro 18289
+ 4957 1
= 18291 4991
imp 18292 89
all 18293
imp 18294 89
= 5883 18
imp 18296 89
all 18297
imp 18298 89
imp 18299 2958
all 18300
spec 181 5 1777
spec 18301 1 18302
spec 179 51 18303
= 184 4991
imp 18305 89
all 18306
imp 18307 89
= 18291 183
imp 18309 89
all 18310
imp 18311 89
+ 3309 1
= 18313 403
imp 18314 89
all 18315
imp 18316 89
= 18313 5
imp 18318 89
all 18319
imp 18320 89
imp 3460 18321
imp 18317 18322
+ 3236 1
= 18324 17
imp 18325 89
all 18326
imp 18327 89
= 18324 5
imp 18329 89
all 18330
imp 18331 89
imp 123 18332
imp 18328 18333
all 18334
spec 140 4991 1777
spec 18335 6 18336
spec 18323 4967 18337
= 4991 6
imp 5751 18321
spec 125 4991 1777
spec 18340 6 18341
subst 3368 6 5733 5767 4161
subst 5751 5733 6 18343 5749
mp 18339 18342 18344
mp 18312 18338 18345
= 7 4991
imp 18347 89
all 18348
imp 18349 89
spec 7814 4967 7815
mp 188 18351 1777
= 208 4967
spec 8392 4967 8393
subst 8399 4967 231 8398 8411
subst 3468 231 4967 18355 8420
mp 18353 18354 18356
mp 18350 18352 18357
mp 18308 18346 18358
mp 18295 18304 18359
intro 18360
gen 18361
gen 18362
mp 373 18290 18363
intro 18364
= 5109 453
imp 18366 89
all 18367
imp 18368 89
* 127 64
= 18370 69
spec 18367 64 1777
* 142 7865
= 18373 1
* 358 5
* 6292 17
= 18376 5779
refl 18375
law 18378
subst 18377 358 17 1777 18379
= 1 18376
spec 15171 1 15172
spec 14720 5 18382
subst 18381 18375 18370 18383 18379
subst 18374 18375 69 18380 18384
mp 18371 18372 18385
intro 18386
mp 18369 1777 18387
intro 18388
gen 18389
mp 361 1777 18390
intro 18391
dne 18392
intro 18393
gen 18394
gen 18395
gen 18396
mp 370 18365 18397
intro 18398
+ 1114 1
= 18400 69
imp 18401 89
all 18402
imp 18403 89
= 18400 5
imp 18405 89
all 18406
imp 18407 89
imp 18408 349
imp 1118 18409
spec 5049 1114 5050
spec 18410 59 18411
= 51 1114
imp 6711 349
spec 125 51 1777
spec 18414 1114 18415
mp 18413 18416 9191
mp 1118 18412 18417
= 18400 163
imp 18419 89
all 18420
imp 18421 89
imp 349 18422
imp 594 18423
= 13424 6292
imp 18425 89
all 18426
imp 18427 89
imp 123 18428
imp 464 18429
all 18430
spec 13439 5 13440
spec 18431 51 18432
spec 18424 1 18433
mp 345 18434 1777
mp 349 18435 1777
mp 18404 18418 18436
intro 18437
intro 18438
gen 18439
gen 18440
mp 357 18399 18441
intro 18442
imp 112 340
spec 190 0 1777
spec 18444 1 18445
mp 112 18446 3575
gen 18447
mp 341 18443 18448
intro 18449
= 0 239
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 237 18455
imp 18456 89
= 0 295
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 293 18462
imp 18463 89
imp 284 18464
= 0 309
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
imp 308 18470
imp 18471 89
imp 304 18472
imp 18473 89
imp 18465 18474
imp 18475 89
imp 11917 18476
imp 250 18477
all 18478
all 18479
imp 18457 89
imp 18480 18481
imp 18482 89
imp 18483 89
imp 18457 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
spec 334 0 1777
* 51 0
s 18491
= 231 18492
imp 18493 89
all 18494
imp 18495 89
* 1 18492
+ 18497 0
= 0 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 18496 18503
imp 18504 89
* 183 0
s 18506
= 7 18507
imp 18508 89
all 18509
imp 18510 89
* 1 18507
+ 18512 5
= 0 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
imp 18511 18518
imp 18519 89
* 287 0
s 18521
= 286 18522
imp 18523 89
all 18524
imp 18525 89
* 1 18522
+ 18527 6
= 0 18528
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 18526 18533
imp 18534 89
imp 284 18535
= 7 18522
imp 18537 89
all 18538
imp 18539 89
+ 18527 5
= 0 18541
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
imp 18540 18546
imp 18547 89
imp 304 18548
imp 18549 89
imp 18536 18550
imp 18551 89
imp 18520 18552
imp 250 18553
all 18554
all 18555
imp 18505 89
imp 18556 18557
imp 18558 89
imp 18559 89
imp 18505 18560
imp 18561 89
spec 18487 0 1777
= 7401 18492
spec 18494 0 1777
= 1 18492
= 18492 208
mul0 51
law 18568
refl 18492
law 18570
subst 18567 18491 0 18569 18571
subst 18566 18492 51 18572 18571
subst 9187 51 18492 18573 7405
mp 18564 18565 18574
intro 18575
mp 18496 1777 18576
* 0 18492
+ 18578 0
= 0 18579
spec 18500 0 1777
= 1 18579
= 18579 1
= 18579 7421
= 18578 1
* 0 51
spec 49 51 1777
= 18578 48
refl 18578
law 18589
subst 18588 18492 51 18572 18590
subst 18585 18586 0 18587 18591
refl 18579
law 18593
subst 18584 18578 0 18592 18594
subst 18583 9172 0 9174 18595
subst 18582 18579 0 18596 18594
mp 18580 18581 18597
intro 18598
mp 18502 18577 18599
intro 18600
mp 18505 1777 18601
mp 18556 1777 10552
mp 18505 18603 18601
intro 18604
mp 18559 18602 18605
intro 18606
mp 18562 18563 18607
intro 18608
mp 18489 18490 18609
intro 18610
mp 336 18450 18611
intro 18612
spec 4522 1 4523
spec 7171 5 18614
spec 10068 1 10069
mp 123 18616 1777
mp 202 18617 1777
mp 201 18615 18618
mp 219 18619 1777
mp 8306 8307 18620
intro 18621
dne 18622
intro 18623
intro 18624
gen 18625
gen 18626
mp 230 18613 18627
intro 18628
mp 207 17724 1777
spec 1188 1 1777
+ 662 5
= 18632 1
= 1 148
refl 150
law 18635
subst 18634 150 17 1777 18636
subst 1560 17 150 18637 4075
= 18632 143
+ 51 11691
+ 127 208
+ 142 6
= 1 18642
= 18642 1
+ 142 5733
= 18645 1
+ 51 5830
= 18647 231
spec 3311 1 3312
refl 5866
law 18650
subst 18648 128 11691 18649 18651
spec 3228 1 3234
subst 18646 5866 18640 18652 18653
= 18642 143
refl 18641
law 18656
subst 18655 208 231 8420 18657
subst 18644 5865 18640 18654 18658
subst 18643 18641 18640 18659 18657
+ 3285 1
+ 3224 5
= 18662 1
+ 3224 1
= 18664 3227
spec 7448 127 7449
spec 18665 1 18666
subst 18663 5866 18640 18652 18667
= 18632 13
refl 766
law 18670
subst 18669 403 3285 3332 18671
subst 18633 18661 18640 18668 18672
subst 18633 18640 18641 18660 18673
subst 18639 208 5 17055 18674
subst 18633 150 17 18638 18675
mp 7166 18631 18676
intro 18677
mp 1190 1777 18678
intro 18679
gen 18680
mp 211 18630 18681
intro 18682
dne 18683
mp 7169 1777 18684
intro 18685
= 127 128
= 1 3316
refl 2903
law 18689
subst 18688 2903 17 2905 18690
subst 18687 0 1 4981 18691
subst 3712 25 5 1777 18692
mp 37 1777 18693
intro 18694
dne 18695
mp 7169 1777 18696
intro 18697
mp 207 18686 18698
intro 18699
dne 18700
mp 7169 1777 18701
intro 18702
gen 18703
mp 122 1777 18704
intro 18705
dne 18706
intro 18707
intro 18708
gen 18709
gen 18710
mp 226 18629 18711
intro 18712
imp 1122 2254
all 18714
imp 221 18715
all 18716
imp 112 89
imp 18718 1385
all 18719
ind 221
mp 112 1777 3575
intro 18722
dne 18723
intro 18724
gen 18725
mp 18720 18721 18726
= 25 403
imp 18728 89
all 18729
imp 18730 89
spec 190 1 1777
spec 189 17 18732
spec 8024 1 1777
imp 736 2226
spec 190 17 1777
spec 18735 1 18736
mp 136 18737 1777
subst 4519 208 5 17055 18738
mp 7169 1777 18739
intro 18740
mp 392 18734 18741
mp 384 18733 18742
subst 2258 208 5 17055 18743
mp 18731 1777 18744
intro 18745
gen 18746
mp 211 18630 18747
intro 18748
dne 18749
mp 2254 1777 18750
intro 18751
spec 112 6 1777
subst 2218 0 1 4981 18753
mp 2254 1777 18754
intro 18755
mp 207 18752 18756
intro 18757
dne 18758
intro 18759
gen 18760
intro 18761
gen 18762
mp 18717 18727 18763
mp 222 18713 18764
intro 18765
= 208 0
imp 18767 89
= 6 208
imp 18769 89
all 18770
imp 18771 89
imp 18768 18772
imp 213 18773
all 18774
= 0 0
imp 18776 89
= 0 208
imp 18778 89
all 18779
imp 18780 89
imp 18777 18781
ind 213
mp 18776 1777 7195
intro 18784
dne 18785
intro 18786
mp 18782 18783 18787
= 208 208
spec 18770 1 1777
refl 208
law 18791
mp 18789 18790 18792
intro 18793
intro 18794
intro 18795
gen 18796
mp 18775 18788 18797
mp 214 18766 18798
intro 18799
mp 201 18615 1777
spec 125 1 1777
spec 124 5 18802
subst 278 5 1 1777 3736
mp 1046 18803 18804
mp 219 18801 18805
mp 8306 8307 18806
intro 18807
intro 18808
gen 18809
gen 18810
mp 205 18800 18811
intro 18812
nz 1
law 18814
+ 5 208
= 18816 5752
+ 1 6
= 18818 7421
= 6 0
imp 18819 18820
+ 1 183
= 18822 13
= 183 5
imp 18823 18824
all 18825
spec 46 208 1777
spec 18826 0 18827
spec 18821 5 18828
+ 17 6
= 18830 1
= 1 2903
refl 5752
law 18833
subst 18832 5752 5 5757 18834
subst 16325 5 5752 18835 1777
+ 17 5733
= 18837 1
spec 5683 1 5689
subst 18838 7446 16322 16332 18839
= 18830 25
refl 18816
law 18842
subst 18841 208 231 8420 18843
subst 18831 15290 16322 18840 18844
subst 18831 16322 7 16343 18845
subst 18831 7 5752 18836 18846
mp 18817 18829 18847
mp 18767 18815 18848
mp 89 1777 18849
intro 18850
gen 18851
mp 194 1777 18852
intro 18853
dne 18854
intro 18855
gen 18856
mp 197 18813 18857
intro 18858
spec 7810 1 1777
+ 403 5
= 18861 208
= 1 150
refl 25
law 18864
subst 18863 25 5 1777 18865
subst 278 5 25 18866 3736
= 18861 1
+ 51 42
s 25
= 1 5669
= 5669 1
+ 42 51
= 5676 1
+ 1 5735
spec 15291 17 15293
+ 1 4957
= 5691 8
refl 18877
law 18879
subst 18878 4957 5735 16699 18880
+ 5672 1
= 18882 5685
spec 22 17 13838
spec 18883 51 18884
subst 18874 18877 18875 18881 18885
subst 18874 18875 18869 18876 18886
s 42
= 1 5676
+ 42 0
s 18890
= 5710 208
add0 42
law 18893
refl 18891
law 18895
subst 18892 18890 42 18894 18896
addS 42 0
law 18898
subst 18874 18891 18888 18897 18899
refl 18873
law 18901
subst 18889 18873 18888 18900 18902
= 5669 208
spec 11692 1 11693
refl 18870
law 18906
subst 18904 25 42 18905 18907
subst 18872 18888 18873 18903 18908
subst 18872 18873 18869 18887 18909
subst 18871 18870 18869 18910 18907
+ 3285 5
= 18912 1
= 5738 231
refl 5682
law 18915
subst 18914 25 42 18905 18916
= 18661 5866
spec 7448 17 7449
spec 18918 1 18919
subst 18913 5682 18869 18917 18920
= 18861 13
refl 184
law 18923
subst 18922 183 5735 16712 18924
subst 18868 16333 18869 18921 18925
subst 18868 18869 18870 18911 18926
subst 18862 25 5 18867 18927
mp 185 18860 18928
intro 18929
mp 7812 1777 18930
intro 18931
gen 18932
mp 122 1777 18933
intro 18934
dne 18935
intro 18936
gen 18937
gen 18938
mp 191 18859 18939
intro 18940
spec 145 1 1777
+ 128 5
= 18943 18
= 5883 128
= 5830 127
imp 18945 18946
= 11401 8
= 11400 5
imp 18948 18949
all 18950
spec 40 128 1777
spec 18951 17 18952
spec 18947 5 18953
+ 5830 17
= 18955 1
+ 1 5672
+ 148 5
= 1 18958
= 18958 1
+ 5677 5
= 18961 1
+ 5 11691
spec 32 127 14135
+ 17 5830
= 18965 25
refl 5685
law 18967
subst 18966 128 11691 18649 18968
spec 5699 1 5703
subst 18962 5685 18963 18969 18970
subst 18962 18963 18957 18964 18971
= 18958 13
refl 174
law 18974
subst 18973 150 5672 5726 18975
subst 18960 18882 18957 18972 18976
subst 18959 174 18957 18977 18975
+ 11691 5
+ 5 142
+ 18980 17
= 18981 1
+ 1 150
+ 5 148
= 18984 8
refl 18983
law 18986
subst 18985 150 5672 5726 18987
+ 18980 1
= 18989 5869
spec 22 127 13838
spec 18990 5 18991
subst 18982 18983 18957 18988 18992
= 18955 42
refl 18943
law 18995
subst 18994 128 11691 18649 18996
subst 18956 18979 18957 18993 18997
subst 18956 18957 174 18978 18998
subst 18956 174 18 1777 18999
mp 18944 18954 19000
mp 129 18942 19001
intro 19002
mp 147 1777 19003
intro 19004
gen 19005
mp 177 1777 19006
intro 19007
dne 19008
intro 19009
gen 19010
gen 19011
gen 19012
mp 182 18941 19013
intro 19014
= 8647 161
imp 19016 89
all 19017
imp 19018 89
= 8659 8489
imp 19020 89
all 19021
imp 19022 89
+ 5806 5109
+ 8489 19024
= 19025 161
spec 19021 19024 1777
+ 8560 64
+ 8508 19028
= 19029 5819
= 1 13684
refl 576
law 19032
subst 19031 576 142 1777 19033
subst 3419 142 576 19034 12677
* 13684 5
+ 8560 19036
+ 8508 19037
* 13684 1
= 19038 19039
= 1 5830
refl 128
law 19042
subst 19041 128 17 1777 19043
subst 1560 17 128 19044 4075
= 19038 1
+ 5806 14604
+ 5810 19047
+ 64 19048
* 576 128
* 13684 5830
= 1 19051
= 19051 1
+ 5 469
* 19054 11691
+ 17 613
* 19056 18980
= 19057 1
+ 64 5806
+ 5810 14604
+ 19059 19060
+ 7865 8560
* 142 613
+ 13742 19063
+ 19062 19064
= 19065 1
+ 5806 19060
+ 64 19067
+ 8560 19064
+ 7865 19069
= 19070 14514
+ 8560 13769
+ 13742 8561
= 19072 19073
spec 16755 5810 16756
spec 19074 14604 19075
refl 19068
law 19077
subst 19071 19067 19048 19076 19078
+ 19062 1
+ 7865 8561
= 19080 19081
spec 14624 5806 14625
spec 19082 19060 19083
subst 19066 19068 19049 19079 19084
* 5 11691
* 469 11691
+ 19086 19087
* 17 18980
* 613 18980
+ 19089 19090
= 19091 1
+ 19059 19087
+ 19062 19090
= 19094 19080
= 19090 1
+ 5118 8489
+ 6559 8508
= 19098 1
+ 5810 8489
+ 13742 8508
= 19101 13769
spec 14341 127 14342
refl 19100
law 19104
subst 19102 8489 14604 19103 19105
+ 1 8508
= 19098 19107
refl 19097
law 19109
subst 19108 5118 5810 14343 19110
subst 19099 19100 19060 19106 19111
* 613 8
+ 6559 5129
= 19113 19114
spec 6657 1 6658
spec 19115 127 19116
subst 19096 19097 19060 19112 19117
refl 19093
law 19119
subst 19095 19087 19060 19118 19120
+ 1 19090
= 19091 19122
= 19089 1
+ 59 5806
+ 69 8560
= 19126 8562
refl 19125
law 19128
subst 19127 59 64 7870 19129
spec 13905 1 13906
spec 72 127 19131
subst 19124 19125 19059 19130 19132
refl 19088
law 19134
subst 19123 19086 19059 19133 19135
subst 19092 19093 19061 19121 19136
* 19056 1
+ 70 5129
= 19138 19139
* 150 1
+ 358 59
= 19141 19142
all 19143
spec 80 5 1777
spec 19144 469 19145
spec 19140 11691 19146
subst 19058 19088 19061 19137 19147
subst 19058 19061 19049 19085 19148
* 19054 128
* 19056 5830
= 19151 19138
refl 19150
law 19153
subst 19152 128 11691 18649 19154
* 1 5830
= 19051 19156
spec 13991 5 13992
refl 19050
law 19159
subst 19157 576 19054 19158 19160
subst 19053 19150 19055 19155 19161
subst 19053 19055 19049 19149 19162
subst 19052 19050 19049 19163 19160
+ 5810 5806
+ 64 19165
+ 14604 19166
+ 13742 8560
+ 7865 19168
+ 19063 19169
= 19170 1
+ 14604 19165
+ 64 19172
+ 19063 19168
+ 7865 19174
= 19175 14514
= 19174 1
+ 14604 5806
+ 5810 19178
+ 19063 8560
+ 13742 19180
= 19181 13769
+ 19063 1
+ 1 19063
= 19183 19184
spec 15 14604 1777
spec 19185 5806 19186
refl 19179
law 19188
subst 19182 19178 19047 19187 19189
+ 19063 13769
+ 13742 19183
= 19191 19192
* 469 620
+ 19194 8
+ 19194 1
+ 5 19196
= 19195 19197
all 19198
spec 34 14604 1777
spec 19199 5810 19200
spec 19193 5806 19201
subst 19177 19179 19048 19190 19202
refl 19173
law 19204
subst 19176 19172 19048 19203 19205
+ 19063 14514
+ 7865 19183
= 19207 19208
spec 19199 64 19200
spec 19209 19165 19210
subst 19171 19173 19049 19206 19211
* 576 1
+ 5806 19213
+ 14604 19214
+ 19063 19037
= 19216 19183
= 19037 1
+ 64 5810
+ 5806 19219
+ 7865 13742
+ 8560 19221
= 19222 1
+ 5806 5810
+ 64 19224
+ 8560 13742
+ 7865 19226
= 19227 14514
spec 8563 5810 8564
refl 19225
law 19230
subst 19228 19224 19165 19229 19231
+ 8560 14514
= 19233 19081
spec 16755 64 16756
spec 19234 5810 19235
subst 19223 19225 19166 19232 19236
= 19037 8561
= 19036 1
* 19054 1
* 19056 5
= 19241 1
+ 59 5118
+ 69 6559
= 19244 1
+ 64 5118
+ 7865 6559
= 19247 14514
refl 19246
law 19249
subst 19248 5118 5810 14343 19250
= 19244 6624
refl 19243
law 19253
subst 19252 59 64 7870 19254
subst 19245 19246 19219 19251 19255
spec 19140 1 19146
subst 19242 19243 19219 19256 19257
= 19036 64
refl 19213
law 19260
subst 19259 576 19054 19158 19261
subst 19239 19240 19219 19258 19262
refl 19214
law 19264
subst 19238 19213 19219 19263 19265
subst 19218 19220 19166 19237 19266
refl 19215
law 19268
subst 19217 19214 19166 19267 19269
+ 1 19037
= 19038 19271
+ 8489 19214
refl 19273
law 19274
subst 19272 8489 14604 19103 19275
subst 19046 19215 19167 19270 19276
subst 19046 19167 19049 19212 19277
subst 19046 19049 19050 19164 19278
subst 19040 128 17 19045 19279
subst 19030 576 142 19035 19280
mp 19026 19027 19281
intro 19282
mp 19023 1777 19283
intro 19284
gen 19285
mp 131 1777 19286
intro 19287
dne 19288
mp 19019 1777 19289
intro 19290
gen 19291
mp 146 1777 19292
intro 19293
dne 19294
intro 19295
intro 19296
gen 19297
gen 19298
gen 19299
gen 19300
mp 173 19015 19301
intro 19302
+ 5655 1
= 19304 148
imp 19305 89
all 19306
imp 19307 89
+ 1441 1
= 19309 5655
imp 19310 89
all 19311
imp 19312 89
+ 5655 8
= 19314 148
spec 19311 8 1777
+ 1441 18
= 19317 11691
+ 13684 1
= 19317 19319
= 19317 1
+ 5 5788
+ 1 19322
+ 576 128
+ 13684 5830
= 1 19325
= 19325 1
+ 19054 11691
+ 19056 18980
= 19329 1
+ 1 5788
+ 5 19331
spec 32 5788 14135
+ 469 11691
+ 5 19334
+ 613 18980
+ 17 19336
= 19337 25
= 19336 1
+ 1 5655
+ 5 1441
= 19341 8
spec 13991 127 13992
refl 19340
law 19344
subst 19342 5655 5788 19343 19345
+ 620 8
+ 5 4496
= 19347 19348
all 19349
spec 34 469 1777
spec 19350 1 19351
spec 3301 127 19352
subst 19339 19340 19331 19346 19353
refl 19335
law 19355
subst 19338 19334 19331 19354 19356
+ 19056 1
+ 17 3299
= 19358 19359
spec 5701 469 5702
spec 19360 11691 19361
subst 19330 19335 19332 19357 19362
subst 19330 19332 19323 19333 19363
+ 19054 128
+ 19056 5830
= 19366 19358
refl 19365
law 19368
subst 19367 128 11691 18649 19369
+ 1 5830
= 19325 19371
refl 19324
law 19373
subst 19372 576 19054 19158 19374
subst 19327 19365 19328 19370 19375
subst 19327 19328 19323 19364 19376
subst 19326 19324 19323 19377 19374
+ 5788 13
+ 142 613
+ 19380 13847
= 19381 1
+ 1 19054
+ 127 19383
+ 5 19056
+ 142 19385
= 19386 1
+ 127 19054
+ 1 19388
+ 142 19056
+ 5 19390
= 19391 8
+ 142 25
= 19393 5698
spec 3232 5 3233
spec 19394 469 19395
refl 19389
law 19397
subst 19392 19388 19322 19396 19398
spec 5870 19054 14279
subst 19387 19389 19323 19399 19400
+ 469 13
+ 127 19402
+ 613 13847
+ 142 19404
= 19405 143
= 19404 1
+ 1 576
+ 5 13684
= 19409 8
refl 19408
law 19411
subst 19410 576 19054 19158 19412
spec 3301 5 19352
subst 19407 19408 19383 19413 19414
refl 19403
law 19416
subst 19406 19402 19383 19415 19417
+ 19380 1
+ 142 3299
= 19419 19420
spec 3253 469 3254
spec 19421 13 19422
subst 19382 19403 19384 19418 19423
subst 19382 19384 19323 19401 19424
+ 5788 8
+ 19380 18
= 19427 19419
refl 19426
law 19429
subst 19428 8 13 14081 19430
+ 1 18
= 19317 19432
refl 19314
law 19434
subst 19433 5655 5788 19343 19435
subst 19321 19426 19379 19431 19436
subst 19321 19379 19323 19425 19437
subst 19321 19323 19324 19378 19438
subst 19320 128 17 19045 19439
subst 19318 576 142 19035 19440
mp 19315 19316 19441
intro 19442
mp 19313 1777 19443
intro 19444
gen 19445
mp 131 1777 19446
intro 19447
dne 19448
mp 19308 1777 19449
intro 19450
gen 19451
mp 146 1777 19452
intro 19453
dne 19454
intro 19455
intro 19456
gen 19457
gen 19458
gen 19459
gen 19460
mp 160 19303 19461
intro 19462
= 5868 17
spec 8007 8 1777
+ 469 18
= 19466 1
= 19466 13
= 1 11400
subst 19469 5830 127 1777 11526
refl 127
law 19471
subst 3361 127 5830 19470 19472
+ 1 18980
+ 11400 5
= 1 19475
= 19475 1
+ 11688 5
= 19478 1
+ 5 3310
spec 32 142 14135
+ 17 576
= 19482 25
spec 3242 1 3243
refl 5869
law 19485
subst 19483 143 3310 19484 19486
+ 11688 1
+ 17 1786
= 19488 19489
spec 5701 142 5702
spec 19490 1 19491
subst 19479 5869 19480 19487 19492
subst 19479 19480 19474 19481 19493
= 19475 13
spec 3242 5 3243
refl 5883
law 19497
subst 19495 5830 18980 19496 19498
subst 19477 18989 19474 19494 19499
subst 19476 5883 19474 19500 19498
+ 142 13
+ 469 13847
= 19503 1
+ 5 11400
= 19505 8
refl 19371
law 19507
subst 19506 5830 18980 19496 19508
spec 3302 1 3303
spec 3231 5 19510
subst 19504 19371 19474 19509 19511
= 19466 1786
refl 5868
law 19514
subst 19513 8 13 14081 19515
subst 19467 19502 19474 19512 19516
subst 19467 19474 5883 19501 19517
subst 19468 5830 127 19473 19518
subst 19467 128 17 19045 19519
mp 19464 19465 19520
intro 19521
mp 8009 1777 19522
intro 19523
gen 19524
mp 131 1777 19525
intro 19526
dne 19527
mp 2958 1777 19528
intro 19529
gen 19530
mp 131 1777 19531
intro 19532
dne 19533
intro 19534
intro 19535
gen 19536
gen 19537
gen 19538
mp 141 19463 19539
intro 19540
= 5752 1
spec 121 0 1777
= 2903 1
subst 19544 5 1 1777 5757
mp 19542 19543 19545
intro 19546
intro 19547
gen 19548
gen 19549
mp 126 19541 19550
intro 19551
= 4967 208
spec 115 51 1777
subst 1634 208 231 8420 18792
subst 4992 231 208 19555 8398
mp 19553 19554 19556
intro 19557
gen 19558
mp 118 19552 19559
intro 19560
spec 110 1 1777
spec 3 1 1777
mp 3 19562 19563
intro 19564
gen 19565
mp 113 19561 19566
intro 19567
= 7421 1
spec 105 0 1777
mp 19569 19570 8403
intro 19571
gen 19572
mp 108 19568 19573
intro 19574
* 1 0
= 19576 0
spec 100 0 1777
mul0 1
law 19579
mp 19577 19578 19580
intro 19581
gen 19582
mp 103 19575 19583
intro 19584
spec 95 1 1777
mp 56 19586 5844
intro 19587
gen 19588
mp 98 19585 19589
intro 19590
spec 90 51 1777
mp 53 19592 5942
intro 19593
gen 19594
mp 93 19591 19595
intro 19596
* 69 208
* 5 208
* 17 19599
= 19598 19600
imp 84 19601
all 19602
* 59 0
* 5 19576
= 19604 19605
ind 84
* 69 0
= 19608 1
* 5 0
= 9366 70
= 1 19610
refl 19576
law 19613
subst 19612 19576 0 19580 19614
refl 19610
law 19616
subst 19611 0 19576 19615 19617
= 1 9366
mul0 5
law 19620
subst 19619 19610 0 19621 19617
subst 4971 19610 19605 19618 19622
mul0 59
law 19624
subst 19609 0 19605 19623 19625
mp 19606 19607 19626
* 453 6
= 19628 1
+ 82 69
* 453 5
+ 19631 453
= 19632 1
+ 83 69
+ 16979 453
= 19635 1
+ 59 5
* 17 19637
+ 69 17
* 127 19639
= 19640 358
* 17 6
= 1 19642
mulS 5 1
law 19644
refl 19599
law 19646
subst 19643 19599 19637 19645 19647
refl 19638
law 19649
subst 19641 19637 19599 19648 19650
= 1 19640
+ 69 1
* 127 19653
+ 16979 358
= 19654 19655
spec 14690 59 14691
spec 19656 5 19657
subst 19652 19638 19634 19658 19650
subst 19636 19638 19600 19651 19659
= 19632 16131
refl 19630
law 19662
subst 19661 82 83 1777 19663
subst 19633 19634 19600 19660 19664
mulS 69 1
law 19666
subst 19629 19630 19600 19665 19667
intro 19668
gen 19669
mp 19603 19627 19670
gen 19671
gen 19672
mp 87 19597 19673
intro 19674
* 2953 5
= 19676 1
* 1 18
* 5 2953
= 19679 1
+ 5779 64
+ 5806 7865
= 19682 1
+ 70 64
+ 163 7865
= 19685 9329
spec 66 1 1777
spec 65 5 19687
refl 19684
law 19689
subst 19686 64 59 19688 19690
+ 1 7865
= 19682 19692
spec 65 17 19687
refl 19681
law 19695
subst 19693 5779 70 19694 19696
subst 19683 19684 77 19691 19697
spec 5933 5 5935
subst 19680 19681 77 19698 19699
* 2953 1
* 1 2953
= 19701 19702
spec 66 18 1777
spec 19703 1 19704
subst 19677 19678 77 19700 19705
gen 19706
gen 19707
gen 19708
mp 81 19675 19709
intro 19710
* 17 18816
* 17 208
+ 69 19713
= 19712 19714
imp 72 19715
all 19716
* 5 7421
+ 59 19610
= 19718 19719
ind 72
* 17 5752
= 19722 1
= 69 1
+ 59 0
+ 69 0
= 19726 19653
refl 19725
law 19728
subst 19727 0 19610 19622 19729
= 1 19726
add0 59
law 19732
subst 19731 19725 59 19733 19729
subst 19724 19725 19719 19730 19734
= 19722 70
refl 19718
law 19737
subst 19736 7421 1 8403 19738
subst 19723 59 19719 19735 19739
mp 19720 19721 19740
* 127 18830
= 19742 1
* 17 9
s 18
* 127 19745
= 19746 1
+ 68 17
* 127 18
+ 19749 127
= 19750 1
+ 71 17
+ 453 163
+ 19753 127
= 19754 1
+ 70 17
+ 69 19756
+ 163 127
+ 453 19758
= 19759 7940
* 127 6
= 1 19761
mulS 17 1
law 19763
refl 19713
law 19765
subst 19762 19713 19756 19764 19766
refl 19757
law 19768
subst 19760 19756 19713 19767 19769
+ 19753 1
+ 453 9329
= 19771 19772
+ 7949 5
+ 19774 1
+ 7949 8
= 19775 19776
all 19777
spec 23 69 1777
spec 19778 70 19779
spec 19773 17 19780
subst 19755 19757 19714 19770 19781
= 19750 11691
refl 19748
law 19784
subst 19783 68 71 1777 19785
subst 19751 19752 19714 19782 19786
mulS 17 8
law 19788
subst 19747 19748 19714 19787 19789
= 19742 358
addS 5 1
law 19792
refl 19712
law 19794
subst 19791 18816 9 19793 19795
subst 19743 19744 19714 19790 19796
intro 19797
gen 19798
mp 19717 19741 19799
gen 19800
gen 19801
mp 75 19711 19802
intro 19803
= 19599 17745
imp 65 19805
all 19806
= 19576 48
ind 65
= 19610 1
subst 9402 48 0 9400 9404
subst 19810 0 48 19811 19580
mp 19808 19809 19812
= 19642 1
= 19639 1
+ 64 5
= 1 10078
spec 62 1 1777
spec 61 5 19818
refl 17745
law 19820
subst 19817 17745 19816 19819 19821
= 19639 42
refl 19637
law 19824
subst 19823 59 64 1777 19825
subst 19815 19816 17745 19822 19826
subst 19814 19637 17745 19827 19645
intro 19828
gen 19829
mp 19807 19813 19830
gen 19831
mp 67 19804 19832
intro 19833
* 6 208
+ 19599 208
= 19835 19836
imp 61 19837
all 19838
+ 19576 0
= 17865 19840
ind 61
= 17869 1
+ 19610 0
= 1 19844
add0 19576
law 19846
refl 19840
law 19848
subst 19845 19840 19576 19847 19849
subst 4971 19576 19840 19850 19615
subst 19843 0 19840 19851 17873
mp 19841 19842 19852
* 183 6
= 19854 1
+ 960 183
= 19856 1
+ 60 6
+ 69 5
+ 19859 183
= 19860 1
+ 60 5
s 19862
+ 19859 17
s 19864
= 19865 1
+ 19637 1
s 19867
+ 19639 5
s 19869
= 19870 1
+ 19637 208
+ 19639 6
= 19873 18818
refl 19872
law 19875
subst 19874 19637 19599 19648 19876
= 1 19873
addS 19637 1
law 19879
subst 19878 19872 19868 19880 19876
subst 19871 19872 19836 19877 19881
= 19865 208
+ 19859 1
+ 19653 5
= 19884 19885
+ 546 1
+ 7940 5
= 19887 19888
all 19889
spec 29 59 1777
spec 19890 1 19891
spec 19886 5 19892
refl 19863
law 19894
subst 19883 19862 19867 19893 19895
subst 19866 19868 19836 19882 19896
addS 60 5
law 19898
subst 19861 19863 19836 19897 19899
= 19856 18822
subst 19901 58 60 1777 17986
subst 19857 19858 19836 19900 19902
mulS 6 1
law 19904
subst 19855 17984 19836 19903 19905
intro 19906
gen 19907
mp 19839 19853 19908
gen 19909
mp 63 19834 19910
intro 19911
* 51 208
= 19913 208
imp 56 19914
all 19915
= 18491 0
ind 56
mp 19917 19918 18569
* 51 6
= 19920 1
+ 55 51
+ 232 51
= 19923 1
+ 55 0
s 19925
+ 232 0
s 19927
= 19928 1
subst 8413 55 1 1777 8415
= 19928 208
add0 55
law 19932
refl 19926
law 19934
subst 19931 19925 55 19933 19935
subst 19929 8388 208 19930 19936
addS 55 0
law 19938
subst 19924 19926 208 19937 19939
mulS 51 1
law 19941
subst 19921 19922 208 19940 19942
intro 19943
gen 19944
mp 19916 19919 19945
mp 57 19912 19946
intro 19947
= 5924 1
+ 19576 1
+ 19610 5
= 19951 1
= 19951 13
refl 19950
law 19954
subst 19953 19576 0 19580 19955
subst 19952 2 1 19563 19956
mulS 1 0
law 19958
subst 19949 19950 1 19957 19959
gen 19960
mp 54 19948 19961
intro 19962
* 0 208
= 19964 0
imp 49 19965
all 19966
= 1108 0
ind 49
mp 19968 19969 9177
* 0 6
= 19971 1
+ 48 0
+ 9401 0
= 19974 1
add0 48
law 19976
subst 19975 48 0 1777 19977
mulS 0 1
law 19979
subst 19972 19973 0 19978 19980
intro 19981
gen 19982
mp 19967 19970 19983
mp 50 19963 19984
intro 19985
= 128 25
imp 19987 4065
= 143 8
= 142 5
imp 19989 19990
all 19991
spec 40 17 1777
spec 19992 5 19993
spec 19988 1 19994
= 150 1
= 5672 1
spec 14 5 8397
subst 19997 13 8 19998 1777
subst 19996 42 8 19999 18905
mp 36 19995 20000
intro 20001
gen 20002
gen 20003
gen 20004
mp 47 19986 20005
intro 20006
+ 17 208
= 20008 18816
imp 20009 37
imp 38 20010
all 20011
= 5752 7421
imp 20013 119
ind 38
subst 19544 7421 1 8403 1777
subst 2842 5752 1 20016 18835
intro 20017
mp 20014 20015 20018
= 18870 9
inj 25 8
law 20021
= 5668 1
subst 20023 18816 9 19793 1777
= 1 5668
addS 17 1
law 20026
refl 20008
law 20028
subst 20025 20008 18870 20027 20029
subst 18872 20008 9 20024 20030
mp 20020 20022 20031
mp 36 1777 20032
intro 20033
intro 20034
gen 20035
mp 20012 20019 20036
gen 20037
gen 20038
mp 41 20007 20039
intro 20040
+ 127 18
= 20042 1
+ 2953 5
= 20044 1
+ 13847 1
+ 6421 1
= 20047 14541
spec 5701 17 5702
spec 20048 1 20049
= 20044 13
spec 11692 5 11693
refl 19
law 20053
subst 20051 18 13847 20052 20054
subst 20045 20046 31 20050 20055
= 1 20044
+ 2953 1
= 20058 14540
spec 5885 5 5886
spec 20059 1 20060
subst 20057 19 20 20061 20054
subst 20043 19 31 20056 20062
gen 20063
gen 20064
gen 20065
mp 35 20041 20066
intro 20067
+ 17 13
+ 150 17
= 1 20070
spec 5885 1 5886
spec 5700 5 20072
refl 26
law 20074
subst 20071 26 20069 20073 20075
= 20042 128
refl 20
law 20078
subst 20077 8 13 14081 20079
subst 20043 20069 26 20076 20080
subst 20045 20 26 20081 20061
gen 20082
gen 20083
gen 20084
mp 30 20068 20085
intro 20086
+ 18 208
+ 17 18816
= 20088 20089
imp 21 20090
all 20091
+ 8 0
+ 5 7421
= 20093 20094
ind 21
+ 18 0
= 20097 1
= 18 25
= 1 5752
refl 7421
law 20101
subst 20100 7421 1 8403 20102
refl 8
law 20104
subst 20099 1 7421 20103 20105
add0 8
law 20107
subst 20098 8 20094 20106 20108
mp 20095 20096 20109
+ 2953 6
= 20111 1
s 19
s 20044
= 20114 1
s 20
s 20042
= 20117 1
+ 17 9
+ 127 19745
= 20120 128
= 1 18830
subst 20122 18816 9 19793 18843
refl 20119
law 20124
subst 20121 9 18816 20123 20125
= 1 20120
addS 17 8
law 20128
subst 20127 20119 20116 20129 20125
subst 20118 20119 20089 20126 20130
= 20114 208
refl 20113
law 20133
subst 20132 19 20 1777 20134
subst 20115 20116 20089 20131 20135
addS 18 1
law 20137
subst 20112 20113 20089 20136 20138
intro 20139
gen 20140
mp 20092 20110 20141
gen 20142
gen 20143
mp 24 20087 20144
intro 20145
= 18816 16317
imp 14 20147
all 20148
= 7421 2
ind 14
= 1 6365
refl 2
law 20153
subst 20152 2 1 19563 20154
subst 19542 1 2 20155 8403
mp 20150 20151 20156
= 19745 1
s 13
= 1 16320
spec 11 1 1777
spec 10 5 20161
subst 20160 16317 20159 20162 16348
= 19745 208
refl 9
law 20165
subst 20164 8 13 1777 20166
subst 20158 20159 16317 20163 20167
subst 18831 9 16317 20168 19793
intro 20169
gen 20170
mp 20149 20157 20171
gen 20172
mp 16 20146 20173
intro 20174
+ 6 208
s 18816
= 20176 20177
imp 10 20178
all 20179
+ 208 0
= 20181 8400
ind 10
+ 6 0
= 20184 1
subst 18769 1 7421 20103 18792
add0 208
law 20187
subst 20185 208 8400 20186 20188
mp 20182 20183 20189
+ 183 6
= 20191 1
s 7
s 16323
= 20194 1
s 9
s 19745
= 20197 208
refl 20196
law 20199
subst 20198 9 18816 20123 20200
= 20194 208
refl 20193
law 20203
subst 20202 7 9 1777 20204
subst 20195 20196 20177 20201 20205
addS 6 1
law 20207
subst 20192 20193 20177 20206 20208
intro 20209
gen 20210
mp 20180 20190 20211
gen 20212
mp 12 20175 20213
intro 20214
+ 0 208
= 20216 208
imp 3 20217
all 20218
= 9172 0
ind 3
mp 20220 20221 9174
+ 0 6
= 20223 1
s 2
s 6365
= 20226 208
refl 20225
law 20228
subst 20227 2 1 1777 20229
addS 0 1
law 20231
subst 20224 20225 208 20230 20232
intro 20233
gen 20234
mp 20219 20222 20235
mp 4 20215 20236"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False))))) → False)) → False)) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n2)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 + n4) = n3)))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n2)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 + n4) = n3)))))))))) :=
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
