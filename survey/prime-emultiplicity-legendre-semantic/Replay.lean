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
* 23 5
s 108
+ 109 3
= 110 55
imp 111 9
all 112
imp 113 9
+ 60 108
= 39 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 114 120
imp 121 9
imp 48 122
imp 29 123
all 124
all 125
imp 126 91
imp 127 9
imp 128 9
imp 22 129
imp 130 9
imp 131 9
all 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
all 140
* 23 49
s 142
= 31 143
imp 144 9
all 145
imp 146 9
v n8
* 3 143
+ 149 5
= 148 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 147 155
imp 156 9
imp 157 48
imp 29 158
all 159
all 160
imp 161 9
imp 90 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 167 9
all 168
imp 169 9
all 170
all 171
all 172
all 173
v n9
= 4 175
imp 176 9
all 177
imp 178 9
* 5 3
v n10
= 180 181
imp 182 9
all 183
imp 184 9
= 3 1
imp 186 9
= 3 175
imp 187 188
imp 185 189
all 190
imp 191 9
imp 179 192
imp 193 9
v n13
= 24 195
imp 196 9
all 197
imp 198 9
imp 199 123
all 200
all 201
v n11
s 203
* 204 5
s 205
= 74 206
imp 207 9
all 208
imp 209 9
* 3 206
+ 211 32
= 13 212
imp 213 9
all 214
imp 215 9
imp 216 9
imp 210 217
imp 218 9
imp 219 9
imp 202 220
imp 221 9
imp 222 9
imp 22 223
imp 224 9
imp 225 9
all 226
imp 227 9
imp 228 9
all 229
imp 230 9
= 4 181
imp 232 9
all 233
imp 234 9
= 180 203
imp 236 9
all 237
imp 238 9
= 3 181
imp 187 240
imp 239 241
all 242
imp 243 9
imp 235 244
imp 245 9
+ 203 3
= 247 1
imp 248 9
all 249
imp 250 9
= 49 0
imp 251 252
= 5 0
imp 254 252
v n16
* 5 256
s 257
+ 258 3
= 259 55
imp 260 9
all 261
imp 262 9
+ 60 257
= 39 264
imp 265 9
all 266
imp 267 9
imp 268 9
imp 263 269
imp 270 9
imp 48 271
imp 199 272
all 273
all 274
imp 275 220
imp 276 9
imp 277 9
imp 22 278
imp 279 9
imp 280 9
all 281
imp 282 9
imp 283 9
all 284
imp 285 9
* 3 5
= 287 13
imp 288 9
imp 286 289
imp 290 9
imp 291 9
all 292
imp 293 9
= 4 203
imp 295 9
all 296
imp 297 9
imp 254 9
* 203 3
= 300 5
imp 301 9
all 302
imp 303 9
imp 304 9
imp 299 305
imp 298 306
imp 307 9
imp 294 308
imp 309 9
imp 310 9
imp 255 311
imp 312 9
imp 313 9
imp 253 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 246 319
imp 246 9
= 25 0
imp 321 322
imp 323 9
imp 320 324
imp 325 9
imp 326 9
imp 231 327
imp 328 9
imp 329 9
all 330
imp 331 9
s 148
+ 333 3
* 1 32
s 335
= 334 336
imp 337 9
all 338
imp 339 9
* 3 336
+ 341 148
= 39 342
imp 343 9
all 344
imp 345 9
imp 346 9
imp 340 347
imp 348 9
+ 1 3
= 350 7
imp 351 9
all 352
imp 353 9
+ 14 0
= 13 355
imp 356 9
all 357
imp 358 9
imp 359 9
imp 354 360
imp 361 9
s 49
* 363 32
s 364
= 350 365
imp 366 9
all 367
imp 368 9
* 3 365
+ 370 0
= 39 371
imp 372 9
all 373
imp 374 9
imp 375 9
imp 369 376
imp 377 9
v n5
s 379
+ 380 3
* 363 5
s 382
= 381 383
imp 384 9
all 385
imp 386 9
* 3 383
+ 388 379
= 13 389
imp 390 9
all 391
imp 392 9
imp 393 9
imp 387 394
imp 395 9
v n12
= 381 397
imp 398 9
all 399
imp 400 9
+ 75 3
* 380 148
s 403
= 402 404
imp 405 9
all 406
imp 407 9
* 3 404
+ 409 39
= 175 410
imp 411 9
all 412
imp 413 9
imp 414 9
imp 408 415
imp 416 9
s 380
* 418 148
s 419
= 74 420
imp 421 9
all 422
imp 423 9
* 3 420
+ 425 32
= 175 426
imp 427 9
all 428
imp 429 9
imp 430 9
imp 424 431
imp 432 9
* 380 25
s 434
= 24 435
imp 436 9
all 437
imp 438 9
* 3 435
+ 440 13
= 49 441
imp 442 9
all 443
imp 444 9
imp 445 9
imp 439 446
imp 447 9
* 418 25
s 449
= 31 450
imp 451 9
all 452
imp 453 9
* 3 450
+ 455 5
= 49 456
imp 457 9
all 458
imp 459 9
imp 460 9
imp 454 461
imp 462 9
= 195 0
= 13 0
imp 464 465
v n14
= 350 467
imp 468 9
all 469
imp 470 9
v n15
= 31 472
imp 473 9
all 474
imp 475 9
* 467 32
+ 477 3
= 478 39
imp 479 9
imp 476 480
imp 481 9
imp 482 9
all 483
imp 484 9
imp 471 485
imp 486 9
imp 466 487
imp 488 9
+ 5 13
= 3 490
imp 491 9
imp 489 492
imp 493 9
imp 463 494
imp 448 495
imp 433 496
imp 417 497
imp 401 498
all 499
all 500
all 501
all 502
all 503
= 379 39
imp 504 505
imp 396 506
imp 378 507
imp 362 508
imp 349 509
imp 332 510
imp 194 511
all 512
all 513
all 514
all 515
all 516
all 517
all 518
all 519
all 520
imp 521 9
imp 174 522
imp 523 9
imp 524 9
imp 141 525
imp 526 9
imp 527 9
imp 107 528
imp 529 9"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
* 183 5
s 924
+ 925 1
= 926 288
imp 927 89
all 928
imp 929 89
+ 293 924
= 142 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 281 938
imp 266 939
all 940
all 941
imp 942 306
imp 943 89
imp 944 89
imp 262 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 770 939
all 954
all 955
imp 956 864
imp 957 89
imp 958 89
imp 262 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 880 939
all 968
all 969
* 648 127
s 971
+ 972 1
= 973 889
imp 974 89
all 975
imp 976 89
+ 894 971
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 970 986
imp 987 89
imp 988 89
imp 262 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 967 997
all 998
all 999
imp 967 89
all 1001
imp 1002 89
all 1003
= 70 5
imp 1005 89
all 1006
imp 1007 89
= 341 5
imp 1009 89
all 1010
imp 1011 89
imp 1008 1012
imp 345 1013
all 1014
all 1015
all 1016
* 5 599
s 1018
+ 1019 1
= 1020 288
imp 1021 89
all 1022
imp 1023 89
+ 293 1018
= 142 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 281 1032
imp 266 1033
all 1034
all 1035
= 752 249
imp 1037 89
all 1038
imp 1039 89
+ 254 127
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1036 1049
imp 1050 89
imp 1051 89
imp 262 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
= 1 51
imp 1060 1061
all 1062
all 1063
= 752 889
imp 1065 89
all 1066
imp 1067 89
+ 894 127
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 883 1077
imp 1078 89
imp 1079 89
imp 262 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
= 184 606
imp 1089 89
all 1090
imp 1091 89
* 5 777
s 1093
+ 1094 1
= 1095 288
imp 1096 89
all 1097
imp 1098 89
+ 293 1093
= 142 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 281 1107
imp 1092 1108
all 1109
all 1110
* 650 5
s 1112
= 752 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1111 1127
imp 1128 89
imp 1129 89
imp 262 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
* 1 127
= 5 1139
imp 1140 89
imp 1138 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1088 1146
all 1147
all 1148
all 1149
= 649 1113
imp 1151 89
all 1152
imp 1153 89
+ 1118 142
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
imp 1162 89
imp 1111 1163
imp 1164 89
imp 1165 89
imp 262 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1138 119
imp 1174 1175
all 1176
all 1177
all 1178
all 1179
* 5 810
s 1181
+ 1182 1
= 1183 288
imp 1184 89
all 1185
imp 1186 89
+ 293 1181
= 142 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 281 1195
imp 770 1196
all 1197
all 1198
imp 1199 864
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
+ 777 599
= 184 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 1196
all 1216
all 1217
* 282 127
s 1219
+ 1220 1
+ 599 142
s 1222
* 1223 5
s 1224
= 1221 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 1219
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1218 1239
imp 1240 89
imp 1241 89
imp 262 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1210 1250
all 1251
all 1252
imp 875 1253
all 1254
all 1255
all 1256
= 184 777
imp 1258 89
all 1259
imp 1260 89
imp 1261 1196
all 1262
all 1263
* 876 5
s 1265
= 649 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 142
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1264 1280
imp 1281 89
imp 1282 89
imp 262 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1092 1196
all 1292
all 1293
imp 1294 1127
imp 1295 89
imp 1296 89
imp 262 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1008
imp 1291 1306
imp 147 1307
all 1308
all 1309
all 1310
all 1311
all 1312
= 17 0
imp 1314 89
* 436 1
= 1316 163
imp 1317 89
all 1318
imp 1319 89
imp 1320 1008
imp 1315 1321
all 1322
all 1323
all 1324
= 247 282
imp 1326 89
all 1327
imp 1328 89
v n10
* 5 1330
s 1331
+ 1332 1
= 1333 288
imp 1334 89
all 1335
imp 1336 89
+ 293 1331
= 142 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 281 1345
imp 1092 1346
all 1347
all 1348
imp 1349 1127
imp 1350 89
imp 1351 89
imp 262 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
= 64 127
imp 1360 1361
all 1362
* 282 1
= 1364 5
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
= 184 810
imp 1370 89
all 1371
imp 1372 89
imp 1373 1346
all 1374
all 1375
s 606
* 1377 5
s 1378
= 752 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 127
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
imp 1392 89
imp 1376 1393
imp 1394 89
imp 1395 89
imp 262 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 584
all 1405
= 143 17
imp 1407 89
all 1408
imp 1409 89
imp 1406 1410
imp 1410 1406
imp 1412 89
imp 1411 1413
imp 1414 89
imp 1369 1415
imp 1363 1416
imp 1315 1417
imp 1329 1418
all 1419
all 1420
all 1421
all 1422
all 1423
+ 282 1
= 1425 51
imp 1426 89
all 1427
imp 1428 89
imp 1429 1314
= 127 0
imp 1431 1314
imp 1261 1346
all 1433
all 1434
= 752 1266
imp 1436 89
all 1437
imp 1438 89
+ 1271 127
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
imp 1435 1448
imp 1449 89
imp 1450 89
imp 262 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 1 17
= 1460 142
imp 1461 89
imp 1459 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1431 89
= 1364 17
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1468 1473
imp 1329 1474
imp 1475 89
imp 1467 1476
imp 1477 89
imp 1478 89
imp 1432 1479
imp 1480 89
imp 1481 89
imp 1430 1482
imp 1483 89
imp 1305 1361
imp 1484 1485
all 1486
all 1487
all 1488
all 1489
all 1490
= 143 51
imp 1492 89
all 1493
imp 1494 89
= 5 0
imp 1495 1496
imp 1314 1496
imp 1361 89
imp 1305 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 247 142
imp 1505 89
all 1506
imp 1507 89
* 142 1
= 1509 5
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1315 1514
imp 1508 1515
imp 1516 89
imp 1504 1517
imp 1518 89
imp 1519 89
imp 1498 1520
imp 1521 89
imp 1522 89
imp 1497 1523
imp 1524 89
all 1485
imp 1525 1526
all 1527
all 1528
all 1529
all 1530
imp 1525 1516
all 1532
all 1533
all 1534
all 1535
imp 1305 584
all 1537
imp 1525 1538
all 1539
all 1540
all 1541
all 1542
= 128 51
imp 1544 89
all 1545
imp 1546 89
imp 1547 1496
= 0 0
imp 1549 1496
= 64 0
imp 1551 89
imp 1138 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
= 247 127
imp 1558 89
all 1559
imp 1560 89
imp 1549 89
imp 1012 89
imp 1562 1563
imp 1561 1564
imp 1565 89
imp 1557 1566
imp 1567 89
imp 1568 89
imp 1550 1569
imp 1570 89
imp 1571 89
imp 1548 1572
imp 1573 89
imp 1574 1496
all 1575
all 1576
all 1577
imp 1525 1497
all 1579
all 1580
all 1581
all 1582
+ 599 1
= 1584 51
imp 1585 89
all 1586
imp 1587 89
imp 1588 1431
= 142 0
imp 1590 1431
v n11
* 5 1592
s 1593
+ 1594 1
= 1595 288
imp 1596 89
all 1597
imp 1598 89
+ 293 1593
= 142 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 281 1607
imp 1373 1608
all 1609
all 1610
imp 1611 1393
imp 1612 89
imp 1613 89
imp 262 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
= 1139 282
imp 1623 89
imp 1622 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
= 247 599
imp 1630 89
all 1631
imp 1632 89
imp 1590 89
* 599 1
= 1635 127
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1633 1641
imp 1642 89
imp 1629 1643
imp 1644 89
imp 1645 89
imp 1591 1646
imp 1647 89
imp 1648 89
imp 1589 1649
imp 1650 89
imp 1588 1496
imp 1590 1496
imp 1092 1608
all 1654
all 1655
imp 1656 1127
imp 1657 89
imp 1658 89
imp 262 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 64 282
imp 1668 89
imp 1667 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
= 1635 5
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1634 1679
imp 1633 1680
imp 1681 89
imp 1674 1682
imp 1683 89
imp 1684 89
imp 1653 1685
imp 1686 89
imp 1687 89
imp 1652 1688
imp 1689 89
= 127 5
imp 1690 1691
imp 1651 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
= 64 142
imp 1700 89
imp 1459 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1468 1369
imp 1329 1707
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1711 89
imp 1432 1712
imp 1713 89
imp 1714 89
imp 1430 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1429 1496
imp 1431 1496
imp 1360 1701
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1709
imp 1728 89
imp 1729 89
imp 1722 1730
imp 1731 89
imp 1732 89
imp 1721 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 119
imp 1720 1739
all 1740
all 1741
all 1742
all 1743
imp 1061 89
= 1 127
imp 1745 1746
imp 584 1747
all 1748
imp 1749 89
imp 1561 1750
imp 1751 89
imp 1495 1314
imp 1590 1314
imp 1264 1448
imp 1755 89
imp 1756 89
imp 262 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1669
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1634 1514
imp 1508 1771
imp 1772 89
imp 1770 1773
imp 1774 89
imp 1775 89
imp 1754 1776
imp 1777 89
imp 1778 89
imp 1753 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1752 1784
imp 1752 89
imp 1786 1496
imp 1787 89
imp 1785 1788
imp 1789 89
imp 1305 1669
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 1773
imp 1796 89
imp 1797 89
imp 1653 1798
imp 1799 89
imp 1800 89
imp 1497 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1752 1806
imp 1786 206
imp 1808 89
imp 1807 1809
imp 1810 89
imp 1811 119
imp 1790 1812
all 1813
all 1814
all 1815
all 1816
imp 942 1049
imp 1818 89
imp 1819 89
imp 262 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 1061
all 1829
imp 970 1077
imp 1831 89
imp 1832 89
imp 262 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1092 939
all 1842
all 1843
imp 1844 1127
imp 1845 89
imp 1846 89
imp 262 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
* 183 1
= 5 1856
imp 1857 89
imp 1855 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1841 1863
all 1864
all 1865
imp 1844 1163
imp 1867 89
imp 1868 89
imp 262 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1855 119
imp 1877 1878
all 1879
all 1880
all 1881
imp 1373 939
all 1883
all 1884
imp 1885 1393
imp 1886 89
imp 1887 89
imp 262 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 1 142
imp 1745 1897
imp 455 1898
all 1899
imp 1900 89
imp 1508 1901
imp 1902 89
imp 1429 1431
imp 1496 1431
= 64 17
imp 1906 89
imp 1404 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1496 89
imp 1913 1369
imp 1329 1914
imp 1915 89
imp 1912 1916
imp 1917 89
imp 1918 89
imp 1905 1919
imp 1920 89
imp 1921 89
imp 1904 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1903 1927
imp 1903 89
imp 1929 1314
imp 1930 89
imp 1928 1931
imp 1932 89
imp 1933 89
imp 1896 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1496 1314
imp 1459 1907
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 1916
imp 1946 89
imp 1947 89
imp 1940 1948
imp 1949 89
imp 1950 89
imp 1430 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1903 1956
imp 1929 1496
imp 1958 89
imp 1957 1959
imp 1960 89
imp 1961 89
imp 1896 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 119
imp 1939 1968
all 1969
all 1970
all 1971
all 1972
= 649 127
imp 1974 89
all 1975
imp 1976 89
s 161
+ 1978 1
= 1979 163
imp 1980 89
all 1981
imp 1982 89
imp 123 1983
imp 328 1984
imp 1977 1985
all 1986
all 1987
all 1988
all 1989
imp 1525 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
all 1996
all 1997
= 247 17
imp 1999 89
all 2000
imp 2001 89
= 1 17
imp 1745 2003
imp 503 2004
all 2005
imp 2006 89
imp 2002 2007
imp 2008 89
imp 1138 1701
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1468 1563
imp 1561 2015
imp 2016 89
imp 2014 2017
imp 2018 89
imp 2019 89
imp 1722 2020
imp 2021 89
imp 2022 89
imp 1548 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2009 2028
imp 2009 89
imp 2030 206
imp 2031 89
imp 2029 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
all 2037
all 2038
imp 1261 939
all 2040
all 2041
imp 2042 1448
imp 2043 89
imp 2044 89
imp 262 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1765 1907
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1913 1514
imp 1508 2059
imp 2060 89
imp 2058 2061
imp 2062 89
imp 2063 89
imp 1940 2064
imp 2065 89
imp 2066 89
imp 1753 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1752 2072
imp 2073 1788
imp 2074 89
imp 2075 89
imp 2053 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
all 2084
all 2085
+ 69 1
= 2087 127
imp 2088 89
imp 510 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 332 2097
all 2098
all 2099
imp 1314 1746
+ 341 5
= 2102 142
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 510 2107
imp 2108 89
imp 580 2109
imp 2110 89
imp 2101 2111
imp 2112 89
imp 2091 2113
all 2114
all 2115
all 2116
all 2117
imp 1496 2003
+ 70 5
= 2120 127
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 466 2125
imp 2126 89
imp 328 2127
imp 2128 89
imp 2119 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
all 2134
all 2135
imp 1690 89
all 2137
imp 2138 89
imp 2139 2003
all 2140
imp 1525 2141
all 2142
all 2143
all 2144
all 2145
imp 231 89
all 2147
imp 2148 89
imp 2149 206
all 2150
imp 371 371
imp 102 2152
all 2153
imp 2154 89
imp 92 2155
imp 2156 89
imp 2157 89
imp 102 2158
imp 2159 89
all 2160
imp 503 371
imp 584 2162
all 2163
imp 2164 89
imp 371 2165
imp 2166 89
imp 2167 89
imp 503 2168
imp 2169 89
imp 584 371
imp 503 2171
all 2172
imp 2173 89
imp 503 2174
imp 2175 89
imp 2176 89
imp 371 2177
imp 2178 89
imp 2170 2179
all 2180
all 2181
all 2182
= 341 18
imp 2184 89
all 2185
imp 2186 89
imp 2187 1012
imp 345 2188
all 2189
all 2190
all 2191
imp 2187 345
imp 1012 2193
all 2194
all 2195
all 2196
+ 17 163
+ 0 341
= 2198 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 1008
all 2207
all 2208
* 282 5
+ 142 2210
+ 127 1364
= 2211 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
+ 127 2210
+ 17 1364
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 2211 2221
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
imp 2219 2236
all 2237
all 2238
all 2239
all 2240
* 142 5
+ 127 2242
+ 17 1509
= 2243 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 17 2242
+ 127 1509
= 2252 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2251 2260
all 2261
all 2262
all 2263
= 1509 127
imp 2265 89
all 2266
imp 2267 89
imp 2251 2228
imp 2268 2269
all 2270
all 2271
all 2272
all 2273
imp 1008 2206
all 2275
all 2276
imp 455 371
imp 584 2278
all 2279
imp 2280 89
imp 584 2281
imp 2282 89
imp 2283 89
imp 503 2284
imp 2285 89
imp 503 2278
all 2287
imp 2288 89
imp 584 2289
imp 2290 89
imp 2291 89
imp 371 2292
imp 2293 89
imp 2286 2294
imp 2219 2295
all 2296
all 2297
all 2298
all 2299
= 7 142
imp 2301 89
all 2302
imp 2303 89
+ 436 1
= 2305 142
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 580 2312
imp 2313 89
imp 1498 2314
imp 2315 89
imp 2091 2316
all 2317
all 2318
all 2319
all 2320
imp 1496 206
imp 328 2094
imp 2323 89
imp 2322 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
all 2329
all 2330
= 752 282
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 282
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 282
imp 2342 89
all 2343
imp 2344 89
+ 2242 1
= 2346 282
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1691 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 2113 2091
imp 2316 2363
imp 580 2364
all 2365
all 2366
all 2367
all 2368
imp 2113 2088
imp 2316 2370
all 2371
all 2372
all 2373
all 2374
+ 142 341
= 2198 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2131 2383
all 2384
all 2385
all 2386
= 5 17
imp 1431 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1509 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 447 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 455 2171
all 2406
imp 2407 89
imp 503 2408
imp 2409 89
imp 2410 89
imp 584 2411
imp 2412 89
imp 2294 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2170 89
all 2420
imp 2421 89
imp 462 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 1008 1320
all 2429
all 2430
all 2431
= 341 282
imp 2433 89
all 2434
imp 2435 89
= 341 142
imp 2437 89
all 2438
imp 2439 89
= 59 599
imp 2441 89
all 2442
imp 2443 89
imp 455 584
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 282
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 142
= 59 2459
imp 2460 89
all 2461
imp 2462 89
* 17 127
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2463 2468
imp 2458 2469
imp 2453 2470
all 2471
all 2472
all 2473
all 2474
all 2475
imp 119 1008
all 2477
all 2478
imp 371 1061
imp 503 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 371 2490
imp 503 2491
all 2492
imp 2493 89
imp 97 2494
imp 2495 89
imp 2496 89
imp 2486 2497
imp 2498 89
imp 2482 2499
all 2500
all 2501
imp 503 1061
imp 371 2503
all 2504
= 59 436
imp 2506 89
all 2507
imp 2508 89
imp 2509 503
imp 503 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 584 1061
imp 371 2519
all 2520
imp 2509 371
imp 371 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 345 89
imp 349 89
imp 1563 2532
imp 2531 2533
imp 1752 2534
all 2535
all 2536
all 2537
= 247 606
imp 2539 89
all 2540
imp 2541 89
= 59 777
imp 2543 89
all 2544
imp 2545 89
= 1 606
imp 1745 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 282 0
imp 2554 89
+ 606 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1431
imp 2554 1431
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 288
imp 2567 89
all 2568
imp 2569 89
+ 293 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 281 2578
imp 1373 2579
all 2580
all 2581
imp 2582 1393
imp 2583 89
imp 2584 89
imp 262 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1460 599
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 606 1
= 2601 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2555 2606
imp 2542 2607
imp 2608 89
imp 2600 2609
imp 2610 89
imp 2611 89
imp 2562 2612
imp 2613 89
imp 2614 89
imp 2561 2615
imp 2616 89
imp 2560 1314
imp 1261 2579
all 2619
all 2620
imp 2621 1448
imp 2622 89
imp 2623 89
imp 262 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1669
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1634 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1754 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 282 142
= 2657 0
imp 2658 2655
+ 810 777
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 606 599
s 2668
* 2669 5
s 2670
= 752 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2667 2685
imp 2686 89
imp 2687 89
imp 262 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 599 282
= 2697 2698
imp 2699 89
imp 2696 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2658 89
= 2601 69
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2706 2711
imp 2542 2712
imp 2713 89
imp 2705 2714
imp 2715 89
imp 2716 89
imp 2659 2717
imp 2718 89
imp 2719 89
imp 2656 2720
imp 2721 89
imp 2653 2722
imp 2617 2723
imp 1634 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1431
= 64 2698
imp 2736 89
imp 2593 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2706 2642
imp 2542 2743
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 2561 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2554 1314
= 64 599
imp 2758 89
imp 2632 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2555 2642
imp 2542 2765
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 89
imp 2757 2770
imp 2771 89
imp 2772 89
imp 2618 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2560 1496
imp 1092 2579
all 2780
all 2781
imp 2782 1127
imp 2783 89
imp 2784 89
imp 262 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1669
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1653 2801
imp 2802 89
imp 2803 89
imp 2779 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 17 8
imp 2809 2810
imp 2778 2811
imp 2756 2812
all 2813
all 2814
all 2815
imp 207 2816
imp 1913 2817
imp 1752 2818
all 2819
all 2820
all 2821
= 59 606
imp 2823 89
all 2824
imp 2825 89
= 1 599
imp 1745 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1633 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 1314
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 1496
imp 2841 89
imp 2840 2842
imp 2843 89
imp 2833 2809
imp 2835 206
imp 2846 89
imp 2845 2847
imp 2848 89
imp 2849 2810
imp 2844 2850
imp 2839 2851
all 2852
all 2853
all 2854
imp 207 2855
imp 1913 2856
all 2857
all 2858
all 2859
imp 967 332
all 2861
all 2862
= 184 1330
imp 2864 89
all 2865
imp 2866 89
imp 2867 939
all 2868
all 2869
s 777
* 2871 5
s 2872
= 752 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 127
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 2870 2887
imp 2888 89
imp 2889 89
imp 262 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 282
imp 1745 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1329 2903
imp 2904 89
imp 1588 1590
imp 1496 1590
imp 2867 1608
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 262 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1907
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1913 1679
imp 1633 2927
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
imp 2907 2932
imp 2933 89
imp 2934 89
imp 2906 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2905 2940
imp 2905 89
imp 2942 1431
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1330
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 939
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 752 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 127
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2960 2977
imp 2978 89
imp 2979 89
imp 262 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1622 1907
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 1905 2996
imp 2997 89
imp 2998 89
imp 1589 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 1314
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 650 0
imp 3016 1496
= 64 876
imp 3018 89
imp 1360 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1369
imp 1329 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1721 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1903 3039
imp 1929 206
imp 3041 89
imp 3040 3042
imp 3043 89
= 5 25
imp 3044 3045
imp 3015 3046
imp 2952 3047
all 3048
all 3049
all 3050
all 3051
all 3052
imp 1008 89
imp 1993 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 371 89
imp 2034 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 1008 3066
all 3067
all 3068
= 2337 0
imp 3070 1496
+ 2657 127
= 64 3072
imp 3073 89
imp 1360 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1369
imp 1329 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1721 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 1903 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 510 3099
imp 332 3100
all 3101
all 3102
all 3103
* 1330 810
+ 3105 777
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 939
all 3111
all 3112
* 777 606
+ 3114 599
s 3115
* 3116 5
s 3117
= 752 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 127
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3113 3132
imp 3133 89
imp 3134 89
imp 262 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1907
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1913 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 1905 3154
imp 3155 89
imp 3156 89
imp 2561 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2833 3162
imp 3163 2837
imp 3164 89
imp 3165 89
imp 3143 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 184 3105
imp 3172 89
all 3173
imp 3174 89
imp 3175 939
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 752 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 262 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1907
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1940 3214
imp 3215 89
imp 3216 89
imp 2618 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2833 3222
imp 3223 2842
imp 3224 89
imp 3225 89
imp 3206 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 119
imp 3171 3232
all 3233
all 3234
imp 510 3235
all 3236
all 3237
all 3238
imp 875 332
all 3240
all 3241
imp 332 3242
all 3243
imp 770 1346
all 3245
all 3246
imp 3247 864
imp 3248 89
imp 3249 89
imp 262 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1588 3259
* 1 142
= 3261 0
imp 3262 3259
+ 810 606
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1608
all 3269
all 3270
+ 606 282
s 3272
* 3273 5
s 3274
= 752 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 262 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1139 283
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1640
imp 1633 3309
imp 3310 89
imp 3307 3311
imp 3312 89
imp 3313 89
imp 3263 3314
imp 3315 89
imp 3316 89
imp 3260 3317
imp 3318 89
imp 3258 3319
imp 1651 3320
imp 1634 3321
imp 1633 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 650 1
= 3330 1266
imp 3331 89
all 3332
imp 3333 89
+ 1271 282
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1435 3343
imp 3344 89
imp 3345 89
imp 262 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 884 0
imp 3355 1314
* 142 599
= 64 3357
imp 3358 89
imp 2632 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3355 89
imp 3365 2642
imp 2542 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3356 3371
imp 3372 89
imp 3373 89
imp 2618 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2554 1496
imp 2793 2759
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 2767
imp 3386 89
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2779 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
+ 1 127
= 5 3397
imp 3396 3398
imp 3379 3399
imp 3354 3400
all 3401
all 3402
all 3403
imp 1913 3404
imp 1561 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 302
all 3414
all 3415
* 246 5
s 3417
= 752 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3416 3432
imp 3433 89
imp 3434 89
imp 262 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2336 0
imp 3445 1314
= 64 2657
imp 3447 89
imp 1459 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1369
imp 1329 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1430 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 1738 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 2002 3475
all 3476
all 3477
s 810
* 1330 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 939
all 3485
all 3486
* 777 1377
s 3488
* 3489 5
s 3490
= 752 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 262 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2560 1590
imp 2867 2579
all 3518
all 3519
imp 3520 2887
imp 3521 89
imp 3522 89
imp 262 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1907
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 3151
imp 3537 89
imp 3538 89
imp 2907 3539
imp 3540 89
imp 3541 89
imp 3517 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2833 3547
imp 2835 1431
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 89
imp 3516 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3206 3166
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 648 0
imp 3564 1496
= 64 650
imp 3566 89
imp 1667 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1679
imp 1633 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1652 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2905 3587
imp 2942 206
imp 3589 89
imp 3588 3590
imp 3591 89
+ 8 51
= 17 3593
imp 3592 3594
imp 3563 3595
imp 3558 3596
all 3597
all 3598
all 3599
imp 2009 3600
all 3601
all 3602
= 247 5
imp 3604 89
all 3605
imp 3606 89
= 1 5
imp 1745 3608
imp 371 3609
all 3610
imp 3611 89
imp 3607 3612
imp 3613 89
* 810 777
= 184 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 939
all 3620
all 3621
* 606 599
s 3623
* 3624 5
s 3625
= 752 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 127
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
imp 3622 3640
imp 3641 89
imp 3642 89
imp 262 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 3010
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 1588 1314
imp 1261 1608
all 3658
all 3659
imp 3660 1448
imp 3661 89
imp 3662 89
imp 262 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1907
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 2929
imp 3677 89
imp 3678 89
imp 1940 3679
imp 3680 89
imp 3681 89
imp 3657 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2905 3687
imp 2942 1496
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
imp 2053 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 5 42
imp 3698 3699
imp 3656 3700
all 3701
all 3702
all 3703
imp 3614 3704
all 3705
imp 1314 206
+ 163 1
= 3708 17
imp 3709 89
imp 2304 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 580 3715
imp 3716 89
imp 3707 3717
imp 3718 89
imp 1896 3166
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 2053 3226
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 3699
imp 3724 3730
all 3731
all 3732
imp 3719 3733
imp 1752 3734
all 3735
all 3736
all 3737
= 48 5
imp 3739 89
all 3740
imp 3741 89
imp 3742 206
all 3743
imp 371 119
imp 1008 3745
all 3746
all 3747
imp 2490 1061
all 3749
= 25 51
imp 3751 89
all 3752
imp 3753 89
imp 3754 3056
all 3755
all 3756
= 51 0
imp 3758 1496
= 64 51
imp 3760 89
imp 1138 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3758 89
imp 3767 1563
imp 1561 3768
imp 3769 89
imp 3766 3770
imp 3771 89
imp 3772 89
imp 3759 3773
imp 3774 89
imp 3775 89
imp 1548 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 206
all 3782
all 3783
imp 2009 3781
imp 3785 2032
imp 3786 89
imp 3787 206
all 3788
all 3789
imp 1828 2076
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 206
all 3796
all 3797
= 247 810
imp 3799 89
all 3800
imp 3801 89
= 59 1330
imp 3803 89
all 3804
imp 3805 89
= 1 810
imp 1745 3807
imp 3806 3808
all 3809
imp 3810 89
imp 3802 3811
imp 3812 89
v n13
= 184 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 939
all 3819
all 3820
s 1592
* 3822 5
s 3823
= 752 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 127
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3821 3838
imp 3839 89
imp 3840 89
imp 262 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
= 247 1330
imp 3850 89
all 3851
imp 3852 89
= 59 1592
imp 3854 89
all 3855
imp 3856 89
= 1 1330
imp 1745 3858
imp 3857 3859
all 3860
imp 3861 89
imp 3853 3862
imp 3863 89
+ 1592 1
= 3865 51
imp 3866 89
all 3867
imp 3868 89
= 606 0
imp 3869 3870
imp 1496 3870
v n16
* 5 3873
s 3874
+ 3875 1
= 3876 288
imp 3877 89
all 3878
imp 3879 89
+ 293 3874
= 142 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 281 3888
imp 3818 3889
all 3890
all 3891
imp 3892 3838
imp 3893 89
imp 3894 89
imp 262 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 1907
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
= 247 1592
imp 3909 89
all 3910
imp 3911 89
* 1592 1
= 3913 5
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 1913 3918
imp 3912 3919
imp 3920 89
imp 3908 3921
imp 3922 89
imp 3923 89
imp 3872 3924
imp 3925 89
imp 3926 89
imp 3871 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3864 3932
imp 3864 89
= 599 0
imp 3934 3935
imp 3936 89
imp 3933 3937
imp 3938 89
imp 3939 89
imp 3849 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
+ 2871 1
* 51 127
s 3947
= 3946 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 777
= 142 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
= 319 249
imp 3962 89
all 3963
imp 3964 89
+ 254 0
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
* 1377 127
s 3974
= 319 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 0
= 142 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
= 3330 1379
imp 3989 89
all 3990
imp 3991 89
+ 1384 282
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
= 3330 2563
imp 4001 89
all 4002
imp 4003 89
* 650 777
s 4005
= 649 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 142
= 810 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
s 650
* 4020 777
s 4021
= 752 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 127
= 810 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
* 650 599
s 4036
= 184 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 17
= 606 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
* 4020 599
s 4051
= 7 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 5
= 606 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
= 3814 0
imp 4066 1314
v n14
= 319 4068
imp 4069 89
all 4070
imp 4071 89
v n15
= 7 4073
imp 4074 89
all 4075
imp 4076 89
* 4068 127
+ 4078 1
= 4079 142
imp 4080 89
imp 4077 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4072 4086
imp 4087 89
imp 4067 4088
imp 4089 89
+ 5 17
= 1 4091
imp 4092 89
imp 4090 4093
imp 4094 89
imp 4065 4095
imp 4050 4096
imp 4035 4097
imp 4019 4098
imp 4004 4099
all 4100
all 4101
all 4102
all 4103
all 4104
= 282 142
imp 4105 4106
imp 4000 4107
imp 3988 4108
imp 3973 4109
imp 3961 4110
imp 3945 4111
imp 3813 4112
all 4113
all 4114
all 4115
all 4116
all 4117
all 4118
all 4119
all 4120
all 4121
imp 4122 89
imp 803 4123
imp 4124 89
imp 4125 89
imp 1004 4126
imp 4127 89
hyp
mp 923 4129 4129
mp 1004 4129 4129
mp 803 4129 4129
mp 4122 4132 4129
intro 4133
mp 4125 4131 4134
intro 4135
mp 4128 4130 4136
intro 4137
intro 4138
= 8 777
imp 4140 89
all 4141
imp 4142 89
* 648 606
s 4144
= 752 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 127
= 777 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
* 648 282
s 4159
= 184 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 17
= 599 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
= 247 4068
imp 4174 89
all 4175
imp 4176 89
= 59 4073
imp 4178 89
all 4179
imp 4180 89
= 1 4068
imp 1745 4182
imp 4181 4183
all 4184
imp 4185 89
imp 4177 4186
imp 4187 89
+ 4073 1
= 4189 51
imp 4190 89
all 4191
imp 4192 89
imp 4193 1314
v n20
* 5 4195
s 4196
+ 4197 1
= 4198 288
imp 4199 89
all 4200
imp 4201 89
+ 293 4196
= 142 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 281 4210
imp 1261 4211
all 4212
all 4213
imp 4214 1448
imp 4215 89
imp 4216 89
imp 262 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 1907
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
= 247 4073
imp 4231 89
all 4232
imp 4233 89
* 4073 1
= 4235 5
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 1913 4240
imp 4234 4241
imp 4242 89
imp 4230 4243
imp 4244 89
imp 4245 89
imp 1940 4246
imp 4247 89
imp 4248 89
imp 4194 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4188 4254
imp 4188 89
imp 4256 1496
imp 4257 89
imp 4255 4258
imp 4259 89
imp 4260 89
imp 2053 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 810 13
imp 4266 4267
imp 4173 4268
imp 4158 4269
all 4270
all 4271
all 4272
imp 4143 4273
all 4274
= 59 2563
imp 4276 89
all 4277
imp 4278 89
= 1 1592
imp 1745 4280
imp 4279 4281
all 4282
imp 4283 89
imp 3912 4284
imp 4285 89
+ 2563 1
= 4287 51
imp 4288 89
all 4289
imp 4290 89
imp 4291 1314
v n17
* 5 4293
s 4294
+ 4295 1
= 4296 288
imp 4297 89
all 4298
imp 4299 89
+ 293 4294
= 142 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 281 4308
imp 1261 4309
all 4310
all 4311
imp 4312 1448
imp 4313 89
imp 4314 89
imp 262 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 1907
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
= 247 2563
imp 4329 89
all 4330
imp 4331 89
* 2563 1
= 4333 5
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 1913 4338
imp 4332 4339
imp 4340 89
imp 4328 4341
imp 4342 89
imp 4343 89
imp 1940 4344
imp 4345 89
imp 4346 89
imp 4292 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4286 4352
imp 4286 89
imp 4354 1496
imp 4355 89
imp 4353 4356
imp 4357 89
imp 4358 89
imp 1828 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 3795 89
all 4367
imp 4368 89
spec 2085 0 4129
spec 4369 777 4370
= 599 282
= 606 1
+ 1 282
+ 5 599
= 4375 1
+ 0 282
spec 3 282 4129
+ 1 599
= 4375 4379
= 59 3814
imp 4381 89
all 4382
imp 4383 89
= 1 2563
imp 1745 4385
imp 4384 4386
all 4387
imp 4388 89
imp 4332 4389
imp 4390 89
+ 3814 1
= 4392 51
imp 4393 89
all 4394
imp 4395 89
imp 4396 1314
v n18
* 5 4398
s 4399
+ 4400 1
= 4401 288
imp 4402 89
all 4403
imp 4404 89
+ 293 4399
= 142 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 281 4413
imp 1261 4414
all 4415
all 4416
imp 4417 1448
imp 4418 89
imp 4419 89
imp 262 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 1907
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
= 247 3814
imp 4434 89
all 4435
imp 4436 89
* 3814 1
= 4438 5
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 1913 4443
imp 4437 4444
imp 4445 89
imp 4433 4446
imp 4447 89
imp 4448 89
imp 1940 4449
imp 4450 89
imp 4451 89
imp 4397 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4391 4457
imp 4391 89
imp 4459 1496
imp 4460 89
imp 4458 4461
imp 4462 89
imp 4463 89
imp 1828 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 206
spec 3797 810 4129
spec 4470 1 4471
mp 4364 4472 4129
refl 4374
law 4474
subst 4380 1 0 4473 4475
subst 4376 4377 282 4378 4476
+ 876 1
* 2871 17
s 4479
= 4478 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 599
= 127 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
* 2871 142
s 4494
= 319 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 0
= 282 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
* 3479 282
s 4509
= 319 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 0
= 599 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
+ 1377 1
* 3479 127
s 4525
= 4524 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 606
= 142 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
= 606 4379
imp 4469 4540
imp 4539 4541
imp 4523 4542
* 2953 599
s 4544
= 319 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 0
= 606 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
* 2953 142
s 4559
= 184 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 17
= 282 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
= 59 4068
imp 4574 89
all 4575
imp 4576 89
= 1 3814
imp 1745 4578
imp 4577 4579
all 4580
imp 4581 89
imp 4437 4582
imp 4583 89
+ 4068 1
= 4585 51
imp 4586 89
all 4587
imp 4588 89
imp 4589 1314
v n19
* 5 4591
s 4592
+ 4593 1
= 4594 288
imp 4595 89
all 4596
imp 4597 89
+ 293 4592
= 142 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 281 4606
imp 1261 4607
all 4608
all 4609
imp 4610 1448
imp 4611 89
imp 4612 89
imp 262 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 1907
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
* 4068 1
= 4627 5
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 1913 4632
imp 4177 4633
imp 4634 89
imp 4626 4635
imp 4636 89
imp 4637 89
imp 1940 4638
imp 4639 89
imp 4640 89
imp 4590 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4584 4646
imp 4584 89
imp 4648 1496
imp 4649 89
imp 4647 4650
imp 4651 89
imp 4652 89
imp 1828 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 777 13
imp 4658 4659
imp 4573 4660
imp 4558 4661
all 4662
* 3822 606
s 4664
= 752 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 127
= 777 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
* 3822 282
s 4679
= 184 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 17
= 599 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
imp 4693 4268
imp 4678 4694
all 4695
all 4696
+ 777 1
= 4698 777
imp 4699 89
all 4700
imp 4701 89
= 8 810
imp 4703 89
all 4704
imp 4705 89
* 648 777
s 4707
= 752 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 127
= 810 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
* 648 599
s 4722
= 184 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 17
= 606 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
= 59 3873
imp 4737 89
all 4738
imp 4739 89
= 1 4073
imp 1745 4741
imp 4740 4742
all 4743
imp 4744 89
imp 4234 4745
imp 4746 89
+ 3873 1
= 4748 51
imp 4749 89
all 4750
imp 4751 89
imp 4752 1314
v n21
* 5 4754
s 4755
+ 4756 1
= 4757 288
imp 4758 89
all 4759
imp 4760 89
+ 293 4755
= 142 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 281 4769
imp 1261 4770
all 4771
all 4772
imp 4773 1448
imp 4774 89
imp 4775 89
imp 262 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 1907
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 247 3873
imp 4790 89
all 4791
imp 4792 89
* 3873 1
= 4794 5
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 1913 4799
imp 4793 4800
imp 4801 89
imp 4789 4802
imp 4803 89
imp 4804 89
imp 1940 4805
imp 4806 89
imp 4807 89
imp 4753 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4747 4813
imp 4747 89
imp 4815 1496
imp 4816 89
imp 4814 4817
imp 4818 89
imp 4819 89
imp 2053 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
= 1330 13
imp 4825 4826
imp 4736 4827
imp 4721 4828
all 4829
all 4830
all 4831
imp 4706 4832
spec 4833 606 4129
spec 107 606 4129
mp 4702 4834 4835
spec 4697 0 4836
spec 4663 282 4837
spec 4543 1 4838
mp 4508 4839 4129
mp 4493 4840 4129
mp 4364 4841 4129
subst 4373 4374 282 4477 4842
mp 4372 4129 4843
intro 4844
gen 4845
mp 4366 4371 4846
intro 4847
dne 4848
intro 4849
= 7 777
imp 4851 89
all 4852
imp 4853 89
* 887 606
s 4855
= 752 4856
imp 4857 89
all 4858
imp 4859 89
* 1 4856
+ 4861 127
= 777 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
* 887 282
s 4870
= 184 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 17
= 599 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
imp 4884 4268
imp 4869 4885
all 4886
all 4887
all 4888
imp 4854 4889
imp 4274 4890
all 4891
= 2 606
imp 4893 89
all 4894
imp 4895 89
* 51 599
s 4897
= 752 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 127
= 606 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
* 51 142
s 4912
= 184 4913
imp 4914 89
all 4915
imp 4916 89
* 1 4913
+ 4918 17
= 282 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4917 4924
imp 4925 89
imp 2053 4653
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 4659
imp 4926 4932
imp 4911 4933
all 4934
all 4935
all 4936
imp 4896 4937
ind 4274
= 810 1
+ 1 0
+ 5 0
= 4942 8
= 319 4913
imp 4944 89
all 4945
imp 4946 89
+ 4918 0
= 282 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
* 51 282
s 4956
= 752 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 127
= 599 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
= 7 4957
imp 4971 89
all 4972
imp 4973 89
+ 4962 5
= 599 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
imp 4982 2351
imp 4970 4983
= 184 4898
imp 4985 89
all 4986
imp 4987 89
+ 4903 17
= 606 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
= 7 4898
imp 4997 89
all 4998
imp 4999 89
+ 4903 5
= 606 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 119
imp 4996 5009
all 5010
* 386 606
s 5012
= 184 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 17
= 777 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
= 7 5013
imp 5027 89
all 5028
imp 5029 89
+ 5018 5
= 777 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 119
imp 5026 5039
all 5040
all 5041
= 810 549
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 547 5047
imp 5048 89
= 810 704
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 703 5054
imp 5055 89
imp 5056 119
imp 5049 5057
all 5058
all 5059
all 5060
spec 717 142 4129
spec 5061 127 5062
spec 5042 0 5063
spec 5011 5 5064
spec 4984 0 5065
mp 4926 5066 4129
mp 4955 5067 4129
refl 5
law 5069
subst 2003 5 0 5068 5070
refl 4941
law 5072
subst 4943 0 5 5071 5073
= 1 4942
add0 1
law 5076
subst 5075 4941 1 5077 5073
subst 119 4941 13 5074 5078
= 184 3873
imp 5080 89
all 5081
imp 5082 89
imp 5083 939
all 5084
all 5085
s 4068
* 5087 5
s 5088
= 752 5089
imp 5090 89
all 5091
imp 5092 89
* 1 5089
+ 5094 127
= 17 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
imp 5102 89
imp 5086 5103
imp 5104 89
imp 5105 89
imp 262 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 4653
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
= 1330 0
imp 4589 5120
imp 1496 5120
imp 5083 4607
all 5123
all 5124
imp 5125 5103
imp 5126 89
imp 5127 89
imp 262 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 1907
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 4635
imp 5142 89
imp 5143 89
imp 5122 5144
imp 5145 89
imp 5146 89
imp 5121 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4584 5152
= 810 0
imp 4648 5154
imp 5155 89
imp 5153 5156
imp 5157 89
imp 5158 89
imp 5114 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
= 184 4293
imp 5165 89
all 5166
imp 5167 89
imp 5168 939
all 5169
all 5170
s 4073
* 5172 5
s 5173
= 752 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 127
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
imp 5187 89
imp 5171 5188
imp 5189 89
imp 5190 89
imp 262 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
= 1592 0
imp 4193 5200
imp 1496 5200
imp 5168 4211
all 5203
all 5204
imp 5205 5188
imp 5206 89
imp 5207 89
imp 262 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 1907
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 4243
imp 5222 89
imp 5223 89
imp 5202 5224
imp 5225 89
imp 5226 89
imp 5201 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 4188 5232
imp 4256 5120
imp 5234 89
imp 5233 5235
imp 5236 89
imp 5237 89
imp 5199 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5199 4261
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 4940
imp 5243 5249
= 184 4398
imp 5251 89
all 5252
imp 5253 89
imp 5254 939
all 5255
all 5256
s 3873
* 5258 5
s 5259
= 752 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 127
= 17 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 89
imp 5257 5274
imp 5275 89
imp 5276 89
imp 262 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 4752 1431
imp 1373 4770
all 5287
all 5288
imp 5289 1393
imp 5290 89
imp 5291 89
imp 262 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 1907
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 4802
imp 5306 89
imp 5307 89
imp 1905 5308
imp 5309 89
imp 5310 89
imp 5286 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 4747 5316
imp 4815 1314
imp 5318 89
imp 5317 5319
imp 5320 89
imp 5321 89
imp 5285 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5285 4820
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 119
imp 5327 5333
all 5334
= 184 4591
imp 5336 89
all 5337
imp 5338 89
imp 5339 939
all 5340
all 5341
s 4293
* 5343 5
s 5344
= 752 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 127
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
imp 5358 89
imp 5342 5359
imp 5360 89
imp 5361 89
imp 262 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 1934
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5370 1962
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 119
imp 5375 5381
all 5382
all 5383
spec 1972 1330 4129
spec 5384 1592 5385
spec 5335 777 5386
spec 5250 1 5387
mp 5164 5388 4129
imp 4193 1431
imp 1373 4211
all 5391
all 5392
imp 5393 1393
imp 5394 89
imp 5395 89
imp 262 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 1907
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 4243
imp 5410 89
imp 5411 89
imp 1905 5412
imp 5413 89
imp 5414 89
imp 5390 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 4188 5420
imp 4256 1314
imp 5422 89
imp 5421 5423
imp 5424 89
imp 5425 89
imp 967 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
+ 3822 1
= 5432 4898
imp 5433 89
all 5434
imp 5435 89
+ 4903 1592
= 606 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
* 51 606
s 5445
= 649 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 142
= 777 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
= 7 5446
imp 5460 89
all 5461
imp 5462 89
+ 5451 5
= 777 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
= 127 1
imp 5471 5472
imp 5459 5473
* 51 777
s 5475
= 184 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 17
= 810 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
= 7 5476
imp 5490 89
all 5491
imp 5492 89
+ 5481 5
= 810 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 119
imp 5489 5502
all 5503
* 386 810
s 5505
= 184 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 17
= 1330 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
= 7 5506
imp 5520 89
all 5521
imp 5522 89
+ 5511 5
= 1330 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
imp 5531 119
imp 5519 5532
all 5533
all 5534
= 1592 549
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 547 5540
imp 5541 89
= 1592 704
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 703 5547
imp 5548 89
imp 5549 119
imp 5542 5550
all 5551
all 5552
all 5553
spec 717 599 4129
spec 5554 282 5555
spec 5535 0 5556
spec 5504 17 5557
spec 5474 1330 5558
mp 4911 5559 4129
mp 5444 5560 4129
subst 5431 17 1330 5561 4129
mp 5119 5389 5562
subst 4940 1 13 5079 5563
intro 5564
intro 5565
intro 5566
gen 5567
gen 5568
gen 5569
intro 5570
mp 4938 4939 5571
= 7 4006
imp 5573 89
all 5574
imp 5575 89
+ 4011 5
= 810 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
all 5585
* 183 810
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 1330 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
= 1592 274
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 272 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
all 5614
spec 423 606 4129
spec 5615 599 5616
spec 5604 127 5617
= 1330 4091
* 876 606
s 5620
= 7 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 5
= 777 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
all 5635
imp 819 89
all 5637
imp 5638 89
= 1330 274
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 272 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
all 5649
spec 423 599 4129
spec 5650 282 5651
spec 5639 142 5652
+ 17 127
= 1592 5654
= 4068 0
imp 5656 1590
= 319 4073
imp 5658 89
all 5659
imp 5660 89
= 7 3873
imp 5662 89
all 5663
imp 5664 89
* 4073 282
+ 5666 1
= 5667 17
imp 5668 89
imp 5665 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5661 5674
imp 5675 89
imp 5657 5676
imp 5677 89
+ 1 142
= 127 5679
imp 5680 89
imp 5678 5681
imp 5682 89
= 247 4293
imp 5684 89
all 5685
imp 5686 89
= 59 4398
imp 5688 89
all 5689
imp 5690 89
= 1 4293
imp 1745 5692
imp 5691 5693
all 5694
imp 5695 89
imp 5687 5696
imp 5697 89
+ 4398 1
= 5699 51
imp 5700 89
all 5701
imp 5702 89
imp 5703 1314
v n23
* 5 5705
s 5706
+ 5707 1
= 5708 288
imp 5709 89
all 5710
imp 5711 89
+ 293 5706
= 142 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 281 5720
imp 1261 5721
all 5722
all 5723
imp 5724 1448
imp 5725 89
imp 5726 89
imp 262 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 1907
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
= 247 4398
imp 5741 89
all 5742
imp 5743 89
* 4398 1
= 5745 5
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 1913 5750
imp 5744 5751
imp 5752 89
imp 5740 5753
imp 5754 89
imp 5755 89
imp 1940 5756
imp 5757 89
imp 5758 89
imp 5704 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5698 5764
imp 5698 89
imp 5766 1496
imp 5767 89
imp 5765 5768
imp 5769 89
imp 5770 89
imp 2053 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 1896 2076
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
spec 2085 5 4129
spec 5786 4068 5787
+ 127 142
= 2563 5789
= 3814 1
= 4091 1
+ 127 282
+ 5793 5
+ 142 599
+ 5795 17
= 5796 1
+ 5 282
+ 127 5798
+ 17 599
+ 142 5800
= 5801 143
refl 142
law 5803
subst 2899 142 5798 4129 5804
refl 5799
law 5806
subst 5802 5798 142 5805 5807
+ 5 5793
= 1 5801
+ 142 25
+ 17 143
= 5811 5812
+ 282 8
+ 5 1425
= 5814 5815
all 5816
spec 34 127 4129
spec 5817 5 5818
spec 5813 282 5819
subst 5810 5799 5809 5820 5807
+ 127 562
+ 599 17
+ 142 5823
= 5824 143
= 1584 4379
spec 15 282 4129
spec 5826 5 5827
refl 5822
law 5829
subst 5825 562 5798 5828 5830
+ 5795 1
+ 142 1584
= 5832 5833
+ 562 1
= 5835 5814
all 5836
spec 23 127 4129
spec 5837 282 5838
spec 5834 5 5839
subst 5797 5822 5799 5831 5840
subst 5797 5799 5809 5820 5841
subst 5797 5809 5799 5821 5842
subst 5797 5799 5789 5808 5843
= 4091 42
= 184 1592
imp 5846 89
all 5847
imp 5848 89
imp 5849 939
all 5850
all 5851
* 3479 5
s 5853
= 752 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 127
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 89
imp 5852 5868
imp 5869 89
imp 5870 89
imp 262 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5703 2554
imp 1496 2554
imp 5849 5721
all 5882
all 5883
imp 5884 5868
imp 5885 89
imp 5886 89
imp 262 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 1907
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 5753
imp 5901 89
imp 5902 89
imp 5881 5903
imp 5904 89
imp 5905 89
imp 5880 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5698 5911
imp 5766 1590
imp 5913 89
imp 5912 5914
imp 5915 89
imp 5916 89
imp 5879 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
= 59 4591
imp 5923 89
all 5924
imp 5925 89
= 1 4398
imp 1745 5927
imp 5926 5928
all 5929
imp 5930 89
imp 5744 5931
imp 5932 89
+ 4591 1
= 5934 51
imp 5935 89
all 5936
imp 5937 89
imp 5938 1431
v n24
* 5 5940
s 5941
+ 5942 1
= 5943 288
imp 5944 89
all 5945
imp 5946 89
+ 293 5941
= 142 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
imp 281 5955
imp 1373 5956
all 5957
all 5958
imp 5959 1393
imp 5960 89
imp 5961 89
imp 262 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 1907
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
= 247 4591
imp 5976 89
all 5977
imp 5978 89
* 4591 1
= 5980 5
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 1913 5985
imp 5979 5986
imp 5987 89
imp 5975 5988
imp 5989 89
imp 5990 89
imp 1905 5991
imp 5992 89
imp 5993 89
imp 5939 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5933 5999
imp 5933 89
imp 6001 1314
imp 6002 89
imp 6000 6003
imp 6004 89
imp 6005 89
imp 1896 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
= 184 2563
imp 6012 89
all 6013
imp 6014 89
imp 6015 939
all 6016
all 6017
* 2953 5
s 6019
= 752 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 127
= 17 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
imp 6033 89
imp 6018 6034
imp 6035 89
imp 6036 89
imp 262 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 5938 1314
imp 1261 5956
all 6047
all 6048
imp 6049 1448
imp 6050 89
imp 6051 89
imp 262 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 1907
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 5988
imp 6066 89
imp 6067 89
imp 1940 6068
imp 6069 89
imp 6070 89
imp 6046 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5933 6076
imp 6001 1496
imp 6078 89
imp 6077 6079
imp 6080 89
imp 6081 89
imp 6045 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 5 4379
imp 6087 6088
imp 6011 6089
= 59 4195
imp 6091 89
all 6092
imp 6093 89
= 1 4591
imp 1745 6095
imp 6094 6096
all 6097
imp 6098 89
imp 5979 6099
imp 6100 89
+ 4195 1
= 6102 51
imp 6103 89
all 6104
imp 6105 89
imp 6106 1431
v n25
* 5 6108
s 6109
+ 6110 1
= 6111 288
imp 6112 89
all 6113
imp 6114 89
+ 293 6109
= 142 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 281 6123
imp 1373 6124
all 6125
all 6126
imp 6127 1393
imp 6128 89
imp 6129 89
imp 262 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 1907
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
= 247 4195
imp 6144 89
all 6145
imp 6146 89
* 4195 1
= 6148 5
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 1913 6153
imp 6147 6154
imp 6155 89
imp 6143 6156
imp 6157 89
imp 6158 89
imp 1905 6159
imp 6160 89
imp 6161 89
imp 6107 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6101 6167
imp 6101 89
imp 6169 1314
imp 6170 89
imp 6168 6171
imp 6172 89
imp 6173 89
imp 2898 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6106 1314
imp 1261 6124
all 6181
all 6182
imp 6183 1448
imp 6184 89
imp 6185 89
imp 262 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 1907
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 6156
imp 6200 89
imp 6201 89
imp 1940 6202
imp 6203 89
imp 6204 89
imp 6180 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6101 6210
imp 6169 1496
imp 6212 89
imp 6211 6213
imp 6214 89
imp 6215 89
imp 3849 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
+ 1 606
= 5 6222
imp 6221 6223
imp 6179 6224
all 6225
= 4073 0
imp 6227 2554
= 319 3873
imp 6229 89
all 6230
imp 6231 89
= 7 4293
imp 6233 89
all 6234
imp 6235 89
* 3873 599
+ 6237 1
= 6238 127
imp 6239 89
imp 6236 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6232 6245
imp 6246 89
imp 6228 6247
imp 6248 89
= 59 4293
imp 6250 89
all 6251
imp 6252 89
= 1 3873
imp 1745 6254
imp 6253 6255
all 6256
imp 6257 89
imp 4793 6258
imp 6259 89
= 3873 0
imp 6261 206
= 319 4293
imp 6263 89
all 6264
imp 6265 89
= 7 4398
imp 6267 89
all 6268
imp 6269 89
* 4293 5
+ 6271 1
= 6272 142
imp 6273 89
imp 6270 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6266 6279
imp 6280 89
imp 6262 6281
imp 6282 89
= 59 4754
imp 6284 89
all 6285
imp 6286 89
= 1 4195
imp 1745 6288
imp 6287 6289
all 6290
imp 6291 89
imp 6147 6292
imp 6293 89
+ 4754 1
= 6295 51
imp 6296 89
all 6297
imp 6298 89
imp 6299 1431
v n26
* 5 6301
s 6302
+ 6303 1
= 6304 288
imp 6305 89
all 6306
imp 6307 89
+ 293 6302
= 142 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6308 6314
imp 6315 89
imp 281 6316
imp 1373 6317
all 6318
all 6319
imp 6320 1393
imp 6321 89
imp 6322 89
imp 262 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 1907
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
= 247 4754
imp 6337 89
all 6338
imp 6339 89
* 4754 1
= 6341 5
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 1913 6346
imp 6340 6347
imp 6348 89
imp 6336 6349
imp 6350 89
imp 6351 89
imp 1905 6352
imp 6353 89
imp 6354 89
imp 6300 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6294 6360
imp 6294 89
imp 6362 1314
imp 6363 89
imp 6361 6364
imp 6365 89
imp 6366 89
imp 5879 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6299 1314
imp 1261 6317
all 6374
all 6375
imp 6376 1448
imp 6377 89
imp 6378 89
imp 262 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 1907
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 6349
imp 6393 89
imp 6394 89
imp 1940 6395
imp 6396 89
imp 6397 89
imp 6373 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6294 6403
imp 6362 1496
imp 6405 89
imp 6404 6406
imp 6407 89
imp 6408 89
imp 2053 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 3699
imp 6372 6415
all 6416
all 6417
imp 6283 6418
imp 5698 6419
= 4293 0
imp 6421 206
= 319 4398
imp 6423 89
all 6424
imp 6425 89
= 7 4591
imp 6427 89
all 6428
imp 6429 89
* 4398 5
+ 6431 1
= 6432 17
imp 6433 89
imp 6430 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6426 6439
imp 6440 89
imp 6422 6441
imp 6442 89
v n22
= 59 6444
imp 6445 89
all 6446
imp 6447 89
= 1 4754
imp 1745 6449
imp 6448 6450
all 6451
imp 6452 89
imp 6340 6453
imp 6454 89
+ 6444 1
= 6456 51
imp 6457 89
all 6458
imp 6459 89
imp 6460 1431
v n27
* 5 6462
s 6463
+ 6464 1
= 6465 288
imp 6466 89
all 6467
imp 6468 89
+ 293 6463
= 142 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
imp 281 6477
imp 1373 6478
all 6479
all 6480
imp 6481 1393
imp 6482 89
imp 6483 89
imp 262 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 1907
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
= 247 6444
imp 6498 89
all 6499
imp 6500 89
* 6444 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 1913 6507
imp 6501 6508
imp 6509 89
imp 6497 6510
imp 6511 89
imp 6512 89
imp 1905 6513
imp 6514 89
imp 6515 89
imp 6461 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6455 6521
imp 6455 89
imp 6523 1314
imp 6524 89
imp 6522 6525
imp 6526 89
imp 6527 89
imp 1896 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6460 1314
imp 1261 6478
all 6535
all 6536
imp 6537 1448
imp 6538 89
imp 6539 89
imp 262 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 1907
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 6510
imp 6554 89
imp 6555 89
imp 1940 6556
imp 6557 89
imp 6558 89
imp 6534 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6455 6564
imp 6523 1496
imp 6566 89
imp 6565 6567
imp 6568 89
imp 6569 89
imp 2053 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 3699
imp 6533 6576
all 6577
all 6578
imp 6443 6579
imp 5933 6580
all 6581
spec 3737 4073 4129
spec 6582 17 6583
spec 6420 282 6584
mp 6260 6585 4129
mp 6249 6586 4129
spec 6226 1 6587
spec 6090 127 6588
mp 5776 6589 4129
mp 5922 6590 4129
refl 13
law 6592
subst 5845 1 5793 6591 6593
subst 5792 5794 5789 5844 6594
* 1377 777
s 6596
= 184 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 17
= 810 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
* 1377 1330
s 6611
= 752 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 127
= 1592 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
* 2871 1592
s 6626
= 649 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 142
= 2563 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
* 2871 810
s 6641
= 752 6642
imp 6643 89
all 6644
imp 6645 89
* 1 6642
+ 6647 127
= 1330 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
imp 1896 6082
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
= 3814 42
imp 6660 6661
imp 6655 6662
imp 6640 6663
* 3479 2563
s 6665
= 3330 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 282
= 3814 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
* 3479 1330
s 6680
= 184 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 17
= 1592 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 2898 6216
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
= 4068 13
imp 6699 6700
imp 6694 6701
imp 6679 6702
all 6703
* 2953 3814
s 6705
= 752 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 127
= 4068 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
* 2953 1592
s 6720
= 184 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 17
= 2563 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
= 4073 13
imp 6414 6735
imp 6734 6736
imp 6719 6737
all 6738
all 6739
= 2556 4068
imp 6741 89
all 6742
imp 6743 89
= 4524 4068
imp 6745 89
all 6746
imp 6747 89
= 2556 1377
imp 6749 89
all 6750
imp 6751 89
= 4698 2871
imp 6753 89
all 6754
imp 6755 89
= 3946 5
imp 6757 89
all 6758
imp 6759 89
= 4698 5
imp 6761 89
all 6762
imp 6763 89
imp 6760 6764
imp 6756 6765
+ 810 1
= 6767 17
imp 6768 89
all 6769
imp 6770 89
= 6767 5
imp 6772 89
all 6773
imp 6774 89
imp 123 6775
imp 6771 6776
all 6777
spec 140 599 4129
spec 6778 876 6779
spec 6766 3814 6780
spec 117 599 4129
mp 6752 6781 6782
mp 6748 6783 4129
mp 6744 4129 6784
spec 6740 17 6785
spec 6704 5 6786
spec 6664 1 6787
mp 6625 6788 4129
mp 6610 6789 4129
mp 5776 6790 4129
subst 5791 13 5789 6595 6791
mp 5790 4129 6792
intro 6793
gen 6794
mp 5778 5788 6795
intro 6796
dne 6797
intro 6798
mp 5680 4129 4129
intro 6800
intro 6801
mp 5682 4129 6802
intro 6803
dne 6804
mp 5680 6799 6805
intro 6806
mp 5678 4129 4129
intro 6808
intro 6809
mp 5682 4129 6810
intro 6811
dne 6812
mp 5678 6807 6813
intro 6814
s 876
* 6816 606
s 6817
= 649 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 142
= 777 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
* 6816 810
s 6832
= 3330 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 282
= 1330 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
* 876 810
s 6847
= 184 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 17
= 1330 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
= 4478 3814
imp 6862 89
all 6863
imp 6864 89
s 1377
* 6866 1330
s 6867
= 4478 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 599
= 1592 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
* 6866 777
s 6882
= 7 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 5
= 810 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
= 1 5798
imp 6897 89
imp 6249 6898
imp 6899 89
imp 6896 6900
imp 6610 6901
imp 6881 6902
imp 6625 6903
imp 6748 6904
= 3946 4073
imp 6906 89
all 6907
imp 6908 89
* 2961 1592
s 6910
= 4524 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 606
= 2563 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
= 184 6642
imp 6925 89
all 6926
imp 6927 89
+ 6647 17
= 1330 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
* 2961 810
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 1330 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6261 3935
* 4293 606
+ 6953 1
= 6954 142
imp 6955 89
imp 6270 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6266 6961
imp 6962 89
imp 6952 6963
imp 6964 89
= 1 4375
imp 6966 89
imp 6965 6967
imp 6968 89
imp 6951 6969
imp 6936 6970
imp 6924 6971
imp 6640 6972
imp 6909 6973
all 6974
+ 3479 1
= 6976 3873
imp 6977 89
all 6978
imp 6979 89
s 3479
* 6981 2563
s 6982
= 752 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 127
= 3814 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
* 6981 1330
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 1592 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 6421 1314
* 4398 127
+ 7013 1
= 7014 282
imp 7015 89
imp 6430 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 6426 7021
imp 7022 89
imp 7012 7023
imp 7024 89
imp 7025 4093
imp 7026 89
imp 7011 7027
imp 6694 7028
imp 6996 7029
imp 6679 7030
imp 6980 7031
all 7032
all 7033
+ 2953 1
= 7035 4293
imp 7036 89
all 7037
imp 7038 89
= 649 6706
imp 7040 89
all 7041
imp 7042 89
+ 6711 142
= 4068 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
s 2953
* 7052 3814
s 7053
= 752 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 127
= 4068 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
* 7052 1592
s 7068
= 7 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 5
= 2563 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
= 4398 0
imp 7083 1314
= 319 4591
imp 7085 89
all 7086
imp 7087 89
= 7 4195
imp 7089 89
all 7090
imp 7091 89
* 4591 127
+ 7093 1
= 7094 142
imp 7095 89
imp 7092 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7088 7101
imp 7102 89
imp 7084 7103
imp 7104 89
imp 7105 4093
imp 7106 89
imp 7082 7107
imp 6734 7108
imp 7067 7109
imp 7051 7110
imp 7039 7111
all 7112
all 7113
all 7114
= 3330 4398
imp 7116 89
all 7117
imp 7118 89
* 650 4068
s 7120
= 649 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 142
= 4073 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
* 4020 4068
s 7135
= 752 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 127
= 4073 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
* 650 2563
s 7150
= 184 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 17
= 3814 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
* 4020 2563
s 7165
= 7 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 5
= 3814 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
= 4591 0
imp 7180 1314
= 319 4195
imp 7182 89
all 7183
imp 7184 89
= 7 4754
imp 7186 89
all 7187
imp 7188 89
* 4195 127
+ 7190 1
= 7191 142
imp 7192 89
imp 7189 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7185 7198
imp 7199 89
imp 7181 7200
imp 7201 89
imp 7202 4093
imp 7203 89
imp 7179 7204
imp 7164 7205
imp 7149 7206
imp 7134 7207
imp 7119 7208
all 7209
all 7210
all 7211
all 7212
spec 7213 282 4129
spec 7115 5 7214
spec 7034 142 7215
spec 6975 1 7216
spec 6905 127 7217
mp 6865 7218 4129
mp 6861 7219 4129
mp 6846 7220 4129
mp 5634 7221 4129
mp 6831 7222 4129
mp 5683 6815 7223
mp 5655 4129 7224
intro 7225
gen 7226
mp 5636 5653 7227
intro 7228
dne 7229
mp 5619 4129 7230
intro 7231
gen 7232
mp 5586 5618 7233
intro 7234
dne 7235
intro 7236
intro 7237
intro 7238
gen 7239
gen 7240
gen 7241
intro 7242
intro 7243
gen 7244
mp 4892 5572 7245
mp 4275 4850 7246
intro 7247
intro 7248
intro 7249
intro 7250
intro 7251
intro 7252
intro 7253
gen 7254
gen 7255
gen 7256
gen 7257
gen 7258
gen 7259
gen 7260
gen 7261
gen 7262
mp 4122 4139 7263
intro 7264
imp 3758 1314
imp 1765 3761
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 3767 1514
imp 1508 7272
imp 7273 89
imp 7271 7274
imp 7275 89
imp 7276 89
imp 7266 7277
imp 7278 89
imp 7279 89
imp 1753 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 1752 7285
imp 7286 1788
imp 7287 89
imp 1360 3761
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 3767 1369
imp 1329 7294
imp 7295 89
imp 7293 7296
imp 7297 89
imp 7298 89
imp 3759 7299
imp 7300 89
imp 7301 89
imp 1721 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 1903 7307
imp 7308 3042
imp 7309 89
imp 7310 206
spec 3789 17 4129
spec 7311 5 7312
= 649 249
imp 7314 89
all 7315
imp 7316 89
+ 254 142
= 17 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 89
imp 942 7326
imp 7327 89
imp 7328 89
imp 262 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 1828 119
imp 7337 7338
all 7339
spec 1881 0 4129
spec 7340 1 7341
spec 7339 51 7342
mp 1828 7343 4129
mp 953 7344 4129
subst 1933 1 51 7345 4129
mp 7288 7313 7346
intro 7347
mp 2075 4129 4129
intro 7349
intro 7350
mp 3791 4129 7351
intro 7352
dne 7353
mp 2075 7348 7354
intro 7355
mp 1828 4129 4129
intro 7357
intro 7358
mp 3791 4129 7359
intro 7360
dne 7361
mp 1828 7356 7362
intro 7363
mp 3792 7364 4129
mp 1496 4129 7365
intro 7366
gen 7367
mp 3794 4129 7368
intro 7369
dne 7370
intro 7371
gen 7372
gen 7373
mp 3798 7265 7374
intro 7375
mp 2031 4129 4129
intro 7377
intro 7378
mp 3786 4129 7379
intro 7380
dne 7381
mp 2030 7382 4129
mp 206 4129 7383
intro 7384
imp 1305 3761
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 7274
imp 7391 89
imp 7392 89
imp 3759 7393
imp 7394 89
imp 7395 89
imp 1497 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 206
spec 3783 5 4129
spec 7402 1 7403
mp 3785 4129 4129
intro 7405
intro 7406
mp 3786 4129 7407
intro 7408
dne 7409
mp 2009 7410 4129
mp 3781 7404 7411
mp 206 4129 7412
intro 7413
mp 2030 7385 7414
intro 7415
dne 7416
intro 7417
gen 7418
gen 7419
mp 3790 7376 7420
intro 7421
= 8 51
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 2490 89
spec 3058 1 4129
spec 3057 51 7429
spec 125 1 4129
spec 124 51 7431
spec 3749 1 4129
mp 2490 7433 4129
mp 1061 7432 7434
mp 7426 4129 7435
intro 7436
mp 7428 7430 7437
mp 3783 4129 7438
intro 7439
spec 3756 1 4129
spec 3755 51 7441
mp 7426 7442 4129
mp 3783 4129 7443
intro 7444
mp 7427 7440 7445
intro 7446
dne 7447
gen 7448
mp 3784 7422 7449
intro 7450
imp 1717 1430
imp 1690 1652
all 7453
imp 2793 1499
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 1315 2642
imp 2542 7460
imp 7461 89
imp 7459 7462
imp 7463 89
imp 7464 89
imp 1498 7465
imp 7466 89
imp 7467 89
imp 2779 7468
imp 7469 89
imp 7470 2779
all 7471
all 7472
spec 1582 127 4129
spec 7473 17 7474
spec 7454 5 7475
spec 7452 1 7476
mp 1525 7477 4129
mp 1495 7478 4129
mp 1496 4129 7479
intro 7480
gen 7481
mp 1992 4129 7482
intro 7483
dne 7484
intro 7485
gen 7486
intro 7487
gen 7488
gen 7489
mp 3757 7451 7490
intro 7491
spec 3747 1 4129
spec 3746 51 7493
mp 2490 7494 4129
spec 97 1 4129
mp 97 7495 7496
intro 7497
gen 7498
mp 3750 7492 7499
intro 7500
imp 367 2351
imp 136 7502
spec 229 5 4129
spec 7503 1 7504
imp 207 136
imp 1012 7506
spec 3068 5 4129
spec 7507 1 7508
mp 1008 7509 4129
mp 207 7510 4129
mp 123 7505 7511
spec 3068 1 4129
spec 3067 5 7513
mp 371 7514 4129
mp 1913 7515 4129
mp 219 7512 7516
mp 119 4129 7517
intro 7518
subst 2003 5 0 4129 5070
subst 119 0 5 7520 4129
intro 7521
= 48 17
imp 7523 89
all 7524
imp 7525 89
spec 3743 5 4129
subst 503 1 0 4129 4129
mp 7526 7527 7528
mp 1496 7522 7529
refl 1
law 7531
subst 3608 1 5 7530 7532
mp 119 4129 7533
intro 7534
mp 207 7519 7535
intro 7536
dne 7537
mp 119 4129 7538
intro 7539
subst 3608 1 0 4129 7532
subst 2351 0 1 7541 4129
intro 7542
spec 3743 1 4129
subst 371 5 0 4129 4129
mp 3742 7544 7545
mp 206 7543 7546
mp 119 4129 7547
intro 7548
mp 1913 7540 7549
intro 7550
dne 7551
intro 7552
intro 7553
gen 7554
gen 7555
mp 3748 7501 7556
intro 7557
spec 49 1 4129
* 0 5
= 1 7560
refl 48
law 7562
subst 7561 48 5 4129 7563
subst 2351 48 0 7559 7564
mp 1496 4129 7565
intro 7566
gen 7567
mp 3741 4129 7568
intro 7569
dne 7570
intro 7571
gen 7572
mp 3744 7558 7573
intro 7574
imp 2554 1897
= 319 599
imp 7577 89
all 7578
imp 7579 89
= 7 599
imp 7581 89
all 7582
imp 7583 89
+ 1635 5
= 7585 282
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
imp 7580 7592
imp 7593 89
imp 7576 7594
imp 7595 89
imp 7596 89
all 7597
imp 1496 2899
= 2120 599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 466 7604
imp 7605 89
imp 328 7606
imp 7607 89
imp 7599 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
spec 2135 127 4129
spec 7613 142 7614
+ 5 127
= 17 7616
* 2563 1330
= 184 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 939
all 7623
all 7624
* 1330 777
s 7626
* 7627 5
s 7628
= 752 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 127
= 17 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
imp 7642 89
imp 7625 7643
imp 7644 89
imp 7645 89
imp 262 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
= 247 777
imp 7655 89
all 7656
imp 7657 89
= 59 810
imp 7659 89
all 7660
imp 7661 89
= 1 777
imp 1745 7663
imp 7662 7664
all 7665
imp 7666 89
imp 7658 7667
imp 7668 89
= 6767 51
imp 7670 89
all 7671
imp 7672 89
imp 7673 1314
* 5 4068
s 7675
+ 7676 1
= 7677 288
imp 7678 89
all 7679
imp 7680 89
+ 293 7675
= 142 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 281 7689
imp 1261 7690
all 7691
all 7692
imp 7693 1448
imp 7694 89
imp 7695 89
imp 262 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 1907
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
* 810 1
= 7710 5
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 1913 7715
imp 3802 7716
imp 7717 89
imp 7709 7718
imp 7719 89
imp 7720 89
imp 1940 7721
imp 7722 89
imp 7723 89
imp 7674 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7669 7729
imp 7669 89
imp 7731 1496
imp 7732 89
imp 7730 7733
imp 7734 89
imp 7735 89
imp 7654 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
* 3814 1592
= 184 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 939
all 7749
all 7750
* 1592 810
s 7752
* 7753 5
s 7754
= 752 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 127
= 17 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
imp 7768 89
imp 7751 7769
imp 7770 89
imp 7771 89
imp 262 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 2076
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
spec 2085 1219 4129
spec 7788 282 7789
+ 17 142
= 127 7791
= 142 1
imp 7673 1590
imp 2867 7690
all 7795
all 7796
imp 7797 2887
imp 7798 89
imp 7799 89
imp 262 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 1907
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 7718
imp 7814 89
imp 7815 89
imp 2907 7816
imp 7817 89
imp 7818 89
imp 7794 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7669 7824
imp 7731 1431
imp 7826 89
imp 7825 7827
imp 7828 89
imp 7829 89
imp 2898 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
+ 1330 1
= 7836 51
imp 7837 89
all 7838
imp 7839 89
imp 7840 1431
* 5 4073
s 7842
+ 7843 1
= 7844 288
imp 7845 89
all 7846
imp 7847 89
+ 293 7842
= 142 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7848 7854
imp 7855 89
imp 281 7856
imp 1373 7857
all 7858
all 7859
imp 7860 1393
imp 7861 89
imp 7862 89
imp 262 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 1907
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
* 1330 1
= 7877 5
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 1913 7882
imp 3853 7883
imp 7884 89
imp 7876 7885
imp 7886 89
imp 7887 89
imp 1905 7888
imp 7889 89
imp 7890 89
imp 7841 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 3813 7896
imp 3813 89
imp 7898 1314
imp 7899 89
imp 7897 7900
imp 7901 89
imp 7902 89
imp 7780 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7840 1314
imp 1261 7857
all 7910
all 7911
imp 7912 1448
imp 7913 89
imp 7914 89
imp 262 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 1907
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 7885
imp 7929 89
imp 7930 89
imp 1940 7931
imp 7932 89
imp 7933 89
imp 7909 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 3813 7939
imp 7898 1496
imp 7941 89
imp 7940 7942
imp 7943 89
imp 7944 89
imp 5879 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
= 5 4374
imp 7950 7951
imp 7908 7952
* 4068 2563
= 184 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 939
all 7959
all 7960
s 7618
* 7962 5
s 7963
= 752 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 127
= 17 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
imp 7977 89
imp 7961 7978
imp 7979 89
imp 7980 89
imp 262 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 3869 1431
imp 1373 3889
all 7991
all 7992
imp 7993 1393
imp 7994 89
imp 7995 89
imp 262 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 1907
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 3921
imp 8010 89
imp 8011 89
imp 1905 8012
imp 8013 89
imp 8014 89
imp 7990 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 3864 8020
imp 3934 1314
imp 8022 89
imp 8021 8023
imp 8024 89
imp 8025 89
imp 7989 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 3869 1314
imp 1261 3889
all 8033
all 8034
imp 8035 1448
imp 8036 89
imp 8037 89
imp 262 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 1907
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 3921
imp 8052 89
imp 8053 89
imp 1940 8054
imp 8055 89
imp 8056 89
imp 8032 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 3864 8062
imp 3934 1496
imp 8064 89
imp 8063 8065
imp 8066 89
imp 8067 89
imp 6045 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 6088
imp 8031 8074
all 8075
* 4073 777
= 184 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 939
all 8082
all 8083
* 3814 599
s 8085
* 8086 5
s 8087
= 752 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 127
= 17 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
imp 8101 89
imp 8084 8102
imp 8103 89
imp 8104 89
imp 262 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 4291 1431
imp 1373 4309
all 8115
all 8116
imp 8117 1393
imp 8118 89
imp 8119 89
imp 262 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 1907
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 4341
imp 8134 89
imp 8135 89
imp 1905 8136
imp 8137 89
imp 8138 89
imp 8114 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 4286 8144
imp 4354 1314
imp 8146 89
imp 8145 8147
imp 8148 89
imp 8149 89
imp 8113 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 2053 4359
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 3699
imp 8155 8161
all 8162
all 8163
spec 3705 599 4129
mp 2553 8165 4129
spec 8164 142 8166
spec 8076 1 8167
spec 7953 17 8168
mp 7741 8169 4129
mp 7835 8170 4129
+ 7618 606
= 184 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 939
all 8177
all 8178
+ 7626 282
s 8180
* 8181 5
s 8182
= 752 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 127
= 17 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
imp 8196 89
imp 8179 8197
imp 8198 89
imp 8199 89
imp 262 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 7673 2554
imp 5849 7690
all 8210
all 8211
imp 8212 5868
imp 8213 89
imp 8214 89
imp 262 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 1907
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 7718
imp 8229 89
imp 8230 89
imp 5881 8231
imp 8232 89
imp 8233 89
imp 8209 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 7669 8239
imp 7731 1590
imp 8241 89
imp 8240 8242
imp 8243 89
imp 8244 89
imp 8208 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
+ 7744 777
= 184 8251
imp 8252 89
all 8253
imp 8254 89
imp 8255 939
all 8256
all 8257
+ 7752 599
s 8259
* 8260 5
s 8261
= 752 8262
imp 8263 89
all 8264
imp 8265 89
* 1 8262
+ 8267 127
= 17 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
imp 8275 89
imp 8258 8276
imp 8277 89
imp 8278 89
imp 262 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 7840 3935
imp 1496 3935
imp 6015 7857
all 8290
all 8291
imp 8292 6034
imp 8293 89
imp 8294 89
imp 262 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 1907
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 7885
imp 8309 89
imp 8310 89
imp 8289 8311
imp 8312 89
imp 8313 89
imp 8288 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 3813 8319
imp 7898 2554
imp 8321 89
imp 8320 8322
imp 8323 89
imp 8324 89
imp 8287 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 7780 7945
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 7793
imp 8330 8336
+ 7954 810
= 184 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 939
all 8343
all 8344
s 8172
* 8346 5
s 8347
= 752 8348
imp 8349 89
all 8350
imp 8351 89
* 1 8348
+ 8353 127
= 17 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8352 8359
imp 8360 89
imp 8361 89
imp 8345 8362
imp 8363 89
imp 8364 89
imp 262 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 8026
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 7989 8068
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 119
imp 8378 8384
all 8385
* 4073 3814
+ 8387 777
= 184 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 939
all 8393
all 8394
+ 7744 599
s 8396
* 8397 5
s 8398
= 752 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 127
= 17 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
imp 8412 89
imp 8395 8413
imp 8414 89
imp 8415 89
imp 262 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 8150
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
= 184 8387
imp 8430 89
all 8431
imp 8432 89
imp 8433 939
all 8434
all 8435
s 7744
* 8437 5
s 8438
= 752 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 127
= 17 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
imp 8452 89
imp 8436 8453
imp 8454 89
imp 8455 89
imp 262 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 4359
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 119
imp 8429 8470
all 8471
all 8472
imp 4854 8473
= 7 810
imp 8475 89
all 8476
imp 8477 89
* 3873 810
+ 8479 777
= 184 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 939
all 8485
all 8486
* 4068 606
+ 8488 599
s 8489
* 8490 5
s 8491
= 752 8492
imp 8493 89
all 8494
imp 8495 89
* 1 8492
+ 8497 127
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8496 8503
imp 8504 89
imp 8505 89
imp 8487 8506
imp 8507 89
imp 8508 89
imp 262 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 4396 1431
imp 1373 4414
all 8519
all 8520
imp 8521 1393
imp 8522 89
imp 8523 89
imp 262 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 1907
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 4446
imp 8538 89
imp 8539 89
imp 1905 8540
imp 8541 89
imp 8542 89
imp 8518 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 4391 8548
imp 4459 1314
imp 8550 89
imp 8549 8551
imp 8552 89
imp 8553 89
imp 8517 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
= 184 8479
imp 8560 89
all 8561
imp 8562 89
imp 8563 939
all 8564
all 8565
s 8488
* 8567 5
s 8568
= 752 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 127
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
imp 262 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 4464
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 119
imp 8559 8600
all 8601
all 8602
imp 8478 8603
all 8604
spec 3238 599 4129
spec 8605 142 8606
spec 8474 5 8607
+ 2601 17
= 8609 599
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 1092 8614
= 319 606
imp 8616 89
all 8617
imp 8618 89
= 5 282
imp 3935 8620
imp 8615 89
imp 8619 8622
imp 8623 89
imp 8621 8624
mp 8623 4129 4129
intro 8626
intro 8627
mp 8625 4129 8628
intro 8629
dne 8630
= 319 246
imp 8632 89
all 8633
imp 8634 89
imp 3607 332
imp 8635 8636
imp 123 332
imp 328 8638
all 8639
spec 140 51 4129
spec 8640 246 8641
spec 8637 599 8642
spec 117 51 4129
mp 8635 8643 8644
mp 2542 4129 4129
intro 8646
intro 8647
mp 2552 4129 8648
intro 8649
dne 8650
mp 2542 8645 8651
mp 8619 8631 8652
mp 1092 4129 4129
intro 8654
intro 8655
mp 8615 8653 8656
intro 8657
dne 8658
mp 1092 8608 8659
spec 8386 127 8660
spec 8337 1 8661
imp 967 8325
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
* 599 142
+ 8668 5
* 606 282
+ 8670 17
= 1 8671
imp 8625 89
imp 3935 1590
+ 8670 1
= 8675 599
imp 8676 89
imp 4854 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8619 8682
imp 8683 89
imp 8674 8684
imp 8685 89
imp 3870 2554
= 319 777
imp 8688 89
all 8689
imp 8690 89
* 777 599
+ 8692 1
= 8693 606
imp 8694 89
imp 8478 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8691 8700
imp 8701 89
imp 8687 8702
imp 8703 89
imp 3870 2827
* 777 1
+ 8706 5
= 8707 606
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 4854 8712
imp 8713 89
imp 8691 8714
imp 8715 89
imp 8705 8716
imp 8717 89
imp 8718 8676
imp 8704 8719
= 777 0
imp 8721 1496
= 319 810
imp 8723 89
all 8724
imp 8725 89
= 7 1330
imp 8727 89
all 8728
imp 8729 89
* 810 17
+ 8731 1
= 8732 777
imp 8733 89
imp 8730 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8726 8739
imp 8740 89
imp 8722 8741
imp 8742 89
imp 8721 2547
+ 7710 5
= 8745 777
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8478 8750
imp 8751 89
imp 8726 8752
imp 8753 89
imp 8744 8754
imp 8755 89
* 777 5
+ 8757 1
= 8758 606
imp 8756 8759
imp 8743 8760
all 8761
= 2305 810
imp 8763 89
imp 2304 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 580 8769
imp 8770 89
imp 1498 8771
imp 8772 89
imp 1314 7663
= 2102 810
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 510 8779
imp 8780 89
imp 580 8781
imp 8782 89
imp 8774 8783
imp 8784 89
= 2087 777
imp 8785 8786
imp 8773 8787
all 8788
all 8789
spec 2374 282 4129
spec 8790 599 8791
spec 8762 142 8792
spec 8720 5 8793
mp 8686 8794 4129
mp 8673 8795 4129
refl 8669
law 8797
subst 8672 8669 282 8796 8798
subst 8667 282 8669 8799 4129
mp 8250 8662 8800
mp 7741 8801 4129
subst 7793 1 7791 8171 8802
mp 7792 4129 8803
intro 8804
gen 8805
mp 7743 7790 8806
intro 8807
dne 8808
mp 7617 4129 8809
intro 8810
gen 8811
mp 7598 7615 8812
intro 8813
dne 8814
intro 8815
intro 8816
gen 8817
gen 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
mp 3738 7575 8824
intro 8825
* 810 2871
= 184 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 939
all 8832
all 8833
* 606 876
s 8835
* 8836 5
s 8837
= 752 8838
imp 8839 89
all 8840
imp 8841 89
* 1 8838
+ 8843 127
= 17 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
imp 8851 89
imp 8834 8852
imp 8853 89
imp 8854 89
imp 262 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 3010
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
= 184 2871
imp 8869 89
all 8870
imp 8871 89
imp 8872 939
all 8873
all 8874
* 6816 5
s 8876
= 752 8877
imp 8878 89
all 8879
imp 8880 89
* 1 8877
+ 8882 127
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8881 8888
imp 8889 89
imp 8890 89
imp 8875 8891
imp 8892 89
imp 8893 89
imp 262 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 3693
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
+ 1 183
= 5 8908
imp 8907 8909
imp 8868 8910
all 8911
all 8912
imp 3703 8913
all 8914
* 777 0
= 184 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 939
all 8921
all 8922
* 599 0
s 8924
* 8925 5
s 8926
= 752 8927
imp 8928 89
all 8929
imp 8930 89
* 1 8927
+ 8932 127
= 17 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8931 8938
imp 8939 89
imp 8940 89
imp 8923 8941
imp 8942 89
imp 8943 89
imp 262 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 1934
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 1828 1962
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
= 5 4941
imp 8962 8963
imp 8957 8964
all 8965
all 8966
ind 3703
imp 1828 1934
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 1828 2947
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 1828 3693
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 2351
imp 8978 8984
imp 1828 3166
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 1828 3226
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 119
imp 8990 8996
all 8997
imp 8962 119
imp 8973 8999
all 9000
all 9001
spec 1972 0 4129
spec 9002 17 9003
spec 8998 5 9004
spec 8985 1 9005
imp 967 2947
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
* 17 0
mul0 17
law 9013
subst 9011 9012 0 9014 4129
mp 8973 9006 9015
mp 8962 9016 4129
subst 2351 1 4941 5078 9017
intro 9018
intro 9019
gen 9020
gen 9021
mp 8967 8968 9022
imp 3231 89
all 9024
* 1592 1330
= 184 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 939
all 9031
all 9032
s 3615
* 9034 5
s 9035
= 752 9036
imp 9037 89
all 9038
imp 9039 89
* 1 9036
+ 9041 127
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9040 9047
imp 9048 89
imp 9049 89
imp 9033 9050
imp 9051 89
imp 9052 89
imp 262 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 2076
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
spec 2085 436 4129
spec 9069 127 9070
+ 5 386
= 17 9072
= 4698 51
imp 9074 89
all 9075
imp 9076 89
imp 9077 1314
* 5 3814
s 9079
+ 9080 1
= 9081 288
imp 9082 89
all 9083
imp 9084 89
+ 293 9079
= 142 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9085 9091
imp 9092 89
imp 281 9093
imp 1261 9094
all 9095
all 9096
imp 9097 1448
imp 9098 89
imp 9099 89
imp 262 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 1907
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
= 8706 5
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 1913 9118
imp 7658 9119
imp 9120 89
imp 9113 9121
imp 9122 89
imp 9123 89
imp 1940 9124
imp 9125 89
imp 9126 89
imp 9078 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 2553 9132
imp 2553 89
imp 9134 1496
imp 9135 89
imp 9133 9136
imp 9137 89
imp 9138 89
imp 2898 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 5879 2076
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
spec 2085 127 4129
spec 9154 142 9155
+ 17 648
= 127 9157
imp 9077 1496
= 876 0
imp 9160 1496
imp 1092 9094
all 9162
all 9163
imp 9164 1127
imp 9165 89
imp 9166 89
imp 262 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
= 64 1377
imp 9176 89
imp 9175 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9160 89
imp 9183 9118
imp 7658 9184
imp 9185 89
imp 9182 9186
imp 9187 89
imp 9188 89
imp 9161 9189
imp 9190 89
imp 9191 89
imp 9159 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 2553 9197
imp 9134 206
imp 9199 89
imp 9198 9200
imp 9201 89
imp 9202 89
all 9203
= 1377 0
imp 9205 1496
= 64 2871
imp 9207 89
imp 1138 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9205 89
imp 9214 1563
imp 1561 9215
imp 9216 89
imp 9213 9217
imp 9218 89
imp 9219 89
imp 9206 9220
imp 9221 89
imp 9222 89
imp 1548 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 2009 9228
imp 9229 2032
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
spec 2038 648 4129
spec 9234 282 9235
+ 127 650
= 142 9237
= 282 1
+ 25 51
+ 13 51
+ 142 876
= 9241 9242
imp 7673 1431
imp 1373 7690
all 9245
all 9246
imp 9247 1393
imp 9248 89
imp 9249 89
imp 262 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 1907
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 7718
imp 9264 89
imp 9265 89
imp 1905 9266
imp 9267 89
imp 9268 89
imp 9244 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 7669 9274
imp 7731 1314
imp 9276 89
imp 9275 9277
imp 9278 89
imp 9279 89
imp 5879 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
* 2563 1592
= 184 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 939
all 9291
all 9292
s 3105
* 9294 5
s 9295
= 752 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 127
= 17 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 89
imp 9293 9310
imp 9311 89
imp 9312 89
imp 262 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 7830
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
* 3814 2563
= 184 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 939
all 9332
all 9333
s 9026
* 9335 5
s 9336
= 752 9337
imp 9338 89
all 9339
imp 9340 89
* 1 9337
+ 9342 127
= 17 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9341 9348
imp 9349 89
imp 9350 89
imp 9334 9351
imp 9352 89
imp 9353 89
imp 262 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 7840 2554
imp 5849 7857
all 9364
all 9365
imp 9366 5868
imp 9367 89
imp 9368 89
imp 262 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 1907
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 7885
imp 9383 89
imp 9384 89
imp 5881 9385
imp 9386 89
imp 9387 89
imp 9363 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 3813 9393
imp 7898 1590
imp 9395 89
imp 9394 9396
imp 9397 89
imp 9398 89
imp 9362 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 6045 7945
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
= 127 4379
imp 9409 9410
imp 9404 9411
* 4068 3814
= 184 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 939
all 9418
all 9419
s 9286
* 9421 5
s 9422
= 752 9423
imp 9424 89
all 9425
imp 9426 89
* 1 9423
+ 9428 127
= 17 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9427 9434
imp 9435 89
imp 9436 89
imp 9420 9437
imp 9438 89
imp 9439 89
imp 262 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 8026
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 3849 8068
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 6223
imp 9453 9459
all 9460
spec 9461 17 4129
spec 9412 5 9462
mp 9326 9463 4129
mp 9285 9464 4129
refl 17
law 9466
subst 1746 17 5798 9465 9467
+ 5800 5
+ 9469 51
+ 1 876
= 9470 9471
= 184 3822
imp 9473 89
all 9474
imp 9475 89
imp 9476 939
all 9477
all 9478
* 6981 5
s 9480
= 752 9481
imp 9482 89
all 9483
imp 9484 89
* 1 9481
+ 9486 127
= 17 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9485 9492
imp 9493 89
imp 9494 89
imp 9479 9495
imp 9496 89
imp 9497 89
imp 262 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 8245
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 7840 1590
imp 2867 7857
all 9513
all 9514
imp 9515 2887
imp 9516 89
imp 9517 89
imp 262 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 1907
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 7885
imp 9532 89
imp 9533 89
imp 2907 9534
imp 9535 89
imp 9536 89
imp 9512 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 3813 9542
imp 7898 1431
imp 9544 89
imp 9543 9545
imp 9546 89
imp 9547 89
imp 6045 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
s 2563
= 184 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 939
all 9559
all 9560
* 7052 5
s 9562
= 752 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 127
= 17 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
imp 9576 89
imp 9561 9577
imp 9578 89
imp 9579 89
imp 262 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 8325
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 7673 1496
imp 1092 7690
all 9595
all 9596
imp 9597 1127
imp 9598 89
imp 9599 89
imp 262 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 9208
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9214 7715
imp 3802 9614
imp 9615 89
imp 9613 9616
imp 9617 89
imp 9618 89
imp 9206 9619
imp 9620 89
imp 9621 89
imp 9594 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 7669 9627
imp 7731 206
imp 9629 89
imp 9628 9630
imp 9631 89
= 142 25
imp 9632 9633
imp 9593 9634
imp 9553 9635
imp 3869 2554
imp 5849 3889
all 9638
all 9639
imp 9640 5868
imp 9641 89
imp 9642 89
imp 262 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 1907
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 3921
imp 9657 89
imp 9658 89
imp 5881 9659
imp 9660 89
imp 9661 89
imp 9637 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 3864 9667
imp 3934 1590
imp 9669 89
imp 9668 9670
imp 9671 89
imp 9672 89
imp 3849 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
s 3814
= 184 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 939
all 9684
all 9685
s 3822
* 9687 5
s 9688
= 752 9689
imp 9690 89
all 9691
imp 9692 89
* 1 9689
+ 9694 127
= 17 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9693 9700
imp 9701 89
imp 9702 89
imp 9686 9703
imp 9704 89
imp 9705 89
imp 262 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 8026
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 7840 1496
= 2871 0
imp 9721 1496
imp 1092 7857
all 9723
all 9724
imp 9725 1127
imp 9726 89
imp 9727 89
imp 262 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
= 64 3479
imp 9737 89
imp 9736 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9721 89
imp 9744 7882
imp 3853 9745
imp 9746 89
imp 9743 9747
imp 9748 89
imp 9749 89
imp 9722 9750
imp 9751 89
imp 9752 89
imp 9720 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 3813 9758
imp 7898 206
imp 9760 89
imp 9759 9761
imp 9762 89
= 5 128
imp 9763 9764
imp 9719 9765
imp 9678 9766
all 9767
= 184 4068
imp 9769 89
all 9770
imp 9771 89
imp 9772 939
all 9773
all 9774
* 9554 5
s 9776
= 752 9777
imp 9778 89
all 9779
imp 9780 89
* 1 9777
+ 9782 127
= 17 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9781 9788
imp 9789 89
imp 9790 89
imp 9775 9791
imp 9792 89
imp 9793 89
imp 262 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 4291 1590
imp 2867 4309
all 9804
all 9805
imp 9806 2887
imp 9807 89
imp 9808 89
imp 262 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 1907
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 4341
imp 9823 89
imp 9824 89
imp 2907 9825
imp 9826 89
imp 9827 89
imp 9803 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 4286 9833
imp 4354 1431
imp 9835 89
imp 9834 9836
imp 9837 89
imp 9838 89
imp 9802 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
= 184 5087
imp 9845 89
all 9846
imp 9847 89
imp 9848 939
all 9849
all 9850
s 9554
* 9852 5
s 9853
= 752 9854
imp 9855 89
all 9856
imp 9857 89
* 1 9854
+ 9859 127
= 17 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9858 9865
imp 9866 89
imp 9867 89
imp 9851 9868
imp 9869 89
imp 9870 89
imp 262 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 8150
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 3869 1496
= 3479 0
imp 9886 1496
imp 1092 3889
all 9888
all 9889
imp 9890 1127
imp 9891 89
imp 9892 89
imp 262 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
= 64 2953
imp 9902 89
imp 9901 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9886 89
imp 9909 3918
imp 3912 9910
imp 9911 89
imp 9908 9912
imp 9913 89
imp 9914 89
imp 9887 9915
imp 9916 89
imp 9917 89
imp 9885 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 3864 9923
imp 3934 206
imp 9925 89
imp 9924 9926
imp 9927 89
imp 9928 3045
imp 9884 9929
imp 9844 9930
all 9931
all 9932
= 184 4073
imp 9934 89
all 9935
imp 9936 89
imp 9937 939
all 9938
all 9939
* 9679 5
s 9941
= 752 9942
imp 9943 89
all 9944
imp 9945 89
* 1 9942
+ 9947 127
= 17 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9946 9953
imp 9954 89
imp 9955 89
imp 9940 9956
imp 9957 89
imp 9958 89
imp 262 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 2947
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
= 184 5172
imp 9973 89
all 9974
imp 9975 89
imp 9976 939
all 9977
all 9978
s 9679
* 9980 5
s 9981
= 752 9982
imp 9983 89
all 9984
imp 9985 89
* 1 9982
+ 9987 127
= 17 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9986 9993
imp 9994 89
imp 9995 89
imp 9979 9996
imp 9997 89
imp 9998 89
imp 262 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 3010
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
= 2953 0
imp 10013 1496
= 64 3822
imp 10015 89
imp 1360 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10013 89
imp 10022 1369
imp 1329 10023
imp 10024 89
imp 10021 10025
imp 10026 89
imp 10027 89
imp 10014 10028
imp 10029 89
imp 10030 89
imp 1721 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 1903 10036
imp 10037 3042
imp 10038 89
imp 10039 3045
imp 10012 10040
imp 9972 10041
all 10042
all 10043
all 10044
spec 3052 282 4129
spec 10045 599 10046
spec 9933 5 10047
spec 9768 127 10048
spec 9636 1 10049
mp 9285 10050 4129
mp 9511 10051 4129
mp 9202 10052 4129
refl 127
law 10054
subst 1897 127 8 10053 10055
= 9470 1
+ 1 5798
+ 51 10058
+ 8 650
+ 18 876
= 1 10061
= 10061 1
+ 51 282
+ 13 10064
+ 51 599
+ 4091 10066
= 10067 1
+ 51 5798
+ 1 10069
+ 5 319
+ 51 8
= 10071 10072
spec 34 1 4129
spec 33 51 10074
spec 10073 5798 10075
+ 5 10064
+ 1 10077
+ 17 10066
+ 5 10079
= 10080 8
+ 17 319
+ 51 25
= 10082 10083
+ 127 8
+ 5 128
= 10085 10086
all 10087
spec 34 5 4129
spec 10088 51 10089
spec 10084 282 10090
refl 10078
law 10092
subst 10081 10077 10069 10091 10093
+ 4091 1
= 10095 31
spec 23 1 4129
spec 22 5 10097
spec 10096 10064 10098
subst 10068 10078 10070 10094 10099
subst 10068 10070 10059 10076 10100
+ 13 650
+ 4091 876
= 10103 10095
= 876 1
+ 282 51
spec 5826 51 5827
+ 599 51
= 1 10108
= 10108 1
+ 282 0
s 10111
+ 599 0
s 10113
= 10114 208
add0 282
law 10116
refl 10112
law 10118
subst 10115 10111 282 10117 10119
addS 282 0
law 10121
subst 10110 10112 650 10120 10122
refl 10106
law 10124
subst 10109 10106 650 10123 10125
subst 10105 10106 10064 10107 10126
refl 10102
law 10128
subst 10104 650 10064 10127 10129
= 10061 9471
= 25 42
spec 15 5 4129
spec 10132 1 10133
refl 10060
law 10135
subst 10131 8 13 10134 10136
subst 10063 10102 10065 10130 10137
subst 10063 10065 10059 10101 10138
subst 10062 10060 10059 10139 10136
+ 10058 51
+ 5 5800
+ 10142 51
= 10143 1
+ 5798 51
+ 1 10145
+ 5800 51
+ 5 10147
= 10148 8
= 10147 1
+ 5 10106
+ 17 10108
= 10152 25
refl 10151
law 10154
subst 10153 10106 10064 10107 10155
+ 5800 1
+ 17 1584
= 10157 10158
= 174 10085
all 10160
spec 23 5 4129
spec 10161 282 10162
spec 10159 51 10163
subst 10150 10151 10077 10156 10164
subst 10150 10077 10069 10091 10165
refl 10146
law 10167
subst 10149 10145 10069 10166 10168
+ 10142 1
+ 5 10157
= 10170 10171
spec 22 5798 10097
spec 10172 51 10173
subst 10144 10146 10070 10169 10174
subst 10144 10070 10059 10076 10175
= 9470 3469
+ 5798 1
= 9469 1
+ 5 4374
spec 10088 1 10089
spec 32 282 10181
+ 599 5
+ 17 10183
= 10184 25
spec 5826 1 5827
refl 5815
law 10187
subst 10185 1425 4374 10186 10188
spec 10159 1 10163
subst 10179 5815 10180 10189 10190
subst 10179 10180 10058 10182 10191
+ 10178 51
refl 10193
law 10194
subst 10177 10178 10058 10192 10195
subst 10057 10141 10059 10176 10196
subst 10057 10059 10060 10140 10197
subst 9472 8 127 10056 10198
subst 9243 5798 17 9468 10199
* 2563 3822
= 184 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 939
all 10206
all 10207
s 3480
* 10209 5
s 10210
= 752 10211
imp 10212 89
all 10213
imp 10214 89
* 1 10211
+ 10216 127
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10215 10222
imp 10223 89
imp 10224 89
imp 10208 10225
imp 10226 89
imp 10227 89
imp 262 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 7673 3935
imp 6015 7690
all 10238
all 10239
imp 10240 6034
imp 10241 89
imp 10242 89
imp 262 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 1907
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 7718
imp 10257 89
imp 10258 89
imp 8289 10259
imp 10260 89
imp 10261 89
imp 10237 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 7669 10267
imp 7731 2554
imp 10269 89
imp 10268 10270
imp 10271 89
imp 10272 89
imp 10236 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
* 3814 9554
= 184 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 939
all 10284
all 10285
* 1592 2953
s 10287
* 10288 5
s 10289
= 752 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 127
= 17 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
imp 10303 89
imp 10286 10304
imp 10305 89
imp 10306 89
imp 262 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 7840 3870
imp 3818 7857
all 10317
all 10318
imp 10319 3838
imp 10320 89
imp 10321 89
imp 262 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 1907
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 7885
imp 10336 89
imp 10337 89
imp 3872 10338
imp 10339 89
imp 10340 89
imp 10316 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 3813 10346
imp 7898 3935
imp 10348 89
imp 10347 10349
imp 10350 89
imp 10351 89
imp 10315 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
+ 128 51
= 282 10358
imp 9632 10359
imp 9404 10360
imp 10357 10361
* 4068 9679
= 184 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 939
all 10368
all 10369
s 10201
* 10371 5
s 10372
= 752 10373
imp 10374 89
all 10375
imp 10376 89
* 1 10373
+ 10378 127
= 17 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
imp 10386 89
imp 10370 10387
imp 10388 89
imp 10389 89
imp 262 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 3869 8721
imp 1496 8721
imp 9772 3889
all 10401
all 10402
imp 10403 9791
imp 10404 89
imp 10405 89
imp 262 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 1907
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 3921
imp 10420 89
imp 10421 89
imp 10400 10422
imp 10423 89
imp 10424 89
imp 10399 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 3864 10430
imp 3934 3870
imp 10432 89
imp 10431 10433
imp 10434 89
imp 10435 89
imp 10398 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
= 599 3593
imp 9763 10442
imp 9453 10443
imp 10441 10444
all 10445
* 4073 5087
= 184 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 939
all 10452
all 10453
s 10279
* 10455 5
s 10456
= 752 10457
imp 10458 89
all 10459
imp 10460 89
* 1 10457
+ 10462 127
= 17 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10461 10468
imp 10469 89
imp 10470 89
imp 10454 10471
imp 10472 89
imp 10473 89
imp 262 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 9839
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
* 4073 4068
= 184 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 939
all 10493
all 10494
s 9327
* 10496 5
s 10497
= 752 10498
imp 10499 89
all 10500
imp 10501 89
* 1 10498
+ 10503 127
= 17 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10502 10509
imp 10510 89
imp 10511 89
imp 10495 10512
imp 10513 89
imp 10514 89
imp 262 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 8150
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 9928 3594
imp 10528 10529
imp 10487 10530
all 10531
all 10532
* 3873 3479
= 184 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 939
all 10539
all 10540
* 4068 1377
s 10542
* 10543 5
s 10544
= 752 10545
imp 10546 89
all 10547
imp 10548 89
* 1 10545
+ 10550 127
= 17 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10549 10556
imp 10557 89
imp 10558 89
imp 10541 10559
imp 10560 89
imp 10561 89
imp 262 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 4396 1590
imp 2867 4414
all 10572
all 10573
imp 10574 2887
imp 10575 89
imp 10576 89
imp 262 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 1907
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 4446
imp 10591 89
imp 10592 89
imp 2907 10593
imp 10594 89
imp 10595 89
imp 10571 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 4391 10601
imp 4459 1431
imp 10603 89
imp 10602 10604
imp 10605 89
imp 10606 89
imp 10570 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 8594 8554
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 4291 1496
imp 1092 4309
all 10619
all 10620
imp 10621 1127
imp 10622 89
imp 10623 89
imp 262 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 3567
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 3573 4338
imp 4332 10638
imp 10639 89
imp 10637 10640
imp 10641 89
imp 10642 89
imp 3565 10643
imp 10644 89
imp 10645 89
imp 10618 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 4286 10651
imp 4354 206
imp 10653 89
imp 10652 10654
imp 10655 89
imp 10656 3594
imp 10617 10657
imp 10612 10658
all 10659
all 10660
all 10661
imp 7669 10662
spec 3602 599 4129
spec 10663 282 10664
mp 2553 10665 4129
spec 10533 142 10666
spec 10446 17 10667
spec 10362 1 10668
mp 10278 10669 4129
mp 9326 10670 4129
mp 9202 10671 4129
subst 9239 9240 9237 10200 10672
mp 9238 4129 10673
intro 10674
gen 10675
mp 9204 9236 10676
intro 10677
dne 10678
mp 9158 4129 10679
intro 10680
gen 10681
mp 9146 9156 10682
intro 10683
dne 10684
mp 9073 4129 10685
intro 10686
gen 10687
mp 9025 9071 10688
intro 10689
dne 10690
intro 10691
intro 10692
gen 10693
gen 10694
intro 10695
gen 10696
mp 8915 9023 10697
intro 10698
gen 10699
mp 3706 8826 10700
intro 10701
= 282 208
imp 10703 89
all 10704
= 319 282
imp 10706 89
all 10707
imp 10708 89
spec 425 142 4129
spec 8637 142 8642
mp 8635 10711 8644
mp 1329 4129 4129
intro 10713
intro 10714
mp 2904 4129 10715
intro 10716
dne 10717
mp 1329 10712 10718
mp 10709 10710 10719
+ 18 51
= 127 10721
+ 9286 606
= 184 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 939
all 10728
all 10729
+ 3105 282
s 10731
* 10732 5
s 10733
= 752 10734
imp 10735 89
all 10736
imp 10737 89
* 1 10734
+ 10739 127
= 17 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10738 10745
imp 10746 89
imp 10747 89
imp 10730 10748
imp 10749 89
imp 10750 89
imp 262 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 7736
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
+ 9327 777
= 184 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 939
all 10772
all 10773
+ 9026 599
s 10775
* 10776 5
s 10777
= 752 10778
imp 10779 89
all 10780
imp 10781 89
* 1 10778
+ 10783 127
= 17 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10782 10789
imp 10790 89
imp 10791 89
imp 10774 10792
imp 10793 89
imp 10794 89
imp 262 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 2076
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
+ 2657 1
spec 2085 10812 4129
spec 10811 282 10813
+ 2654 51
= 142 10815
= 3488 0
imp 10817 1496
= 64 8827
imp 10819 89
imp 9608 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10817 89
imp 10826 7715
imp 3802 10827
imp 10828 89
imp 10825 10829
imp 10830 89
imp 10831 89
imp 10818 10832
imp 10833 89
imp 10834 89
imp 9594 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 7669 10840
imp 10841 9630
imp 10842 89
imp 10843 89
all 10844
= 8827 0
imp 10846 1496
= 64 3480
imp 10848 89
imp 1138 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10846 89
imp 10855 1563
imp 1561 10856
imp 10857 89
imp 10854 10858
imp 10859 89
imp 10860 89
imp 10847 10861
imp 10862 89
imp 10863 89
imp 1548 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 2009 10869
imp 10870 2032
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
* 599 650
spec 2038 10876 4129
spec 10875 599 10877
+ 142 127
+ 10879 51
= 282 10880
= 599 1
+ 282 142
+ 10883 51
= 13 10884
imp 9362 8325
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10803 7903
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
+ 9413 810
= 184 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 939
all 10901
all 10902
s 10723
* 10904 5
s 10905
= 752 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 127
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
imp 10919 89
imp 10903 10920
imp 10921 89
imp 10922 89
imp 262 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 3869 1590
imp 2867 3889
all 10933
all 10934
imp 10935 2887
imp 10936 89
imp 10937 89
imp 262 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 1907
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 3921
imp 10952 89
imp 10953 89
imp 2907 10954
imp 10955 89
imp 10956 89
imp 10932 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 3864 10962
imp 3934 1431
imp 10964 89
imp 10963 10965
imp 10966 89
imp 10967 89
imp 10931 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 9448 8068
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 2351
imp 10973 10979
+ 10488 1330
= 184 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 939
all 10986
all 10987
s 10767
* 10989 5
s 10990
= 752 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 127
= 17 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
imp 11004 89
imp 10988 11005
imp 11006 89
imp 11007 89
imp 262 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 8150
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 10523 4359
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 119
imp 11021 11027
all 11028
= 752 777
imp 11030 89
all 11031
imp 11032 89
* 3873 4073
+ 11034 777
= 184 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 939
all 11040
all 11041
+ 9413 599
s 11043
* 11044 5
s 11045
= 752 11046
imp 11047 89
all 11048
imp 11049 89
* 1 11046
+ 11051 127
= 17 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11050 11057
imp 11058 89
imp 11059 89
imp 11042 11060
imp 11061 89
imp 11062 89
imp 262 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 8554
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
= 184 11034
imp 11077 89
all 11078
imp 11079 89
imp 11080 939
all 11081
all 11082
s 9413
* 11084 5
s 11085
= 752 11086
imp 11087 89
all 11088
imp 11089 89
* 1 11086
+ 11091 127
= 17 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11090 11097
imp 11098 89
imp 11099 89
imp 11083 11100
imp 11101 89
imp 11102 89
imp 262 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 4464
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 119
imp 11076 11117
all 11118
all 11119
imp 8478 11120
* 4293 810
+ 11122 777
= 184 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 939
all 11128
all 11129
* 4073 606
+ 11131 599
s 11132
* 11133 5
s 11134
= 752 11135
imp 11136 89
all 11137
imp 11138 89
* 1 11135
+ 11140 127
= 17 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11139 11146
imp 11147 89
imp 11148 89
imp 11130 11149
imp 11150 89
imp 11151 89
imp 262 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 4589 1431
imp 1373 4607
all 11162
all 11163
imp 11164 1393
imp 11165 89
imp 11166 89
imp 262 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 1907
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 4635
imp 11181 89
imp 11182 89
imp 1905 11183
imp 11184 89
imp 11185 89
imp 11161 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 4584 11191
imp 4648 1314
imp 11193 89
imp 11192 11194
imp 11195 89
imp 11196 89
imp 11160 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 184 11122
imp 11203 89
all 11204
imp 11205 89
imp 11206 939
all 11207
all 11208
s 11131
* 11210 5
s 11211
= 752 11212
imp 11213 89
all 11214
imp 11215 89
* 1 11212
+ 11217 127
= 17 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11216 11223
imp 11224 89
imp 11225 89
imp 11209 11226
imp 11227 89
imp 11228 89
imp 262 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 4653
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 119
imp 11202 11243
all 11244
all 11245
imp 8730 11246
all 11247
spec 3238 606 4129
spec 11248 599 11249
spec 11121 17 11250
= 649 5
imp 11252 89
all 11253
imp 11254 89
refl 606
law 11256
subst 7663 606 183 4129 11257
spec 107 183 4129
subst 11255 183 606 11258 11259
mp 11033 11251 11260
spec 11029 5 11261
spec 10980 142 11262
mp 10895 11263 4129
mp 10890 11264 4129
subst 2003 5 142 11265 5070
= 1425 10884
+ 127 51
imp 9205 1590
imp 7808 9208
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 9616
imp 11275 89
imp 11276 89
imp 11269 11277
imp 11278 89
imp 11279 89
imp 7794 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 10846 1314
imp 7923 10849
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 10855 7882
imp 3853 11292
imp 11293 89
imp 11291 11294
imp 11295 89
imp 11296 89
imp 11286 11297
imp 11298 89
imp 11299 89
imp 7909 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 9758 3470
imp 11305 11306
= 3480 0
imp 11308 1314
= 64 10287
imp 11310 89
imp 8046 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11308 89
imp 11317 3918
imp 3912 11318
imp 11319 89
imp 11316 11320
imp 11321 89
imp 11322 89
imp 11309 11323
imp 11324 89
imp 11325 89
imp 8032 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 9923 3470
imp 11331 11332
all 11333
* 1592 127
= 11335 0
imp 11336 1314
* 2563 142
= 64 11338
imp 11339 89
imp 4323 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11336 89
imp 11346 4338
imp 4332 11347
imp 11348 89
imp 11345 11349
imp 11350 89
imp 11351 89
imp 11337 11352
imp 11353 89
imp 11354 89
imp 4292 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 10632 1701
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 1468 4338
imp 4332 11366
imp 11367 89
imp 11365 11368
imp 11369 89
imp 11370 89
imp 1722 11371
imp 11372 89
imp 11373 89
imp 10618 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 3470
imp 11360 11380
all 11381
all 11382
imp 207 11383
imp 3802 11384
spec 3477 606 4129
spec 11385 876 11386
mp 7658 4129 4129
intro 11388
intro 11389
mp 7668 4129 11390
intro 11391
dne 11392
mp 7658 11387 11393
= 0 876
= 319 1377
imp 11396 89
all 11397
imp 11398 89
= 0 1
imp 11400 89
imp 332 11401
spec 204 0 4129
spec 11402 876 11403
spec 323 599 4129
mp 11399 11404 11405
= 1 1377
refl 876
law 11408
subst 11407 876 0 4129 11409
mp 11395 11406 11410
intro 11411
mp 9183 11394 11412
spec 11334 1 11413
spec 11307 127 11414
mp 10841 4129 4129
intro 11416
intro 11417
mp 10842 4129 11418
intro 11419
dne 11420
mp 7669 11421 4129
mp 10840 11415 11422
imp 7669 11285
imp 11424 7827
mp 11424 4129 4129
intro 11426
intro 11427
mp 11425 4129 11428
intro 11429
dne 11430
mp 7669 11431 4129
mp 11285 11423 11432
subst 3608 1 11268 11433 7532
+ 142 51
+ 282 11435
= 11436 1
+ 51 5789
= 1 10884
= 10884 1
+ 5789 51
+ 142 282
+ 11442 51
= 11443 1
+ 51 142
+ 127 11445
+ 142 319
+ 51 143
= 11447 11448
spec 5817 51 5818
spec 11449 142 11450
+ 127 11435
+ 142 10106
= 11453 143
= 1425 4374
spec 15 142 4129
spec 11455 51 11456
refl 11452
law 11458
subst 11454 11435 11445 11457 11459
+ 11442 1
+ 142 1425
= 11461 11462
spec 5837 142 5838
spec 11463 51 11464
subst 11444 11452 11446 11460 11465
subst 11444 11446 11438 11451 11466
= 10884 3469
spec 11455 127 11456
refl 10880
law 11470
subst 11468 10879 5789 11469 11471
subst 11440 11441 11438 11467 11472
subst 11439 10880 11438 11473 11471
+ 51 127
+ 142 11475
+ 282 11445
= 11477 1
+ 51 10879
+ 51 10883
= 11480 319
refl 11479
law 11482
subst 11481 10879 5789 11469 11483
+ 282 319
+ 51 1425
= 11485 11486
+ 599 8
+ 5 1584
= 11488 11489
all 11490
spec 34 142 4129
spec 11491 51 11492
spec 11487 127 11493
subst 11478 11479 11438 11484 11494
= 11436 1425
= 143 5679
spec 15 127 4129
spec 11497 51 11498
+ 142 11268
refl 11500
law 11501
subst 11496 11268 11475 11499 11502
subst 11437 11476 11438 11495 11503
subst 11437 11438 10880 11474 11504
subst 11267 11268 1 11434 11505
subst 10885 142 5 11266 11506
+ 3114 127
s 11508
= 11509 0
imp 11510 1496
+ 3615 142
s 11512
= 64 11513
imp 11514 89
imp 9608 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11510 89
imp 11521 7715
imp 3802 11522
imp 11523 89
imp 11520 11524
imp 11525 89
imp 11526 89
imp 11511 11527
imp 11528 89
imp 11529 89
imp 9594 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 7669 11535
imp 11536 9630
imp 11537 89
= 184 10989
imp 11539 89
all 11540
imp 11541 89
imp 11542 939
all 11543
all 11544
s 10776
* 11546 5
s 11547
= 752 11548
imp 11549 89
all 11550
imp 11551 89
* 1 11548
+ 11553 127
= 17 11554
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 11552 11559
imp 11560 89
imp 11561 89
imp 11545 11562
imp 11563 89
imp 11564 89
imp 262 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 10352
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
s 10896
= 184 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 939
all 11584
all 11585
s 10904
* 11587 5
s 11588
= 752 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 127
= 17 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
imp 11602 89
imp 11586 11603
imp 11604 89
imp 11605 89
imp 262 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 10436
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
= 11513 0
imp 11620 1496
= 64 10732
imp 11622 89
imp 9736 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11620 89
imp 11629 7882
imp 3853 11630
imp 11631 89
imp 11628 11632
imp 11633 89
imp 11634 89
imp 11621 11635
imp 11636 89
imp 11637 89
imp 9720 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 3813 11643
imp 11644 9761
imp 11645 89
= 599 25
imp 11646 11647
imp 11619 11648
imp 10973 11649
imp 4291 2554
imp 5849 4309
all 11652
all 11653
imp 11654 5868
imp 11655 89
imp 11656 89
imp 262 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 1907
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 4341
imp 11671 89
imp 11672 89
imp 5881 11673
imp 11674 89
imp 11675 89
imp 11651 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 4286 11681
imp 4354 1590
imp 11683 89
imp 11682 11684
imp 11685 89
imp 11686 89
imp 11016 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
s 10981
= 184 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 939
all 11698
all 11699
s 10989
* 11701 5
s 11702
= 752 11703
imp 11704 89
all 11705
imp 11706 89
* 1 11703
+ 11708 127
= 17 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11707 11714
imp 11715 89
imp 11716 89
imp 11700 11717
imp 11718 89
imp 11719 89
imp 262 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 8150
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
= 10732 0
imp 11734 1496
= 64 10776
imp 11736 89
imp 9901 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11734 89
imp 11743 3918
imp 3912 11744
imp 11745 89
imp 11742 11746
imp 11747 89
imp 11748 89
imp 11735 11749
imp 11750 89
imp 11751 89
imp 9885 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 3864 11757
imp 11758 9926
imp 11759 89
imp 11760 9764
imp 11733 11761
imp 11692 11762
all 11763
+ 11034 1592
= 184 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 939
all 11770
all 11771
* 11579 5
s 11773
= 752 11774
imp 11775 89
all 11776
imp 11777 89
* 1 11774
+ 11779 127
= 17 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11778 11785
imp 11786 89
imp 11787 89
imp 11772 11788
imp 11789 89
imp 11790 89
imp 262 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 10607
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
s 11765
= 184 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 939
all 11810
all 11811
s 11579
* 11813 5
s 11814
= 752 11815
imp 11816 89
all 11817
imp 11818 89
* 1 11815
+ 11820 127
= 17 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11819 11826
imp 11827 89
imp 11828 89
imp 11812 11829
imp 11830 89
imp 11831 89
imp 262 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 8554
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
= 10776 0
imp 11846 1496
= 64 10904
imp 11848 89
imp 10632 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11846 89
imp 11855 4338
imp 4332 11856
imp 11857 89
imp 11854 11858
imp 11859 89
imp 11860 89
imp 11847 11861
imp 11862 89
imp 11863 89
imp 10618 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 4286 11869
imp 11870 10654
imp 11871 89
imp 11872 3045
imp 11845 11873
imp 11804 11874
all 11875
all 11876
* 4293 3873
+ 11878 2563
= 184 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 939
all 11884
all 11885
* 11693 5
s 11887
= 752 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 127
= 17 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
imp 11901 89
imp 11886 11902
imp 11903 89
imp 11904 89
imp 262 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 2947
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
s 11879
= 184 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 939
all 11924
all 11925
s 11693
* 11927 5
s 11928
= 752 11929
imp 11930 89
all 11931
imp 11932 89
* 1 11929
+ 11934 127
= 17 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11933 11940
imp 11941 89
imp 11942 89
imp 11926 11943
imp 11944 89
imp 11945 89
imp 262 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 3010
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
= 10904 0
imp 11960 1496
= 64 10989
imp 11962 89
imp 1360 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11960 89
imp 11969 1369
imp 1329 11970
imp 11971 89
imp 11968 11972
imp 11973 89
imp 11974 89
imp 11961 11975
imp 11976 89
imp 11977 89
imp 1721 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 1903 11983
imp 11984 3042
imp 11985 89
imp 11986 3045
imp 11959 11987
imp 11918 11988
all 11989
all 11990
all 11991
+ 3623 17
spec 3052 11993 4129
spec 11992 606 11994
spec 11877 5 11995
spec 11764 282 11996
spec 11650 1 11997
mp 10895 11998 4129
imp 967 10436
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
s 11993
= 1 11509
* 1 606
+ 12007 127
s 12008
* 1 1377
= 12009 12010
+ 5012 127
s 12012
= 12013 1
* 17 599
+ 12015 599
+ 17 12016
+ 51 12017
* 183 876
* 386 1377
= 1 12020
= 12020 1
+ 51 17
* 12023 10066
+ 51 606
* 11475 12025
= 12026 1
+ 17 12015
+ 10066 12028
* 127 606
+ 127 12030
+ 12025 12031
= 12032 1
+ 599 12028
+ 51 12034
+ 606 12031
+ 51 12036
= 12037 319
= 12036 1
+ 599 12015
+ 17 12040
+ 606 12030
+ 127 12042
= 12043 128
= 2556 6222
spec 15 599 4129
spec 12045 12015 12046
refl 12041
law 12048
subst 12044 12040 12016 12047 12049
+ 606 128
+ 127 2556
= 12051 12052
+ 777 8
+ 5 4698
= 12054 12055
all 12056
spec 34 599 4129
spec 12057 17 12058
spec 12053 12015 12059
subst 12039 12041 12017 12050 12060
refl 12035
law 12062
subst 12038 12034 12017 12061 12063
+ 12025 1
+ 51 2556
= 12065 12066
+ 51 5
+ 12068 1
= 12069 10072
all 12070
spec 23 51 4129
spec 12071 599 12072
spec 12067 12028 12073
subst 12033 12035 12018 12064 12074
* 51 10066
* 17 10066
+ 12076 12077
* 51 12025
* 127 12025
+ 12079 12080
= 12081 1
+ 10066 12077
+ 12025 12080
= 12084 12065
= 12080 1
* 17 51
+ 12087 12015
* 127 51
+ 12089 12030
+ 1 12030
= 12090 12091
spec 53 17 4129
refl 12088
law 12094
subst 12092 12087 17 12093 12095
* 127 319
+ 12089 341
= 12097 12098
* 142 8
+ 2242 1509
= 12100 12101
all 12102
spec 74 17 4129
spec 12103 51 12104
spec 12099 599 12105
subst 12086 12088 12028 12096 12106
refl 12083
law 12108
subst 12085 12077 12028 12107 12109
+ 1 12080
= 12081 12111
= 12079 1
* 51 51
+ 12114 4897
+ 12114 5445
= 12116 1
+ 51 4897
+ 51 5445
= 12119 319
spec 56 599 4129
refl 12118
law 12122
subst 12120 4897 599 12121 12123
+ 1 5445
= 12116 12125
spec 56 51 4129
refl 12115
law 12128
subst 12126 12114 51 12127 12129
subst 12117 12118 10066 12124 12130
* 51 319
+ 12114 55
= 12132 12133
* 51 8
+ 248 55
= 12135 12136
all 12137
spec 74 51 4129
spec 12138 51 12139
spec 12134 599 12140
subst 12113 12115 10066 12131 12141
refl 12078
law 12143
subst 12112 12076 10066 12142 12144
subst 12082 12083 12029 12110 12145
* 11475 1
+ 55 341
= 12147 12148
* 12068 1
+ 55 59
= 12150 12151
all 12152
spec 80 51 4129
spec 12153 17 12154
spec 12149 10066 12155
subst 12027 12078 12029 12146 12156
subst 12027 12029 12018 12075 12157
* 12023 876
* 11475 1377
= 12160 12147
= 1377 1
spec 12045 51 12046
+ 606 51
= 1 12164
= 12164 1
+ 606 0
s 12167
= 12168 208
add0 599
law 12170
refl 10114
law 12172
subst 12169 10113 599 12171 12173
addS 599 0
law 12175
subst 12166 10114 876 12174 12176
refl 10108
law 12178
subst 12165 10108 876 12177 12179
subst 12162 10108 10066 12163 12180
refl 12159
law 12182
subst 12161 876 10066 12181 12183
= 12020 12010
= 386 1
+ 17 51
= 128 3397
spec 15 17 4129
spec 12188 51 12189
= 1 11268
= 11268 1
+ 17 0
s 12193
+ 127 0
s 12195
= 12196 208
add0 17
law 12198
refl 12194
law 12200
subst 12197 12193 17 12199 12201
addS 17 0
law 12203
subst 12192 12194 183 12202 12204
refl 12187
law 12206
subst 12191 12187 183 12205 12207
subst 12186 12187 12023 12190 12208
refl 12019
law 12210
subst 12185 183 12023 12209 12211
subst 12022 12159 12024 12184 12212
subst 12022 12024 12018 12158 12213
subst 12021 12019 12018 12214 12211
+ 12017 51
+ 12030 606
+ 127 12217
+ 12218 51
= 12219 1
+ 51 12016
+ 17 12221
+ 127 319
+ 51 128
= 12223 12224
+ 142 8
+ 5 143
= 12226 12227
all 12228
spec 34 17 4129
spec 12229 51 12230
spec 12225 12016 12231
+ 12016 51
+ 17 12233
+ 12217 51
+ 127 12235
= 12236 128
= 12235 1
+ 12015 10066
+ 12030 319
+ 12030 1
+ 51 12241
= 12240 12242
* 142 777
+ 12244 8
+ 12244 1
+ 5 12246
= 12245 12247
all 12248
spec 34 12015 4129
spec 12249 51 12250
spec 12243 599 12251
+ 12015 10108
+ 12030 12164
= 12254 12241
refl 12253
law 12256
subst 12255 10108 10066 12163 12257
+ 12217 1
+ 12030 2556
= 12259 12260
+ 12244 5
+ 12262 1
= 12263 12245
all 12264
spec 23 12015 4129
spec 12265 599 12266
spec 12261 51 12267
subst 12238 12253 12239 12258 12268
subst 12238 12239 12221 12252 12269
refl 12234
law 12271
subst 12237 12233 12221 12270 12272
+ 12218 1
+ 127 12259
= 12274 12275
+ 142 5
+ 12277 1
= 12278 12226
all 12279
spec 23 17 4129
spec 12280 12016 12281
spec 12276 51 12282
subst 12220 12234 12222 12273 12283
subst 12220 12222 12018 12232 12284
s 12017
= 1 12219
+ 12017 0
s 12288
+ 12218 0
s 12290
= 12291 208
add0 12017
law 12293
refl 12289
law 12295
subst 12292 12288 12017 12294 12296
addS 12017 0
law 12298
subst 12220 12289 12286 12297 12299
refl 12216
law 12301
subst 12287 12216 12286 12300 12302
= 12013 208
+ 600 17
= 12012 1
+ 12016 17
+ 12217 127
= 12308 1
+ 12015 5800
+ 12030 128
+ 127 12241
= 12311 12312
spec 12249 17 12250
spec 12313 599 12314
+ 12015 5823
+ 606 127
+ 12030 12317
= 12318 12241
spec 12045 17 12046
refl 12316
law 12321
subst 12319 5823 5800 12320 12322
spec 12261 17 12267
subst 12309 12316 12310 12323 12324
subst 12309 12310 12017 12315 12325
= 12012 3397
= 5012 1
* 12023 599
* 11475 606
= 12330 1
+ 4897 12015
+ 5445 12030
= 12333 12091
refl 12332
law 12335
subst 12334 4897 599 12121 12336
spec 12149 599 12155
subst 12331 12332 12040 12337 12338
subst 12331 12040 12016 12047 12339
= 5012 12007
refl 600
law 12342
subst 12341 183 12023 12209 12343
subst 12328 12329 12016 12340 12344
refl 12305
law 12346
subst 12327 600 12016 12345 12347
subst 12306 12307 12017 12326 12348
s 12305
refl 12350
law 12351
subst 12304 12305 12017 12349 12352
subst 12014 12286 12216 12303 12353
subst 12014 12216 12018 12285 12354
subst 12014 12018 12019 12215 12355
subst 12011 183 606 11258 12356
refl 12005
law 12358
subst 12006 12005 8835 12357 12359
subst 12004 8835 12005 12360 4129
mp 11578 11999 12361
subst 7944 8835 12005 12360 4129
mp 11538 12362 12363
subst 10882 8 10880 11507 12364
mp 10881 4129 12365
intro 12366
gen 12367
mp 10845 10878 12368
intro 12369
dne 12370
mp 10816 4129 12371
intro 12372
gen 12373
mp 10766 10814 12374
intro 12375
dne 12376
mp 10722 4129 12377
intro 12378
gen 12379
mp 10705 10720 12380
intro 12381
dne 12382
intro 12383
intro 12384
intro 12385
gen 12386
gen 12387
gen 12388
intro 12389
gen 12390
gen 12391
mp 3603 10702 12392
intro 12393
imp 3413 1108
all 12395
all 12396
= 4478 3418
imp 12398 89
all 12399
imp 12400 89
+ 3423 599
= 17 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12401 12407
imp 12408 89
imp 12409 89
imp 12397 12410
imp 12411 89
imp 12412 89
imp 262 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 3413 1196
all 12422
all 12423
= 4524 3418
imp 12425 89
all 12426
imp 12427 89
+ 3423 606
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 89
imp 12424 12437
imp 12438 89
imp 12439 89
imp 262 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 1622 2737
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 2706 1679
imp 1633 12454
imp 12455 89
imp 12453 12456
imp 12457 89
imp 12458 89
imp 2735 12459
imp 12460 89
imp 12461 89
imp 1589 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
= 17 3469
imp 2139 12468
imp 12467 12469
imp 12448 12470
imp 3413 1346
all 12472
all 12473
= 3946 3418
imp 12475 89
all 12476
imp 12477 89
+ 3423 777
= 17 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12478 12484
imp 12485 89
imp 12486 89
imp 12474 12487
imp 12488 89
imp 12489 89
imp 262 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
= 2698 0
imp 12499 1314
= 64 3623
imp 12501 89
imp 2632 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12499 89
imp 12508 2642
imp 2542 12509
imp 12510 89
imp 12507 12511
imp 12512 89
imp 12513 89
imp 12500 12514
imp 12515 89
imp 12516 89
imp 2618 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 3396 3470
imp 12522 12523
imp 12498 12524
all 12525
imp 3413 1608
all 12527
all 12528
= 3330 3418
imp 12530 89
all 12531
imp 12532 89
+ 3423 282
= 17 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12533 12539
imp 12540 89
imp 12541 89
imp 12529 12542
imp 12543 89
imp 12544 89
imp 262 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
* 127 599
= 12554 0
imp 12555 1314
* 142 606
= 64 12557
imp 12558 89
imp 9108 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12555 89
imp 12565 9118
imp 7658 12566
imp 12567 89
imp 12564 12568
imp 12569 89
imp 12570 89
imp 12556 12571
imp 12572 89
imp 12573 89
imp 9078 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 3935 1496
= 64 606
imp 12581 89
imp 9175 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 3935 89
imp 12588 9118
imp 7658 12589
imp 12590 89
imp 12587 12591
imp 12592 89
imp 12593 89
imp 12580 12594
imp 12595 89
imp 12596 89
imp 9159 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 3470
imp 12579 12603
imp 12553 12604
all 12605
all 12606
imp 2621 3343
imp 12608 89
imp 12609 89
imp 262 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
= 12030 0
imp 12619 1314
= 64 12244
imp 12621 89
imp 7704 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12619 89
imp 12628 7715
imp 3802 12629
imp 12630 89
imp 12627 12631
imp 12632 89
imp 12633 89
imp 12620 12634
imp 12635 89
imp 12636 89
imp 7674 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 3870 1496
= 64 777
imp 12644 89
imp 9608 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 3870 89
imp 12651 7715
imp 3802 12652
imp 12653 89
imp 12650 12654
imp 12655 89
imp 12656 89
imp 12643 12657
imp 12658 89
imp 12659 89
imp 9594 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 3398
imp 12642 12666
imp 12618 12667
all 12668
all 12669
all 12670
imp 1468 12671
imp 1329 12672
imp 9097 3343
imp 12674 89
imp 12675 89
imp 262 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 7923 3359
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 3365 7882
imp 3853 12690
imp 12691 89
imp 12689 12692
imp 12693 89
imp 12694 89
imp 3356 12695
imp 12696 89
imp 12697 89
imp 7909 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 9736 2759
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 2555 7882
imp 3853 12709
imp 12710 89
imp 12708 12711
imp 12712 89
imp 12713 89
imp 3380 12714
imp 12715 89
imp 12716 89
imp 9720 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 3398
imp 12703 12723
imp 12684 12724
all 12725
all 12726
all 12727
imp 1913 12728
imp 1633 12729
all 12730
spec 3408 127 4129
spec 12731 17 12732
spec 12673 51 12733
mp 1508 12734 4129
mp 1315 12735 4129
spec 12607 127 12736
spec 12526 5 12737
spec 12471 1 12738
spec 3443 127 4129
mp 12421 12739 12740
mp 3468 12741 4129
mp 1738 12742 4129
intro 12743
intro 12744
gen 12745
gen 12746
intro 12747
intro 12748
gen 12749
gen 12750
mp 3478 12394 12751
intro 12752
imp 3413 1033
all 12754
all 12755
imp 12756 3432
imp 12757 89
imp 12758 89
imp 262 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
spec 56 1 4129
* 127 142
s 12769
+ 12770 1
= 12771 3418
imp 12772 89
all 12773
imp 12774 89
+ 3423 12769
= 17 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
imp 12756 12784
imp 12785 89
imp 12786 89
imp 262 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 1060 12795
spec 917 1 4129
spec 916 0 12797
spec 12796 51 12798
spec 317 1 4129
mp 317 12799 12800
subst 12767 55 1 12768 12801
gen 12802
mp 3444 12753 12803
intro 12804
+ 5 142
= 17 12806
imp 9077 1431
= 3357 0
imp 12809 1431
imp 1373 9094
all 12811
all 12812
imp 12813 1393
imp 12814 89
imp 12815 89
imp 262 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
* 282 606
= 64 12825
imp 12826 89
imp 12824 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12809 89
imp 12833 9118
imp 7658 12834
imp 12835 89
imp 12832 12836
imp 12837 89
imp 12838 89
imp 12810 12839
imp 12840 89
imp 12841 89
imp 12808 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
= 12825 0
imp 12848 1496
* 599 777
= 64 12850
imp 12851 89
imp 9608 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12848 89
imp 12858 7715
imp 3802 12859
imp 12860 89
imp 12857 12861
imp 12862 89
imp 12863 89
imp 12849 12864
imp 12865 89
imp 12866 89
imp 9594 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
+ 17 282
= 1 12873
imp 12872 12874
= 12806 0
imp 2560 12876
imp 3355 12876
+ 606 1330
= 184 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 2579
all 12884
all 12885
+ 282 777
s 12887
* 12888 5
s 12889
= 752 12890
imp 12891 89
all 12892
imp 12893 89
* 1 12890
+ 12895 127
= 17 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
imp 12903 89
imp 12886 12904
imp 12905 89
imp 12906 89
imp 262 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 3359
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 3368
imp 12921 89
imp 12922 89
imp 12878 12923
imp 12924 89
imp 12925 89
imp 12877 12926
imp 12927 89
= 12873 0
imp 9077 12929
imp 12809 12929
+ 777 1592
= 184 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 9094
all 12937
all 12938
+ 599 810
s 12940
* 12941 5
s 12942
= 752 12943
imp 12944 89
all 12945
imp 12946 89
* 1 12943
+ 12948 127
= 17 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12947 12954
imp 12955 89
imp 12956 89
imp 12939 12957
imp 12958 89
imp 12959 89
imp 262 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 12827
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 12836
imp 12974 89
imp 12975 89
imp 12931 12976
imp 12977 89
imp 12978 89
imp 12930 12979
imp 12980 89
= 12850 0
imp 12982 1496
* 606 810
= 64 12984
imp 12985 89
imp 9736 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12982 89
imp 12992 7882
imp 3853 12993
imp 12994 89
imp 12991 12995
imp 12996 89
imp 12997 89
imp 12983 12998
imp 12999 89
imp 13000 89
imp 9720 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
+ 127 599
= 1 13007
imp 13006 13008
all 13009
imp 12981 13010
= 12984 0
imp 13012 1496
* 777 1330
= 64 13014
imp 13015 89
imp 9901 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13012 89
imp 13022 3918
imp 3912 13023
imp 13024 89
imp 13021 13025
imp 13026 89
imp 13027 89
imp 13013 13028
imp 13029 89
imp 13030 89
imp 9885 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 2003
all 13037
imp 12869 13038
all 13039
imp 9736 1499
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 1315 7882
imp 3853 13046
imp 13047 89
imp 13045 13048
imp 13049 89
imp 13050 89
imp 1498 13051
imp 13052 89
imp 13053 89
imp 9720 13054
imp 13055 89
imp 10632 1669
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 1634 4338
imp 4332 13062
imp 13063 89
imp 13061 13064
imp 13065 89
imp 13066 89
imp 1653 13067
imp 13068 89
imp 13069 89
imp 10618 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 2003
all 13076
imp 13056 13077
all 13078
all 13079
spec 2145 599 4129
spec 13080 884 13081
spec 13040 12806 13082
spec 13011 1 13083
= 4478 1379
imp 13085 89
all 13086
imp 13087 89
+ 1384 599
= 17 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
imp 13096 89
imp 1611 13097
imp 13098 89
imp 13099 89
imp 262 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 3935 1314
= 1460 606
imp 13110 89
imp 9108 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
= 8706 17
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 12588 13121
imp 7658 13122
imp 13123 89
imp 13116 13124
imp 13125 89
imp 13126 89
imp 13109 13127
imp 13128 89
imp 13129 89
imp 9078 13130
imp 13131 89
* 1 599
= 13133 0
imp 13134 12929
= 1460 845
imp 13136 89
imp 12968 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13134 89
imp 13143 13121
imp 7658 13144
imp 13145 89
imp 13142 13146
imp 13147 89
imp 13148 89
imp 13135 13149
imp 13150 89
imp 13151 89
imp 12930 13152
imp 13153 89
imp 3531 13154
imp 13132 13155
imp 12588 13156
imp 7658 13157
imp 3870 1431
= 1139 777
imp 13160 89
imp 9258 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
= 7710 127
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 12651 13171
imp 3802 13172
imp 13173 89
imp 13166 13174
imp 13175 89
imp 13176 89
imp 13159 13177
imp 13178 89
imp 13179 89
imp 9244 13180
imp 13181 89
imp 770 9094
all 13183
all 13184
imp 13185 864
imp 13186 89
imp 13187 89
imp 262 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 7673 3259
= 12007 0
imp 13198 3259
imp 3268 7690
all 13200
all 13201
imp 13202 3289
imp 13203 89
imp 13204 89
imp 262 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
= 1139 1093
imp 13214 89
imp 13213 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13198 89
imp 13221 13171
imp 3802 13222
imp 13223 89
imp 13220 13224
imp 13225 89
imp 13226 89
imp 13199 13227
imp 13228 89
imp 13229 89
imp 13197 13230
imp 13231 89
imp 13196 13232
imp 13182 13233
imp 12651 13234
imp 3802 13235
all 13236
imp 8721 89
imp 8721 1590
= 1139 810
imp 13240 89
imp 9526 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
= 7877 127
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13238 13251
imp 3853 13252
imp 13253 89
imp 13246 13254
imp 13255 89
imp 13256 89
imp 13239 13257
imp 13258 89
imp 13259 89
imp 9512 13260
imp 13261 89
imp 770 7690
all 13263
all 13264
imp 13265 864
imp 13266 89
imp 13267 89
imp 262 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 12277 0
imp 7840 13277
* 1 777
= 13279 0
imp 13280 13277
+ 1330 606
= 184 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 7857
all 13287
all 13288
+ 777 282
s 13290
* 13291 5
s 13292
= 752 13293
imp 13294 89
all 13295
imp 13296 89
* 1 13293
+ 13298 127
= 17 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13297 13304
imp 13305 89
imp 13306 89
imp 13289 13307
imp 13308 89
imp 13309 89
imp 262 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
= 1139 1181
imp 13319 89
imp 13318 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13280 89
imp 13326 13251
imp 3853 13327
imp 13328 89
imp 13325 13329
imp 13330 89
imp 13331 89
imp 13281 13332
imp 13333 89
imp 13334 89
imp 13278 13335
imp 13336 89
imp 13276 13337
imp 13262 13338
imp 13238 13339
imp 3853 13340
all 13341
all 13342
imp 5154 89
imp 5154 1431
= 1139 1330
imp 13346 89
imp 8004 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
= 3913 127
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13344 13357
imp 3912 13358
imp 13359 89
imp 13352 13360
imp 13361 89
imp 13362 89
imp 13345 13363
imp 13364 89
imp 13365 89
imp 7990 13366
imp 13367 89
imp 770 7857
all 13369
all 13370
imp 13371 864
imp 13372 89
imp 13373 89
imp 262 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 3869 3259
* 1 810
= 13384 0
imp 13385 3259
imp 3268 3889
all 13387
all 13388
imp 13389 3289
imp 13390 89
imp 13391 89
imp 262 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
= 1139 1331
imp 13401 89
imp 13400 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13385 89
imp 13408 13357
imp 3912 13409
imp 13410 89
imp 13407 13411
imp 13412 89
imp 13413 89
imp 13386 13414
imp 13415 89
imp 13416 89
imp 13383 13417
imp 13418 89
imp 13382 13419
imp 13368 13420
imp 13344 13421
imp 3912 13422
all 13423
all 13424
all 13425
imp 8128 1624
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
= 4333 127
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 1634 13436
imp 4332 13437
imp 13438 89
imp 13431 13439
imp 13440 89
imp 13441 89
imp 1591 13442
imp 13443 89
imp 13444 89
imp 8114 13445
imp 13446 89
imp 770 3889
all 13448
all 13449
imp 13450 864
imp 13451 89
imp 13452 89
imp 262 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 4291 3259
imp 3268 4309
all 13463
all 13464
imp 13465 3289
imp 13466 89
imp 13467 89
imp 262 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 3302
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 3308 13436
imp 4332 13482
imp 13483 89
imp 13481 13484
imp 13485 89
imp 13486 89
imp 3263 13487
imp 13488 89
imp 13489 89
imp 13462 13490
imp 13491 89
imp 13461 13492
imp 13447 13493
imp 1634 13494
imp 4332 13495
all 13496
all 13497
all 13498
all 13499
spec 3328 599 4129
spec 13500 282 13501
spec 13426 5 13502
spec 13343 1 13503
spec 13237 142 13504
spec 13158 127 13505
mp 2542 13506 4129
mp 2555 13507 4129
mp 3393 13508 4129
mp 13108 13509 4129
mp 12928 13084 13510
spec 12875 17 13511
mp 12847 13512 4129
mp 12807 4129 13513
intro 13514
gen 13515
mp 3395 4129 13516
intro 13517
dne 13518
intro 13519
intro 13520
intro 13521
gen 13522
gen 13523
gen 13524
intro 13525
intro 13526
gen 13527
gen 13528
gen 13529
mp 3409 12805 13530
intro 13531
= 148 0
imp 2560 13533
= 283 0
imp 13535 13533
+ 1330 777
= 184 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 2579
all 13542
all 13543
s 1211
* 13545 5
s 13546
= 752 13547
imp 13548 89
all 13549
imp 13550 89
* 1 13547
+ 13552 127
= 17 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13551 13558
imp 13559 89
imp 13560 89
imp 13544 13561
imp 13562 89
imp 13563 89
imp 262 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
= 3261 12015
imp 13573 89
imp 13572 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13535 89
= 2601 142
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 13580 13585
imp 2542 13586
imp 13587 89
imp 13579 13588
imp 13589 89
imp 13590 89
imp 13536 13591
imp 13592 89
imp 13593 89
imp 13534 13594
imp 13595 89
= 247 51
imp 13597 89
all 13598
imp 13599 89
spec 196 51 4129
imp 6764 3607
imp 7658 13602
imp 123 3607
imp 2002 13604
all 13605
spec 140 246 4129
spec 13606 599 13607
spec 13603 51 13608
mp 2542 13609 4129
mp 2560 13610 4129
mp 13600 13601 13611
intro 13612
dne 13613
intro 13614
mp 13534 4129 13615
= 0 283
= 319 12015
imp 13618 89
all 13619
imp 13620 89
spec 11402 283 11403
= 319 163
imp 13623 89
all 13624
imp 13625 89
imp 332 13626
imp 580 13627
spec 339 5 4129
spec 13628 282 13629
imp 1656 1163
imp 13631 89
imp 13632 89
imp 262 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 2632 332
imp 13196 332
all 13643
spec 3243 599 4129
mp 2542 8645 4129
mp 8619 13645 13646
spec 13644 17 13647
spec 13642 5 13648
mp 13641 13649 4129
mp 328 13630 13650
= 0 282
imp 13652 89
= 2 599
imp 13654 89
all 13655
imp 13656 89
imp 11401 332
imp 112 13658
spec 225 0 4129
spec 13659 282 13660
spec 112 282 4129
mp 13657 13661 13662
refl 0
law 13664
subst 206 0 282 4129 13665
mp 2554 4129 13666
intro 13667
mp 13653 13663 13668
mp 7580 13651 13669
mp 13621 13622 13670
= 1 12015
refl 283
law 13673
subst 13672 283 0 4129 13674
mp 13617 13671 13675
intro 13676
mp 13535 13677 4129
intro 13678
dne 13679
intro 13680
mp 13536 4129 13681
= 12771 3275
imp 13683 89
all 13684
imp 13685 89
+ 3280 12769
= 17 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 13694 89
imp 3271 13695
imp 13696 89
imp 13697 89
imp 262 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
* 64 127
= 13707 283
imp 13708 89
imp 13706 13709
imp 13710 89
spec 13577 64 4129
s 2336
+ 13713 1
= 13714 13547
imp 13715 89
all 13716
imp 13717 89
+ 13552 2336
= 17 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13718 13724
imp 13725 89
imp 13726 89
imp 13544 13727
imp 13728 89
imp 13729 89
imp 262 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 2632 13738
+ 1592 599
= 184 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 9094
all 13745
all 13746
+ 810 142
s 13748
* 13749 5
s 13750
= 1221 13751
imp 13752 89
all 13753
imp 13754 89
* 1 13751
+ 13756 1219
= 17 13757
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
imp 13755 13762
imp 13763 89
imp 13764 89
imp 13747 13765
imp 13766 89
imp 13767 89
imp 262 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13196 13776
all 13777
+ 2563 599
= 184 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 7690
all 13784
all 13785
+ 1330 142
s 13787
* 13788 5
s 13789
= 1221 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 1219
= 17 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
imp 13803 89
imp 13786 13804
imp 13805 89
imp 13806 89
imp 262 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13276 13815
all 13816
all 13817
imp 3531 13818
imp 1215 7857
all 13820
all 13821
imp 13822 1239
imp 13823 89
imp 13824 89
imp 262 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13382 13833
all 13834
all 13835
imp 13196 13836
all 13837
spec 1256 599 4129
spec 13838 142 13839
spec 13819 1 13840
mp 1622 13841 4129
spec 13778 17 13842
spec 13739 5 13843
mp 13641 13844 4129
mp 13706 4129 13845
* 5 17
* 13847 142
= 13848 1
* 5 1139
* 5 142
* 17 13851
= 13852 70
refl 13850
law 13854
subst 13853 1139 282 4129 13855
* 5 127
* 1 13857
= 1 13852
= 13852 1
* 13847 1
* 5 70
= 13861 13862
spec 86 1 4129
spec 85 5 13864
spec 13863 127 13865
* 59 127
* 69 142
= 13868 3261
= 70 1460
spec 66 5 4129
spec 13870 1 13871
refl 13867
law 13873
subst 13869 59 64 13872 13874
= 1 13868
* 163 1
* 127 59
= 13877 13878
all 13879
spec 86 5 4129
spec 13880 1 13881
spec 84 127 13882
subst 13876 13867 13850 13883 13874
subst 13860 13867 13707 13875 13884
subst 13860 13707 13858 13866 13885
subst 13859 13850 13858 13886 13855
subst 13849 13858 13850 13887 13866
subst 13849 13850 283 13856 13888
mp 13708 13846 13889
intro 13890
mp 13711 13712 13891
intro 13892
mp 13579 4129 13893
imp 2554 1590
= 3261 599
imp 13896 89
imp 3531 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 2555 13585
imp 2542 13903
imp 13904 89
imp 13902 13905
imp 13906 89
imp 13907 89
imp 13895 13908
imp 13909 89
imp 13910 89
imp 3517 13911
imp 13912 89
imp 9077 2554
imp 3935 2554
imp 5849 9094
all 13916
all 13917
imp 13918 5868
imp 13919 89
imp 13920 89
imp 262 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 12582
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 12591
imp 13935 89
imp 13936 89
imp 13915 13937
imp 13938 89
imp 13939 89
imp 13914 13940
imp 13941 89
imp 13942 12590
imp 12662 12653
all 13944
imp 13056 13047
all 13946
all 13947
spec 1535 599 4129
spec 13948 282 13949
spec 13945 142 13950
spec 13943 127 13951
mp 13913 13952 4129
mp 2542 13953 4129
mp 2555 13954 4129
intro 13955
intro 13956
mp 13587 13894 13957
intro 13958
mp 13590 13682 13959
intro 13960
mp 13593 13616 13961
intro 13962
intro 13963
mp 1623 4129 4129
intro 13965
intro 13966
mp 1625 4129 13967
intro 13968
dne 13969
mp 1623 13964 13970
intro 13971
mp 1622 4129 4129
intro 13973
intro 13974
mp 1625 4129 13975
intro 13976
dne 13977
mp 1622 13972 13978
intro 13979
mp 1626 13980 4129
mp 13596 4129 13981
intro 13982
gen 13983
mp 1628 4129 13984
intro 13985
dne 13986
intro 13987
mp 1642 4129 4129
intro 13989
intro 13990
mp 1644 4129 13991
intro 13992
dne 13993
mp 1642 13988 13994
intro 13995
mp 1629 4129 4129
intro 13997
intro 13998
mp 1644 4129 13999
intro 14000
dne 14001
mp 1629 13996 14002
intro 14003
mp 1645 4129 4129
intro 14005
intro 14006
mp 1647 4129 14007
intro 14008
dne 14009
mp 1645 14004 14010
intro 14011
mp 1591 4129 4129
intro 14013
intro 14014
mp 1647 4129 14015
intro 14016
dne 14017
mp 1591 14012 14018
intro 14019
mp 1648 4129 4129
intro 14021
intro 14022
mp 1650 4129 14023
intro 14024
dne 14025
mp 1648 14020 14026
intro 14027
mp 1589 4129 4129
intro 14029
intro 14030
mp 1650 4129 14031
intro 14032
dne 14033
mp 1589 14028 14034
intro 14035
mp 1651 14036 4129
intro 14037
intro 14038
intro 14039
intro 14040
gen 14041
gen 14042
gen 14043
gen 14044
gen 14045
gen 14046
mp 3329 13532 14047
intro 14048
imp 1088 332
all 14050
imp 3241 14051
all 14052
imp 1060 332
all 14054
ind 3241
imp 266 860
all 14057
all 14058
imp 14059 1049
imp 14060 89
imp 14061 89
imp 262 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 1061
spec 1063 5 4129
spec 14071 1 14072
mp 1060 14073 4129
subst 3608 1 51 14074 7532
spec 107 51 4129
subst 332 51 1 14075 14076
intro 14077
gen 14078
mp 14055 14056 14079
= 184 1377
imp 14081 89
all 14082
imp 14083 89
imp 14084 1108
all 14085
all 14086
* 4020 5
s 14088
= 752 14089
imp 14090 89
all 14091
imp 14092 89
* 1 14089
+ 14094 127
= 17 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14093 14100
imp 14101 89
imp 14102 89
imp 14087 14103
imp 14104 89
imp 14105 89
imp 262 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
= 5 3261
imp 14115 89
imp 1765 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14114 14121
imp 880 1196
all 14123
all 14124
imp 14125 1077
imp 14126 89
imp 14127 89
imp 262 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
* 1 282
= 5 14137
imp 14138 89
imp 1360 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14136 14144
all 14145
spec 1149 17 4129
spec 14146 5 14147
spec 14122 1 14148
mp 1088 14149 4129
mp 1140 4129 4129
intro 14151
intro 14152
mp 1142 4129 14153
intro 14154
dne 14155
subst 2003 5 1139 14156 5070
spec 339 1 4129
spec 338 127 14158
imp 1765 332
spec 14160 1 4129
mp 1138 4129 4129
intro 14162
intro 14163
mp 1142 4129 14164
intro 14165
dne 14166
mp 1138 14161 14167
mp 332 14159 14168
mp 447 14169 4129
subst 332 1139 5 14157 14170
mp 328 4129 14171
intro 14172
gen 14173
mp 1145 14150 14174
intro 14175
dne 14176
intro 14177
gen 14178
intro 14179
gen 14180
mp 14053 14080 14181
intro 14182
gen 14183
mp 3244 14049 14184
intro 14185
s 6
+ 14187 1
= 14188 127
imp 14189 89
all 14190
imp 14191 89
+ 3105 2871
= 184 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 939
all 14198
all 14199
+ 3114 876
s 14201
* 14202 5
s 14203
= 752 14204
imp 14205 89
all 14206
imp 14207 89
* 1 14204
+ 14209 127
= 17 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14208 14215
imp 14216 89
imp 14217 89
imp 14200 14218
imp 14219 89
imp 14220 89
imp 262 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 3166
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 3232
all 14235
all 14236
imp 14192 14237
imp 3236 14238
all 14239
+ 3615 0
= 184 14241
imp 14242 89
all 14243
imp 14244 89
imp 14245 939
all 14246
all 14247
+ 3623 0
s 14249
* 14250 5
s 14251
= 752 14252
imp 14253 89
all 14254
imp 14255 89
* 1 14252
+ 14257 127
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14256 14263
imp 14264 89
imp 14265 89
imp 14248 14266
imp 14267 89
imp 14268 89
imp 262 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 3010
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 3651 3693
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14287 119
imp 14282 14288
all 14289
all 14290
imp 328 14291
ind 3236
imp 3206 3553
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 3231 2351
imp 14298 14299
imp 12824 1907
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 9121
imp 14306 89
imp 14307 89
imp 1905 14308
imp 14309 89
imp 14310 89
imp 12808 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 2553 14316
imp 9134 1314
imp 14318 89
imp 14317 14319
imp 14320 89
imp 14321 89
imp 9061 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 9061 9139
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 14332 119
imp 14327 14333
all 14334
imp 9321 1934
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 9321 1962
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 119
imp 14340 14346
all 14347
all 14348
spec 1972 436 4129
spec 14349 127 14350
spec 14335 5 14351
spec 14300 1 14352
imp 967 3553
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
+ 436 0
+ 2336 0
= 14360 1
= 1 2336
= 1509 3261
spec 66 127 4129
spec 14363 17 14364
refl 436
law 14366
subst 14362 436 2464 14365 14367
+ 2464 0
add0 2464
law 14370
= 14360 4941
refl 14359
law 14373
subst 14372 436 2464 14365 14374
subst 14361 14369 2464 14371 14375
subst 14361 2464 436 14368 14376
subst 14358 14359 436 14377 4129
mp 3656 14353 14378
mp 14287 14379 4129
intro 14380
intro 14381
gen 14382
gen 14383
intro 14384
mp 14292 14293 14385
+ 9026 810
= 184 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 939
all 14392
all 14393
+ 3615 606
s 14395
* 14396 5
s 14397
= 752 14398
imp 14399 89
all 14400
imp 14401 89
* 1 14398
+ 14403 127
= 17 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14402 14409
imp 14410 89
imp 14411 89
imp 14394 14412
imp 14413 89
imp 14414 89
imp 262 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 9139
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
+ 9286 1330
= 184 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 939
all 14436
all 14437
s 3106
* 14439 5
s 14440
= 752 14441
imp 14442 89
all 14443
imp 14444 89
* 1 14441
+ 14446 127
= 17 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14445 14452
imp 14453 89
imp 14454 89
imp 14438 14455
imp 14456 89
imp 14457 89
imp 262 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 2076
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
spec 2085 2337 4129
spec 14474 142 14475
+ 3623 650
= 14477 0
imp 14478 1496
= 64 14201
imp 14480 89
imp 9175 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14478 89
imp 14487 9118
imp 7658 14488
imp 14489 89
imp 14486 14490
imp 14491 89
imp 14492 89
imp 14479 14493
imp 14494 89
imp 14495 89
imp 9159 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 2553 14501
imp 14502 9200
imp 14503 89
imp 14504 89
all 14505
= 14201 0
imp 14507 1496
+ 3615 1377
= 64 14509
imp 14510 89
imp 1138 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14507 89
imp 14517 1563
imp 1561 14518
imp 14519 89
imp 14516 14520
imp 14521 89
imp 14522 89
imp 14508 14523
imp 14524 89
imp 14525 89
imp 1548 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 2009 14531
imp 14532 2032
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
+ 2657 386
spec 2038 14538 4129
spec 14537 282 14539
= 127 17
= 13 127
imp 14466 9280
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
+ 9327 1592
= 184 14548
imp 14549 89
all 14550
imp 14551 89
imp 14552 939
all 14553
all 14554
s 14387
* 14556 5
s 14557
= 752 14558
imp 14559 89
all 14560
imp 14561 89
* 1 14558
+ 14563 127
= 17 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14562 14569
imp 14570 89
imp 14571 89
imp 14555 14572
imp 14573 89
imp 14574 89
imp 262 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14583 9548
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 9362 7945
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 2351
imp 14588 14594
+ 9413 2563
= 184 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 939
all 14601
all 14602
s 14431
* 14604 5
s 14605
= 752 14606
imp 14607 89
all 14608
imp 14609 89
* 1 14606
+ 14611 127
= 17 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14610 14617
imp 14618 89
imp 14619 89
imp 14603 14620
imp 14621 89
imp 14622 89
imp 262 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 8026
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 10978 119
imp 14636 14637
all 14638
= 3330 606
imp 14640 89
all 14641
imp 14642 89
= 3330 650
imp 14644 89
all 14645
imp 14646 89
= 4478 876
imp 14648 89
all 14649
imp 14650 89
= 4478 5
imp 14652 89
all 14653
imp 14654 89
imp 14655 14655
imp 14651 14656
= 4524 17
imp 14658 89
all 14659
imp 14660 89
= 4524 5
imp 14662 89
all 14663
imp 14664 89
imp 123 14665
imp 14661 14666
all 14667
spec 140 648 4129
spec 14668 648 14669
spec 14657 599 14670
spec 107 648 4129
mp 14647 14671 14672
+ 4020 1
= 14674 606
imp 14675 89
all 14676
imp 14677 89
= 3330 4020
imp 14679 89
all 14680
imp 14681 89
= 4478 6816
imp 14683 89
all 14684
imp 14685 89
+ 6816 1
= 14687 5
imp 14688 89
all 14689
imp 14690 89
imp 14691 14655
imp 14686 14692
spec 14668 887 14669
spec 14693 599 14694
spec 117 648 4129
mp 14682 14695 14696
mp 14678 14697 4129
mp 14643 14673 14698
mp 14643 4129 14699
spec 14639 5 14700
spec 14595 17 14701
mp 14547 14702 4129
mp 9326 14703 4129
subst 2003 5 17 14704 5070
= 128 127
imp 9608 14511
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14517 7715
imp 3802 14712
imp 14713 89
imp 14711 14714
imp 14715 89
imp 14716 89
imp 14508 14717
imp 14718 89
imp 14719 89
imp 9594 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 7669 14725
imp 14726 9630
imp 14727 89
imp 14728 206
= 319 650
imp 14730 89
all 14731
imp 14732 89
+ 3615 17
= 14734 0
imp 14735 1496
+ 3105 127
= 64 14737
imp 14738 89
imp 9736 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14735 89
imp 14745 7882
imp 3853 14746
imp 14747 89
imp 14744 14748
imp 14749 89
imp 14750 89
imp 14736 14751
imp 14752 89
imp 14753 89
imp 9720 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 3813 14759
imp 14760 9761
imp 14761 89
imp 14762 206
all 14763
imp 4854 14764
imp 332 14765
* 1330 127
+ 14767 17
= 14768 0
imp 14769 1496
* 1592 142
+ 14771 127
= 64 14772
imp 14773 89
imp 9901 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14769 89
imp 14780 3918
imp 3912 14781
imp 14782 89
imp 14779 14783
imp 14784 89
imp 14785 89
imp 14770 14786
imp 14787 89
imp 14788 89
imp 9885 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 3864 14794
imp 14795 9926
imp 14796 89
imp 14797 206
all 14798
imp 8478 14799
imp 332 14800
all 14801
spec 3103 599 4129
spec 14802 282 14803
spec 14766 648 14804
spec 323 142 4129
mp 14733 14805 14806
mp 14678 14807 4129
spec 14729 1 14808
mp 14504 14809 4129
subst 3608 1 0 14810 7532
subst 14706 0 1 14811 12199
subst 14542 17 5 14705 14812
+ 3623 282
s 14814
= 14815 0
imp 14816 1496
= 64 3116
imp 14818 89
imp 9175 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14816 89
imp 14825 9118
imp 7658 14826
imp 14827 89
imp 14824 14828
imp 14829 89
imp 14830 89
imp 14817 14831
imp 14832 89
imp 14833 89
imp 9159 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 2553 14839
imp 14840 9200
imp 14841 89
= 184 14604
imp 14843 89
all 14844
imp 14845 89
imp 14846 939
all 14847
all 14848
s 14439
* 14850 5
s 14851
= 752 14852
imp 14853 89
all 14854
imp 14855 89
* 1 14852
+ 14857 127
= 17 14858
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
imp 14856 14863
imp 14864 89
imp 14865 89
imp 14849 14866
imp 14867 89
imp 14868 89
imp 262 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 8245
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
s 14548
= 184 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 939
all 14888
all 14889
s 14556
* 14891 5
s 14892
= 752 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 127
= 17 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
imp 14906 89
imp 14890 14907
imp 14908 89
imp 14909 89
imp 262 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 8325
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
= 3116 0
imp 14924 1496
= 64 14396
imp 14926 89
imp 9608 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14924 89
imp 14933 7715
imp 3802 14934
imp 14935 89
imp 14932 14936
imp 14937 89
imp 14938 89
imp 14925 14939
imp 14940 89
imp 14941 89
imp 9594 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 7669 14947
imp 14948 9630
imp 14949 89
imp 14950 9633
imp 14923 14951
imp 14588 14952
imp 14631 9673
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
s 14596
= 184 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 939
all 14964
all 14965
s 14604
* 14967 5
s 14968
= 752 14969
imp 14970 89
all 14971
imp 14972 89
* 1 14969
+ 14974 127
= 17 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14973 14980
imp 14981 89
imp 14982 89
imp 14966 14983
imp 14984 89
imp 14985 89
imp 262 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 8026
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
= 14396 0
imp 15000 1496
= 64 14439
imp 15002 89
imp 9736 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15000 89
imp 15009 7882
imp 3853 15010
imp 15011 89
imp 15008 15012
imp 15013 89
imp 15014 89
imp 15001 15015
imp 15016 89
imp 15017 89
imp 9720 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 3813 15023
imp 15024 9761
imp 15025 89
imp 15026 9764
imp 14999 15027
imp 14958 15028
all 15029
+ 10488 3814
= 184 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 939
all 15036
all 15037
* 14883 5
s 15039
= 752 15040
imp 15041 89
all 15042
imp 15043 89
* 1 15040
+ 15045 127
= 17 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15044 15051
imp 15052 89
imp 15053 89
imp 15038 15054
imp 15055 89
imp 15056 89
imp 262 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 9839
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
s 15031
= 184 15071
imp 15072 89
all 15073
imp 15074 89
imp 15075 939
all 15076
all 15077
s 14883
* 15079 5
s 15080
= 752 15081
imp 15082 89
all 15083
imp 15084 89
* 1 15081
+ 15086 127
= 17 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15085 15092
imp 15093 89
imp 15094 89
imp 15078 15095
imp 15096 89
imp 15097 89
imp 262 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 8150
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
= 14439 0
imp 15112 1496
= 64 14556
imp 15114 89
imp 9901 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15112 89
imp 15121 3918
imp 3912 15122
imp 15123 89
imp 15120 15124
imp 15125 89
imp 15126 89
imp 15113 15127
imp 15128 89
imp 15129 89
imp 9885 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 3864 15135
imp 15136 9926
imp 15137 89
imp 15138 3045
imp 15111 15139
imp 15070 15140
all 15141
all 15142
+ 11034 4068
= 184 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 939
all 15149
all 15150
* 14959 5
s 15152
= 752 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 127
= 17 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
imp 15166 89
imp 15151 15167
imp 15168 89
imp 15169 89
imp 262 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 2947
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
s 15144
= 184 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 939
all 15189
all 15190
s 14959
* 15192 5
s 15193
= 752 15194
imp 15195 89
all 15196
imp 15197 89
* 1 15194
+ 15199 127
= 17 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15198 15205
imp 15206 89
imp 15207 89
imp 15191 15208
imp 15209 89
imp 15210 89
imp 262 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 3010
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
= 14556 0
imp 15225 1496
= 64 14604
imp 15227 89
imp 1360 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 15225 89
imp 15234 1369
imp 1329 15235
imp 15236 89
imp 15233 15237
imp 15238 89
imp 15239 89
imp 15226 15240
imp 15241 89
imp 15242 89
imp 1721 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 1903 15248
imp 15249 3042
imp 15250 89
imp 15251 3045
imp 15224 15252
imp 15183 15253
all 15254
all 15255
all 15256
+ 2698 142
spec 3052 15258 4129
spec 15257 599 15259
spec 15143 5 15260
spec 15030 127 15261
spec 14953 1 15262
mp 14547 15263 4129
+ 2698 648
s 15258
= 14477 1
* 282 599
+ 142 15268
+ 51 15269
= 1 14815
= 14815 1
+ 15269 51
* 599 606
+ 282 15274
+ 15275 51
= 15276 1
+ 51 15268
+ 142 15278
spec 11487 15268 11493
+ 15268 51
+ 142 15281
+ 15274 51
+ 282 15283
= 15284 1425
+ 15274 1
+ 1 15274
= 15286 15287
spec 15 15268 4129
spec 15288 51 15289
refl 15282
law 15291
subst 15285 15281 15278 15290 15292
+ 15275 1
+ 282 15286
= 15294 15295
+ 10183 1
= 15297 11488
all 15298
spec 23 142 4129
spec 15299 15268 15300
spec 15296 51 15301
subst 15277 15282 15279 15293 15302
subst 15277 15279 15270 15280 15303
s 15269
= 1 15276
+ 15269 0
s 15307
+ 15275 0
s 15309
= 15310 208
add0 15269
law 15312
refl 15308
law 15314
subst 15311 15307 15269 15313 15315
addS 15269 0
law 15317
subst 15277 15308 15305 15316 15318
refl 15273
law 15320
subst 15306 15273 15305 15319 15321
= 14815 208
= 14814 1
+ 15268 142
spec 15288 142 15289
= 14814 4374
= 2601 12007
spec 66 599 4129
spec 15328 282 15329
refl 15258
law 15331
subst 15327 2698 15268 15330 15332
subst 15324 15325 15269 15326 15333
refl 15266
law 15335
subst 15323 15258 15269 15334 15336
subst 15272 15305 15273 15322 15337
subst 15272 15273 15270 15304 15338
subst 15271 15266 15270 15339 15336
+ 15268 11445
+ 15274 10064
= 15342 1
+ 51 15325
+ 15274 282
+ 51 15345
= 15346 319
refl 15344
law 15348
subst 15347 15325 15269 15326 15349
+ 15274 319
+ 51 15286
= 15351 15352
* 606 777
+ 15354 8
+ 15354 1
+ 5 15356
= 15355 15357
all 15358
spec 34 15268 4129
spec 15359 51 15360
spec 15353 142 15361
subst 15343 15344 15270 15350 15362
+ 15268 648
+ 15274 650
= 15365 15286
= 650 1
= 1 10106
= 10106 1
+ 142 0
s 15370
= 10112 208
add0 142
law 15373
refl 15371
law 15375
subst 15372 15370 142 15374 15376
addS 142 0
law 15378
subst 15369 15371 648 15377 15379
refl 11435
law 15381
subst 15368 11435 648 15380 15382
subst 15367 11435 11445 11457 15383
refl 15364
law 15385
subst 15366 648 11445 15384 15386
+ 1 650
= 14477 15388
refl 15265
law 15390
subst 15389 2698 15268 15330 15391
subst 15267 15364 15341 15387 15392
subst 15267 15341 15270 15363 15393
subst 15267 15270 15266 15340 15394
subst 8667 15265 15266 15395 4129
mp 14882 15264 15396
subst 7735 15265 15266 15395 4129
mp 14842 15397 15398
subst 7793 8 17 14813 15399
mp 14541 4129 15400
intro 15401
gen 15402
mp 14506 14540 15403
intro 15404
dne 15405
mp 37 4129 15406
intro 15407
gen 15408
mp 14430 14476 15409
intro 15410
dne 15411
intro 15412
intro 15413
gen 15414
gen 15415
intro 15416
intro 15417
gen 15418
mp 14240 14386 15419
gen 15420
gen 15421
mp 3239 14186 15422
intro 15423
= 341 532
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
= 59 2337
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
= 3072 0
imp 15435 1496
= 64 15258
imp 15437 89
imp 1138 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15435 89
imp 15444 1563
imp 1561 15445
imp 15446 89
imp 15443 15447
imp 15448 89
imp 15449 89
imp 15436 15450
imp 15451 89
imp 15452 89
imp 1548 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 2009 15458
imp 15459 2032
imp 15460 89
imp 15461 206
all 15462
imp 15434 15463
spec 3064 2087 4129
spec 15464 17 15465
spec 196 1 4129
imp 722 201
imp 2393 15468
= 752 17
imp 15470 89
all 15471
imp 15472 89
= 752 5
imp 15474 89
all 15475
imp 15476 89
imp 123 15477
imp 15473 15478
all 15479
spec 140 208 4129
spec 15480 17 15481
spec 15469 1 15482
mp 510 15483 4129
imp 207 722
imp 1513 15485
spec 3068 17 4129
spec 15486 1 15487
= 341 436
imp 15489 89
all 15490
imp 15491 89
= 1509 2336
imp 15493 89
all 15494
imp 15495 89
+ 2336 5
= 1509 15497
imp 15498 89
all 15499
imp 15500 89
imp 15501 1513
imp 15496 15502
= 1364 18
imp 15504 89
all 15505
imp 15506 89
imp 15507 1368
imp 1472 15508
all 15509
spec 2191 17 4129
spec 15510 69 15511
spec 15503 1 15512
= 69 69
spec 15490 5 4129
refl 69
law 15516
mp 15514 15515 15517
intro 15518
mp 15492 15513 15519
mp 15428 15520 4129
mp 1012 15488 15521
spec 11402 1 11403
mp 332 15523 4129
mp 11400 15524 7541
intro 15525
mp 207 15522 15526
mp 136 15484 15527
mp 195 15467 15528
intro 15529
mp 15429 15466 15530
intro 15531
intro 15532
gen 15533
gen 15534
gen 15535
mp 3104 15424 15536
intro 15537
all 3710
imp 15539 89
= 128 163
imp 15541 89
all 15542
imp 15543 89
= 143 161
imp 15545 89
all 15546
imp 15547 89
= 162 5
imp 15549 89
all 15550
imp 15551 89
imp 15552 722
imp 15548 15553
= 1425 17
imp 15555 89
all 15556
imp 15557 89
= 1425 5
imp 15559 89
all 15560
imp 15561 89
imp 123 15562
imp 15558 15563
all 15564
spec 140 17 4129
spec 15565 70 15566
spec 15554 5 15567
= 143 2242
imp 15569 89
all 15570
imp 15571 89
imp 332 15572
spec 362 17 4129
spec 15573 1 15574
spec 13659 1 13660
spec 112 1 4129
mp 112 15576 15577
subst 206 0 1 4129 13665
mp 206 4129 15579
intro 15580
mp 11401 15578 15581
mp 332 15575 15582
mp 15544 15568 15583
= 163 1
imp 15585 15552
spec 125 70 4129
spec 15586 5 15587
mp 1005 15588 4129
mp 15540 15584 15589
intro 15590
= 163 341
refl 70
law 15593
subst 15592 1 0 4129 15594
subst 15585 9012 0 9014 15595
= 1 163
subst 15597 70 5 4129 15594
subst 2351 70 0 15596 15598
mp 1496 4129 15599
intro 15600
mp 207 15591 15601
mp 132 4129 15602
intro 15603
gen 15604
mp 1007 4129 15605
intro 15606
dne 15607
intro 15608
intro 15609
gen 15610
gen 15611
mp 3069 15538 15612
intro 15613
mp 2033 4129 7379
intro 15615
dne 15616
mp 2030 15617 4129
mp 206 4129 15618
intro 15619
imp 1806 206
= 70 127
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 1360 1499
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 1315 1369
imp 1329 15632
imp 15633 89
imp 15631 15634
imp 15635 89
imp 15636 89
imp 1498 15637
imp 15638 89
imp 15639 89
imp 1721 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 206
all 15646
imp 1563 15647
spec 3058 5 4129
spec 15648 17 15649
mp 15626 15650 4129
spec 15621 1 15651
mp 2029 4129 4129
intro 15653
intro 15654
mp 2033 4129 15655
intro 15656
dne 15657
mp 2009 15658 4129
mp 2028 15652 15659
mp 206 4129 15660
intro 15661
mp 2030 15620 15662
intro 15663
dne 15664
intro 15665
gen 15666
intro 15667
gen 15668
gen 15669
mp 3065 15614 15670
intro 15671
imp 1495 1549
imp 1314 1549
imp 266 1196
all 15675
all 15676
imp 15677 1049
imp 15678 89
imp 15679 89
imp 262 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
= 1139 127
imp 15689 89
imp 15688 15690
imp 15691 89
imp 15692 89
all 15693
imp 15694 89
imp 2268 89
imp 1315 15696
imp 1508 15697
imp 15698 89
imp 15695 15699
imp 15700 89
imp 15701 89
imp 15674 15702
imp 15703 89
imp 15704 89
imp 15673 15705
imp 15706 89
imp 1429 1549
imp 1431 1549
imp 266 1346
all 15710
all 15711
imp 15712 1049
imp 15713 89
imp 15714 89
imp 262 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 1701
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 15728 1709
imp 15729 89
imp 15730 89
imp 15709 15731
imp 15732 89
imp 15733 89
imp 15708 15734
imp 15735 89
imp 15736 1314
imp 1484 15737
= 1139 599
imp 15739 89
imp 3531 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
= 2601 127
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 2555 15750
imp 2542 15751
imp 15752 89
imp 15745 15753
imp 15754 89
imp 15755 89
imp 13895 15756
imp 15757 89
imp 15758 89
imp 3517 15759
imp 15760 89
= 142 5
imp 3393 15762
imp 15761 15763
all 15764
all 15765
imp 3935 1431
= 1139 606
imp 15768 89
imp 12824 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
= 8706 127
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 12588 15779
imp 7658 15780
imp 15781 89
imp 15774 15782
imp 15783 89
imp 15784 89
imp 15767 15785
imp 15786 89
imp 15787 89
imp 12808 15788
imp 15789 89
imp 12599 1691
imp 15790 15791
all 15792
all 15793
all 15794
imp 9258 1624
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 1634 13171
imp 3802 15801
imp 15802 89
imp 15800 15803
imp 15804 89
imp 15805 89
imp 1591 15806
imp 15807 89
imp 15808 89
imp 9244 15809
imp 15810 89
imp 9608 1669
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 1634 7715
imp 3802 15817
imp 15818 89
imp 15816 15819
imp 15820 89
imp 15821 89
imp 1653 15822
imp 15823 89
imp 15824 89
imp 9594 15825
imp 15826 89
imp 15827 1691
imp 15811 15828
all 15829
all 15830
all 15831
all 15832
spec 1698 127 4129
spec 15833 17 15834
spec 15795 5 15835
spec 15766 1 15836
spec 1694 0 15837
spec 15738 17 15838
mp 1525 15839 4129
intro 13665
mp 15673 4129 15841
mp 15674 4129 15841
imp 266 1108
all 15844
all 15845
imp 15846 306
imp 15847 89
imp 15848 89
imp 262 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
* 51 17
= 15858 17
imp 15859 89
imp 15857 15860
imp 15861 89
spec 15693 51 4129
spec 317 127 4129
mp 15857 4129 15864
spec 56 17 4129
mp 15859 15865 15866
intro 15867
mp 15862 15863 15868
intro 15869
mp 15695 4129 15870
intro 4129
intro 15872
mp 15698 15871 15873
intro 15874
mp 15701 15843 15875
intro 15876
mp 15704 15842 15877
intro 15878
mp 15707 15840 15879
mp 1496 4129 15880
intro 15881
gen 15882
mp 1992 4129 15883
intro 15884
dne 15885
intro 15886
gen 15887
intro 15888
gen 15889
gen 15890
mp 3059 15672 15891
intro 15892
= 17 150
imp 9506 3553
imp 15895 89
imp 15896 89
all 15897
= 127 148
+ 282 127
= 1 15900
spec 11455 17 11456
refl 148
law 15903
subst 15901 148 7791 15902 15904
imp 2560 2554
imp 1314 2554
imp 5849 2579
all 15908
all 15909
imp 15910 5868
imp 15911 89
imp 15912 89
imp 262 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 1499
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 7462
imp 15927 89
imp 15928 89
imp 15907 15929
imp 15930 89
imp 15931 89
imp 15906 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 2833 15937
imp 2835 1590
imp 15939 89
imp 15938 15940
imp 15941 89
imp 9205 1431
imp 2593 9208
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 9214 2642
imp 2542 15949
imp 15950 89
imp 15948 15951
imp 15952 89
imp 15953 89
imp 15943 15954
imp 15955 89
imp 15956 89
imp 2561 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 2833 15962
imp 15963 2837
imp 15964 89
* 1377 17
= 15966 0
imp 15967 1590
* 2871 127
= 64 15969
imp 15970 89
imp 3531 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15967 89
imp 15977 2642
imp 2542 15978
imp 15979 89
imp 15976 15980
imp 15981 89
imp 15982 89
imp 15968 15983
imp 15984 89
imp 15985 89
imp 3517 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 2833 15991
imp 15992 3550
imp 15993 89
= 15969 0
imp 15995 2554
* 3479 142
= 64 15997
imp 15998 89
imp 13929 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 15995 89
imp 16005 9118
imp 7658 16006
imp 16007 89
imp 16004 16008
imp 16009 89
imp 16010 89
imp 15996 16011
imp 16012 89
imp 16013 89
imp 13914 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 2553 16019
imp 9134 1590
imp 16021 89
imp 16020 16022
imp 16023 89
imp 9077 1590
imp 9721 1590
imp 2867 9094
all 16027
all 16028
imp 16029 2887
imp 16030 89
imp 16031 89
imp 262 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 9738
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 9744 9118
imp 7658 16046
imp 16047 89
imp 16045 16048
imp 16049 89
imp 16050 89
imp 16026 16051
imp 16052 89
imp 16053 89
imp 16025 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 2553 16059
imp 9134 1431
imp 16061 89
imp 16060 16062
imp 16063 89
imp 9175 1701
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 1468 9118
imp 7658 16070
imp 16071 89
imp 16069 16072
imp 16073 89
imp 16074 89
imp 1722 16075
imp 16076 89
imp 16077 89
imp 9159 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 2553 16083
imp 16084 9200
imp 16085 89
= 142 128
imp 16086 16087
imp 16064 16088
imp 16024 16089
= 15997 0
imp 16091 3935
* 2953 282
= 64 16093
imp 16094 89
imp 10251 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16091 89
imp 16101 7715
imp 3802 16102
imp 16103 89
imp 16100 16104
imp 16105 89
imp 16106 89
imp 16092 16107
imp 16108 89
imp 16109 89
imp 10237 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 7669 16115
imp 16116 10270
imp 16117 89
imp 9886 1314
imp 7704 9903
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 9909 7715
imp 3802 16125
imp 16126 89
imp 16124 16127
imp 16128 89
imp 16129 89
imp 16119 16130
imp 16131 89
imp 16132 89
imp 7674 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 7669 16138
imp 16139 7733
imp 16140 89
imp 15827 89
all 16142
imp 16143 89
imp 7669 16144
imp 16145 9630
imp 16146 89
= 282 8
imp 16147 16148
imp 16141 16149
imp 16118 16150
all 16151
= 16093 0
imp 16153 1431
* 3822 599
= 64 16155
imp 16156 89
imp 7871 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16153 89
imp 16163 7882
imp 3853 16164
imp 16165 89
imp 16162 16166
imp 16167 89
imp 16168 89
imp 16154 16169
imp 16170 89
imp 16171 89
imp 7841 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 3813 16177
imp 16178 7900
imp 16179 89
imp 10013 1314
imp 7923 10016
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 10022 7882
imp 3853 16187
imp 16188 89
imp 16186 16189
imp 16190 89
imp 16191 89
imp 16181 16192
imp 16193 89
imp 16194 89
imp 7909 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 3813 16200
imp 16201 7942
imp 16202 89
imp 3813 12722
imp 16204 9761
imp 16205 89
imp 16206 2810
imp 16203 16207
imp 16180 16208
all 16209
all 16210
* 3822 142
= 16212 0
imp 16213 1431
* 9554 282
= 64 16215
imp 16216 89
imp 8004 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16213 89
imp 16223 3918
imp 3912 16224
imp 16225 89
imp 16222 16226
imp 16227 89
imp 16228 89
imp 16214 16229
imp 16230 89
imp 16231 89
imp 7990 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 3864 16237
imp 16238 8023
imp 16239 89
= 3822 0
imp 16241 1314
= 64 9554
imp 16243 89
imp 8046 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16241 89
imp 16250 3918
imp 3912 16251
imp 16252 89
imp 16249 16253
imp 16254 89
imp 16255 89
imp 16242 16256
imp 16257 89
imp 16258 89
imp 8032 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 3864 16264
imp 16265 8065
imp 16266 89
imp 9901 1669
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 1634 3918
imp 3912 16273
imp 16274 89
imp 16272 16275
imp 16276 89
imp 16277 89
imp 1653 16278
imp 16279 89
imp 16280 89
imp 9885 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 3864 16286
imp 16287 9926
imp 16288 89
imp 16289 2810
imp 16267 16290
imp 16240 16291
all 16292
all 16293
all 16294
imp 207 16295
imp 9214 16296
imp 8128 2737
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 2706 4338
imp 4332 16303
imp 16304 89
imp 16302 16305
imp 16306 89
imp 16307 89
imp 2735 16308
imp 16309 89
imp 16310 89
imp 8114 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 4286 16316
imp 16317 8147
imp 16318 89
imp 4323 2759
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 2555 4338
imp 4332 16325
imp 16326 89
imp 16324 16327
imp 16328 89
imp 16329 89
imp 2757 16330
imp 16331 89
imp 16332 89
imp 4292 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 4286 16338
imp 16339 4356
imp 16340 89
imp 4286 13075
imp 16342 10654
imp 16343 89
imp 16344 2810
imp 16341 16345
imp 16319 16346
all 16347
all 16348
all 16349
imp 207 16350
imp 1913 16351
all 16352
spec 2859 282 4129
spec 16353 876 16354
spec 16297 5 16355
mp 9183 16356 11412
= 0 5
spec 11402 5 11403
= 649 5854
imp 16360 89
all 16361
imp 16362 89
+ 5859 142
= 17 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 89
imp 5852 16372
imp 16373 89
imp 16374 89
imp 262 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 6045 332
spec 2862 599 4129
spec 16384 5 16385
mp 16383 16386 4129
mp 328 16359 16387
mp 16358 16388 7520
intro 16389
mp 1913 16357 16390
spec 16211 127 16391
spec 16152 17 16392
spec 16090 142 16393
imp 13929 1907
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 9121
imp 16400 89
imp 16401 89
imp 5881 16402
imp 16403 89
imp 16404 89
imp 13914 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 2553 16410
imp 16411 16022
imp 16412 89
s 15997
+ 16414 1
= 16415 9481
imp 16416 89
all 16417
imp 16418 89
+ 9486 15997
= 17 16420
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 16419 16425
imp 16426 89
imp 16427 89
imp 9479 16428
imp 16429 89
imp 16430 89
imp 262 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
= 649 9563
imp 16440 89
all 16441
imp 16442 89
+ 9568 142
= 17 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16443 16449
imp 16450 89
imp 16451 89
imp 9561 16452
imp 16453 89
imp 16454 89
imp 262 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 9588 119
imp 16463 16464
= 649 9689
imp 16466 89
all 16467
imp 16468 89
+ 9694 142
= 17 16470
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 16469 16475
imp 16476 89
imp 16477 89
imp 9686 16478
imp 16479 89
imp 16480 89
imp 262 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 9714 119
imp 16489 16490
all 16491
spec 1881 876 4129
spec 16492 1 16493
spec 16465 1265 16494
mp 9506 16495 4129
* 2953 127
s 16497
+ 16498 1
= 16499 9563
imp 16500 89
all 16501
imp 16502 89
+ 9568 16497
= 17 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 16503 16509
imp 16510 89
imp 16511 89
imp 9561 16512
imp 16513 89
imp 16514 89
imp 262 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 6045 16523
spec 999 599 4129
spec 16524 5 16525
mp 16383 16526 4129
mp 16439 16496 16527
subst 16413 1 1265 16528 4129
mp 15994 16394 16529
mp 15965 16530 4129
mp 15942 16531 4129
subst 7793 7791 148 15905 16532
intro 16533
mp 3552 4129 4129
intro 16535
intro 16536
mp 15895 4129 16537
intro 16538
dne 16539
mp 3552 16534 16540
intro 16541
mp 9506 4129 4129
intro 16543
intro 16544
mp 15895 4129 16545
intro 16546
dne 16547
mp 9506 16542 16548
intro 16549
mp 15896 16550 4129
mp 15899 4129 16551
intro 16552
gen 16553
mp 15898 4129 16554
intro 16555
dne 16556
intro 16557
mp 2946 4129 4129
intro 16559
intro 16560
mp 2948 4129 16561
intro 16562
dne 16563
mp 2946 16558 16564
intro 16565
mp 2898 4129 4129
intro 16567
intro 16568
mp 2948 4129 16569
intro 16570
dne 16571
mp 2898 16566 16572
intro 16573
mp 2949 16574 4129
mp 15894 4129 16575
intro 16576
gen 16577
mp 2951 4129 16578
intro 16579
dne 16580
intro 16581
intro 16582
intro 16583
gen 16584
gen 16585
gen 16586
gen 16587
gen 16588
mp 3053 15893 16589
intro 16590
imp 1841 332
all 16592
imp 2862 16593
all 16594
imp 1828 332
all 16596
ind 2862
spec 1829 1 4129
mp 1828 16599 4129
subst 3608 1 51 16600 7532
spec 323 0 4129
subst 332 51 1 16601 16602
intro 16603
gen 16604
mp 16597 16598 16605
imp 14084 939
all 16607
all 16608
imp 16609 14103
imp 16610 89
imp 16611 89
imp 262 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
= 5 391
imp 16621 89
imp 2053 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16620 16627
spec 1865 5 4129
spec 16628 1 16629
mp 1841 16630 4129
subst 2003 5 1856 4129 5070
= 319 386
imp 16633 89
all 16634
imp 16635 89
= 319 648
imp 16637 89
all 16638
imp 16639 89
= 319 655
imp 16641 89
all 16642
imp 16643 89
imp 332 16644
imp 16640 16645
spec 339 183 4129
spec 16646 1 16647
spec 323 17 4129
mp 16636 16648 16649
imp 2053 332
spec 16651 1 4129
mp 1855 16652 4129
mp 332 16650 16653
subst 332 1856 5 16632 16654
intro 16655
mp 1857 4129 4129
intro 16657
intro 16658
mp 1859 4129 16659
intro 16660
dne 16661
mp 1857 16656 16662
intro 16663
mp 1855 4129 4129
intro 16665
intro 16666
mp 1859 4129 16667
intro 16668
dne 16669
mp 1855 16664 16670
intro 16671
mp 1860 16672 4129
mp 328 4129 16673
intro 16674
gen 16675
mp 1862 16631 16676
intro 16677
dne 16678
intro 16679
gen 16680
intro 16681
gen 16682
mp 16595 16606 16683
mp 2863 16591 16684
intro 16685
= 1 18
= 13 0
mp 2841 4129 4129
intro 16689
intro 16690
mp 2843 4129 16691
intro 16692
dne 16693
mp 2835 16694 4129
subst 2003 5 0 16695 5070
= 2 0
mp 2846 4129 4129
intro 16698
intro 16699
mp 2848 4129 16700
intro 16701
dne 16702
mp 2835 16703 4129
subst 3608 1 0 16704 7532
add0 0
law 16706
subst 16697 0 1 16705 16707
subst 16688 0 5 16696 16708
refl 8
law 16710
subst 16687 8 0 16709 16711
mp 2836 4129 4129
intro 16713
intro 16714
mp 2838 4129 16715
intro 16716
dne 16717
mp 2835 16718 4129
subst 5472 0 8 16712 16719
mp 2810 4129 16720
intro 16721
imp 12499 1590
imp 16040 12502
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 12508 9118
imp 7658 16729
imp 16730 89
imp 16728 16731
imp 16732 89
imp 16733 89
imp 16723 16734
imp 16735 89
imp 16736 89
imp 16025 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 12824 12582
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 12591
imp 16748 89
imp 16749 89
imp 15767 16750
imp 16751 89
imp 16752 89
imp 12808 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 9175 2759
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 2555 9118
imp 7658 16764
imp 16765 89
imp 16763 16766
imp 16767 89
imp 16768 89
imp 3380 16769
imp 16770 89
imp 16771 89
imp 9159 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
= 127 25
imp 16777 16778
imp 16758 16779
imp 16742 16780
= 3623 0
imp 16782 2554
= 64 3114
imp 16784 89
imp 8223 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16782 89
imp 16791 7715
imp 3802 16792
imp 16793 89
imp 16790 16794
imp 16795 89
imp 16796 89
imp 16783 16797
imp 16798 89
imp 16799 89
imp 8209 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 3870 1314
imp 7704 12645
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 12654
imp 16812 89
imp 16813 89
imp 16806 16814
imp 16815 89
imp 16816 89
imp 7674 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 9608 12582
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 12588 7715
imp 3802 16828
imp 16829 89
imp 16827 16830
imp 16831 89
imp 16832 89
imp 12580 16833
imp 16834 89
imp 16835 89
imp 9594 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
= 142 8
imp 16841 16842
imp 16822 16843
imp 16805 16844
all 16845
= 3114 0
imp 16847 1431
= 64 3615
imp 16849 89
imp 7871 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16847 89
imp 16856 7882
imp 3853 16857
imp 16858 89
imp 16855 16859
imp 16860 89
imp 16861 89
imp 16848 16862
imp 16863 89
imp 16864 89
imp 7841 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 8721 1314
= 64 810
imp 16872 89
imp 7923 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 13238 7882
imp 3853 16879
imp 16880 89
imp 16878 16881
imp 16882 89
imp 16883 89
imp 16871 16884
imp 16885 89
imp 16886 89
imp 7909 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 9736 12645
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 12651 7882
imp 3853 16898
imp 16899 89
imp 16897 16900
imp 16901 89
imp 16902 89
imp 12643 16903
imp 16904 89
imp 16905 89
imp 9720 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 2810
imp 16892 16912
imp 16870 16913
all 16914
all 16915
* 810 142
= 16917 0
imp 16918 1431
* 1330 282
= 64 16920
imp 16921 89
imp 8004 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16918 89
imp 16928 3918
imp 3912 16929
imp 16930 89
imp 16927 16931
imp 16932 89
imp 16933 89
imp 16919 16934
imp 16935 89
imp 16936 89
imp 7990 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 5154 1314
= 64 1330
imp 16944 89
imp 8046 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 13344 3918
imp 3912 16951
imp 16952 89
imp 16950 16953
imp 16954 89
imp 16955 89
imp 16943 16956
imp 16957 89
imp 16958 89
imp 8032 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16286 2810
imp 16964 16965
imp 16942 16966
all 16967
all 16968
all 16969
imp 207 16970
imp 2555 16971
imp 2553 16972
imp 13075 2810
imp 16338 16974
imp 16316 16975
all 16976
all 16977
all 16978
imp 207 16979
imp 1913 16980
imp 7669 16981
all 16982
spec 2821 282 4129
spec 16983 142 16984
spec 16973 127 16985
mp 2833 16986 4129
mp 1634 16987 4129
mp 1468 16988 4129
spec 16916 17 16989
spec 16846 5 16990
spec 16781 1 16991
mp 2834 4129 4129
intro 16993
intro 16994
mp 2838 4129 16995
intro 16996
dne 16997
mp 2833 16998 4129
mp 2756 16992 16999
mp 2840 4129 4129
intro 17001
intro 17002
mp 2843 4129 17003
intro 17004
dne 17005
mp 2833 17006 4129
mp 2778 17000 17007
mp 2845 4129 4129
intro 17009
intro 17010
mp 2848 4129 17011
intro 17012
dne 17013
mp 2833 17014 4129
mp 2809 17008 17015
mp 2810 4129 17016
intro 17017
mp 2835 16722 17018
intro 17019
dne 17020
intro 17021
intro 17022
intro 17023
gen 17024
gen 17025
gen 17026
intro 17027
intro 17028
gen 17029
gen 17030
gen 17031
mp 2860 16686 17032
intro 17033
= 127 18
imp 9108 2759
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 16766
imp 17041 89
imp 17042 89
imp 2757 17043
imp 17044 89
imp 17045 89
imp 9078 17046
imp 17047 89
imp 17048 89
all 17049
= 142 2654
imp 16847 1496
imp 9736 16850
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 16859
imp 17058 89
imp 17059 89
imp 17052 17060
imp 17061 89
imp 17062 89
imp 9720 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
= 1 10879
imp 17068 17069
imp 9077 2655
imp 12499 2655
imp 2664 9094
all 17073
all 17074
imp 17075 2685
imp 17076 89
imp 17077 89
imp 262 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
= 2697 3623
imp 17087 89
imp 17086 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
= 8706 69
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 12508 17098
imp 7658 17099
imp 17100 89
imp 17093 17101
imp 17102 89
imp 17103 89
imp 17072 17104
imp 17105 89
imp 17106 89
imp 17071 17107
imp 17108 89
= 10879 0
imp 7673 17110
imp 16782 17110
+ 1330 810
= 184 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 7690
all 17118
all 17119
+ 777 606
s 17121
* 17122 5
s 17123
= 752 17124
imp 17125 89
all 17126
imp 17127 89
* 1 17124
+ 17129 127
= 17 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17128 17135
imp 17136 89
imp 17137 89
imp 17120 17138
imp 17139 89
imp 17140 89
imp 262 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 16785
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 16794
imp 17155 89
imp 17156 89
imp 17112 17157
imp 17158 89
imp 17159 89
imp 17111 17160
imp 17161 89
= 3615 0
imp 17163 1496
= 64 3105
imp 17165 89
imp 9901 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17163 89
imp 17172 3918
imp 3912 17173
imp 17174 89
imp 17171 17175
imp 17176 89
imp 17177 89
imp 17164 17178
imp 17179 89
imp 17180 89
imp 9885 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
= 1 10883
imp 17186 17187
all 17188
imp 17162 17189
= 3105 0
imp 17191 1496
= 64 9026
imp 17193 89
imp 10632 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17191 89
imp 17200 4338
imp 4332 17201
imp 17202 89
imp 17199 17203
imp 17204 89
imp 17205 89
imp 17192 17206
imp 17207 89
imp 17208 89
imp 10618 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 2003
all 17215
imp 17065 17216
all 17217
imp 9901 1499
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 1315 3918
imp 3912 17224
imp 17225 89
imp 17223 17226
imp 17227 89
imp 17228 89
imp 1498 17229
imp 17230 89
imp 17231 89
imp 9885 17232
imp 17233 89
imp 4396 1496
imp 1092 4414
all 17236
all 17237
imp 17238 1127
imp 17239 89
imp 17240 89
imp 262 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 1669
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 1634 4443
imp 4437 17255
imp 17256 89
imp 17254 17257
imp 17258 89
imp 17259 89
imp 1653 17260
imp 17261 89
imp 17262 89
imp 17235 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 2003
all 17269
imp 17234 17270
all 17271
all 17272
spec 2145 606 4129
spec 17273 2698 17274
spec 17218 2654 17275
spec 17190 59 17276
imp 12824 13111
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 13124
imp 17283 89
imp 17284 89
imp 15767 17285
imp 17286 89
imp 17287 89
imp 12808 17288
imp 17289 89
imp 3870 1590
imp 7808 13161
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 13174
imp 17297 89
imp 17298 89
imp 17291 17299
imp 17300 89
imp 17301 89
imp 7794 17302
imp 17303 89
imp 9258 12582
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 16830
imp 17310 89
imp 17311 89
imp 15767 17312
imp 17313 89
imp 17314 89
imp 9244 17315
imp 17316 89
* 1 163
= 17318 3114
imp 17319 89
imp 17149 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
= 7710 163
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 16791 17330
imp 3802 17331
imp 17332 89
imp 17325 17333
imp 17334 89
imp 17335 89
imp 17112 17336
imp 17337 89
imp 17338 89
imp 17111 17339
imp 17340 89
imp 17317 17341
imp 17304 17342
imp 12588 17343
imp 12651 17344
imp 3813 17345
imp 8721 2554
= 1460 810
imp 17348 89
imp 9377 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
= 7877 17
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 13238 17359
imp 3853 17360
imp 17361 89
imp 17354 17362
imp 17363 89
imp 17364 89
imp 17347 17365
imp 17366 89
imp 17367 89
imp 9363 17368
imp 17369 89
imp 9526 12645
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 16900
imp 17376 89
imp 17377 89
imp 17291 17378
imp 17379 89
imp 17380 89
imp 9512 17381
imp 17382 89
= 10883 0
imp 7840 17384
imp 16847 17384
+ 1592 1330
= 184 17387
imp 17388 89
all 17389
imp 17390 89
imp 17391 7857
all 17392
all 17393
s 2660
* 17395 5
s 17396
= 752 17397
imp 17398 89
all 17399
imp 17400 89
* 1 17397
+ 17402 127
= 17 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17401 17408
imp 17409 89
imp 17410 89
imp 17394 17411
imp 17412 89
imp 17413 89
imp 262 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
= 2697 3615
imp 17423 89
imp 17422 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
= 7877 69
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 16856 17434
imp 3853 17435
imp 17436 89
imp 17429 17437
imp 17438 89
imp 17439 89
imp 17386 17440
imp 17441 89
imp 17442 89
imp 17385 17443
imp 17444 89
imp 17383 17445
imp 17370 17446
imp 12651 17447
imp 13238 17448
imp 3864 17449
all 17450
imp 3869 3935
imp 5154 3935
imp 6015 3889
all 17454
all 17455
imp 17456 6034
imp 17457 89
imp 17458 89
imp 262 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
= 1460 1330
imp 17468 89
imp 17467 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
= 3913 17
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 13344 17479
imp 3912 17480
imp 17481 89
imp 17474 17482
imp 17483 89
imp 17484 89
imp 17453 17485
imp 17486 89
imp 17487 89
imp 17452 17488
imp 17489 89
imp 8046 16873
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 13238 3918
imp 3912 17496
imp 17497 89
imp 17495 17498
imp 17499 89
imp 17500 89
imp 16871 17501
imp 17502 89
imp 17503 89
imp 8032 17504
imp 17505 89
= 5823 0
imp 3869 17507
imp 17163 17507
+ 2563 777
= 184 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 3889
all 17515
all 17516
+ 1330 599
s 17518
* 17519 5
s 17520
= 752 17521
imp 17522 89
all 17523
imp 17524 89
* 1 17521
+ 17526 127
= 17 17527
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 17525 17532
imp 17533 89
imp 17534 89
imp 17517 17535
imp 17536 89
imp 17537 89
imp 262 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
= 2697 3105
imp 17547 89
imp 17546 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
= 3913 69
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 17172 17558
imp 3912 17559
imp 17560 89
imp 17553 17561
imp 17562 89
imp 17563 89
imp 17509 17564
imp 17565 89
imp 17566 89
imp 17508 17567
imp 17568 89
imp 17506 17569
imp 17490 17570
imp 13238 17571
imp 13344 17572
imp 4286 17573
all 17574
all 17575
imp 5120 89
imp 5120 1431
= 1460 1592
imp 17579 89
imp 8128 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
= 4333 17
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17577 17590
imp 4332 17591
imp 17592 89
imp 17585 17593
imp 17594 89
imp 17595 89
imp 17578 17596
imp 17597 89
imp 17598 89
imp 8114 17599
imp 17600 89
imp 4323 16945
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 13344 4338
imp 4332 17607
imp 17608 89
imp 17606 17609
imp 17610 89
imp 17611 89
imp 16943 17612
imp 17613 89
imp 17614 89
imp 4292 17615
imp 17616 89
imp 4291 2655
imp 17191 2655
imp 2664 4309
all 17620
all 17621
imp 17622 2685
imp 17623 89
imp 17624 89
imp 262 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
= 2697 9026
imp 17634 89
imp 17633 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
= 4333 69
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17200 17645
imp 4332 17646
imp 17647 89
imp 17640 17648
imp 17649 89
imp 17650 89
imp 17619 17651
imp 17652 89
imp 17653 89
imp 17618 17654
imp 17655 89
imp 17617 17656
imp 17601 17657
imp 13344 17658
imp 17577 17659
imp 4391 17660
all 17661
all 17662
all 17663
imp 5200 89
imp 5200 1431
= 1460 2563
imp 17667 89
imp 8532 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
= 4438 17
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 17665 17678
imp 4437 17679
imp 17680 89
imp 17673 17681
imp 17682 89
imp 17683 89
imp 17666 17684
imp 17685 89
imp 17686 89
imp 8518 17687
imp 17688 89
imp 4428 1669
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 17257
imp 17695 89
imp 17696 89
imp 1754 17697
imp 17698 89
imp 17699 89
imp 4397 17700
imp 17701 89
imp 4396 2655
= 14771 0
imp 17704 2655
imp 2664 4414
all 17706
all 17707
imp 17708 2685
imp 17709 89
imp 17710 89
imp 262 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
* 2563 282
= 2697 17720
imp 17721 89
imp 17719 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17704 89
= 4438 69
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17728 17733
imp 4437 17734
imp 17735 89
imp 17727 17736
imp 17737 89
imp 17738 89
imp 17705 17739
imp 17740 89
imp 17741 89
imp 17703 17742
imp 17743 89
imp 17702 17744
imp 17689 17745
imp 1634 17746
imp 17665 17747
imp 4584 17748
all 17749
all 17750
all 17751
all 17752
imp 11175 2595
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
= 4627 17
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 2555 17763
imp 4177 17764
imp 17765 89
imp 17758 17766
imp 17767 89
imp 17768 89
imp 2562 17769
imp 17770 89
imp 17771 89
imp 11161 17772
imp 17773 89
imp 4621 1669
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 1634 4632
imp 4177 17780
imp 17781 89
imp 17779 17782
imp 17783 89
imp 17784 89
imp 1754 17785
imp 17786 89
imp 17787 89
imp 4590 17788
imp 17789 89
imp 4589 2655
imp 2664 4607
all 17792
all 17793
imp 17794 2685
imp 17795 89
imp 17796 89
imp 262 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 2700
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
= 4627 69
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 2706 17815
imp 4177 17816
imp 17817 89
imp 17810 17818
imp 17819 89
imp 17820 89
imp 2659 17821
imp 17822 89
imp 17823 89
imp 17791 17824
imp 17825 89
imp 17790 17826
imp 17774 17827
imp 1634 17828
imp 2555 17829
imp 4188 17830
all 17831
all 17832
all 17833
all 17834
all 17835
spec 2733 606 4129
spec 17836 599 17837
spec 17753 282 17838
spec 17664 127 17839
spec 17576 17 17840
spec 17451 5 17841
spec 17346 1 17842
mp 7669 17843 4129
mp 12588 17844 4129
mp 2555 17845 4129
mp 17290 17846 4129
mp 17048 17847 4129
mp 17109 17277 17848
spec 17070 142 17849
mp 16805 17850 4129
mp 17051 4129 17851
intro 17852
gen 17853
mp 17050 4129 17854
intro 17855
dne 17856
mp 17035 4129 17857
intro 17858
gen 17859
mp 2777 4129 17860
intro 17861
dne 17862
intro 17863
intro 17864
intro 17865
gen 17866
gen 17867
gen 17868
intro 17869
intro 17870
intro 17871
gen 17872
gen 17873
gen 17874
mp 2822 17034 17875
intro 17876
imp 9077 17110
imp 12499 17110
imp 17117 9094
all 17880
all 17881
imp 17882 17138
imp 17883 89
imp 17884 89
imp 262 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
* 1 436
= 17894 3623
imp 17895 89
imp 17893 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
= 8706 436
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 12508 17906
imp 7658 17907
imp 17908 89
imp 17901 17909
imp 17910 89
imp 17911 89
imp 17879 17912
imp 17913 89
imp 17914 89
imp 17878 17915
imp 17916 89
imp 12824 2595
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
imp 2555 13121
imp 7658 17923
imp 17924 89
imp 17922 17925
imp 17926 89
imp 17927 89
imp 2562 17928
imp 17929 89
imp 17930 89
imp 12808 17931
imp 17932 89
imp 7673 17384
imp 16782 17384
imp 17391 7690
all 17936
all 17937
imp 17938 17411
imp 17939 89
imp 17940 89
imp 262 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
* 1 2336
= 17950 3114
imp 17951 89
imp 17949 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
= 7710 2336
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 16791 17962
imp 3802 17963
imp 17964 89
imp 17957 17965
imp 17966 89
imp 17967 89
imp 17935 17968
imp 17969 89
imp 17970 89
imp 17934 17971
imp 17972 89
= 7836 5
imp 17974 89
all 17975
imp 17976 89
imp 17977 3607
imp 3853 17978
spec 13606 777 13607
spec 17979 51 17980
mp 3802 4129 4129
intro 17982
intro 17983
mp 3812 4129 17984
intro 17985
dne 17986
mp 3802 17981 17987
mp 7673 17988 4129
mp 13600 13601 17989
intro 17990
dne 17991
intro 17992
mp 17934 4129 17993
= 0 3623
= 319 3114
imp 17996 89
all 17997
imp 17998 89
spec 11402 3623 11403
* 810 5
= 319 18001
imp 18002 89
all 18003
imp 18004 89
imp 332 18005
imp 8726 18006
spec 339 606 4129
spec 18007 599 18008
= 0 606
imp 18010 89
= 2 777
imp 18012 89
all 18013
imp 18014 89
spec 13659 606 13660
spec 112 606 4129
mp 18015 18016 18017
subst 206 0 606 4129 13665
mp 3870 4129 18019
intro 18020
mp 18011 18018 18021
mp 8691 18009 18022
= 0 599
imp 18024 89
spec 13659 599 13660
spec 112 599 4129
mp 4896 18026 18027
subst 206 0 599 4129 13665
mp 3935 4129 18029
intro 18030
mp 18025 18028 18031
mp 8619 18023 18032
mp 17999 18000 18033
= 1 3114
refl 3623
law 18036
subst 18035 3623 0 4129 18037
mp 17995 18034 18038
intro 18039
mp 16782 18040 4129
intro 18041
dne 18042
intro 18043
mp 17935 4129 18044
= 13714 17124
imp 18046 89
all 18047
imp 18048 89
+ 17129 2336
= 17 18050
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 18049 18055
imp 18056 89
imp 18057 89
imp 17882 18058
imp 18059 89
imp 18060 89
imp 262 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
* 59 436
= 18070 3623
imp 18071 89
imp 18069 18072
imp 18073 89
spec 17955 59 4129
= 1221 17397
imp 18076 89
all 18077
imp 18078 89
+ 17402 1219
= 17 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 18079 18085
imp 18086 89
imp 18087 89
imp 17938 18088
imp 18089 89
imp 18090 89
imp 262 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 7808 18099
imp 13783 7857
all 18101
all 18102
* 599 127
s 18104
+ 18105 1
= 18106 13790
imp 18107 89
all 18108
imp 18109 89
+ 13795 18104
= 17 18111
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 18110 18116
imp 18117 89
imp 18118 89
imp 18103 18119
imp 18120 89
imp 18121 89
imp 262 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 13382 18130
all 18131
= 649 2873
imp 18133 89
all 18134
imp 18135 89
+ 2878 142
= 17 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18136 18142
imp 18143 89
imp 18144 89
imp 16029 18145
imp 18146 89
imp 18147 89
imp 262 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
+ 3814 599
= 184 18157
imp 18158 89
all 18159
imp 18160 89
imp 18161 3889
all 18162
all 18163
+ 1592 142
s 18165
* 18166 5
s 18167
= 1221 18168
imp 18169 89
all 18170
imp 18171 89
* 1 18168
+ 18173 1219
= 17 18174
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 18172 18179
imp 18180 89
imp 18181 89
imp 18164 18182
imp 18183 89
imp 18184 89
imp 262 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 13461 18193
all 18194
all 18195
imp 8223 18196
imp 770 4309
all 18198
all 18199
imp 18200 864
imp 18201 89
imp 18202 89
imp 262 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 1215 4309
all 18212
all 18213
imp 18214 1239
imp 18215 89
imp 18216 89
imp 262 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18211 18225
all 18226
all 18227
imp 13382 18228
all 18229
spec 1256 777 4129
spec 18230 282 18231
spec 18197 5 18232
mp 18156 18233 4129
spec 18132 142 18234
spec 18100 1 18235
mp 12824 18236 4129
mp 18069 4129 18237
* 69 2336
= 18239 1
* 13857 1460
* 2459 13857
= 18242 1
* 606 1460
* 777 13857
= 18245 8706
refl 18244
law 18247
subst 18246 1460 599 4129 18248
= 18242 13858
refl 18241
law 18251
subst 18250 13857 606 4129 18252
subst 18243 18244 3623 18249 18253
* 5 2464
* 1 18255
= 1 18242
* 1 2464
* 5 18258
* 5 12769
* 17 18260
= 18261 1
* 64 2464
spec 13863 2464 13865
* 59 2464
* 69 12769
* 1 12769
= 18266 18267
refl 18265
law 18269
subst 18268 59 64 13872 18270
= 1 18266
spec 84 2464 13882
subst 18272 18265 18259 18273 18270
subst 18262 18265 18263 18271 18274
subst 18262 18263 18256 18264 18275
* 127 1460
* 5 18277
* 142 13857
* 17 18279
= 18280 70
= 18279 1
* 5 2336
= 18283 59
refl 17894
law 18285
subst 18284 436 2464 14365 18286
* 1139 17
* 13851 1
* 5 1509
= 18289 18290
spec 85 127 13864
spec 18291 17 18292
* 341 17
* 2242 127
= 18295 1139
spec 14363 1 14364
refl 18294
law 18298
subst 18296 341 1139 18297 18299
= 1 18295
* 2242 1
* 142 59
= 18302 18303
* 2210 1
* 282 59
= 18305 18306
all 18307
spec 86 127 4129
spec 18308 1 18309
spec 18304 17 18310
subst 18301 18294 18277 18311 18299
subst 18282 18294 18288 18300 18312
subst 18282 18288 17894 18293 18313
subst 18282 17894 18258 18287 18314
refl 18278
law 18316
subst 18281 18277 18258 18315 18317
* 2459 1
* 17 1509
= 18319 18320
spec 13880 127 13881
spec 18321 1460 18322
subst 18243 18278 18259 18318 18323
subst 18243 18259 18256 18276 18324
subst 18257 18241 18256 18325 18252
* 64 436
* 13847 2336
= 18328 13861
refl 18327
law 18330
subst 18329 436 2464 14365 18331
= 18239 17950
refl 18070
law 18334
subst 18333 59 64 13872 18335
subst 18240 18327 18263 18332 18336
subst 18240 18263 18256 18264 18337
subst 18240 18256 18241 18326 18338
subst 18240 18241 3623 18254 18339
mp 18071 18238 18340
intro 18341
mp 18074 18075 18342
intro 18343
mp 17957 4129 18344
= 7710 142
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
= 7877 282
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
= 7877 2210
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 7882 18360
imp 18355 18361
imp 3864 18362
imp 3918 17558
imp 17479 18364
imp 4286 18365
all 18366
spec 2537 777 4129
spec 18367 127 18368
spec 18363 17 18369
mp 3813 18370 4129
= 3261 777
imp 18372 89
imp 8223 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 12651 18350
imp 3802 18379
imp 18380 89
imp 18378 18381
imp 18382 89
imp 18383 89
imp 8687 18384
imp 18385 89
imp 18386 89
imp 8209 18387
imp 18388 89
imp 8721 3935
imp 8303 16873
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 16881
imp 18396 89
imp 18397 89
imp 18390 18398
imp 18399 89
imp 18400 89
imp 8288 18401
imp 18402 89
imp 18403 16880
imp 5154 1496
imp 9901 16945
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 16953
imp 18411 89
imp 18412 89
imp 18405 18413
imp 18414 89
imp 18415 89
imp 9885 18416
imp 18417 89
imp 18418 16952
all 18419
imp 10632 1499
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 1315 4338
imp 4332 18426
imp 18427 89
imp 18425 18428
imp 18429 89
imp 18430 89
imp 1498 18431
imp 18432 89
imp 18433 89
imp 10618 18434
imp 18435 89
imp 18436 18427
all 18437
all 18438
spec 1535 777 4129
spec 18439 606 18440
spec 18420 282 18441
spec 18404 127 18442
mp 18389 18443 4129
mp 3802 18444 17987
mp 12651 18445 4129
mp 18350 18371 18446
imp 7808 15769
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 12588 13171
imp 3802 18453
imp 18454 89
imp 18452 18455
imp 18456 89
imp 18457 89
imp 8674 18458
imp 18459 89
imp 18460 89
imp 7794 18461
imp 18462 89
imp 9377 12645
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 16900
imp 18469 89
imp 18470 89
imp 8687 18471
imp 18472 89
imp 18473 89
imp 9363 18474
imp 18475 89
imp 18476 16899
imp 9901 16873
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 17498
imp 18483 89
imp 18484 89
imp 8722 18485
imp 18486 89
imp 18487 89
imp 9885 18488
imp 18489 89
imp 18490 17497
all 18491
spec 18439 599 18440
spec 18492 142 18493
spec 18477 17 18494
mp 18463 18495 4129
mp 3802 18496 17987
mp 12588 18497 4129
mp 13171 18447 18498
intro 18499
intro 18500
mp 17964 18345 18501
intro 18502
mp 17967 18045 18503
intro 18504
mp 17970 17994 18505
intro 18506
intro 18507
mp 2594 4129 4129
intro 18509
intro 18510
mp 17918 4129 18511
intro 18512
dne 18513
mp 2594 18508 18514
intro 18515
mp 12824 4129 4129
intro 18517
intro 18518
mp 17918 4129 18519
intro 18520
dne 18521
mp 12824 18516 18522
intro 18523
mp 17919 18524 4129
mp 17973 4129 18525
intro 18526
gen 18527
mp 17921 4129 18528
intro 18529
dne 18530
intro 18531
mp 17924 4129 4129
intro 18533
intro 18534
mp 17926 4129 18535
intro 18536
dne 18537
mp 17924 18532 18538
intro 18539
mp 17922 4129 4129
intro 18541
intro 18542
mp 17926 4129 18543
intro 18544
dne 18545
mp 17922 18540 18546
intro 18547
mp 17927 4129 4129
intro 18549
intro 18550
mp 17929 4129 18551
intro 18552
dne 18553
mp 17927 18548 18554
intro 18555
mp 2562 4129 4129
intro 18557
intro 18558
mp 17929 4129 18559
intro 18560
dne 18561
mp 2562 18556 18562
intro 18563
mp 17930 4129 4129
intro 18565
intro 18566
mp 17932 4129 18567
intro 18568
dne 18569
mp 17930 18564 18570
intro 18571
mp 12808 4129 4129
intro 18573
intro 18574
mp 17932 4129 18575
intro 18576
dne 18577
mp 12808 18572 18578
intro 18579
mp 17933 18580 4129
intro 18581
mp 2596 4129 18511
intro 18583
dne 18584
mp 2594 18582 18585
intro 18586
mp 2593 4129 4129
intro 18588
intro 18589
mp 2596 4129 18590
intro 18591
dne 18592
mp 2593 18587 18593
intro 18594
mp 2597 18595 4129
mp 17917 4129 18596
intro 18597
gen 18598
mp 2599 4129 18599
intro 18600
dne 18601
intro 18602
mp 2608 4129 4129
intro 18604
intro 18605
mp 2610 4129 18606
intro 18607
dne 18608
mp 2608 18603 18609
intro 18610
mp 2600 4129 4129
intro 18612
intro 18613
mp 2610 4129 18614
intro 18615
dne 18616
mp 2600 18611 18617
intro 18618
mp 2611 4129 4129
intro 18620
intro 18621
mp 2613 4129 18622
intro 18623
dne 18624
mp 2611 18619 18625
intro 18626
mp 2613 4129 18559
intro 18628
dne 18629
mp 2562 18627 18630
intro 18631
mp 2614 4129 4129
intro 18633
intro 18634
mp 2616 4129 18635
intro 18636
dne 18637
mp 2614 18632 18638
intro 18639
mp 2561 4129 4129
intro 18641
intro 18642
mp 2616 4129 18643
intro 18644
dne 18645
mp 2561 18640 18646
intro 18647
mp 2617 18648 4129
intro 18649
intro 18650
intro 18651
intro 18652
intro 18653
gen 18654
gen 18655
gen 18656
gen 18657
gen 18658
gen 18659
gen 18660
mp 2734 17877 18661
intro 18662
imp 349 1012
imp 1012 349
imp 18665 89
imp 18664 18666
imp 584 2503
all 18668
imp 455 1061
imp 371 18670
all 18671
= 59 161
imp 18673 89
all 18674
imp 18675 89
imp 18676 371
imp 371 18676
imp 18678 89
imp 18677 18679
imp 18680 89
imp 18672 18681
all 18682
spec 2529 5 4129
spec 18683 1 18684
spec 2527 17 18685
mp 1900 4129 4129
intro 18687
intro 18688
mp 1902 4129 18689
intro 18690
dne 18691
spec 1899 1 18692
mp 584 18693 4129
mp 1745 18694 4129
subst 584 1 127 18695 4129
mp 2268 4129 18696
intro 18697
dne 18698
intro 18699
intro 18700
gen 18701
mp 18669 18686 18702
mp 18664 4129 4129
intro 18704
intro 18705
mp 18667 18703 18706
intro 18707
dne 18708
mp 349 18709 4129
mp 1012 4129 18710
intro 18711
intro 18712
intro 18713
intro 18714
gen 18715
gen 18716
gen 18717
mp 2538 18663 18718
intro 18719
imp 2468 371
imp 371 2468
imp 18722 89
imp 18721 18723
= 59 12769
imp 18725 89
all 18726
imp 18727 89
imp 18728 503
imp 503 18728
imp 18730 89
imp 18729 18731
imp 18732 89
imp 18672 18733
imp 18676 584
imp 584 18676
imp 18736 89
imp 18735 18737
imp 18738 89
imp 2505 18739
all 18740
spec 2517 5 4129
spec 18741 17 18742
spec 18734 1 18743
mp 2521 18744 4129
mp 18721 4129 4129
intro 18746
intro 18747
mp 18724 18745 18748
intro 18749
dne 18750
= 341 1139
spec 66 17 4129
spec 18752 5 18753
subst 1008 69 13847 18754 4129
mp 2468 18751 18755
intro 18756
mp 2522 4129 18757
= 1 436
subst 18759 69 13847 18754 15517
= 70 163
imp 18761 89
all 18762
imp 18763 89
imp 15625 18764
spec 352 1 4129
spec 351 5 18766
spec 18765 17 18767
mp 371 18768 4129
subst 1008 13847 69 18760 18769
intro 18770
mp 2523 18758 18771
intro 18772
intro 18773
gen 18774
gen 18775
gen 18776
mp 2530 18720 18777
intro 18778
= 59 163
imp 18780 89
all 18781
imp 18782 89
imp 503 2490
imp 371 18784
all 18785
imp 18786 89
imp 2486 18787
imp 18788 89
imp 18789 89
imp 97 18790
imp 18791 89
= 55 127
imp 18793 89
all 18794
imp 18795 89
imp 584 2490
imp 503 18797
all 18798
imp 18799 89
imp 18796 18800
imp 18801 89
imp 18802 89
imp 2486 18803
imp 18804 89
= 59 2336
imp 18806 89
all 18807
imp 18808 89
* 142 51
= 59 18810
imp 18811 89
all 18812
imp 18813 89
imp 18809 18814
imp 18676 18815
imp 18805 18816
= 55 142
imp 18818 89
all 18819
imp 18820 89
imp 455 2490
imp 584 18822
all 18823
imp 18824 89
imp 18821 18825
imp 18826 89
imp 18827 89
imp 18796 18828
imp 18829 89
= 59 12087
imp 18831 89
all 18832
imp 18833 89
imp 2463 18834
imp 2468 18835
imp 18830 18836
all 18837
imp 2444 584
imp 455 18839
all 18840
imp 18841 89
imp 2436 18842
imp 18843 89
imp 18844 89
imp 2440 18845
imp 18846 89
imp 2458 2468
imp 2463 18848
imp 18847 18849
all 18850
all 18851
spec 2475 1 4129
spec 2474 5 18853
spec 18852 51 18854
spec 18838 17 18855
spec 18817 1 18856
spec 2501 1 4129
spec 2500 5 18858
mp 2505 18859 4129
mp 18792 18857 18860
= 1460 70
spec 18781 17 4129
spec 18752 1 18753
subst 15597 70 1460 18864 15594
mp 18862 18863 18865
intro 18866
mp 18783 18861 18867
mp 2509 18868 4129
subst 1008 12087 17 12093 18869
intro 18870
mp 2510 4129 18871
= 70 142
imp 18873 89
all 18874
imp 18875 89
= 70 2242
imp 18877 89
all 18878
imp 18879 89
imp 18876 18880
spec 351 17 18766
spec 18881 5 18882
mp 503 18883 4129
intro 18884
mp 2511 18872 18885
intro 18886
intro 18887
gen 18888
gen 18889
gen 18890
mp 2518 18779 18891
intro 18892
spec 97 5 4129
mp 2486 4129 18894
mp 97 4129 7496
spec 2478 1 4129
spec 2477 51 18897
spec 18668 1 4129
mp 503 18899 4129
mp 371 18900 4129
mp 1061 18898 18901
intro 18902
intro 18903
gen 18904
mp 2493 18896 18905
intro 18906
mp 2496 18895 18907
intro 18908
intro 18909
gen 18910
gen 18911
mp 2502 18893 18912
intro 18913
spec 92 5 4129
subst 1012 5 1 4129 18915
intro 18916
gen 18917
gen 18918
mp 2479 18914 18919
intro 18920
= 59 12554
imp 18922 89
all 18923
imp 18924 89
= 59 884
imp 18926 89
all 18927
imp 18928 89
= 59 12557
imp 18930 89
all 18931
imp 18932 89
= 59 3357
imp 18934 89
all 18935
imp 18936 89
imp 18937 371
imp 18933 18938
all 18939
imp 18940 89
imp 18929 18941
imp 18942 89
imp 18943 89
imp 18925 18944
imp 18945 89
imp 18946 89
all 18947
* 282 777
= 59 18949
imp 18950 89
all 18951
imp 18952 89
imp 18953 2162
all 18954
imp 18955 89
imp 371 18956
imp 18957 89
imp 18958 89
imp 18933 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
spec 2427 13851 4129
spec 18964 13857 18965
= 70 12769
imp 18967 89
all 18968
imp 18969 89
= 341 884
imp 18971 89
all 18972
imp 18973 89
= 341 12554
imp 18975 89
all 18976
imp 18977 89
mp 18943 4129 4129
intro 18979
intro 18980
mp 18945 4129 18981
intro 18982
dne 18983
mp 18940 4129 4129
intro 18985
intro 18986
mp 18942 18984 18987
intro 18988
dne 18989
spec 18939 17 18990
= 2454 2454
spec 18976 282 4129
refl 2454
law 18994
mp 18992 18993 18995
intro 18996
mp 18978 18991 18997
= 2459 2459
spec 18972 142 4129
refl 2459
law 19001
mp 18999 19000 19002
intro 19003
mp 18974 18998 19004
* 142 282
= 341 19006
imp 19007 89
all 19008
imp 19009 89
= 70 19006
imp 19011 89
all 19012
imp 19013 89
imp 1012 1513
imp 2268 19015
imp 1008 1368
imp 1472 19017
all 19018
spec 1016 17 4129
spec 19019 5 19020
spec 19016 12769 19021
= 341 3357
imp 19023 89
all 19024
imp 19025 89
= 341 12557
imp 19027 89
all 19028
imp 19029 89
= 59 12825
imp 19031 89
all 19032
imp 19033 89
imp 19034 503
imp 18953 19035
= 70 3357
imp 19037 89
all 19038
imp 19039 89
all 19036
imp 19041 89
imp 19040 19042
= 70 12557
imp 19044 89
all 19045
imp 19046 89
imp 19043 89
imp 19048 89
imp 19047 19049
mp 19048 4129 4129
intro 19051
intro 19052
mp 19050 4129 19053
intro 19054
dne 19055
mp 19041 4129 4129
intro 19057
intro 19058
mp 19043 19056 19059
intro 19060
dne 19061
spec 19036 17 19062
mp 19030 19063 4129
mp 19026 19064 4129
mp 345 19022 19065
= 59 15268
imp 19067 89
all 19068
imp 19069 89
* 282 17
* 19071 1
= 19072 2210
imp 19073 89
all 19074
imp 19075 89
imp 1008 19076
* 599 17
* 19078 1
* 599 5
= 19079 19080
imp 19081 89
all 19082
imp 19083 89
imp 1008 19084
all 19085
spec 2431 127 4129
spec 19086 1 19087
spec 19077 142 19088
imp 2826 2444
imp 2546 19090
= 1364 599
imp 19092 89
all 19093
imp 19094 89
all 19091
imp 19096 89
imp 19095 19097
= 1364 606
imp 19099 89
all 19100
imp 19101 89
imp 19098 89
imp 19103 89
imp 19102 19104
mp 19103 4129 4129
intro 19106
intro 19107
mp 19105 4129 19108
intro 19109
dne 19110
mp 19096 4129 4129
intro 19112
intro 19113
mp 19098 19111 19114
intro 19115
dne 19116
spec 19091 1 19117
= 18302 12557
imp 19119 89
all 19120
imp 19121 89
imp 19076 1008
imp 1634 19123
imp 19084 1008
imp 2555 19125
all 19126
spec 1324 127 4129
spec 19127 1 19128
spec 19124 599 19129
mp 1468 19130 4129
= 1 2242
refl 341
law 19133
subst 19132 341 5 4129 19134
mp 19047 4129 4129
intro 19136
intro 19137
mp 19050 4129 19138
intro 19139
dne 19140
subst 18953 5 341 19135 19141
mp 19122 19131 19142
mp 2826 19118 19143
= 18302 3357
imp 19145 89
all 19146
imp 19147 89
spec 19124 282 19129
mp 1468 19149 4129
mp 19040 4129 4129
intro 19151
intro 19152
mp 19043 19056 19153
intro 19154
dne 19155
subst 19034 5 341 19135 19156
mp 19148 19150 19157
mp 2444 19144 19158
mp 455 19089 19159
subst 19070 341 5 4129 19160
mp 19014 19066 19161
mp 19010 4129 19162
intro 19163
gen 19164
mp 1011 19005 19165
intro 19166
dne 19167
mp 18970 4129 19168
intro 19169
gen 19170
mp 18948 18966 19171
intro 19172
dne 19173
mp 2468 4129 19174
intro 19175
= 1 2464
= 1139 0
spec 49 17 4129
subst 19178 0 5 7520 19179
refl 13847
law 19181
subst 19177 13847 0 19180 19182
spec 102 1 4129
subst 1008 0 13847 19183 19184
mp 2468 4129 19185
intro 19186
mp 1913 19176 19187
intro 19188
dne 19189
intro 19190
intro 19191
intro 19192
gen 19193
gen 19194
gen 19195
gen 19196
gen 19197
mp 2476 18921 19198
intro 19199
* 2336 1
= 19201 161
imp 19202 89
all 19203
imp 19204 89
spec 19203 1 4129
* 2336 5
= 19207 1
* 127 70
* 142 163
= 19210 1509
refl 19209
law 19212
subst 19211 70 5 4129 19213
= 1 19210
= 19210 1
subst 19211 70 1460 18864 19213
subst 19216 18277 18258 18315 19217
subst 19215 19209 18258 19218 19213
* 2464 1
* 12769 5
= 19221 1
* 17 1139
* 127 13851
= 19224 1
* 1460 127
* 13857 1
* 5 341
= 19227 19228
spec 85 17 13864
spec 19229 127 19230
* 70 127
* 163 142
= 19233 3261
refl 19232
law 19235
subst 19234 70 1460 18864 19236
= 1 19233
all 18304
spec 86 17 4129
spec 19239 1 19240
spec 13879 127 19241
subst 19238 19232 19223 19242 19236
subst 19225 19232 19226 19237 19243
subst 19225 19226 18258 19231 19244
* 17 341
* 127 2242
= 19247 341
refl 19246
law 19249
subst 19248 341 1139 18297 19250
* 12769 1
* 127 1509
= 19252 19253
spec 19239 127 19240
spec 19254 1 19255
subst 19222 19246 19223 19251 19256
subst 19222 19223 18258 19245 19257
= 19207 64
refl 1316
law 19260
subst 19259 436 2464 14365 19261
subst 19208 19220 18258 19258 19262
subst 19208 18258 19209 19219 19263
subst 19208 19209 163 19214 19264
mp 1317 19206 19265
intro 19266
mp 19205 4129 19267
intro 19268
gen 19269
mp 1007 4129 19270
intro 19271
dne 19272
intro 19273
gen 19274
gen 19275
gen 19276
mp 2432 19200 19277
intro 19278
= 25 17
imp 19280 89
all 19281
imp 19282 89
imp 14706 89
all 19284
imp 19285 89
imp 455 2162
all 19287
imp 19288 89
imp 371 19289
imp 19290 89
imp 19291 89
imp 584 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19286 19297
= 25 142
imp 19299 89
all 19300
imp 19301 89
imp 19302 2422
all 19303
spec 2425 5 4129
spec 19304 5 19305
spec 19298 1 19306
spec 107 5 4129
mp 19283 19307 19308
gen 19309
gen 19310
mp 2428 19279 19311
intro 19312
= 25 386
imp 19314 89
all 19315
imp 19316 89
imp 19317 2422
all 19318
all 19319
imp 2425 19320
all 19321
= 25 0
imp 19323 89
all 19324
imp 19325 89
imp 19326 2422
all 19327
all 19328
ind 2425
imp 503 2152
all 19331
imp 19332 89
imp 92 19333
imp 19334 89
imp 19335 89
imp 371 19336
imp 19337 89
spec 2420 1 4129
= 70 17
imp 19340 89
all 19341
imp 19342 89
imp 503 503
imp 371 19344
all 19345
imp 19346 89
imp 19343 19347
imp 19348 89
imp 19349 89
imp 1008 19350
imp 19351 89
spec 2150 5 4129
mp 19326 19353 4129
subst 2003 5 0 19354 5070
spec 2160 1 4129
subst 19352 0 5 19355 19356
mp 19338 19339 19357
intro 19358
intro 19359
gen 19360
gen 19361
mp 19329 19330 19362
imp 1314 3608
= 2102 17
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 510 19369
imp 19370 89
imp 580 19371
imp 19372 89
imp 19364 19373
imp 19374 89
imp 19375 89
all 19376
spec 2135 1 4129
spec 2134 5 19378
imp 2413 89
all 19380
imp 19381 89
imp 2294 89
all 19383
= 25 282
imp 19385 89
all 19386
imp 19387 89
imp 19388 2422
= 25 599
imp 19390 89
all 19391
imp 19392 89
imp 19393 2422
all 19394
spec 19395 1 4129
spec 19389 17 19396
= 7 648
imp 19398 89
all 19399
imp 19400 89
spec 355 1 4129
spec 354 127 19402
= 128 648
imp 19404 89
all 19405
imp 19406 89
spec 15469 386 15482
mp 19372 4129 4129
intro 19409
intro 19410
mp 19374 4129 19411
intro 19412
dne 19413
= 0 17
imp 19415 89
= 2 127
imp 19417 89
all 19418
imp 19419 89
spec 13659 17 13660
spec 112 17 4129
mp 19420 19421 19422
subst 206 0 17 4129 13665
mp 1314 4129 19424
intro 19425
mp 19416 19423 19426
mp 580 19414 19427
mp 510 4129 4129
intro 19429
intro 19430
mp 19370 19428 19431
intro 19432
dne 19433
mp 510 19408 19434
mp 19407 19435 4129
mp 19401 19403 19436
mp 451 19397 19437
imp 2444 2278
all 19439
imp 19440 89
imp 584 19441
imp 19442 89
imp 19443 89
imp 455 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
spec 19447 1 4129
= 17 127
imp 1590 19451
+ 1364 127
= 19453 142
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 2335 19458
imp 19459 89
imp 10709 19460
imp 19461 89
imp 19452 19462
imp 19463 89
imp 2444 371
imp 584 19465
all 19466
imp 19467 89
imp 455 19468
imp 19469 89
imp 19470 89
imp 503 19471
imp 19472 89
imp 19473 19446
imp 19464 19474
= 5 142
imp 2554 19476
+ 1635 17
= 19478 282
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 770 19483
imp 19484 89
imp 7580 19485
imp 19486 89
imp 19477 19487
imp 19488 89
imp 2826 371
imp 503 19490
all 19491
imp 19492 89
imp 2444 19493
imp 19494 89
imp 19495 89
imp 371 19496
imp 19497 89
imp 2826 19465
all 19499
imp 19500 89
imp 455 19501
imp 19502 89
imp 19503 89
imp 2444 19504
imp 19505 89
imp 19498 19506
imp 19489 19507
all 19508
imp 3935 2388
= 8609 127
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
imp 1092 19515
imp 19516 89
imp 8619 19517
imp 19518 89
imp 19510 19519
imp 19520 89
imp 2546 371
imp 503 19522
all 19523
imp 19524 89
imp 2826 19525
imp 19526 89
imp 19527 89
imp 371 19528
imp 19529 89
imp 2546 2171
all 19531
imp 19532 89
imp 503 19533
imp 19534 89
imp 19535 89
imp 2826 19536
imp 19537 89
imp 19530 19538
imp 19521 19539
all 19540
all 19541
spec 2418 127 4129
spec 19542 17 19543
spec 19509 5 19544
spec 19475 1 19545
mp 2405 19546 4129
mp 2294 19547 4129
mp 2413 19450 19548
intro 19549
mp 19449 4129 19550
intro 19551
gen 19552
mp 19384 19438 19553
intro 19554
dne 19555
mp 19382 4129 19556
intro 19557
gen 19558
mp 19377 19379 19559
intro 19560
dne 19561
mp 2422 4129 19562
intro 19563
subst 19352 0 5 7520 19356
mp 19338 19339 19565
intro 19566
mp 2422 4129 19567
intro 19568
mp 1913 19564 19569
intro 19570
dne 19571
intro 19572
gen 19573
gen 19574
intro 19575
gen 19576
mp 19322 19363 19577
mp 2426 19313 19578
intro 19579
imp 455 19465
all 19581
imp 19582 89
imp 455 19583
imp 19584 89
imp 19585 89
imp 584 19586
imp 19587 89
imp 19588 19446
imp 2444 2162
all 19590
imp 19591 89
imp 371 19592
imp 19593 89
imp 19594 89
imp 455 19595
imp 19596 89
imp 503 19465
all 19598
imp 19599 89
imp 455 19600
imp 19601 89
imp 19602 89
imp 371 19603
imp 19604 89
imp 19597 19605
all 19606
spec 2182 17 4129
spec 19607 127 19608
spec 19589 1 19609
+ 142 1364
= 2220 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
+ 142 19080
+ 282 1635
= 19619 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19473 19588
imp 19627 19628
* 606 5
+ 282 19630
+ 127 2601
= 19631 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 455 19490
all 19640
imp 19641 89
imp 2444 19642
imp 19643 89
imp 19644 89
imp 584 19645
imp 19646 89
imp 19647 19498
imp 19639 19648
all 19649
+ 142 8757
+ 127 8706
= 19651 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 584 19522
all 19660
imp 19661 89
imp 2826 19662
imp 19663 89
imp 19664 89
imp 503 19665
imp 19666 89
imp 19667 19530
imp 19659 19668
all 19669
all 19670
spec 2299 127 4129
spec 19671 5 19672
spec 19650 17 19673
spec 19629 1 19674
imp 1590 1746
+ 1364 5
= 19677 142
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 2345 19682
imp 19683 89
imp 10709 19684
imp 19685 89
imp 19676 19686
imp 19687 89
+ 17 19080
= 19689 19620
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19688 19696
imp 1496 1897
= 2120 282
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 466 19703
imp 19704 89
imp 328 19705
imp 19706 89
imp 19698 19707
imp 19708 89
+ 599 341
= 2198 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19709 19717
all 19718
spec 2386 17 4129
spec 19719 127 19720
spec 19697 5 19721
mp 2405 19722 4129
mp 19618 19675 19723
mp 2294 19724 4129
mp 2286 19610 19725
intro 19726
intro 19727
gen 19728
gen 19729
gen 19730
gen 19731
mp 2419 19580 19732
intro 19733
= 3708 142
imp 19735 89
imp 2304 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 580 19741
imp 19742 89
imp 3707 19743
imp 19744 89
imp 19745 89
all 19746
= 2087 282
imp 19748 89
imp 510 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 328 19754
imp 19755 89
imp 2322 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
spec 2330 17 4129
spec 19761 5 19762
+ 282 1509
= 2243 19764
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
spec 19769 1 4129
+ 5 70
+ 127 9012
= 19773 19774
spec 2378 0 4129
= 2198 1
+ 163 17
= 19778 1
* 127 0
+ 142 19780
= 1 19781
= 19781 1
add0 127
law 19784
= 19781 143
refl 19774
law 19787
subst 19786 9012 0 9014 19788
subst 19783 12195 127 19785 19789
subst 19782 19774 127 19790 19788
= 5 127
imp 1314 19792
+ 341 17
= 19794 142
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 827 19799
imp 19800 89
imp 580 19801
imp 19802 89
imp 19793 19803
imp 19804 89
= 162 282
imp 19806 89
imp 2345 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 447 19812
imp 19813 89
imp 1722 19814
imp 19815 89
imp 1431 1897
+ 1509 5
= 19818 282
imp 19819 89
all 19820
imp 19821 89
imp 19822 89
imp 2304 19823
imp 19824 89
imp 447 19825
imp 19826 89
imp 19817 19827
imp 19828 89
imp 19829 19735
imp 19816 19830
+ 19071 1
= 19832 599
imp 19833 89
imp 7584 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 10709 19839
imp 19840 89
imp 1653 19841
imp 19842 89
imp 1590 2899
= 19677 599
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 2345 19849
imp 19850 89
imp 10709 19851
imp 19852 89
imp 19844 19853
imp 19854 89
imp 19855 2347
imp 19843 19856
all 19857
= 2305 606
imp 19859 89
imp 2304 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
imp 580 19865
imp 19866 89
imp 1498 19867
imp 19868 89
imp 1314 2827
= 2102 606
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 510 19875
imp 19876 89
imp 580 19877
imp 19878 89
imp 19870 19879
imp 19880 89
= 2087 599
imp 19881 19882
imp 19869 19883
all 19884
all 19885
spec 2374 127 4129
spec 19886 17 19887
spec 19858 1 19888
spec 19831 5 19889
mp 19745 19890 4129
mp 19805 19891 4129
subst 19779 127 19774 19791 19892
+ 1460 5
= 1 19778
= 19778 42
refl 2120
law 19897
subst 19896 70 1460 18864 19898
subst 19895 2120 19894 19899 19898
+ 5 1460
spec 10132 1460 10133
= 2198 25
refl 19773
law 19904
subst 19903 70 1460 18864 19905
subst 19777 19901 19894 19902 19906
subst 19777 19894 2120 19900 19907
subst 19777 2120 19774 19893 19908
mp 19775 19776 19909
intro 19910
mp 2380 19772 19911
intro 19912
mp 19771 4129 19913
intro 19914
gen 19915
mp 19747 19763 19916
intro 19917
dne 19918
intro 19919
gen 19920
gen 19921
gen 19922
mp 2387 19734 19923
intro 19924
+ 2336 1
= 19926 282
imp 19927 89
imp 2345 19928
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 447 19933
imp 19934 89
imp 1432 19935
imp 19936 89
imp 19829 2309
imp 19937 19938
imp 447 19939
imp 19855 2350
imp 19843 19941
imp 10709 19942
all 19943
imp 19882 89
imp 510 19945
imp 19946 89
imp 19881 19947
imp 19869 19948
imp 580 19949
all 19950
all 19951
spec 2368 127 4129
spec 19952 17 19953
spec 19944 5 19954
spec 19940 1 19955
mp 580 19956 19427
mp 2316 19957 4129
mp 2113 19958 4129
mp 2088 4129 4129
intro 19960
intro 19961
mp 2090 19959 19962
intro 19963
dne 19964
mp 2088 4129 19965
intro 19966
= 532 1
mp 2101 4129 4129
intro 19969
intro 19970
mp 2112 4129 19971
intro 19972
dne 19973
mp 1314 19974 4129
spec 3 1 4129
= 532 13
= 436 1
spec 49 5 4129
= 436 1460
subst 19980 17 0 4129 15517
subst 19978 7560 0 19979 19981
refl 2087
law 19983
subst 19977 69 0 19982 19984
subst 19968 2 1 19976 19985
subst 19968 1 127 19975 19986
mp 2088 4129 19987
intro 19988
mp 1315 19967 19989
intro 19990
dne 19991
intro 19992
intro 19993
gen 19994
gen 19995
gen 19996
gen 19997
mp 2375 19925 19998
intro 19999
mp 2313 4129 4129
intro 20001
intro 20002
mp 2315 4129 20003
intro 20004
dne 20005
mp 580 20006 4129
= 532 142
imp 20008 89
imp 2393 20009
imp 20010 89
= 2394 282
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 2393 20016
imp 20017 89
imp 2335 20013
imp 20019 89
= 10812 599
imp 20021 89
imp 7584 20022
imp 20023 89
imp 2388 89
imp 5472 20025
= 15497 282
imp 20027 89
imp 598 20028
imp 20029 89
= 752 599
imp 20031 89
all 20032
imp 20033 89
+ 2657 17
= 20035 599
imp 20036 89
imp 20034 20037
imp 20038 89
+ 2210 1
= 20040 599
imp 20041 89
imp 7584 20042
imp 20043 89
imp 15762 2352
imp 20045 89
imp 20044 20046
imp 20039 20047
= 649 606
imp 20049 89
all 20050
imp 20051 89
+ 2698 127
= 20053 606
imp 20054 89
imp 20052 20055
imp 20056 89
= 7 606
imp 20058 89
all 20059
imp 20060 89
+ 19080 1
= 20062 606
imp 20063 89
imp 20061 20064
imp 20065 89
= 282 5
imp 5472 89
imp 20067 20068
imp 20069 89
imp 20066 20070
imp 20057 20071
all 20072
= 11993 777
imp 20074 89
imp 11033 20075
imp 20076 89
+ 19630 1
= 20078 777
imp 20079 89
imp 4854 20080
imp 20081 89
= 599 5
imp 20083 2352
imp 20084 89
imp 20082 20085
imp 20077 20086
all 20087
all 20088
= 752 810
imp 20090 89
all 20091
imp 20092 89
* 777 127
+ 20094 17
= 20095 810
imp 20096 89
imp 20093 20097
imp 20098 89
= 8758 810
imp 20100 89
imp 8478 20101
imp 20102 89
imp 20103 2354
imp 20099 20104
all 20105
all 20106
all 20107
= 2337 1330
imp 20109 89
imp 2335 20110
imp 20111 89
= 2346 1330
imp 20113 89
imp 2345 20114
imp 20115 89
imp 20116 2354
imp 20112 20117
all 20118
all 20119
all 20120
all 20121
spec 2361 282 4129
spec 20122 142 20123
spec 20108 127 20124
spec 20089 5 20125
spec 20073 1 20126
spec 20048 17 20127
mp 20030 20128 4129
mp 20020 20129 4129
mp 2388 4129 4129
intro 20131
intro 20132
mp 20026 20130 20133
intro 20134
dne 20135
subst 20024 5 17 20136 4129
intro 20137
mp 2335 4129 4129
mp 20012 20139 4129
intro 20140
mp 20020 20138 20141
mp 2341 4129 20142
intro 20143
gen 20144
mp 20014 4129 20145
intro 20146
dne 20147
intro 20148
mp 20015 4129 4129
intro 20150
intro 20151
mp 20017 4129 20152
intro 20153
dne 20154
mp 20015 20149 20155
intro 20156
mp 2393 4129 4129
intro 20158
intro 20159
mp 20017 4129 20160
intro 20161
dne 20162
mp 2393 20157 20163
intro 20164
imp 1431 19476
imp 447 20018
imp 20167 89
imp 20166 20168
mp 20167 4129 4129
intro 20170
intro 20171
mp 20169 4129 20172
intro 20173
dne 20174
mp 447 20175 4129
mp 20018 20165 20176
intro 20177
mp 2306 4129 4129
intro 20179
intro 20180
mp 2308 4129 20181
intro 20182
dne 20183
mp 2306 20178 20184
intro 20185
mp 2304 4129 4129
intro 20187
intro 20188
mp 2308 4129 20189
intro 20190
dne 20191
mp 2304 20186 20192
intro 20193
mp 2309 20194 4129
mp 20011 4129 20195
intro 20196
gen 20197
mp 2311 20007 20198
intro 20199
dne 20200
intro 20201
intro 20202
intro 20203
gen 20204
gen 20205
gen 20206
gen 20207
mp 2369 20000 20208
intro 20209
imp 11255 332
imp 16640 20211
spec 8640 183 8641
spec 20212 142 20213
imp 112 323
spec 190 0 4129
spec 20215 17 20216
mp 19420 20217 19422
mp 16636 20214 20218
intro 20139
intro 20220
mp 2340 4129 20221
intro 20222
dne 20223
mp 2335 20219 20224
mp 10709 10710 20225
= 142 17
imp 1691 89
imp 20227 20228
imp 20229 89
= 649 6
imp 20231 89
all 20232
imp 20233 89
* 208 142
+ 20235 127
= 20236 599
imp 20237 89
imp 20234 20238
imp 20239 89
* 208 17
+ 20241 5
= 20242 599
imp 20243 89
imp 188 20244
imp 20245 89
= 128 282
imp 20247 89
all 20248
imp 20249 89
= 1425 127
imp 20251 89
all 20252
imp 20253 89
= 1584 5
imp 20255 89
all 20256
imp 20257 89
= 8 599
imp 20259 89
all 20260
imp 20261 89
imp 20262 9239
imp 20258 20263
spec 229 142 4129
spec 20264 17 20265
= 752 183
imp 20267 89
all 20268
imp 20269 89
* 6 127
+ 20271 17
= 20272 606
+ 58 142
= 20274 606
imp 20275 451
imp 20273 20276
imp 20270 20277
= 649 386
imp 20279 89
all 20280
imp 20281 89
+ 924 127
= 20283 777
+ 1856 282
= 20285 777
imp 20286 219
imp 20284 20287
imp 20282 20288
all 20289
= 3330 648
imp 20291 89
all 20292
imp 20293 89
* 386 5
+ 20295 142
= 20296 810
= 674 810
imp 20298 219
imp 20297 20299
imp 20294 20300
all 20301
all 20302
= 656 1330
= 659 1330
imp 20305 219
imp 20304 20306
imp 654 20307
all 20308
all 20309
all 20310
= 656 1592
= 659 1592
imp 20313 219
imp 20312 20314
imp 654 20315
all 20316
all 20317
all 20318
all 20319
spec 668 599 4129
spec 20320 1 20321
spec 20311 5 20322
spec 20303 127 20323
spec 20290 17 20324
spec 20278 142 20325
mp 188 20326 4129
mp 20243 20327 4129
mp 20237 20328 4129
mp 20254 20266 20329
= 3330 183
imp 20331 89
all 20332
imp 20333 89
* 6 282
+ 20335 142
= 20336 606
+ 58 17
= 20338 606
imp 20339 20262
imp 20337 20340
imp 20334 20341
= 4478 386
imp 20343 89
all 20344
imp 20345 89
+ 924 282
= 20347 777
+ 1856 127
= 20349 777
imp 20350 219
imp 20348 20351
imp 20346 20352
all 20353
= 4524 648
imp 20355 89
all 20356
imp 20357 89
+ 20295 599
= 20359 810
imp 20360 20299
imp 20358 20361
all 20362
all 20363
spec 20311 127 20322
spec 20364 5 20365
spec 20354 142 20366
spec 20342 17 20367
mp 20234 20368 4129
mp 20237 20369 4129
mp 20243 20370 4129
mp 20250 20330 20371
mp 20227 4129 20372
+ 20235 5
= 20236 20374
= 5679 42
imp 20376 20227
= 4374 13
imp 20378 20067
all 20379
spec 46 127 4129
spec 20380 5 20381
spec 20377 20235 20382
= 20336 1
= 20272 20338
subst 2899 142 17 20372 5804
refl 20242
law 20387
subst 20385 17 142 20386 20388
= 1 20272
subst 20390 20242 599 4129 20388
subst 4373 20242 20374 20389 20391
subst 20384 599 20374 20392 4129
mp 20375 20383 20393
mp 1691 20373 20394
intro 20395
intro 20396
mp 20243 4129 4129
intro 20398
intro 20399
mp 20245 4129 20400
intro 20401
dne 20402
mp 20243 20397 20403
intro 20404
mp 188 4129 4129
intro 20406
intro 20407
mp 20245 4129 20408
intro 20409
dne 20410
mp 188 20405 20411
intro 20412
+ 1139 17
= 20414 606
imp 20415 89
imp 15477 20416
imp 20417 89
subst 20418 282 208 4129 4129
mp 20246 20413 20419
intro 20420
mp 20237 4129 4129
intro 20422
intro 20423
mp 20239 4129 20424
intro 20425
dne 20426
mp 20237 20421 20427
intro 20428
mp 20234 4129 4129
intro 20430
intro 20431
mp 20239 4129 20432
intro 20433
dne 20434
mp 20234 20429 20435
intro 20436
= 3330 5
imp 20438 89
all 20439
imp 20440 89
+ 14137 142
= 20442 606
imp 20443 89
imp 20441 20444
imp 20445 89
subst 20446 282 208 4129 4129
mp 20240 20437 20447
mp 20230 4129 20448
intro 20449
gen 20450
mp 10705 20226 20451
intro 20452
dne 20453
intro 20454
intro 20455
gen 20456
gen 20457
gen 20458
gen 20459
gen 20460
gen 20461
mp 2362 20210 20462
intro 20463
= 2087 142
imp 20465 89
imp 510 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 332 20474
spec 2099 5 4129
spec 20475 1 20476
mp 332 20477 15582
imp 19747 89
imp 1431 206
imp 2350 89
all 20481
imp 20482 89
imp 447 20483
imp 20484 89
imp 20480 20485
imp 20486 89
imp 20487 89
all 20488
imp 20489 89
spec 20488 5 4129
imp 2309 19937
imp 2350 19843
all 20493
imp 19947 19869
all 20495
all 20496
spec 2320 127 4129
spec 20497 17 20498
spec 20494 5 20499
spec 20492 1 20500
mp 2091 20501 4129
mp 2316 20491 20502
intro 20503
mp 20490 4129 20504
intro 20505
gen 20506
mp 2093 4129 20507
intro 20508
dne 20509
mp 20479 4129 20510
intro 20511
gen 20512
mp 2096 20478 20513
intro 20514
dne 20515
mp 2329 4129 20516
intro 20517
imp 206 1549
* 5 0
+ 20520 1
= 20521 17
imp 20522 89
imp 466 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 332 20528
imp 20529 89
imp 20519 20530
imp 20531 89
spec 2327 0 4129
mp 20519 4129 15841
dne 15526
intro 20535
mp 20529 20534 20536
intro 20537
mp 20532 20533 20538
intro 20539
mp 2329 4129 20540
intro 20541
mp 207 20518 20542
intro 20543
dne 20544
gen 20545
gen 20546
mp 2331 20464 20547
intro 20548
spec 11402 17 11403
= 319 183
imp 20551 89
all 20552
imp 20553 89
imp 201 332
imp 20554 20555
spec 8640 208 8641
spec 20556 17 20557
spec 20215 1 20216
mp 112 20559 15577
mp 323 20558 20560
mp 2090 4129 19431
intro 20562
dne 20563
mp 510 20561 20564
mp 580 20550 20565
subst 1746 17 0 4129 9467
mp 19415 20566 20567
intro 20568
dne 20569
intro 20570
mp 1498 4129 20571
spec 2310 1 4129
mp 2091 20573 4129
intro 20574
intro 20575
mp 2313 20572 20576
intro 20577
intro 20578
gen 20579
gen 20580
gen 20581
gen 20582
mp 2321 20549 20583
intro 20584
+ 127 69
+ 0 70
= 20586 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
spec 2208 1 4129
spec 2207 5 20595
+ 142 69
= 20597 20587
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
+ 142 70
= 20586 20605
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
+ 142 163
+ 282 341
= 20613 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
+ 282 163
+ 17 341
= 20622 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
= 20613 20623
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20630 20637
imp 20621 20638
+ 282 2242
= 20640 2253
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
= 20640 2244
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 2251 20654
imp 20647 20655
all 20656
spec 2240 1 4129
spec 2239 5 20658
spec 20657 17 20659
spec 20639 0 20660
+ 127 70
= 20597 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
= 2198 20614
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 20630 20676
spec 2263 1 4129
spec 2262 17 20678
spec 20677 5 20679
= 70 282
imp 20681 89
all 20682
imp 20683 89
+ 282 19080
+ 17 1635
= 20685 20686
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 20630
imp 20684 20694
= 341 599
imp 20696 89
all 20697
imp 20698 89
+ 127 19630
+ 17 2601
= 20700 20701
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 20708 2251
imp 20699 20709
all 20710
spec 2273 1 4129
spec 2272 127 20712
spec 20711 17 20713
spec 20695 5 20714
mp 2283 4129 4129
intro 20716
intro 20717
mp 2285 4129 20718
intro 20719
dne 20720
mp 584 4129 4129
intro 20722
intro 20723
mp 2282 20721 20724
intro 20725
dne 20726
mp 584 20715 20727
mp 2219 20728 4129
mp 20669 20680 20729
mp 20612 20661 20730
spec 2276 1 4129
spec 2275 17 20732
mp 503 4129 4129
intro 20734
intro 20735
mp 2285 4129 20736
intro 20737
dne 20738
mp 503 20733 20739
mp 20604 20731 20740
mp 20594 20596 20741
mp 371 4129 20742
mp 584 4129 20727
imp 2444 503
imp 455 20745
all 20746
imp 20747 89
imp 20684 20748
imp 20749 89
imp 20750 89
imp 18876 20751
mp 20750 4129 4129
intro 20753
intro 20754
mp 20752 4129 20755
intro 20756
dne 20757
mp 20747 4129 4129
intro 20759
intro 20760
mp 20749 20758 20761
intro 20762
dne 20763
spec 20746 1 20764
+ 282 69
= 20766 20587
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
spec 2207 127 20595
= 20766 20605
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
+ 599 163
= 20782 20614
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
= 20782 20623
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20630 20796
imp 20789 20797
+ 606 2242
= 20799 2253
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
= 20799 2244
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 2251 20813
imp 20806 20814
all 20815
spec 2239 127 20658
spec 20816 17 20817
spec 20798 0 20818
+ 282 70
= 20597 20820
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
spec 20677 127 20679
= 70 599
imp 20829 89
all 20830
imp 20831 89
= 19631 20701
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 20839 20630
imp 20832 20840
= 341 606
imp 20842 89
all 20843
imp 20844 89
+ 127 8757
+ 17 8706
= 20846 20847
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 20854 2251
imp 20845 20855
all 20856
spec 2272 142 20712
spec 20857 17 20858
spec 20841 127 20859
mp 455 20860 4129
+ 142 1635
= 20685 20862
imp 20863 89
all 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
+ 599 19630
= 20870 20701
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
+ 17 19630
+ 599 2601
= 20878 20879
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20877 20886
+ 17 8757
= 20888 19652
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20854 20895
all 20896
spec 2263 142 4129
spec 20897 127 20898
spec 20887 17 20899
mp 20869 20900 4129
mp 19627 20861 20901
mp 20827 20828 20902
mp 20781 20819 20903
mp 503 20733 4129
mp 20604 20904 20905
mp 20773 20774 20906
mp 584 20765 20907
mp 455 20908 4129
intro 20909
intro 20910
gen 20911
mp 2288 20744 20912
intro 20913
mp 2291 20743 20914
intro 20915
intro 20916
intro 20917
gen 20918
gen 20919
gen 20920
gen 20921
mp 2300 20585 20922
intro 20923
+ 0 1509
= 2243 20925
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
+ 17 19780
= 20933 2199
imp 20934 89
all 20935
imp 20936 89
spec 20930 0 4129
+ 5 9012
= 20939 20587
spec 20935 1 4129
= 20933 1
+ 0 163
= 1 20943
= 20943 1
+ 0 1460
spec 3 1460 4129
= 20943 2
refl 20587
law 20949
subst 20948 70 1460 18864 20950
subst 20945 20946 1460 20947 20951
subst 20944 20587 1460 20952 20950
subst 15585 1460 20587 20953 18864
subst 2351 70 20587 20954 15598
add0 5
law 20956
= 20933 25
refl 20939
law 20959
subst 20958 9012 0 9014 20960
subst 20942 4942 5 20957 20961
subst 20942 5 20587 20955 20962
mp 20940 20941 20963
intro 20964
mp 20937 20938 20965
intro 20966
mp 20932 4129 20967
intro 20968
gen 20969
mp 1007 4129 20970
intro 20971
dne 20972
intro 20973
gen 20974
gen 20975
mp 2277 20924 20976
intro 20977
+ 127 1635
= 19619 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
+ 142 2601
= 19631 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
+ 599 8757
+ 282 8706
= 20995 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
* 606 436
+ 282 21004
= 21005 20987
imp 21006 89
all 21007
imp 21008 89
spec 21001 69 4129
* 599 69
+ 142 21011
* 599 70
+ 127 21013
= 21012 21014
spec 21007 70 4129
= 21005 1
* 19078 5
+ 142 21018
* 606 127
* 21020 17
+ 282 21021
= 21022 1
+ 282 19078
= 21024 1
= 19619 1
+ 127 19079
* 21020 5
+ 142 21028
= 21029 1
* 1 12015
+ 21031 127
* 606 163
+ 142 21033
= 1 21034
= 21034 1
+ 127 21031
spec 11497 21031 11498
= 21034 143
= 21033 1
* 599 1460
* 606 13857
= 21042 1
* 1 19078
* 5 21020
= 21045 59
spec 15328 17 15329
refl 21044
law 21048
subst 21046 19078 12015 21047 21049
* 13133 17
* 845 1
* 5 2601
= 21052 21053
spec 85 599 13864
spec 21054 17 21055
* 1635 17
* 19630 127
= 21058 1139
spec 15328 1 15329
refl 21057
law 21061
subst 21059 1635 13133 21060 21062
= 1 21058
* 19630 1
* 606 59
= 21065 21066
* 8757 1
* 777 59
= 21068 21069
all 21070
spec 86 599 4129
spec 21071 1 21072
spec 21067 17 21073
subst 21064 21057 21041 21074 21062
subst 21043 21057 21051 21063 21075
subst 21043 21051 21044 21056 21076
subst 21043 21044 21031 21050 21077
= 21033 2601
refl 21013
law 21080
subst 21079 70 1460 18864 21081
subst 21040 21041 21031 21078 21082
refl 21014
law 21084
subst 21039 21013 21031 21083 21085
subst 21036 21037 21032 21038 21086
subst 21035 21014 21032 21087 21085
= 21029 143
= 21028 1
* 12015 1
* 12030 5
= 21092 1
* 17 13133
* 127 845
= 21095 1
* 1460 599
spec 19229 599 19230
* 70 599
* 163 606
= 21100 12007
refl 21099
law 21102
subst 21101 70 1460 18864 21103
= 1 21100
spec 13879 599 19241
subst 21105 21099 21094 21106 21103
subst 21096 21099 21097 21104 21107
subst 21096 21097 21031 21098 21108
* 17 1635
* 127 19630
= 21111 341
refl 21110
law 21113
subst 21112 1635 13133 21060 21114
* 12030 1
* 127 2601
= 21116 21117
spec 19239 599 19240
spec 21118 1 21119
subst 21093 21110 21094 21115 21120
subst 21093 21094 21031 21109 21121
= 21028 64
refl 19079
law 21124
subst 21123 19078 12015 21047 21125
subst 21090 21091 21031 21122 21126
refl 21027
law 21128
subst 21089 19079 21031 21127 21129
subst 21030 21037 21032 21038 21130
subst 21030 21032 21014 21088 21131
+ 142 64
= 19619 21133
= 1 21020
refl 19078
law 21136
subst 21135 19078 282 4129 21137
refl 2212
law 21139
subst 21134 282 19078 21138 21140
subst 21026 21027 21014 21132 21141
subst 21025 2212 21014 21142 4129
+ 282 1460
= 21022 21144
refl 21019
law 21146
subst 21145 19078 282 4129 21147
subst 21023 2211 21014 21143 21148
* 5 12015
+ 21150 142
= 1 21022
+ 142 21150
spec 11455 21150 11456
= 21022 1425
= 21021 1
* 12015 5
* 12030 17
= 21158 1
* 17 1018
* 17 606
* 127 21161
= 21162 1
* 13847 599
= 19220 19246
spec 13880 17 13881
spec 21165 599 21166
* 69 599
* 436 606
= 21169 12007
refl 21168
law 21171
subst 21170 69 13847 18754 21172
= 1 21169
= 1316 19209
spec 19239 5 19240
spec 21175 599 21176
subst 21174 21168 21160 21177 21172
subst 21163 21168 21164 21173 21178
subst 21163 21164 21150 21167 21179
* 17 19080
* 606 17
* 127 21182
= 21183 341
spec 15328 5 15329
refl 21181
law 21186
subst 21184 19080 1018 21185 21187
spec 21118 5 21119
subst 21159 21181 21160 21188 21189
subst 21159 21160 21150 21180 21190
= 21021 1460
refl 21018
law 21193
subst 21192 19078 12015 21047 21194
subst 21156 21157 21150 21191 21195
subst 21155 21018 21150 21196 21147
subst 21023 21153 21151 21154 21197
subst 21152 21019 21151 21198 21147
= 21005 1425
= 21004 1
* 599 13847
* 606 2464
= 21203 1
* 5 19078
* 17 21020
= 21206 70
refl 21205
law 21208
subst 21207 19078 12015 21047 21209
* 1018 17
* 21161 1
* 17 2601
= 21212 21213
spec 13880 599 13881
spec 21214 17 21215
* 19080 17
* 21182 127
= 21218 1139
refl 21217
law 21220
subst 21219 19080 1018 21185 21221
= 1 21218
* 21182 1
* 606 70
= 21224 21225
spec 21071 5 21072
spec 21226 17 21227
subst 21223 21217 21202 21228 21221
subst 21204 21217 21211 21222 21229
subst 21204 21211 21205 21216 21230
subst 21204 21205 21150 21210 21231
= 21004 2601
refl 21011
law 21234
subst 21233 69 13847 18754 21235
subst 21201 21202 21150 21232 21236
refl 21012
law 21238
subst 21200 21011 21150 21237 21239
subst 21017 21153 21151 21154 21240
subst 21017 21151 21019 21199 21241
subst 21017 21019 21014 21149 21242
mp 21015 21016 21243
intro 21244
mp 21009 21010 21245
intro 21246
mp 21003 4129 21247
intro 21248
gen 21249
mp 2215 4129 21250
intro 21251
dne 21252
mp 20994 4129 21253
intro 21254
gen 21255
mp 2218 4129 21256
intro 21257
dne 21258
mp 20986 4129 21259
intro 21260
gen 21261
mp 2267 4129 21262
intro 21263
dne 21264
intro 21265
intro 21266
gen 21267
gen 21268
gen 21269
gen 21270
mp 2274 20978 21271
intro 21272
spec 19625 1 4129
= 2244 2243
spec 19613 5 4129
+ 142 19071
= 1 21277
refl 2243
law 21279
subst 21278 2243 2244 4129 21280
mp 21275 21276 21281
intro 21282
mp 19615 21274 21283
intro 21284
mp 19627 4129 21285
intro 21286
gen 21287
mp 2247 4129 21288
intro 21289
dne 21290
mp 19618 4129 21291
intro 21292
gen 21293
mp 2250 4129 21294
intro 21295
dne 21296
intro 21297
gen 21298
gen 21299
gen 21300
mp 2264 21273 21301
intro 21302
= 20685 20979
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
= 20870 20987
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
+ 606 8757
= 21318 20996
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
+ 777 18001
+ 599 7710
= 21326 21327
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
* 777 148
+ 606 21335
= 21336 20996
imp 21337 89
all 21338
imp 21339 89
spec 21332 150 4129
* 606 150
+ 599 21342
* 606 25
+ 142 21344
= 21343 21345
spec 21338 25 4129
= 21336 1
+ 599 21020
+ 21349 19630
* 777 142
+ 606 21351
* 777 17
+ 21352 21353
= 21354 1
+ 282 21182
+ 21356 19630
+ 599 20094
+ 21358 21353
= 21359 1
+ 19631 21182
+ 599 21353
+ 21362 20094
= 21363 1
+ 20987 21182
+ 282 8757
+ 21366 20094
= 21367 1
+ 21161 142
+ 12007 21369
* 777 150
+ 282 21371
= 1 21372
= 21372 1
+ 12007 21161
+ 142 21375
* 127 777
+ 1093 21377
+ 282 21378
= 21379 1
+ 142 21161
+ 12007 21381
+ 282 21377
+ 1093 21383
+ 1093 1
= 21384 21385
spec 11455 21161 11456
refl 21382
law 21388
subst 21386 21381 21369 21387 21389
+ 282 21385
+ 1093 1425
= 21391 21392
spec 11491 12007 11492
spec 21393 21161 21394
subst 21380 21382 21370 21390 21395
= 21372 1425
= 21371 1
* 606 42
* 777 7616
= 21400 1
+ 2601 21182
+ 8757 20094
= 21403 1
+ 12007 21182
+ 1093 20094
= 21406 21385
= 8706 13279
spec 66 606 4129
spec 21408 17 21409
refl 21405
law 21411
subst 21407 21182 21161 21410 21412
+ 1 20094
= 21403 21414
spec 21408 1 21409
refl 21402
law 21417
subst 21415 2601 12007 21416 21418
subst 21404 21405 21375 21413 21419
* 777 8
+ 8757 8706
= 21421 21422
* 810 8
+ 18001 7710
= 21424 21425
all 21426
spec 74 606 4129
spec 21427 1 21428
spec 21423 17 21429
subst 21401 21402 21375 21420 21430
= 21371 8706
spec 12188 1 12189
refl 21344
law 21434
subst 21432 25 42 21433 21435
subst 21398 21399 21375 21431 21436
refl 21345
law 21438
subst 21397 21344 21375 21437 21439
subst 21374 21376 21370 21396 21440
subst 21373 21345 21370 21441 21439
+ 12007 142
+ 21443 21161
+ 1093 282
+ 21445 21377
= 21446 1
+ 21445 1
= 21448 21392
* 17 810
+ 21450 5
+ 21451 1
+ 21450 8
= 21452 21453
all 21454
spec 23 12007 4129
spec 21455 142 21456
spec 21449 21161 21457
subst 21447 21382 21370 21390 21458
+ 21443 21182
+ 21445 20094
= 21461 21448
refl 21460
law 21463
subst 21462 21182 21161 21410 21464
= 21367 21414
= 21366 1
+ 142 12007
spec 11455 12007 11456
= 21366 1425
refl 20987
law 21471
subst 21470 2601 12007 21416 21472
subst 21467 21468 21443 21469 21473
refl 21365
law 21475
subst 21466 20987 21443 21474 21476
subst 21368 21460 21444 21465 21477
subst 21368 21444 21370 21459 21478
subst 21368 21370 21345 21442 21479
= 21363 21414
refl 21361
law 21482
subst 21481 19631 20987 4129 21483
subst 21364 21365 21345 21480 21484
+ 21161 282
+ 845 21486
= 1 21363
+ 845 282
+ 21489 21161
* 17 777
+ 21491 599
+ 21492 21377
= 21493 1
+ 282 21161
+ 845 21495
+ 599 21377
+ 21491 21497
+ 21491 1
= 21498 21499
spec 5826 21161 5827
refl 21496
law 21502
subst 21500 21495 21486 21501 21503
+ 21492 1
+ 21491 1584
= 21505 21506
* 127 810
+ 21508 5
+ 21509 1
+ 21508 8
= 21510 21511
all 21512
spec 23 845 4129
spec 21513 282 21514
spec 21507 21161 21515
subst 21494 21496 21487 21504 21516
+ 21489 21182
+ 21492 20094
= 21519 21505
refl 21518
law 21521
subst 21520 21182 21161 21410 21522
= 21362 1
+ 282 845
spec 5826 845 5827
= 21362 1584
spec 21408 5 21409
refl 19631
law 21529
subst 21527 19630 845 21528 21530
subst 21524 21525 21489 21526 21531
subst 21481 19631 21489 21532 21483
subst 21364 21518 21490 21523 21533
subst 21364 21490 21487 21517 21534
subst 21488 21361 21487 21535 21483
+ 21486 845
+ 21377 599
+ 21538 21491
= 21539 1
+ 21161 21489
+ 21377 21499
+ 21377 1
+ 21491 21543
= 21542 21544
* 142 810
+ 21546 8
+ 21546 1
+ 5 21548
= 21547 21549
all 21550
spec 34 21161 4129
spec 21551 845 21552
spec 21545 282 21553
+ 21161 21525
+ 599 21491
+ 21377 21556
= 21557 21543
refl 21555
law 21559
subst 21558 21525 21489 21526 21560
+ 21538 1
+ 21377 1584
= 21562 21563
+ 21546 5
+ 21565 1
= 21566 21547
all 21567
spec 23 21161 4129
spec 21568 282 21569
spec 21564 845 21570
subst 21540 21555 21541 21561 21571
subst 21540 21541 21487 21554 21572
+ 21486 19630
+ 21538 21353
= 21575 21562
refl 21574
law 21577
subst 21576 19630 845 21528 21578
+ 1 21353
= 21359 21580
= 21358 1
= 21358 1584
refl 21356
law 21584
subst 21583 21182 21161 21410 21585
subst 21582 21495 21486 21501 21586
refl 21357
law 21588
subst 21581 21356 21486 21587 21589
subst 21360 21574 21537 21579 21590
subst 21360 21537 21487 21573 21591
subst 21360 21487 21361 21536 21592
subst 21360 21361 21345 21485 21593
= 21354 21580
refl 21350
law 21596
subst 21595 21349 21356 4129 21597
subst 21355 21357 21345 21594 21598
+ 12030 599
+ 845 21600
= 1 21354
+ 21600 845
+ 12244 606
+ 21604 21491
= 21605 1
+ 845 599
+ 12030 21607
+ 12244 21499
+ 21491 12246
= 21609 21610
* 282 810
+ 21612 8
+ 21612 1
+ 5 21614
= 21613 21615
all 21616
spec 34 12030 4129
spec 21617 845 21618
spec 21611 599 21619
+ 599 845
+ 12030 21621
+ 606 21491
+ 12244 21623
= 21624 12246
spec 12045 845 12046
refl 21622
law 21627
subst 21625 21621 21607 21626 21628
+ 21604 1
+ 12244 2556
= 21630 21631
+ 21612 5
+ 21633 1
= 21634 21613
all 21635
spec 23 12030 4129
spec 21636 599 21637
spec 21632 845 21638
subst 21606 21622 21608 21629 21639
subst 21606 21608 21601 21620 21640
+ 21600 19630
+ 21604 21353
= 21643 21630
refl 21642
law 21645
subst 21644 19630 845 21528 21646
= 21352 1
+ 599 12030
spec 12045 12030 12046
= 21352 2556
spec 21408 127 21409
refl 21349
law 21653
subst 21651 21020 12030 21652 21654
subst 21648 21649 21600 21650 21655
subst 21595 21349 21600 21656 21597
subst 21355 21642 21603 21647 21657
subst 21355 21603 21601 21641 21658
subst 21602 21350 21601 21659 21597
+ 845 12030
+ 599 21661
+ 21491 12244
+ 606 21663
= 21664 1
+ 845 21649
+ 606 12244
+ 21491 21667
= 21668 21499
refl 21666
law 21670
subst 21669 21649 21600 21650 21671
+ 606 21499
+ 21491 2556
= 21673 21674
spec 12057 845 12058
spec 21675 12030 21676
subst 21665 21666 21601 21672 21677
= 21336 2556
= 21335 1
* 606 7616
* 777 7791
= 21682 1
+ 19630 21020
+ 21353 21351
= 21685 1
+ 845 21020
+ 21491 21351
= 21688 21499
refl 21687
law 21690
subst 21689 21020 12030 21652 21691
+ 1 21351
= 21685 21693
refl 21684
law 21695
subst 21694 19630 845 21528 21696
subst 21686 21687 21661 21692 21697
* 777 25
+ 21353 8706
= 21699 21700
spec 21427 5 21428
spec 21701 127 21702
subst 21683 21684 21661 21698 21703
= 21335 8706
spec 11497 5 11498
refl 21342
law 21707
subst 21705 150 7616 21706 21708
subst 21680 21681 21661 21704 21709
refl 21343
law 21711
subst 21679 21342 21661 21710 21712
subst 21348 21662 21601 21678 21713
subst 21348 21601 21350 21660 21714
subst 21348 21350 21345 21599 21715
mp 21346 21347 21716
intro 21717
mp 21340 21341 21718
intro 21719
mp 21334 4129 21720
intro 21721
gen 21722
mp 20990 4129 21723
intro 21724
dne 21725
mp 21325 4129 21726
intro 21727
gen 21728
mp 20993 4129 21729
intro 21730
dne 21731
mp 21317 4129 21732
intro 21733
gen 21734
mp 2215 4129 21735
intro 21736
dne 21737
mp 21310 4129 21738
intro 21739
gen 21740
mp 2218 4129 21741
intro 21742
dne 21743
intro 21744
intro 21745
gen 21746
gen 21747
gen 21748
gen 21749
mp 2241 21303 21750
intro 21751
+ 127 161
= 1509 21753
imp 21754 89
all 21755
imp 21756 89
= 1509 161
imp 21758 89
all 21759
imp 21760 89
= 1364 12277
imp 21762 89
all 21763
imp 21764 89
= 1364 142
imp 21766 89
all 21767
imp 21768 89
imp 21765 21769
imp 1368 21770
= 1635 18
imp 21772 89
all 21773
imp 21774 89
= 1635 17
imp 21776 89
all 21777
imp 21778 89
imp 21775 21779
imp 1678 21780
all 21781
spec 2196 127 4129
spec 21782 17 21783
spec 21771 163 21784
= 163 163
spec 21759 5 4129
refl 163
law 21788
mp 21786 21787 21789
intro 21790
mp 21761 21785 21791
= 341 2198
spec 21755 1 4129
= 2242 1
= 1 21753
refl 2198
law 21797
subst 21796 2198 2199 4129 21798
+ 0 2242
= 1 21800
= 21800 1
+ 0 1139
spec 3 1139 4129
= 21800 2
refl 2199
law 21806
subst 21805 341 1139 18297 21807
subst 21802 21803 1139 21804 21808
subst 21801 2199 1139 21809 21807
subst 21795 1139 2199 21810 18297
subst 21795 2199 2198 21799 21811
mp 21793 21794 21812
intro 21813
mp 21757 21792 21814
mp 2268 4129 21815
intro 21816
gen 21817
mp 2202 4129 21818
intro 21819
dne 21820
mp 345 4129 21821
intro 21822
gen 21823
mp 2205 4129 21824
intro 21825
dne 21826
intro 21827
gen 21828
gen 21829
mp 2209 21752 21830
intro 21831
= 341 4091
imp 21833 89
all 21834
imp 21835 89
= 1509 17
imp 21837 89
all 21838
imp 21839 89
= 1509 18
imp 21841 89
all 21842
imp 21843 89
imp 21844 1513
imp 21840 21845
spec 15510 1 15511
spec 21846 5 21847
mp 1012 21848 4129
subst 1513 8 13 10134 4129
mp 21836 21849 21850
intro 21851
intro 21852
gen 21853
gen 21854
gen 21855
mp 2197 21832 21856
intro 21857
= 1509 2654
imp 21859 89
all 21860
= 1364 127
imp 21862 89
all 21863
imp 21864 89
+ 10879 1
= 21866 142
imp 21867 89
all 21868
imp 21869 89
spec 102 142 4129
subst 1678 0 17 20567 21871
intro 21872
= 128 0
imp 21874 89
all 21875
imp 21876 89
spec 2150 17 4129
+ 5789 1
+ 0 142
= 21879 21880
imp 21881 89
all 21882
imp 21883 89
+ 0 5
= 12278 21885
imp 21886 89
all 21887
imp 21888 89
= 143 0
imp 21890 89
all 21891
imp 21892 89
imp 21889 21893
= 5835 18
imp 21895 89
all 21896
imp 21897 89
imp 21898 15558
all 21899
spec 181 17 4129
spec 21900 0 21901
spec 21894 127 21902
= 21866 21880
imp 21904 89
all 21905
imp 21906 89
= 21879 10879
imp 21908 89
all 21909
imp 21910 89
= 11461 10883
imp 21912 89
all 21913
imp 21914 89
+ 10883 1
= 21916 5
imp 21917 89
all 21918
imp 21919 89
= 11461 5
imp 21921 89
all 21922
imp 21923 89
imp 21920 21924
imp 21915 21925
+ 0 127
+ 282 599
+ 21928 1
= 21929 17
imp 21930 89
all 21931
imp 21932 89
= 21929 5
imp 21934 89
all 21935
imp 21936 89
imp 123 21937
imp 21933 21938
all 21939
spec 140 5654 4129
spec 21940 2654 21941
spec 21926 21927 21942
= 5654 2654
= 5789 1
imp 21945 21924
spec 125 5654 4129
spec 21946 2654 21947
spec 11497 17 11498
refl 2654
law 21950
subst 17069 2654 5654 21949 21951
mp 21944 21948 21952
mp 21911 21943 21953
= 143 21880
imp 21955 89
all 21956
imp 21957 89
= 21916 282
imp 21959 89
all 21960
imp 21961 89
imp 15562 21920
imp 21962 21963
+ 599 282
+ 21965 1
= 21966 17
imp 21967 89
all 21968
imp 21969 89
= 21966 5
imp 21971 89
all 21972
imp 21973 89
imp 123 21974
imp 21970 21975
all 21976
spec 140 2654 4129
spec 21977 127 21978
spec 21964 21927 21979
mp 21870 21980 4129
= 127 21927
imp 7793 15562
spec 125 127 4129
spec 21983 21927 21984
= 1 21880
spec 3 127 4129
refl 21927
law 21988
subst 21986 21927 127 21987 21989
mp 21982 21985 21990
mp 21958 21981 21991
mp 21907 21954 21992
mp 21884 21903 21993
mp 21877 21878 21994
mp 1314 21873 21995
intro 21996
= 20040 142
imp 21998 89
all 21999
imp 22000 89
= 21866 2210
imp 22002 89
all 22003
imp 22004 89
= 21916 19078
imp 22006 89
all 22007
imp 22008 89
+ 19078 1
= 22010 5
imp 22011 89
all 22012
imp 22013 89
imp 22014 21920
imp 22009 22015
spec 21977 1509 21978
spec 22016 127 22017
= 2654 1509
= 10879 1
imp 22020 21920
spec 125 2654 4129
spec 22021 1509 22022
= 1 2210
refl 1509
law 22025
subst 22024 1509 2654 4129 22026
mp 22019 22023 22027
mp 22005 22018 22028
= 19832 142
imp 22030 89
all 22031
imp 22032 89
= 20040 19071
imp 22034 89
all 22035
imp 22036 89
= 22010 18104
imp 22038 89
all 22039
imp 22040 89
+ 18104 1
= 22042 5
imp 22043 89
all 22044
imp 22045 89
imp 22046 22014
imp 22041 22047
+ 21020 1
= 22049 17
imp 22050 89
all 22051
imp 22052 89
= 22049 5
imp 22054 89
all 22055
imp 22056 89
imp 123 22057
imp 22053 22058
all 22059
spec 140 1509 4129
spec 22060 2242 22061
spec 22048 127 22062
= 1425 282
imp 22064 89
all 22065
imp 22066 89
= 1584 599
imp 22068 89
all 22069
imp 22070 89
= 22010 19080
imp 22072 89
all 22073
imp 22074 89
imp 123 22075
imp 22071 22076
= 2556 606
imp 22078 89
all 22079
imp 22080 89
+ 21182 1
= 22082 19630
imp 22083 89
all 22084
imp 22085 89
imp 123 22086
imp 22081 22087
all 22088
= 4698 127
imp 22090 89
all 22091
imp 22092 89
+ 21353 1
= 22094 163
imp 22095 89
all 22096
imp 22097 89
imp 123 22098
imp 22093 22099
all 22100
all 22101
spec 172 142 4129
spec 22102 142 22103
spec 22089 1 22104
spec 22077 5 22105
spec 107 142 4129
mp 22067 22106 22107
imp 375 367
spec 221 5 4129
spec 22109 1 22110
mp 215 22111 4129
mp 219 22108 22112
mp 22037 22063 22113
= 2242 127
= 19071 1
imp 22116 22046
spec 125 2242 4129
spec 22117 127 22118
mp 22115 22119 4129
mp 22033 22114 22120
mp 22001 22029 22121
mp 21870 21997 22122
mp 21865 4129 22123
intro 22124
= 1635 142
imp 22126 89
all 22127
imp 22128 89
spec 22127 1 4129
= 19611 10879
+ 1 19080
= 22132 5679
= 19080 142
imp 22133 22134
+ 1 21182
= 22136 13
= 21182 5
imp 22137 22138
all 22139
spec 46 1364 4129
spec 22140 127 22141
spec 22135 142 22142
= 20685 1
+ 19071 1364
+ 18104 19080
= 22146 1
* 282 25
* 599 150
= 22149 1
= 22149 1635
refl 22148
law 22152
subst 22151 25 5 4129 22153
subst 22150 2210 10879 4129 22154
= 1 22149
* 599 128
+ 18104 1635
= 22157 22158
* 606 8
+ 19630 2601
= 22160 22161
all 22162
spec 74 282 4129
spec 22163 17 22164
spec 22159 1 22165
subst 22156 22148 22145 22166 22153
subst 22147 22148 10879 22155 22167
= 20685 22132
= 1 18104
refl 19071
law 22171
subst 22170 19071 142 4129 22172
refl 19611
law 22174
subst 22169 142 19071 22173 22175
subst 22144 22145 10879 22168 22176
mp 22131 22143 22177
mp 21862 22130 22178
intro 22179
mp 22129 4129 22180
intro 22181
gen 22182
mp 122 4129 22183
intro 22184
dne 22185
mp 21865 4129 22186
intro 22187
mp 215 22125 22188
intro 22189
dne 22190
mp 21865 4129 22191
intro 22192
gen 22193
mp 21861 4129 22194
intro 22195
dne 22196
mp 21840 4129 22197
intro 22198
gen 22199
mp 344 4129 22200
intro 22201
dne 22202
intro 22203
intro 22204
gen 22205
gen 22206
gen 22207
mp 2192 21858 22208
intro 22209
mp 2167 4129 4129
intro 22211
intro 22212
mp 2169 4129 22213
intro 22214
dne 22215
mp 371 4129 4129
intro 22217
intro 22218
mp 2166 22216 22219
intro 22220
dne 22221
mp 371 4129 22222
mp 2169 4129 20736
intro 22224
dne 22225
mp 503 4129 22226
imp 584 503
imp 455 22228
all 22229
imp 22230 89
imp 15625 22231
imp 22232 89
imp 22233 89
imp 18876 22234
mp 22233 4129 4129
intro 22236
intro 22237
mp 22235 4129 22238
intro 22239
dne 22240
mp 22230 4129 4129
intro 22242
intro 22243
mp 22232 22241 22244
intro 22245
dne 22246
spec 22229 1 22247
mp 584 22248 4129
mp 503 22249 4129
intro 22250
intro 22251
gen 22252
mp 2173 22227 22253
intro 22254
mp 2176 22223 22255
intro 22256
intro 22257
gen 22258
gen 22259
gen 22260
mp 2183 22210 22261
intro 22262
mp 102 4129 19184
spec 92 1 4129
mp 92 4129 22265
gen 15873
mp 2154 22266 22267
intro 22268
mp 2157 22264 22269
intro 22270
gen 22271
mp 2161 22263 22272
intro 22273
spec 229 1 4129
spec 228 0 22275
mp 2149 22276 4129
mp 112 22277 15577
intro 22278
gen 22279
mp 2151 22274 22280
intro 22281
imp 2632 2595
imp 22283 89
imp 22284 89
all 22285
imp 22286 89
imp 22287 2609
imp 22288 89
imp 22289 89
imp 2757 22290
imp 22291 89
imp 22292 89
imp 2618 22293
imp 22294 89
imp 3531 2759
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 2767
imp 22301 89
imp 22302 89
imp 13895 22303
imp 22304 89
imp 22305 89
imp 3517 22306
imp 22307 89
= 17 142
imp 22308 22309
imp 22295 22310
imp 12662 15762
imp 17304 22312
all 22313
all 22314
imp 8721 1431
imp 7871 13241
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 13254
imp 22322 89
imp 22323 89
imp 22316 22324
imp 22325 89
imp 22326 89
imp 7841 22327
imp 22328 89
imp 9736 16873
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 16881
imp 22335 89
imp 22336 89
imp 8722 22337
imp 22338 89
imp 22339 89
imp 9720 22340
imp 22341 89
imp 22342 1691
imp 22329 22343
all 22344
all 22345
all 22346
imp 8004 1624
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
imp 1634 13357
imp 3912 22353
imp 22354 89
imp 22352 22355
imp 22356 89
imp 22357 89
imp 1591 22358
imp 22359 89
imp 22360 89
imp 7990 22361
imp 22362 89
imp 16283 1691
imp 22363 22364
all 22365
all 22366
all 22367
all 22368
spec 1698 282 4129
spec 22369 142 22370
spec 22347 5 22371
spec 22315 1 22372
spec 15793 127 22373
spec 22311 17 22374
mp 1690 22375 4129
mp 1651 22376 4129
mp 19792 4129 22377
intro 22378
gen 22379
mp 2138 4129 22380
intro 22381
dne 22382
intro 22383
gen 22384
intro 22385
gen 22386
gen 22387
gen 22388
gen 22389
mp 2146 22282 22390
intro 22391
imp 2113 89
all 22393
imp 22394 89
imp 19829 89
all 22396
imp 22397 89
spec 22396 1 4129
imp 2309 19829
imp 2350 19855
all 22401
imp 19947 19881
all 22403
all 22404
spec 2117 127 4129
spec 22405 17 22406
spec 22402 5 22407
spec 22400 1 22408
mp 2091 22409 4129
mp 2113 22399 22410
intro 22411
mp 22398 4129 22412
intro 22413
gen 22414
mp 2093 4129 22415
intro 22416
dne 22417
mp 22395 4129 22418
intro 22419
gen 22420
mp 2096 20478 22421
intro 22422
dne 22423
mp 2134 4129 22424
intro 22425
= 5 5
imp 206 22427
+ 59 17
= 22429 17
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 201 22434
imp 22435 89
imp 332 22436
imp 22437 89
imp 22428 22438
imp 22439 89
spec 2132 5 4129
intro 5070
mp 22428 4129 22442
mp 22437 22443 20536
intro 22444
mp 22440 22441 22445
intro 22446
mp 2134 4129 22447
intro 22448
mp 207 22426 22449
intro 22450
dne 22451
gen 22452
gen 22453
mp 2136 22392 22454
intro 22455
mp 2101 4129 20571
mp 510 4129 20564
spec 2104 5 4129
mp 2090 4129 19962
intro 22460
dne 22461
mp 2088 22459 22462
intro 22463
mp 2106 22458 22464
intro 22465
intro 22466
mp 2110 22457 22467
intro 22468
intro 22469
gen 22470
gen 22471
gen 22472
gen 22473
mp 2118 22456 22474
intro 22475
spec 425 1 4129
mp 332 22477 4129
imp 19741 89
all 22479
imp 22480 89
imp 19754 89
all 22482
imp 22483 89
subst 2003 5 208 4129 5070
= 7 183
imp 22486 89
all 22487
imp 22488 89
+ 1856 5
= 22490 142
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22489 22495
imp 22496 89
imp 22497 89
all 22498
spec 403 1 4129
spec 402 17 22500
+ 20295 1
= 22502 282
imp 22503 89
imp 19401 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
all 22510
imp 22511 89
= 7 650
imp 22513 89
all 22514
imp 22515 89
+ 655 1
= 22517 599
imp 22518 89
imp 22516 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
spec 22525 1 4129
imp 673 22492
imp 22529 89
spec 22507 5 4129
mp 673 4129 4129
mp 22491 22532 4129
intro 22533
mp 22530 22531 22534
intro 22535
mp 22509 22528 22536
intro 22537
mp 22527 4129 22538
intro 22539
gen 22540
mp 22493 4129 22541
intro 22542
dne 22543
intro 22544
mp 22494 4129 4129
intro 22546
intro 22547
mp 22496 4129 22548
intro 22549
dne 22550
mp 22494 22545 22551
intro 22552
mp 22489 4129 4129
intro 22554
intro 22555
mp 22496 4129 22556
intro 22557
dne 22558
mp 22489 22553 22559
intro 22560
mp 22497 22561 4129
mp 22512 4129 22562
intro 22563
gen 22564
mp 22499 22501 22565
intro 22566
dne 22567
subst 22484 208 5 22485 22568
mp 22481 4129 22569
intro 22570
gen 22571
mp 211 22478 22572
intro 22573
dne 22574
intro 22575
gen 22576
gen 22577
mp 2100 22476 22578
intro 22579
imp 1855 89
all 22581
spec 1003 5 4129
imp 1967 89
all 22584
imp 22585 89
imp 1752 1993
imp 22587 1809
imp 22588 89
imp 22589 89
all 22590
spec 2038 1 4129
spec 2037 5 22592
imp 2898 3693
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
spec 22599 1 4129
imp 2042 1280
imp 22603 89
imp 22604 89
imp 262 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
all 22611
imp 22612 89
imp 22613 22590
imp 22614 89
spec 1965 5 4129
mp 22613 4129 4129
mp 22589 22617 4129
intro 22618
mp 22615 22616 22619
intro 22620
mp 1967 22602 22621
intro 22622
mp 22601 4129 22623
intro 22624
gen 22625
mp 22591 22593 22626
intro 22627
dne 22628
mp 22586 4129 22629
intro 22630
gen 22631
mp 22582 22583 22632
intro 22633
dne 22634
gen 22635
gen 22636
mp 2086 22580 22637
intro 22638
imp 3614 89
imp 3754 1549
imp 14070 1499
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 1315 3054
imp 2002 22647
imp 22648 89
imp 22646 22649
imp 22650 89
imp 22651 89
imp 15674 22652
imp 22653 89
imp 22654 89
imp 22641 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 3614 22660
imp 22640 1549
imp 22662 89
imp 22661 22663
imp 22664 89
spec 2035 0 4129
mp 3614 4129 4129
intro 22667
dne 22668
intro 22669
mp 22661 4129 22670
mp 22662 22671 15841
intro 22672
mp 22665 22666 22673
intro 22674
mp 2037 4129 22675
intro 22676
imp 2028 89
all 22678
spec 1997 1 4129
spec 1996 5 22680
imp 1811 89
all 22682
imp 22683 89
spec 22682 1 4129
mp 2029 4129 15872
mp 2009 4129 4129
intro 22687
dne 22688
intro 22689
mp 2031 22686 22690
intro 22691
mp 2034 22685 22692
intro 22693
mp 22684 4129 22694
intro 22695
gen 22696
mp 22679 22681 22697
intro 22698
dne 22699
mp 2037 4129 22700
intro 22701
mp 22640 22677 22702
intro 22703
dne 22704
gen 22705
gen 22706
mp 2039 22639 22707
intro 22708
imp 15645 89
all 22710
imp 22711 89
spec 1997 5 4129
spec 22712 1 22713
imp 1738 89
all 22715
imp 22716 89
imp 2139 89
all 22718
imp 22719 89
spec 22718 5 4129
spec 1718 1 4129
mp 1525 22722 4129
intro 22723
mp 1720 22721 22724
intro 22725
mp 22720 4129 22726
intro 22727
gen 22728
mp 1992 4129 22729
intro 22730
dne 22731
mp 22717 4129 22732
intro 22733
gen 22734
mp 1995 22714 22735
intro 22736
dne 22737
gen 22738
gen 22739
mp 1998 22709 22740
intro 22741
imp 466 22712
all 22743
all 22744
= 7 6
imp 22746 89
all 22747
imp 22748 89
imp 22489 22712
imp 1667 1499
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 1315 1679
imp 1633 22756
imp 22757 89
imp 22755 22758
imp 22759 89
imp 22760 89
imp 1498 22761
imp 22762 89
imp 22763 89
imp 1652 22764
imp 22765 89
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
imp 466 22772
all 22773
spec 22774 208 4129
spec 22750 1 22775
spec 107 208 4129
mp 22749 22776 22777
gen 22778
intro 22779
all 22750
imp 22744 22781
all 22782
= 7 0
imp 22784 89
all 22785
imp 22786 89
imp 22787 1996
all 22788
ind 22744
imp 112 201
imp 266 22791
spec 15480 0 15481
spec 22792 1 22793
mp 22787 22794 4129
mp 112 22795 15577
mp 195 15467 22796
intro 22797
dne 22798
intro 22799
gen 22800
mp 22789 22790 22801
imp 1547 89
imp 1496 1549
imp 15688 1907
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 22809 2061
imp 22810 89
imp 22811 89
imp 22804 22812
imp 22813 89
imp 22814 89
imp 15673 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
spec 22710 0 4129
imp 1547 1549
imp 15846 1049
imp 22823 89
imp 22824 89
imp 262 22825
imp 22826 89
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
= 64 5
imp 22834 89
imp 22833 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 207 1563
imp 1561 22841
imp 22842 89
imp 22840 22843
imp 22844 89
imp 22845 89
imp 20519 22846
imp 22847 89
imp 22848 89
imp 22822 22849
imp 22850 89
spec 22818 1 4129
mp 22822 4129 15841
imp 14059 306
imp 22854 89
imp 22855 89
imp 262 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 56 89
imp 22864 22865
imp 22866 89
spec 22838 51 4129
spec 317 17 4129
mp 22864 4129 22869
mp 56 22870 12768
intro 22871
mp 22867 22868 22872
intro 22873
mp 22840 4129 22874
mp 22842 22875 15873
intro 22876
mp 22845 20534 22877
intro 22878
mp 22848 22853 22879
intro 22880
mp 22851 22852 22881
intro 22882
mp 22820 22821 22883
intro 22884
mp 22712 4129 22885
intro 22886
imp 1667 1701
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 1468 1679
imp 1633 22893
imp 22894 89
imp 22892 22895
imp 22896 89
imp 22897 89
imp 1722 22898
imp 22899 89
imp 22900 89
imp 1652 22901
imp 22902 89
imp 22903 89
all 22904
imp 22905 89
imp 22906 89
all 22907
imp 22908 89
imp 7470 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
imp 510 22915
spec 22916 1 4129
+ 249 1
= 22918 17
imp 22919 89
all 22920
imp 22921 89
= 7 249
imp 22923 89
all 22924
imp 22925 89
s 15858
= 184 22927
imp 22928 89
all 22929
imp 22930 89
+ 22927 1
= 22932 5
imp 22933 89
all 22934
imp 22935 89
imp 22936 201
imp 22931 22937
s 55
spec 15480 22939 15481
spec 22938 5 22940
= 208 22939
= 6 1
imp 22943 201
spec 125 208 4129
spec 22944 22939 22945
= 1 249
= 249 1
spec 15 1 4129
spec 14 51 22949
+ 5 51
= 1 22951
= 22951 1
s 4941
s 4942
= 22955 208
refl 22954
law 22957
subst 22956 4941 1 5077 22958
addS 1 0
law 22960
subst 22953 22954 208 22959 22961
refl 3469
law 22963
subst 22952 3469 208 22962 22964
= 249 208
refl 22939
law 22967
subst 22966 55 1 12768 22968
subst 22948 208 3469 22965 22969
subst 22948 3469 319 22950 22970
subst 22947 22939 319 22971 22968
subst 22943 3469 319 22950 22965
subst 22943 319 22939 22972 22973
mp 22942 22946 22974
mp 22926 22941 22975
= 2346 17
imp 22977 89
all 22978
imp 22979 89
= 22918 2242
imp 22981 89
all 22982
imp 22983 89
= 22932 19071
imp 22985 89
all 22986
imp 22987 89
= 19832 5
imp 22989 89
all 22990
imp 22991 89
imp 22992 22936
imp 22988 22993
+ 3948 1
= 22995 17
imp 22996 89
all 22997
imp 22998 89
= 22995 5
imp 23000 89
all 23001
imp 23002 89
imp 123 23003
imp 22999 23004
all 23005
spec 140 22939 4129
spec 23006 341 23007
spec 22994 5 23008
= 22932 2210
imp 23010 89
all 23011
imp 23012 89
imp 123 23013
imp 328 23014
imp 1329 23015
= 22932 19080
imp 23017 89
all 23018
imp 23019 89
imp 123 23020
imp 328 23021
imp 1633 23022
all 23023
= 22932 163
imp 23025 89
all 23026
imp 23027 89
imp 123 23028
imp 328 23029
imp 1561 23030
all 23031
all 23032
spec 1989 51 4129
spec 23033 127 23034
spec 23024 1 23035
spec 23016 1 23036
imp 1495 89
imp 15562 89
imp 23039 2345
spec 646 127 4129
spec 23040 51 23041
mp 23038 23042 4129
mp 1508 23037 23043
= 1509 0
mul0 127
law 23046
subst 23045 0 1 7541 23047
subst 2351 341 0 23048 19135
mp 1496 4129 23049
intro 23050
mp 206 23051 15579
intro 23052
mp 11401 15578 23053
mp 332 23044 23054
spec 107 1 4129
mp 107 23055 23056
mp 22984 23009 23057
imp 21795 22992
spec 125 341 4129
spec 23059 5 23060
mp 1009 23061 4129
mp 22980 23058 23062
mp 22922 22976 23063
mp 466 22917 23064
imp 2809 89
all 23066
imp 23067 89
imp 16777 89
all 23069
imp 23070 89
imp 16841 89
all 23072
imp 23073 89
= 386 0
imp 9077 23075
imp 2554 23075
= 184 3479
imp 23078 89
all 23079
imp 23080 89
imp 23081 9094
all 23082
all 23083
* 6866 5
s 23085
= 752 23086
imp 23087 89
all 23088
imp 23089 89
* 1 23086
+ 23091 127
= 17 23092
imp 23093 89
all 23094
imp 23095 89
imp 23096 89
imp 23090 23097
imp 23098 89
imp 23099 89
imp 23084 23100
imp 23101 89
imp 23102 89
imp 262 23103
imp 23104 89
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
imp 23111 2759
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
imp 23116 16766
imp 23117 89
imp 23118 89
imp 23077 23119
imp 23120 89
imp 23121 89
imp 23076 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
spec 23072 183 4129
= 183 0
imp 2560 23129
imp 1590 23129
imp 8872 2579
all 23132
all 23133
imp 23134 8891
imp 23135 89
imp 23136 89
imp 262 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
= 1460 282
imp 23146 89
imp 23145 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 1634 2606
imp 2542 23153
imp 23154 89
imp 23152 23155
imp 23156 89
imp 23157 89
imp 23131 23158
imp 23159 89
imp 23160 89
imp 23130 23161
imp 23162 89
spec 23125 5 4129
mp 2560 4129 4129
intro 23165
dne 23166
intro 23167
mp 23130 4129 23168
mp 1590 4129 4129
intro 23170
dne 23171
intro 23172
mp 23131 4129 23173
imp 14084 1608
all 23175
all 23176
s 21508
+ 23178 1
= 23179 14089
imp 23180 89
all 23181
imp 23182 89
+ 14094 21508
= 17 23184
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
imp 23183 23189
imp 23190 89
imp 23191 89
imp 23177 23192
imp 23193 89
imp 23194 89
imp 262 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
all 23201
imp 23202 89
* 13133 5
= 23204 142
imp 23205 89
imp 23203 23206
imp 23207 89
spec 23150 13133 4129
* 127 1330
s 23210
+ 23211 1
= 23212 8877
imp 23213 89
all 23214
imp 23215 89
+ 8882 23210
= 17 23217
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
imp 23216 23222
imp 23223 89
imp 23224 89
imp 23134 23225
imp 23226 89
imp 23227 89
imp 262 23228
imp 23229 89
imp 23230 89
all 23231
imp 23232 89
imp 23233 89
all 23234
imp 23235 89
imp 2632 23236
imp 880 9094
all 23238
all 23239
* 127 1592
s 23241
+ 23242 1
= 23243 889
imp 23244 89
all 23245
imp 23246 89
+ 894 23241
= 17 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23247 23253
imp 23254 89
imp 23255 89
imp 23240 23256
imp 23257 89
imp 23258 89
imp 262 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 13196 23267
all 23268
spec 917 599 4129
spec 23269 17 23270
spec 23237 1 23271
mp 1667 23272 4129
mp 23203 4129 23273
* 845 17
= 23275 1
* 599 64
* 606 13847
= 23278 1
= 23278 2601
refl 23277
law 23281
subst 23280 64 127 4129 23282
subst 23279 18104 142 4129 23283
* 1 1018
= 1 23278
* 1 19080
* 5 21182
= 23288 59
refl 23287
law 23290
subst 23289 19080 1018 21185 23291
spec 21054 5 21055
* 1635 5
* 19630 17
= 23295 1460
refl 23294
law 23297
subst 23296 1635 13133 21060 23298
= 1 23295
spec 21067 5 21073
subst 23300 23294 23277 23301 23298
subst 23279 23294 23204 23299 23302
subst 23279 23204 23287 23293 23303
subst 23279 23287 23285 23292 23304
subst 23286 23277 23285 23305 23282
subst 23276 23287 23285 23292 23293
subst 23276 23285 23277 23306 23307
subst 23276 23277 142 23284 23308
mp 23205 23274 23309
intro 23310
mp 23208 23209 23311
intro 23312
mp 23152 4129 23313
= 2601 0
subst 1897 127 0 4129 10055
mul0 599
law 23317
subst 23315 0 127 23316 23318
* 606 142
= 1 23320
refl 18104
law 23322
subst 23321 18104 142 4129 23323
subst 9239 18104 0 23319 23324
mp 1590 4129 23325
intro 23326
mp 1468 8646 23327
intro 23328
intro 23329
mp 23154 23314 23330
intro 23331
mp 23157 23174 23332
intro 23333
mp 23160 23169 23334
intro 23335
mp 23163 23164 23336
intro 23337
mp 23127 23128 23338
intro 23339
intro 23340
mp 1361 4129 4129
intro 23342
intro 23343
mp 22751 4129 23344
intro 23345
dne 23346
mp 1361 23341 23347
intro 23348
mp 1667 4129 4129
intro 23350
intro 23351
mp 22751 4129 23352
intro 23353
dne 23354
mp 1667 23349 23355
intro 23356
mp 22752 23357 4129
mp 23074 4129 23358
intro 23359
gen 23360
mp 22754 4129 23361
intro 23362
dne 23363
intro 23364
mp 22757 4129 4129
intro 23366
intro 23367
mp 22759 4129 23368
intro 23369
dne 23370
mp 22757 23365 23371
intro 23372
mp 22755 4129 4129
intro 23374
intro 23375
mp 22759 4129 23376
intro 23377
dne 23378
mp 22755 23373 23379
intro 23380
mp 22760 4129 4129
intro 23382
intro 23383
mp 22762 4129 23384
intro 23385
dne 23386
mp 22760 23381 23387
intro 23388
mp 1498 4129 4129
intro 23390
intro 23391
mp 22762 4129 23392
intro 23393
dne 23394
mp 1498 23389 23395
intro 23396
mp 22763 4129 4129
intro 23398
intro 23399
mp 22765 4129 23400
intro 23401
dne 23402
mp 22763 23397 23403
intro 23404
mp 1652 4129 4129
intro 23406
intro 23407
mp 22765 4129 23408
intro 23409
dne 23410
mp 1652 23405 23411
intro 23412
mp 22766 23413 4129
mp 23071 4129 23414
intro 23415
gen 23416
mp 22768 4129 23417
intro 23418
dne 23419
mp 23068 4129 23420
intro 23421
gen 23422
mp 22771 23065 23423
intro 23424
dne 23425
mp 22909 4129 23426
intro 23427
gen 23428
mp 1011 4129 23429
intro 23430
dne 23431
mp 22712 4129 23432
intro 23433
mp 1563 22887 23434
intro 23435
dne 23436
mp 22712 4129 23437
intro 23438
mp 206 4129 4129
intro 23440
dne 23441
intro 23442
intro 23443
mp 22842 22875 23444
intro 23445
mp 22845 20534 23446
intro 23447
mp 22848 22853 23448
intro 23449
mp 22851 22852 23450
intro 23451
mp 22820 22821 23452
intro 23453
mp 22712 4129 23454
intro 23455
mp 207 23439 23456
intro 23457
dne 23458
mp 22712 4129 23459
intro 23460
imp 722 3607
imp 1508 23462
spec 13606 17 13607
spec 23463 51 23464
mp 1561 23465 4129
mp 1547 23466 4129
mp 13600 13601 23467
intro 23468
dne 23469
intro 23470
intro 23471
mp 22842 22875 23472
intro 23473
mp 22845 20534 23474
intro 23475
mp 22848 22853 23476
intro 23477
mp 22851 22852 23478
intro 23479
mp 22820 22821 23480
intro 23481
mp 22712 4129 23482
intro 23483
mp 22803 23461 23484
intro 23485
dne 23486
intro 23487
imp 2304 22915
spec 23489 1 4129
imp 136 201
imp 827 23491
spec 15480 5 15481
spec 23492 17 23493
mp 466 23494 4129
= 752 6
imp 23496 89
all 23497
imp 23498 89
imp 23499 136
spec 355 5 4129
spec 23500 17 23501
mp 673 23502 4129
mp 462 23495 23503
mp 510 23490 23504
intro 23505
gen 23506
mp 22774 23488 23507
intro 23508
gen 23509
intro 23510
gen 23511
mp 22783 22802 23512
mp 22745 22780 23513
gen 23514
mp 1998 22742 23515
intro 23516
* 648 17
+ 23518 1
= 23519 163
imp 23520 89
all 23521
imp 23522 89
= 1979 23518
imp 23524 89
all 23525
imp 23526 89
* 650 127
= 1221 23528
imp 23529 89
all 23530
imp 23531 89
+ 23528 1
= 23533 5
imp 23534 89
all 23535
imp 23536 89
= 1221 5
imp 23538 89
all 23539
imp 23540 89
imp 23537 23541
imp 23532 23542
s 8668
+ 23544 1
= 23545 17
imp 23546 89
all 23547
imp 23548 89
= 23545 5
imp 23550 89
all 23551
imp 23552 89
imp 123 23553
imp 23549 23554
all 23555
s 163
spec 140 23557 4129
spec 23556 20295 23558
spec 23543 70 23559
+ 161 51
+ 23561 1
= 23562 23518
imp 23563 89
all 23564
imp 23565 89
= 1979 23561
imp 23567 89
all 23568
imp 23569 89
+ 1219 51
= 1221 23571
imp 23572 89
all 23573
imp 23574 89
+ 23571 1
= 23576 5
imp 23577 89
all 23578
imp 23579 89
imp 23580 23541
imp 23575 23581
+ 163 51
spec 23556 23583 23558
spec 23582 20295 23584
= 23557 23583
= 1978 1
imp 23587 23541
spec 125 23557 4129
spec 23588 23583 23589
+ 51 13857
= 1 23561
= 23561 1
+ 13857 51
+ 2459 1
+ 1 2459
= 23595 23596
spec 15 13857 4129
spec 23597 51 23598
= 23561 3469
spec 14363 5 14364
refl 23583
law 23602
subst 23600 163 13857 23601 23603
subst 23593 23594 23591 23599 23604
subst 23592 23583 23591 23605 23603
s 13857
+ 2459 51
= 1 23608
= 23608 1
+ 13857 0
s 23611
+ 2459 0
s 23613
= 23614 208
add0 13857
law 23616
refl 23612
law 23618
subst 23615 23611 13857 23617 23619
addS 13857 0
law 23621
subst 23610 23612 23607 23620 23622
refl 23594
law 23624
subst 23609 23594 23607 23623 23625
= 1978 208
refl 23557
law 23628
subst 23627 163 13857 23601 23629
subst 23587 23607 23594 23626 23630
subst 23587 23594 23591 23599 23631
subst 23587 23591 23583 23606 23632
mp 23586 23590 23633
mp 23570 23585 23634
+ 161 17
+ 23636 1
= 23637 23518
imp 23638 89
all 23639
imp 23640 89
= 23562 23636
imp 23642 89
all 23643
imp 23644 89
+ 1219 127
= 23576 23646
imp 23647 89
all 23648
imp 23649 89
+ 23646 1
= 23651 5
imp 23652 89
all 23653
imp 23654 89
imp 23655 23580
imp 23650 23656
+ 8668 51
+ 23658 1
= 23659 17
imp 23660 89
all 23661
imp 23662 89
= 23659 5
imp 23664 89
all 23665
imp 23666 89
imp 123 23667
imp 23663 23668
all 23669
+ 163 5
spec 140 23583 4129
spec 23670 23671 23672
spec 23657 20295 23673
= 162 161
imp 23675 89
all 23676
imp 23677 89
+ 1219 1
= 23679 1219
imp 23680 89
all 23681
imp 23682 89
+ 1219 5
= 23576 23684
imp 23685 89
all 23686
imp 23687 89
imp 332 23688
imp 23683 23689
+ 8668 1
= 23691 8668
imp 23692 89
all 23693
imp 23694 89
+ 8668 17
+ 23696 1
= 23697 8669
imp 23698 89
all 23699
imp 23700 89
imp 123 23701
imp 23695 23702
all 23703
= 8675 127
imp 23705 89
all 23706
imp 23707 89
+ 8671 1
= 23709 150
imp 23710 89
all 23711
imp 23712 89
imp 123 23713
imp 23708 23714
all 23715
all 23716
spec 159 163 4129
spec 23717 163 23718
spec 23704 51 23719
spec 23690 5 23720
spec 107 163 4129
mp 23678 23721 23722
mp 328 23723 4129
mp 23645 23674 23724
= 23671 20295
= 23636 1
imp 23727 23655
spec 125 23671 4129
spec 23728 20295 23729
+ 5 13857
= 1 23518
= 23518 1
* 11475 5
* 11445 17
= 23735 1
+ 248 163
+ 15858 161
= 23738 1
+ 5 163
+ 17 161
= 23741 25
refl 23740
law 23743
subst 23742 163 13857 23601 23744
+ 1 161
= 23738 23746
spec 56 5 4129
refl 23737
law 23749
subst 23747 248 5 23748 23750
subst 23739 23740 23731 23745 23751
* 11445 1
+ 55 1509
= 23753 23754
spec 12153 127 12154
spec 23755 5 23756
subst 23736 23737 23731 23752 23757
= 23518 1460
= 648 1
= 1 11435
= 11435 1
= 15371 208
refl 12196
law 23764
subst 23763 12195 127 19785 23765
addS 127 0
law 23767
subst 23762 12196 386 23766 23768
refl 11268
law 23770
subst 23761 11268 386 23769 23771
subst 23760 11268 11475 11499 23772
refl 20295
law 23774
subst 23759 386 11475 23773 23775
subst 23733 23734 23731 23758 23776
subst 23732 20295 23731 23777 23775
+ 13857 5
spec 23597 5 23598
= 23636 42
refl 23671
law 23782
subst 23781 163 13857 23601 23783
subst 23727 23779 23731 23780 23784
subst 23727 23731 20295 23778 23785
mp 23726 23730 23786
mp 23641 23725 23787
mp 23566 23635 23788
mp 23527 23560 23789
= 3330 142
imp 23791 89
all 23792
imp 23793 89
= 23533 2242
imp 23795 89
all 23796
imp 23797 89
imp 136 23798
imp 23794 23799
= 4478 282
imp 23801 89
all 23802
imp 23803 89
* 876 17
+ 23805 1
= 23806 2210
imp 23807 89
all 23808
imp 23809 89
imp 123 23810
imp 23804 23811
all 23812
= 4524 127
imp 23814 89
all 23815
imp 23816 89
+ 15966 1
= 23818 163
imp 23819 89
all 23820
imp 23821 89
imp 123 23822
imp 23817 23823
all 23824
all 23825
spec 172 386 4129
spec 23826 17 23827
spec 23813 5 23828
spec 23800 1 23829
mp 1977 23830 4129
mp 123 23831 4129
mp 23523 23790 23832
intro 23833
intro 23834
intro 23835
gen 23836
gen 23837
gen 23838
gen 23839
mp 1990 23517 23840
intro 23841
imp 2898 3010
imp 23843 89
imp 23844 89
all 23845
imp 2833 22912
imp 23847 2847
imp 23848 89
imp 23849 7793
imp 15942 23850
imp 9108 1701
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 16072
imp 23857 89
imp 23858 89
imp 1432 23859
imp 23860 89
imp 23861 89
imp 9078 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 2553 23867
imp 23868 9136
imp 23869 89
imp 16086 119
imp 23870 23871
all 23872
spec 1816 1 4129
spec 1815 142 23874
spec 23873 127 23875
spec 23851 17 23876
imp 15921 1907
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 23882 3151
imp 23883 89
imp 23884 89
imp 5881 23885
imp 23886 89
imp 23887 89
imp 15906 23888
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
imp 2833 23893
imp 23894 15940
imp 23895 89
imp 2870 18145
imp 23897 89
imp 23898 89
imp 262 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
= 3330 5854
imp 23908 89
all 23909
imp 23910 89
+ 5859 282
= 17 23912
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 23911 23917
imp 23918 89
imp 23919 89
imp 5852 23920
imp 23921 89
imp 23922 89
imp 262 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 5879 2351
imp 23931 23932
= 649 6020
imp 23934 89
all 23935
imp 23936 89
+ 6025 142
= 17 23938
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
imp 23937 23943
imp 23944 89
imp 23945 89
imp 6018 23946
imp 23947 89
imp 23948 89
imp 262 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 6045 119
imp 23957 23958
all 23959
spec 1881 282 4129
spec 23960 5 23961
spec 23933 1 23962
mp 23907 23963 4129
mp 2898 23964 4129
subst 23896 5 1 23965 4129
mp 2946 23877 23966
mp 3009 23967 4129
intro 23968
mp 3009 4129 4129
intro 23970
intro 23971
mp 23843 4129 23972
intro 23973
dne 23974
mp 3009 23969 23975
intro 23976
mp 23843 4129 16569
intro 23978
dne 23979
mp 2898 23977 23980
intro 23981
mp 23844 23982 4129
mp 14541 4129 23983
intro 23984
gen 23985
mp 23846 4129 23986
intro 23987
dne 23988
intro 23989
mp 1933 4129 4129
intro 23991
intro 23992
mp 1935 4129 23993
intro 23994
dne 23995
mp 1933 23990 23996
intro 23997
mp 1896 4129 4129
intro 23999
intro 24000
mp 1935 4129 24001
intro 24002
dne 24003
mp 1896 23998 24004
intro 24005
mp 1936 24006 4129
mp 37 4129 24007
intro 24008
gen 24009
mp 1938 4129 24010
intro 24011
dne 24012
intro 24013
intro 24014
gen 24015
gen 24016
gen 24017
gen 24018
mp 1973 23842 24019
intro 24020
= 649 14089
imp 24022 89
all 24023
imp 24024 89
+ 14094 142
= 17 24026
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
imp 24025 24031
imp 24032 89
imp 24033 89
imp 16609 24034
imp 24035 89
imp 24036 89
imp 262 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 16620 119
imp 24045 24046
all 24047
all 24048
imp 1881 24049
all 24050
all 7340
ind 1881
spec 1829 5 4129
mp 7337 24054 4129
subst 2351 51 1 16601 24055
intro 24056
intro 24057
gen 24058
gen 24059
mp 24052 24053 24060
= 17 391
imp 24062 89
imp 2053 24063
imp 24064 89
imp 24065 89
all 24066
= 5 658
imp 24068 89
imp 1896 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 8902 24074
spec 1865 17 4129
spec 24075 5 24076
mp 24045 24077 4129
= 17 658
imp 24079 89
imp 1896 24080
imp 24081 89
imp 24082 89
all 24083
= 649 8877
imp 24085 89
all 24086
imp 24087 89
+ 8882 142
= 17 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 24088 24094
imp 24095 89
imp 24096 89
imp 8875 24097
imp 24098 89
imp 24099 89
imp 262 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
imp 23081 939
all 24109
all 24110
imp 24111 23100
imp 24112 89
imp 24113 89
imp 262 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
* 650 1
= 5 24123
imp 24124 89
imp 2898 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24122 24130
spec 1865 127 4129
spec 24131 5 24132
mp 24108 24133 4129
* 650 17
= 24135 1
mp 24079 4129 4129
intro 24137
intro 24138
mp 24081 4129 24139
intro 24140
dne 24141
subst 1746 17 658 24142 9467
= 24135 24123
= 649 1379
imp 24145 89
all 24146
imp 24147 89
+ 1384 142
= 17 24149
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
imp 24148 24154
imp 24155 89
imp 24156 89
imp 1885 24157
imp 24158 89
imp 24159 89
imp 262 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
= 3330 2873
imp 24169 89
all 24170
imp 24171 89
+ 2878 282
= 17 24173
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 24172 24178
imp 24179 89
imp 24180 89
imp 2870 24181
imp 24182 89
imp 24183 89
imp 262 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 2898 2351
imp 24192 24193
imp 5879 119
imp 16383 24195
all 24196
spec 24197 5 4129
spec 24194 1 24198
= 127 655
imp 24200 89
imp 24168 24201
mp 24168 4129 4129
intro 24203
intro 24204
mp 24202 4129 24205
intro 24206
dne 24207
mp 24168 24199 24208
mp 24081 4129 24001
intro 24210
dne 24211
mp 1896 24209 24212
refl 655
law 24214
subst 24144 5 1 24213 24215
subst 24136 658 17 24143 24216
mp 24200 4129 4129
intro 24218
intro 24219
mp 24202 4129 24220
intro 24221
dne 24222
subst 7793 655 17 24217 24223
mp 14541 4129 24224
intro 24225
gen 24226
mp 24084 24134 24227
intro 24228
dne 24229
mp 37 4129 24230
intro 24231
gen 24232
mp 24067 24078 24233
intro 24234
dne 24235
intro 24236
intro 24237
gen 24238
gen 24239
intro 24240
gen 24241
mp 24051 24061 24242
mp 1882 24021 24243
intro 24244
imp 24067 89
= 127 658
imp 24247 89
imp 1896 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
s 24135
= 7 24254
imp 24255 89
all 24256
imp 24257 89
* 1 24254
+ 24259 5
= 127 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 24258 24265
imp 24266 89
imp 24267 89
all 24268
= 282 274
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
imp 272 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
all 24279
spec 423 5 4129
spec 24280 1 24281
spec 421 127 24282
= 142 24123
imp 24284 89
imp 2898 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
spec 24288 1 4129
= 142 255
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 253 24296
imp 24297 89
= 599 274
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
imp 272 24303
imp 24304 89
= 599 931
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 930 24310
imp 24311 89
imp 24305 24312
imp 1261 24313
all 24314
all 24315
= 184 1266
imp 24317 89
all 24318
imp 24319 89
+ 1271 17
= 142 24321
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
imp 24320 24326
imp 24327 89
imp 24328 89
imp 24316 24329
imp 24330 89
imp 24331 89
imp 24298 24332
imp 24333 89
imp 24334 89
all 24335
imp 24336 89
spec 1894 17 4129
= 247 22927
imp 24339 89
all 24340
imp 24341 89
* 1 22927
+ 24343 51
= 127 24344
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
imp 24342 24349
imp 24350 89
* 286 142
s 24352
= 926 24353
imp 24354 89
all 24355
imp 24356 89
* 1 24353
+ 24358 924
= 282 24359
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
imp 24357 24364
imp 24365 89
imp 834 24366
imp 1092 24367
all 24368
all 24369
imp 24370 24268
imp 24371 89
imp 24372 89
imp 24351 24373
imp 24374 89
spec 24335 5 4129
mp 24351 4129 4129
= 752 2871
imp 24378 89
all 24379
imp 24380 89
= 7 471
imp 24382 89
all 24383
imp 24384 89
* 1 471
+ 24386 5
= 599 24387
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
imp 24385 24392
imp 24393 89
s 20295
+ 24395 1
s 386
* 24397 282
s 24398
= 24396 24399
imp 24400 89
all 24401
imp 24402 89
* 1 24399
+ 24404 20295
= 599 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 24403 24410
imp 24411 89
imp 24394 24412
imp 24381 24413
* 286 599
s 24415
= 926 24416
imp 24417 89
all 24418
imp 24419 89
* 1 24416
+ 24421 924
= 606 24422
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
imp 24420 24427
imp 24428 89
imp 615 24429
imp 23081 24430
all 24431
spec 24432 5 4129
spec 24414 1 24433
imp 6764 15477
imp 11033 24435
= 649 17
imp 24437 89
all 24438
imp 24439 89
imp 123 11255
imp 24440 24441
all 24442
spec 140 6 4129
spec 24443 599 24444
spec 24436 876 24445
mp 1092 24446 4129
mp 6752 24447 6782
mp 14084 24434 24448
mp 834 24449 4129
intro 24450
intro 24451
gen 24452
gen 24453
mp 24370 4129 24454
mp 24267 24455 4129
intro 24456
mp 24372 24377 24457
intro 24458
mp 24375 24376 24459
intro 24460
mp 24337 24338 24461
intro 24462
mp 1896 4129 24463
+ 1113 1
* 4020 17
s 24466
= 24465 24467
imp 24468 89
all 24469
imp 24470 89
* 1 24467
+ 24472 1112
= 127 24473
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
imp 24471 24478
imp 24479 89
= 649 24467
imp 24481 89
all 24482
imp 24483 89
+ 24472 142
= 127 24485
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 24484 24490
imp 24491 89
* 6816 127
s 24493
= 3330 24494
imp 24495 89
all 24496
imp 24497 89
* 1 24494
+ 24499 282
= 142 24500
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 24498 24505
imp 24506 89
= 7 24494
imp 24508 89
all 24509
imp 24510 89
+ 24499 5
= 142 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24511 24517
imp 24518 89
imp 24519 7793
imp 24507 24520
* 6866 142
s 24522
= 184 24523
imp 24524 89
all 24525
imp 24526 89
* 1 24523
+ 24528 17
= 282 24529
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
imp 24527 24534
imp 24535 89
= 7 24523
imp 24537 89
all 24538
imp 24539 89
+ 24528 5
= 282 24541
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 24540 24546
imp 24547 89
imp 24548 119
imp 24536 24549
all 24550
= 184 471
imp 24552 89
all 24553
imp 24554 89
+ 24386 17
= 599 24556
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
imp 24555 24561
imp 24562 89
imp 24394 119
imp 24563 24564
all 24565
all 24566
= 606 549
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
imp 547 24572
imp 24573 89
= 606 704
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
imp 703 24579
imp 24580 89
imp 24581 119
imp 24574 24582
all 24583
all 24584
all 24585
spec 717 17 4129
spec 24586 5 24587
spec 24567 648 24588
spec 24551 127 24589
spec 24521 658 24590
mp 24492 24591 4129
* 876 127
s 24593
= 7 24594
imp 24595 89
all 24596
imp 24597 89
* 1 24594
+ 24599 5
= 142 24600
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 24598 24605
imp 24606 89
+ 1266 1
= 24608 24494
imp 24609 89
all 24610
imp 24611 89
+ 24499 1265
= 142 24613
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 24612 24618
imp 24619 89
imp 24607 24620
imp 14651 24621
imp 14084 24367
all 24623
spec 24624 142 4129
spec 24622 1 24625
mp 14647 24626 14672
mp 24267 24627 4129
mp 24480 24592 24628
mp 24247 24464 24629
intro 24630
mp 24250 24291 24631
intro 24632
mp 24290 4129 24633
intro 24634
gen 24635
mp 24269 24283 24636
intro 24637
dne 24638
intro 24639
mp 1076 4129 4129
intro 24641
intro 24642
mp 1831 4129 24643
intro 24644
dne 24645
mp 1076 24640 24646
intro 24647
mp 970 4129 4129
intro 24649
intro 24650
mp 1831 4129 24651
intro 24652
dne 24653
mp 970 24648 24654
intro 24655
mp 1832 4129 4129
intro 24657
intro 24658
mp 1834 4129 24659
intro 24660
dne 24661
mp 1832 24656 24662
intro 24663
mp 262 4129 4129
intro 24665
intro 24666
mp 1834 4129 24667
intro 24668
dne 24669
mp 262 24664 24670
intro 24671
mp 1835 24672 4129
mp 24253 4129 24673
intro 24674
gen 24675
mp 1837 4129 24676
intro 24677
dne 24678
mp 24246 4129 24679
intro 24680
gen 24681
mp 1840 4129 24682
intro 24683
dne 24684
intro 24685
gen 24686
gen 24687
mp 1866 24245 24688
intro 24689
= 5 51
= 17 51
= 649 22927
imp 24693 89
all 24694
imp 24695 89
+ 24343 142
= 127 24697
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 24696 24702
imp 24703 89
= 7 22927
imp 24705 89
all 24706
imp 24707 89
+ 24343 5
= 127 24709
imp 24710 89
all 24711
imp 24712 89
imp 24713 89
imp 24708 24714
imp 24715 89
imp 24716 5472
imp 24704 24717
= 184 3948
imp 24719 89
all 24720
imp 24721 89
+ 3953 17
= 142 24723
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
imp 24722 24728
imp 24729 89
= 7 3948
imp 24731 89
all 24732
imp 24733 89
+ 3953 5
= 142 24735
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
imp 24734 24740
imp 24741 89
imp 24742 119
imp 24730 24743
all 24744
= 599 549
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 547 24750
imp 24751 89
= 599 704
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
imp 703 24757
imp 24758 89
imp 24759 119
imp 24752 24760
all 24761
all 24762
all 24763
spec 717 5 4129
spec 24764 1 24765
spec 715 0 24766
spec 24745 17 24767
spec 24718 51 24768
mp 1048 24769 4129
mp 262 24770 4129
intro 24771
mp 1048 4129 4129
intro 24773
intro 24774
mp 1818 4129 24775
intro 24776
dne 24777
mp 1048 24772 24778
intro 24779
mp 942 4129 4129
intro 24781
intro 24782
mp 1818 4129 24783
intro 24784
dne 24785
mp 942 24780 24786
intro 24787
mp 1819 4129 4129
intro 24789
intro 24790
mp 1821 4129 24791
intro 24792
dne 24793
mp 1819 24788 24794
intro 24795
mp 1821 4129 24667
intro 24797
dne 24798
mp 262 24796 24799
intro 24800
mp 1822 24801 4129
mp 24692 4129 24802
intro 24803
gen 24804
mp 1824 4129 24805
intro 24806
dne 24807
mp 24691 4129 24808
intro 24809
gen 24810
mp 1827 4129 24811
intro 24812
dne 24813
intro 24814
gen 24815
mp 1830 24690 24816
intro 24817
mp 1808 4129 4129
intro 24819
intro 24820
mp 1810 4129 24821
intro 24822
dne 24823
mp 1786 24824 4129
subst 3608 1 0 24825 7532
mp 1787 4129 4129
intro 24827
intro 24828
mp 1789 4129 24829
intro 24830
dne 24831
mp 1786 24832 4129
subst 2351 0 1 24826 24833
mp 119 4129 24834
intro 24835
imp 1404 2759
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 2555 1369
imp 1329 24842
imp 24843 89
imp 24841 24844
imp 24845 89
imp 24846 89
imp 2562 24847
imp 24848 89
imp 24849 89
imp 1904 24850
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 1360 2759
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
imp 24860 24844
imp 24861 89
imp 24862 89
imp 3380 24863
imp 24864 89
imp 24865 89
imp 1721 24866
imp 24867 89
imp 24868 89
all 24869
imp 24870 89
imp 24871 2351
imp 24855 24872
imp 3671 12582
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 12588 1679
imp 1633 24879
imp 24880 89
imp 24878 24881
imp 24882 89
imp 24883 89
imp 13109 24884
imp 24885 89
imp 24886 89
imp 3657 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 1667 12582
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24897 24881
imp 24898 89
imp 24899 89
imp 12580 24900
imp 24901 89
imp 24902 89
imp 1652 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 24908 119
imp 24892 24909
all 24910
imp 2632 1701
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 1468 2642
imp 2542 24917
imp 24918 89
imp 24916 24919
imp 24920 89
imp 24921 89
imp 1432 24922
imp 24923 89
imp 24924 89
imp 2618 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
imp 2793 1701
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 24935 24919
imp 24936 89
imp 24937 89
imp 1722 24938
imp 24939 89
imp 24940 89
imp 2779 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
imp 24946 119
imp 24930 24947
all 24948
all 24949
spec 1743 17 4129
spec 24950 127 24951
spec 24911 5 24952
spec 24873 1 24953
mp 1785 4129 4129
intro 24955
intro 24956
mp 1789 4129 24957
intro 24958
dne 24959
mp 1752 24960 4129
mp 1784 24954 24961
mp 1807 4129 4129
intro 24963
intro 24964
mp 1810 4129 24965
intro 24966
dne 24967
mp 1752 24968 4129
mp 1806 24962 24969
mp 119 4129 24970
intro 24971
mp 1786 24836 24972
intro 24973
dne 24974
intro 24975
intro 24976
gen 24977
gen 24978
gen 24979
gen 24980
mp 1817 24818 24981
intro 24982
imp 3671 1669
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 1682
imp 24989 89
imp 24990 89
imp 1754 24991
imp 24992 89
imp 24993 89
imp 3657 24994
imp 24995 89
imp 24996 89
all 24997
imp 1622 23147
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
imp 21779 89
imp 1634 25004
imp 1633 25005
imp 25006 89
imp 25003 25007
imp 25008 89
imp 25009 89
imp 1591 25010
imp 25011 89
imp 25012 89
imp 1589 25013
imp 25014 89
imp 2593 2759
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 25020 2767
imp 25021 89
imp 25022 89
imp 2562 25023
imp 25024 89
imp 25025 89
imp 2561 25026
imp 25027 89
= 142 127
imp 25028 25029
imp 15761 25030
= 3261 606
imp 25032 89
imp 13929 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
= 8706 142
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 12588 25043
imp 7658 25044
imp 25045 89
imp 25038 25046
imp 25047 89
imp 25048 89
imp 13915 25049
imp 25050 89
imp 25051 89
imp 13914 25052
imp 25053 89
imp 12599 20067
imp 25054 25055
all 25056
imp 3870 3935
imp 10251 13161
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
imp 25063 13174
imp 25064 89
imp 25065 89
imp 25058 25066
imp 25067 89
imp 25068 89
imp 10237 25069
imp 25070 89
imp 12662 20083
imp 25071 25072
all 25073
all 25074
spec 22347 127 22371
spec 25075 5 25076
spec 25057 17 25077
spec 25031 1 25078
mp 25015 25079 4129
mp 24996 25080 4129
mp 14541 4129 25081
intro 25082
gen 25083
mp 24998 4129 25084
intro 25085
dne 25086
mp 37 4129 25087
intro 25088
gen 25089
mp 1719 4129 25090
intro 25091
dne 25092
intro 25093
intro 25094
gen 25095
gen 25096
gen 25097
gen 25098
mp 1744 24983 25099
intro 25100
imp 1588 89
= 8 282
imp 25103 89
all 25104
imp 25105 89
imp 25106 7793
imp 15562 25107
spec 229 127 4129
spec 25108 5 25109
imp 1622 2444
all 25111
imp 25112 1410
imp 1410 25112
imp 25114 89
imp 25113 25115
imp 1667 1668
all 25117
imp 2632 2758
all 25119
imp 3531 2826
all 25121
imp 25122 20254
imp 20254 25122
imp 25124 89
imp 25123 25125
imp 25126 89
imp 2642 25127
imp 25120 25128
imp 2555 25129
imp 2542 25130
imp 9175 12581
all 25132
imp 13929 2546
all 25134
= 1584 17
imp 25136 89
all 25137
imp 25138 89
imp 25135 25139
imp 25139 25135
imp 25141 89
imp 25140 25142
imp 25143 89
imp 9118 25144
imp 25133 25145
imp 12588 25146
imp 7658 25147
all 25148
imp 9608 1361
all 25150
imp 10251 584
all 25152
= 2556 17
imp 25154 89
all 25155
imp 25156 89
imp 25153 25157
imp 25157 25153
imp 25159 89
imp 25158 25160
imp 25161 89
imp 7715 25162
imp 25151 25163
imp 1315 25164
imp 3802 25165
all 25166
all 25167
imp 9736 1361
all 25169
imp 7871 584
all 25171
imp 25172 1410
imp 1410 25172
imp 25174 89
imp 25173 25175
imp 25176 89
imp 7882 25177
imp 25170 25178
imp 1315 25179
imp 3853 25180
all 25181
all 25182
all 25183
spec 1423 282 4129
spec 25184 127 25185
spec 25168 142 25186
spec 25149 5 25187
spec 25131 1 25188
= 2556 5
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
imp 25194 20061
spec 646 282 4129
spec 25195 51 25196
mp 25102 25197 4129
mp 1633 25189 25198
mp 1634 25199 4129
imp 2775 25120
imp 12599 25133
all 25202
imp 9608 1499
imp 25204 89
imp 25205 89
all 25206
imp 25207 89
imp 1315 7715
imp 3802 25209
imp 25210 89
imp 25208 25211
imp 25212 89
imp 25213 89
imp 1498 25214
imp 25215 89
imp 25216 89
imp 9594 25217
imp 25218 89
imp 25219 25151
all 25220
all 25221
spec 1530 282 4129
spec 25222 142 25223
spec 25203 5 25224
spec 25201 1 25225
mp 1690 25226 4129
mp 25118 25200 25227
imp 2775 2766
imp 12599 12590
all 25230
imp 25219 25210
all 25232
all 25233
spec 1535 282 4129
spec 25234 142 25235
spec 25231 5 25236
spec 25229 1 25237
mp 1690 25238 4129
mp 1633 25239 25198
mp 1634 25240 4129
mp 1679 25228 25241
mp 25113 4129 4129
intro 25243
intro 25244
mp 25116 25242 25245
intro 25246
dne 25247
imp 22308 25122
imp 9175 2546
all 25250
imp 12599 25251
all 25252
imp 9608 584
all 25254
imp 25219 25255
all 25256
all 25257
spec 1542 282 4129
spec 25258 142 25259
spec 25253 127 25260
spec 25249 17 25261
mp 1651 25262 4129
mp 25112 25248 25263
mp 1410 25110 25264
imp 1667 2444
all 25266
imp 25267 19302
imp 19302 25267
imp 25269 89
imp 25268 25270
imp 1622 1623
all 25272
imp 3531 2758
all 25274
imp 2632 2826
all 25276
imp 25277 20250
imp 20250 25277
imp 25279 89
imp 25278 25280
imp 25281 89
imp 2642 25282
imp 25275 25283
imp 2555 25284
imp 2542 25285
imp 12824 2546
all 25287
imp 25288 1410
imp 1410 25288
imp 25290 89
imp 25289 25291
imp 25292 89
imp 9118 25293
imp 25133 25294
imp 12588 25295
imp 7658 25296
all 25297
imp 7808 584
all 25299
imp 25300 15558
imp 15558 25300
imp 25302 89
imp 25301 25303
imp 25304 89
imp 7715 25305
imp 25151 25306
imp 1315 25307
imp 3802 25308
all 25309
all 25310
spec 25184 5 25185
spec 25311 142 25312
spec 25298 127 25313
spec 25286 17 25314
mp 1633 25315 25198
mp 1634 25316 4129
imp 22308 25275
spec 25203 127 25224
spec 25318 17 25319
mp 1651 25320 4129
mp 25273 25317 25321
imp 22308 2766
spec 25231 127 25236
spec 25323 17 25324
mp 1651 25325 4129
mp 1633 25326 25198
mp 1634 25327 4129
mp 1640 25322 25328
mp 25268 4129 4129
intro 25330
intro 25331
mp 25271 25329 25332
intro 25333
dne 25334
imp 2775 25277
spec 25253 5 25260
spec 25336 1 25337
mp 1690 25338 4129
mp 25267 25335 25339
mp 19302 25265 25340
mp 1691 4129 25341
intro 25342
imp 1667 1552
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 1562 1679
imp 1633 25349
imp 25350 89
imp 25348 25351
imp 25352 89
imp 25353 89
imp 1550 25354
imp 25355 89
imp 25356 89
imp 1652 25357
imp 25358 89
imp 1549 1314
imp 2632 1552
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 1562 2642
imp 2542 25366
imp 25367 89
imp 25365 25368
imp 25369 89
imp 25370 89
imp 25360 25371
imp 25372 89
imp 25373 89
imp 2618 25374
imp 25375 89
imp 25376 1314
imp 9175 1552
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
imp 1562 9118
imp 7658 25383
imp 25384 89
imp 25382 25385
imp 25386 89
imp 25387 89
imp 1550 25388
imp 25389 89
imp 25390 89
imp 9159 25391
imp 25392 89
imp 25393 1496
all 25394
spec 1577 282 4129
spec 25395 5 25396
spec 25377 1 25397
imp 206 1314
= 1460 5
imp 25400 89
imp 2632 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 207 2606
imp 2542 25407
imp 25408 89
imp 25406 25409
imp 25410 89
imp 25411 89
imp 25399 25412
imp 25413 89
imp 25414 89
imp 2618 25415
imp 25416 89
subst 25417 142 0 4129 4129
mp 25359 25398 25418
subst 2003 5 0 25419 5070
imp 1549 1431
imp 19178 89
imp 1622 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 1562 1640
imp 1633 25428
imp 25429 89
imp 25427 25430
imp 25431 89
imp 25432 89
imp 25421 25433
imp 25434 89
imp 25435 89
imp 1589 25436
imp 25437 89
imp 1549 1590
imp 3531 1552
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25444 25368
imp 25445 89
imp 25446 89
imp 25439 25447
imp 25448 89
imp 25449 89
imp 3517 25450
imp 25451 89
imp 25452 1590
spec 25395 127 25396
spec 25453 17 25454
imp 206 1590
= 3261 5
imp 25457 89
imp 3531 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 207 13585
imp 2542 25464
imp 25465 89
imp 25463 25466
imp 25467 89
imp 25468 89
imp 25456 25469
imp 25470 89
imp 25471 89
imp 3517 25472
imp 25473 89
subst 25474 142 0 4129 4129
mp 25438 25455 25475
subst 7793 0 5 25420 25476
mp 1691 4129 25477
intro 25478
mp 1634 25343 25479
intro 25480
dne 25481
mp 1691 4129 25482
intro 25483
imp 2775 2618
imp 12599 9159
all 25486
imp 25219 9594
all 25488
all 25489
spec 1582 282 4129
spec 25490 142 25491
spec 25487 5 25492
spec 25485 1 25493
mp 1690 25494 4129
mp 1588 25495 4129
subst 2003 5 0 25496 5070
imp 22308 3517
spec 25487 127 25492
spec 25498 17 25499
mp 1651 25500 4129
mp 1588 25501 4129
subst 7793 0 5 25497 25502
mp 1691 4129 25503
intro 25504
mp 25102 25484 25505
intro 25506
dne 25507
intro 25508
intro 25509
gen 25510
gen 25511
gen 25512
gen 25513
gen 25514
gen 25515
mp 1699 25101 25516
intro 25517
mp 1495 4129 4129
intro 25519
mp 1516 4129 4129
intro 25521
intro 25522
mp 1518 4129 25523
intro 25524
dne 25525
mp 1516 25520 25526
intro 25527
mp 1504 4129 4129
intro 25529
intro 25530
mp 1518 4129 25531
intro 25532
dne 25533
mp 1504 25528 25534
intro 25535
mp 1519 4129 4129
intro 25537
intro 25538
mp 1521 4129 25539
intro 25540
dne 25541
mp 1519 25536 25542
intro 25543
mp 1521 4129 23392
intro 25545
dne 25546
mp 1498 25544 25547
intro 25548
mp 1522 4129 4129
intro 25550
intro 25551
mp 1524 4129 25552
intro 25553
dne 25554
mp 1522 25549 25555
intro 25556
mp 1497 4129 4129
intro 25558
intro 25559
mp 1524 4129 25560
intro 25561
dne 25562
mp 1497 25557 25563
intro 25564
mp 1525 25565 4129
intro 25566
intro 25567
gen 25568
gen 25569
gen 25570
gen 25571
mp 1583 25518 25572
intro 25573
mp 1549 4129 13665
intro 25575
mp 1565 4129 4129
intro 25577
intro 25578
mp 1567 4129 25579
intro 25580
dne 25581
mp 1565 25576 25582
intro 25583
mp 1557 4129 4129
intro 25585
intro 25586
mp 1567 4129 25587
intro 25588
dne 25589
mp 1557 25584 25590
intro 25591
mp 1568 4129 4129
intro 25593
intro 25594
mp 1570 4129 25595
intro 25596
dne 25597
mp 1568 25592 25598
intro 25599
mp 1550 4129 4129
intro 25601
intro 25602
mp 1570 4129 25603
intro 25604
dne 25605
mp 1550 25600 25606
intro 25607
mp 1571 4129 4129
intro 25609
intro 25610
mp 1573 4129 25611
intro 25612
dne 25613
mp 1571 25608 25614
intro 25615
mp 1548 4129 4129
intro 25617
intro 25618
mp 1573 4129 25619
intro 25620
dne 25621
mp 1548 25616 25622
intro 25623
mp 1574 25624 4129
intro 25625
gen 25626
gen 25627
gen 25628
mp 1578 25574 25629
intro 25630
spec 582 5 4129
imp 1459 1461
imp 1651 25633
imp 3531 2595
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
imp 25639 2609
imp 25640 89
imp 25641 89
imp 13895 25642
imp 25643 89
imp 25644 89
imp 3517 25645
imp 25646 89
imp 1622 1668
imp 25647 25648
all 25649
imp 2793 2758
imp 13132 25651
all 25652
all 25653
imp 7704 1462
imp 25655 89
imp 25656 89
all 25657
imp 25658 89
= 7710 17
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 1468 25664
imp 3802 25665
imp 25666 89
imp 25659 25667
imp 25668 89
imp 25669 89
imp 1432 25670
imp 25671 89
imp 25672 89
imp 7674 25673
imp 25674 89
imp 9175 1361
imp 25675 25676
all 25677
all 25678
all 25679
spec 1490 142 4129
spec 25680 127 25681
spec 25654 17 25682
spec 25650 5 25683
spec 25634 1 25684
mp 1484 25685 4129
mp 1305 25686 4129
mp 1361 25632 25687
intro 25688
intro 25689
gen 25690
intro 25691
gen 25692
gen 25693
gen 25694
gen 25695
mp 1543 25631 25696
intro 25697
mp 1508 4129 4129
mp 1315 25699 4129
intro 25700
mp 1516 25701 25526
intro 25702
mp 1504 25703 25534
intro 25704
mp 1519 25705 25542
intro 25706
mp 1498 25707 25547
intro 25708
mp 1522 25709 25555
intro 25710
mp 1497 25711 25563
intro 25712
mp 1525 25713 4129
intro 25714
intro 25715
intro 25716
gen 25717
gen 25718
gen 25719
gen 25720
mp 1536 25698 25721
intro 25722
intro 25687
gen 25724
intro 25725
gen 25726
gen 25727
gen 25728
gen 25729
mp 1531 25723 25730
intro 25731
= 13847 142
imp 1435 1280
imp 25734 89
imp 25735 89
imp 262 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
imp 1611 24157
imp 25745 89
imp 25746 89
imp 262 25747
imp 25748 89
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
imp 1622 119
imp 25755 25756
imp 3520 18145
imp 25758 89
imp 25759 89
imp 262 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
all 25766
imp 25767 89
imp 3531 119
imp 25768 25769
all 25770
imp 9164 1163
imp 25772 89
imp 25773 89
imp 262 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25779 89
all 25780
imp 25781 89
imp 9175 119
imp 25782 25783
all 25784
all 25785
spec 1179 282 4129
spec 25786 127 25787
spec 25771 1 25788
spec 25757 5 25789
mp 1459 25790 4129
mp 25744 25791 4129
subst 1623 1 5 25792 4129
intro 25793
mp 1461 4129 4129
intro 25795
intro 25796
mp 1463 4129 25797
intro 25798
dne 25799
mp 1461 25794 25800
intro 25801
mp 1459 4129 4129
intro 25803
intro 25804
mp 1463 4129 25805
intro 25806
dne 25807
mp 1459 25802 25808
intro 25809
mp 1464 25810 4129
mp 25733 4129 25811
intro 25812
gen 25813
mp 1466 4129 25814
intro 25815
dne 25816
intro 25817
mp 1475 4129 4129
intro 25819
intro 25820
mp 1477 4129 25821
intro 25822
dne 25823
mp 1475 25818 25824
intro 25825
mp 1467 4129 4129
intro 25827
intro 25828
mp 1477 4129 25829
intro 25830
dne 25831
mp 1467 25826 25832
intro 25833
mp 1478 4129 4129
intro 25835
intro 25836
mp 1480 4129 25837
intro 25838
dne 25839
mp 1478 25834 25840
intro 25841
mp 1432 4129 4129
intro 25843
intro 25844
mp 1480 4129 25845
intro 25846
dne 25847
mp 1432 25842 25848
intro 25849
mp 1481 4129 4129
intro 25851
intro 25852
mp 1483 4129 25853
intro 25854
dne 25855
mp 1481 25850 25856
intro 25857
mp 1430 4129 4129
intro 25859
intro 25860
mp 1483 4129 25861
intro 25862
dne 25863
mp 1430 25858 25864
intro 25865
mp 1484 25866 4129
intro 25867
intro 25868
gen 25869
gen 25870
gen 25871
gen 25872
gen 25873
mp 1491 25732 25874
intro 25875
imp 1360 89
all 25877
imp 770 1608
all 25879
all 25880
imp 25881 864
imp 25882 89
imp 25883 89
imp 262 25884
imp 25885 89
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
imp 25892 89
all 25893
imp 25894 89
spec 922 142 4129
spec 25895 5 25896
imp 2921 89
all 25898
imp 770 2579
all 25900
all 25901
imp 25902 864
imp 25903 89
imp 25904 89
imp 262 25905
imp 25906 89
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
spec 922 282 4129
spec 25916 142 25917
= 21212 282
imp 25919 89
all 25920
imp 25921 89
= 21212 2464
imp 25923 89
all 25924
imp 25925 89
* 21377 1
= 25927 163
imp 25928 89
all 25929
imp 25930 89
imp 25931 9117
imp 1315 25932
* 161 1
= 25934 2242
imp 25935 89
all 25936
imp 25937 89
imp 25938 1008
imp 1468 25939
all 25940
spec 1324 5 4129
spec 25941 599 25942
spec 25933 17 25943
subst 19177 13847 142 4129 19182
subst 9239 13847 0 19180 25945
mp 1590 4129 25946
intro 25947
mp 1913 25944 25948
= 25927 5
imp 25950 89
all 25951
imp 25952 89
subst 25953 142 13847 25945 4129
mp 25926 25949 25954
mp 15749 4129 25955
intro 25956
= 21212 5
imp 25958 89
all 25959
imp 25960 89
= 25927 17
imp 25962 89
all 25963
imp 25964 89
imp 1008 25953
imp 25965 25966
* 21546 1
= 25968 17
imp 25969 89
all 25970
imp 25971 89
= 25968 5
imp 25973 89
all 25974
imp 25975 89
imp 1008 25976
imp 25972 25977
all 25978
spec 1016 1018 4129
spec 25979 1 25980
spec 25967 142 25981
imp 8872 1608
all 25983
all 25984
s 21546
+ 25986 1
= 25987 8877
imp 25988 89
all 25989
imp 25990 89
+ 8882 21546
= 17 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 25991 25997
imp 25998 89
imp 25999 89
imp 25985 26000
imp 26001 89
imp 26002 89
imp 262 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 26010 89
= 649 599
imp 26012 89
all 26013
imp 26014 89
imp 23081 2579
all 26016
all 26017
* 282 1330
s 26019
+ 26020 1
= 26021 23086
imp 26022 89
all 26023
imp 26024 89
+ 23091 26019
= 17 26026
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 26025 26031
imp 26032 89
imp 26033 89
imp 26018 26034
imp 26035 89
imp 26036 89
imp 262 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 15921 25953
imp 26045 26046
imp 14643 26047
= 4478 777
imp 26049 89
all 26050
imp 26051 89
imp 2957 9094
all 26053
all 26054
= 649 2963
imp 26056 89
all 26057
imp 26058 89
+ 2968 142
= 17 26060
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
imp 26059 26065
imp 26066 89
imp 26067 89
imp 26055 26068
imp 26069 89
imp 26070 89
imp 262 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 6015 9094
all 26080
all 26081
imp 26082 6034
imp 26083 89
imp 26084 89
imp 262 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26093 1008
imp 26079 26094
imp 26052 26095
all 26096
imp 9476 7690
all 26098
all 26099
= 649 9481
imp 26101 89
all 26102
imp 26103 89
+ 9486 142
= 17 26105
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 26104 26110
imp 26111 89
imp 26112 89
imp 26100 26113
imp 26114 89
imp 26115 89
imp 262 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
imp 26121 89
all 26122
imp 26123 89
imp 9608 1008
imp 26124 26125
imp 23817 26126
all 26127
all 26128
imp 7912 1280
imp 26130 89
imp 26131 89
imp 262 26132
imp 26133 89
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
all 26138
imp 26139 89
imp 9736 1008
imp 26140 26141
imp 147 26142
all 26143
all 26144
all 26145
spec 1312 599 4129
spec 26146 386 26147
spec 26129 282 26148
spec 26097 1018 26149
spec 26048 1 26150
= 1584 142
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
spec 25195 127 25196
mp 26156 26157 4129
mp 26015 26151 26158
imp 3660 1280
imp 26160 89
imp 26161 89
imp 262 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 26167 89
all 26168
imp 26169 89
= 23212 23086
imp 26171 89
all 26172
imp 26173 89
+ 23091 23210
= 17 26175
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
imp 26174 26180
imp 26181 89
imp 26182 89
imp 26018 26183
imp 26184 89
imp 26185 89
imp 262 26186
imp 26187 89
imp 26188 89
all 26189
imp 26190 89
imp 26191 89
all 26192
imp 26193 89
imp 2593 26194
spec 23269 127 23270
spec 26195 5 26196
mp 26170 26197 4129
mp 26011 26159 26198
mp 2921 26199 4129
mp 25961 25982 26200
imp 15921 2444
spec 26202 1 4129
mp 2921 26203 4129
mp 455 26201 26204
mp 25922 25957 26205
intro 26206
imp 2593 1623
spec 26208 5 4129
mp 26170 26209 4129
mp 25733 26207 26210
mp 89 4129 26211
intro 26212
gen 26213
mp 25899 25918 26214
intro 26215
dne 26216
mp 89 4129 26217
intro 26218
gen 26219
mp 25878 25897 26220
intro 26221
dne 26222
intro 26223
dne 26224
intro 26225
mp 1411 4129 26226
imp 3671 89
all 26228
spec 25916 17 25917
imp 1008 1513
imp 21840 26231
all 26232
spec 1016 5 4129
spec 26233 1 26234
spec 1014 142 26235
imp 2910 18145
imp 26237 89
imp 26238 89
imp 262 26239
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
all 26245
imp 26246 89
= 2556 282
imp 26248 89
all 26249
imp 26250 89
imp 15910 23920
imp 26252 89
imp 26253 89
imp 262 26254
imp 26255 89
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
imp 2593 1012
imp 26262 26263
imp 26251 26264
= 4698 599
imp 26266 89
all 26267
imp 26268 89
imp 26082 23946
imp 26270 89
imp 26271 89
imp 262 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 16040 1008
imp 26280 26281
imp 26269 26282
all 26283
= 6767 127
imp 26285 89
all 26286
imp 26287 89
imp 3818 7690
all 26289
all 26290
= 649 3824
imp 26292 89
all 26293
imp 26294 89
+ 3829 142
= 17 26296
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
imp 26295 26301
imp 26302 89
imp 26303 89
imp 26291 26304
imp 26305 89
imp 26306 89
imp 262 26307
imp 26308 89
imp 26309 89
all 26310
imp 26311 89
imp 26312 89
all 26313
imp 26314 89
imp 26315 26125
imp 26288 26316
all 26317
all 26318
spec 26146 282 26147
spec 26319 127 26320
spec 26284 5 26321
spec 26265 1 26322
mp 26155 26323 4129
mp 26247 26324 4129
mp 3671 26325 4129
mp 1008 26236 26326
spec 453 17 4129
spec 26208 1 4129
mp 3671 26329 4129
mp 1461 26328 26330
intro 26331
mp 455 26327 26332
mp 20684 4129 26333
intro 26334
gen 26335
mp 26229 26230 26336
intro 26337
dne 26338
intro 26339
gen 26340
intro 26341
mp 1412 26227 26342
intro 26343
intro 26344
intro 26345
intro 26346
intro 26347
gen 26348
gen 26349
gen 26350
gen 26351
gen 26352
mp 1424 25876 26353
intro 26354
spec 343 1 4129
= 142 208
imp 26357 89
all 26358
spec 213 127 4129
mp 1468 26360 4129
= 163 17
* 163 208
= 26363 235
* 161 208
* 127 208
= 26365 26366
= 161 127
imp 26367 26368
* 1219 208
= 26370 236
= 1219 5
imp 26371 26372
all 26373
spec 244 163 4129
spec 26374 17 26375
spec 26369 1 26376
= 25934 341
* 161 282
= 26379 1
* 2657 17
= 26381 1
= 1364 14137
spec 66 142 4129
spec 26383 17 26384
subst 26382 161 2459 26385 4129
= 1 26381
* 19006 17
= 26388 1
* 142 2454
= 26390 1
* 13857 142
spec 18321 142 18322
= 26379 14137
refl 19233
law 26395
subst 26394 163 13857 23601 26396
= 1 26379
* 142 70
= 25934 26399
spec 18308 5 18309
spec 26400 142 26401
subst 26398 19233 19224 26402 26396
subst 26391 19233 26392 26397 26403
subst 26391 26392 18260 26393 26404
* 142 19071
= 26406 1509
spec 26383 5 26384
refl 19247
law 26409
subst 26407 2242 13851 26408 26410
* 19006 1
* 142 1364
= 26412 26413
spec 18308 142 18309
spec 26414 5 26415
subst 26389 19247 19224 26411 26416
subst 26389 19224 18260 26405 26417
= 26381 1460
spec 26383 127 26384
refl 19207
law 26421
subst 26419 2336 12769 26420 26422
subst 26382 19221 18260 26418 26423
subst 26387 19207 18260 26424 26422
subst 26380 26392 18260 26393 26397
subst 26380 18260 19207 26425 26426
subst 26380 19207 2459 26386 26427
subst 26378 142 208 4129 26428
mp 26364 26377 26429
mp 26362 4129 26430
intro 26431
gen 26432
mp 26359 26361 26433
intro 26434
dne 26435
mp 1005 26356 26436
intro 26437
mp 345 4129 26438
intro 26439
gen 26440
mp 1319 4129 26441
intro 26442
dne 26443
intro 26444
intro 26445
gen 26446
gen 26447
gen 26448
mp 1325 26355 26449
intro 26450
spec 25916 1 25917
imp 4000 89
imp 1611 26453
imp 26454 89
imp 26455 89
imp 262 26456
imp 26457 89
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
all 26462
imp 26463 89
= 18106 1379
imp 26465 89
all 26466
imp 26467 89
+ 1384 18104
= 17 26469
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
imp 26468 26474
imp 26475 89
imp 26476 89
imp 1611 26477
imp 26478 89
imp 26479 89
imp 262 26480
imp 26481 89
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
s 23320
+ 26489 1
= 26490 2873
imp 26491 89
all 26492
imp 26493 89
+ 2878 23320
= 17 26495
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
imp 26494 26500
imp 26501 89
imp 26502 89
imp 3520 26503
imp 26504 89
imp 26505 89
imp 262 26506
imp 26507 89
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
all 26512
imp 26513 89
imp 3531 21795
imp 26514 26515
imp 13918 16372
imp 26517 89
imp 26518 89
imp 262 26519
imp 26520 89
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
imp 13929 119
imp 26527 26528
all 26529
imp 9597 1163
imp 26531 89
imp 26532 89
imp 262 26533
imp 26534 89
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
all 26539
imp 26540 89
imp 9608 119
imp 26541 26542
all 26543
all 26544
spec 1179 599 4129
spec 26545 142 26546
spec 26530 341 26547
spec 26516 17 26548
imp 598 2579
all 26550
all 26551
= 26490 24395
imp 26553 89
all 26554
imp 26555 89
* 1 24395
+ 26557 23320
= 17 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26556 26563
imp 26564 89
imp 26565 89
imp 26552 26566
imp 26567 89
imp 26568 89
imp 262 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
+ 1592 606
= 184 26578
imp 26579 89
all 26580
imp 26581 89
imp 26582 2579
all 26583
all 26584
s 21020
+ 26586 1
+ 810 282
s 26588
* 26589 5
s 26590
= 26587 26591
imp 26592 89
all 26593
imp 26594 89
* 1 26591
+ 26596 21020
= 17 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26595 26602
imp 26603 89
imp 26604 89
imp 26585 26605
imp 26606 89
imp 26607 89
imp 262 26608
imp 26609 89
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
imp 2793 26616
imp 13783 9094
all 26618
all 26619
s 20094
+ 26621 1
= 26622 13790
imp 26623 89
all 26624
imp 26625 89
+ 13795 20094
= 17 26627
imp 26628 89
all 26629
imp 26630 89
imp 26631 89
imp 26626 26632
imp 26633 89
imp 26634 89
imp 26620 26635
imp 26636 89
imp 26637 89
imp 262 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 26643 89
all 26644
imp 26645 89
imp 13196 26646
all 26647
= 4478 2873
imp 26649 89
all 26650
imp 26651 89
+ 2878 599
= 17 26653
imp 26654 89
all 26655
imp 26656 89
imp 26657 89
imp 26652 26658
imp 26659 89
imp 26660 89
imp 2910 26661
imp 26662 89
imp 26663 89
imp 262 26664
imp 26665 89
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
all 26670
imp 26671 89
imp 18161 7690
all 26673
all 26674
imp 26675 18182
imp 26676 89
imp 26677 89
imp 262 26678
imp 26679 89
imp 26680 89
all 26681
imp 26682 89
imp 26683 89
all 26684
imp 26685 89
imp 13276 26686
all 26687
all 26688
imp 15921 26689
spec 13838 282 13839
spec 26690 127 26691
mp 26672 26692 4129
spec 26648 5 26693
spec 26617 1 26694
mp 25892 26695 4129
subst 26577 562 142 4129 26696
mp 26488 26549 26697
mp 26464 26698 4129
= 341 341
= 1509 2242
imp 26701 89
spec 26702 1 4129
mp 26700 26703 19134
intro 26704
subst 1368 341 17 26699 26705
mp 2268 4129 26706
intro 26707
gen 26708
mp 25894 26452 26709
intro 26710
dne 26711
mp 345 4129 26712
intro 26713
gen 26714
mp 146 4129 26715
intro 26716
dne 26717
intro 26718
intro 26719
intro 26720
gen 26721
gen 26722
gen 26723
gen 26724
gen 26725
mp 1313 26451 26726
intro 26727
+ 777 876
= 184 26729
imp 26730 89
all 26731
imp 26732 89
imp 26733 1196
all 26734
all 26735
+ 599 648
s 26737
* 26738 5
s 26739
= 1221 26740
imp 26741 89
all 26742
imp 26743 89
* 1 26740
+ 26745 1219
= 17 26746
imp 26747 89
all 26748
imp 26749 89
imp 26750 89
imp 26744 26751
imp 26752 89
imp 26753 89
imp 26736 26754
imp 26755 89
imp 26756 89
imp 262 26757
imp 26758 89
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
all 26763
imp 26764 89
imp 14136 26765
all 26766
imp 1252 26767
all 26768
= 184 12167
imp 26770 89
all 26771
imp 26772 89
imp 26773 1108
all 26774
all 26775
* 10112 5
s 26777
= 13714 26778
imp 26779 89
all 26780
imp 26781 89
* 1 26778
+ 26783 2336
= 17 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 26782 26789
imp 26790 89
imp 26791 89
imp 26776 26792
imp 26793 89
imp 26794 89
imp 262 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
all 26801
imp 26802 89
imp 22833 26803
all 26804
ind 1252
+ 777 0
= 184 26807
imp 26808 89
all 26809
imp 26810 89
imp 26811 1196
all 26812
all 26813
* 10114 5
s 26815
= 752 26816
imp 26817 89
all 26818
imp 26819 89
* 1 26816
+ 26821 127
= 17 26822
imp 26823 89
all 26824
imp 26825 89
imp 26826 89
imp 26820 26827
imp 26828 89
imp 26829 89
imp 26814 26830
imp 26831 89
imp 26832 89
imp 262 26833
imp 26834 89
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
= 1 69
imp 15688 1061
spec 1063 127 4129
spec 26843 1 26844
mp 22833 26845 4129
subst 3608 1 51 26846 7532
spec 53 5 4129
subst 19340 51 1 26847 26848
refl 59
law 26850
subst 26842 59 5 26849 26851
imp 598 1196
all 26853
all 26854
= 3330 24395
imp 26856 89
all 26857
imp 26858 89
+ 26557 282
= 17 26860
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
imp 26859 26865
imp 26866 89
imp 26867 89
imp 26855 26868
imp 26869 89
imp 26870 89
imp 262 26871
imp 26872 89
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
all 26877
imp 26878 89
= 1 12195
refl 12193
law 26881
subst 26880 12193 17 12199 26882
subst 26879 17 12193 26883 4129
subst 26841 5 59 26852 26884
intro 26885
gen 26886
mp 26805 26806 26887
imp 14084 1346
all 26889
all 26890
imp 26891 14103
imp 26892 89
imp 26893 89
imp 262 26894
imp 26895 89
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
all 26900
imp 26901 89
= 5 13133
imp 26903 89
imp 3671 26904
imp 26905 89
imp 26906 89
all 26907
imp 26908 89
imp 26902 26909
imp 880 1608
all 26911
all 26912
imp 26913 1077
imp 26914 89
imp 26915 89
imp 262 26916
imp 26917 89
imp 26918 89
all 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
= 5 12007
imp 26925 89
imp 2793 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26924 26931
all 26932
spec 1149 142 4129
spec 26933 5 26934
spec 26910 1 26935
mp 14136 26936 4129
+ 810 1377
= 184 26938
imp 26939 89
all 26940
imp 26941 89
imp 26942 1346
all 26943
all 26944
+ 606 650
s 26946
* 26947 5
s 26948
= 23545 26949
imp 26950 89
all 26951
imp 26952 89
* 1 26949
+ 26954 8668
= 17 26955
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
imp 26953 26960
imp 26961 89
imp 26962 89
imp 26945 26963
imp 26964 89
imp 26965 89
imp 262 26966
imp 26967 89
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
+ 1330 2871
= 184 26975
imp 26976 89
all 26977
imp 26978 89
imp 26979 1608
all 26980
all 26981
s 26729
* 26983 5
s 26984
= 752 26985
imp 26986 89
all 26987
imp 26988 89
* 1 26985
+ 26990 127
= 17 26991
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
imp 26989 26996
imp 26997 89
imp 26998 89
imp 26982 26999
imp 27000 89
imp 27001 89
imp 262 27002
imp 27003 89
imp 27004 89
all 27005
imp 27006 89
imp 27007 89
all 27008
imp 27009 89
* 341 282
* 2242 599
= 27012 1
* 127 14137
* 142 1018
= 27015 1509
subst 2003 5 14137 4129 5070
refl 27014
law 27018
subst 27016 14137 5 27017 27019
* 1 884
= 1 27015
= 27015 1
* 1139 282
spec 18291 282 18292
= 27012 13133
refl 27011
law 27027
subst 27026 341 1139 18297 27028
= 1 27012
spec 18304 282 18310
subst 27030 27011 27014 27031 27028
subst 27023 27011 27024 27029 27032
subst 27023 27024 27021 27025 27033
subst 27022 27014 27021 27034 27019
subst 27013 27024 27021 27025 27029
subst 27013 27021 27014 27035 27036
subst 27013 27014 163 27020 27037
imp 598 1608
all 27039
all 27040
* 23320 810
s 27042
+ 27043 1
= 27044 24395
imp 27045 89
all 27046
imp 27047 89
+ 26557 27042
= 17 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27048 27054
imp 27055 89
imp 27056 89
imp 27041 27057
imp 27058 89
imp 27059 89
imp 262 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 27065 89
all 27066
imp 27067 89
s 148
+ 142 183
s 15900
= 27071 1
+ 51 7791
+ 282 386
= 1 27074
= 27074 1
+ 142 12023
+ 282 11475
= 27078 1
+ 51 148
+ 51 15900
= 27081 319
refl 27080
law 27083
subst 27082 148 7791 15902 27084
spec 11487 17 11493
subst 27079 27080 27073 27085 27086
= 27074 1425
refl 27070
law 27089
subst 27088 183 12023 12209 27090
subst 27076 27077 27073 27087 27091
subst 27075 27070 27073 27092 27090
+ 7791 51
+ 5793 51
= 27095 1
+ 17 11445
spec 12225 142 12231
+ 17 11435
+ 127 10106
= 27100 128
refl 27099
law 27102
subst 27101 11435 11445 11457 27103
+ 5793 1
+ 127 1425
= 27105 27106
spec 12280 142 12281
spec 27107 51 27108
subst 27096 27099 27097 27104 27109
subst 27096 27097 27073 27098 27110
s 7791
= 1 27095
+ 7791 0
s 27114
+ 5793 0
s 27116
= 27117 208
add0 7791
law 27119
refl 27115
law 27121
subst 27118 27114 7791 27120 27122
addS 7791 0
law 27124
subst 27096 27115 27112 27123 27125
refl 27094
law 27127
subst 27113 27094 27112 27126 27128
= 27071 208
refl 27069
law 27131
subst 27130 148 7791 15902 27132
subst 27072 27112 27094 27129 27133
subst 27072 27094 27073 27111 27134
subst 27072 27073 27070 27093 27135
imp 3268 1346
all 27137
all 27138
= 18106 3275
imp 27140 89
all 27141
imp 27142 89
+ 3280 18104
= 17 27144
imp 27145 89
all 27146
imp 27147 89
imp 27148 89
imp 27143 27149
imp 27150 89
imp 27151 89
imp 27139 27152
imp 27153 89
imp 27154 89
imp 262 27155
imp 27156 89
imp 27157 89
all 27158
imp 27159 89
imp 27160 89
all 27161
imp 27162 89
imp 13541 1608
all 27164
all 27165
imp 27166 13561
imp 27167 89
imp 27168 89
imp 262 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
s 13537
= 184 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 1608
all 27183
all 27184
s 13545
* 27186 5
s 27187
= 23179 27188
imp 27189 89
all 27190
imp 27191 89
* 1 27188
+ 27193 21508
= 17 27194
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
imp 27192 27199
imp 27200 89
imp 27201 89
imp 27185 27202
imp 27203 89
imp 27204 89
imp 262 27205
imp 27206 89
imp 27207 89
all 27208
imp 27209 89
imp 27210 89
all 27211
imp 27212 89
imp 27177 27213
imp 880 2579
all 27215
all 27216
= 23212 889
imp 27218 89
all 27219
imp 27220 89
+ 894 23210
= 17 27222
imp 27223 89
all 27224
imp 27225 89
imp 27226 89
imp 27221 27227
imp 27228 89
imp 27229 89
imp 27217 27230
imp 27231 89
imp 27232 89
imp 262 27233
imp 27234 89
imp 27235 89
all 27236
imp 27237 89
imp 27238 89
all 27239
imp 27240 89
imp 25913 27241
all 27242
spec 917 282 4129
spec 27243 148 27244
spec 27214 341 27245
= 26587 13547
imp 27247 89
all 27248
imp 27249 89
+ 13552 21020
= 17 27251
imp 27252 89
all 27253
imp 27254 89
imp 27255 89
imp 27250 27256
imp 27257 89
imp 27258 89
imp 27166 27259
imp 27260 89
imp 27261 89
imp 262 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 3671 27270
spec 27271 1 4129
mp 1360 27272 4129
mp 27163 27246 27273
subst 27068 27069 27070 27136 27274
subst 27010 27011 163 27038 27275
intro 27276
mp 14138 4129 4129
intro 27278
intro 27279
mp 14140 4129 27280
intro 27281
dne 27282
mp 14138 27277 27283
intro 27284
mp 1360 4129 4129
intro 27286
intro 27287
mp 14140 4129 27288
intro 27289
dne 27290
mp 1360 27285 27291
intro 27292
mp 14141 27293 4129
mp 26974 4129 27294
intro 27295
gen 27296
mp 14143 26937 27297
intro 27298
dne 27299
intro 27300
gen 27301
intro 27302
gen 27303
mp 26769 26888 27304
intro 27305
gen 27306
gen 27307
gen 27308
mp 1257 26728 27309
intro 27310
imp 14087 24034
imp 27312 89
imp 27313 89
imp 262 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
all 27320
imp 27321 89
imp 14114 119
imp 27322 27323
all 27324
all 27325
imp 1178 27326
all 27327
imp 14059 7326
imp 27329 89
imp 27330 89
imp 262 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
all 27337
imp 27338 89
imp 14070 119
imp 27339 27340
all 27341
all 27342
ind 1178
imp 22833 1061
spec 1063 17 4129
spec 27345 1 27346
mp 14070 27347 4129
subst 3608 1 51 27348 7532
spec 27345 5 27346
mp 27339 27350 4129
subst 2351 51 1 27349 27351
intro 27352
intro 27353
gen 27354
gen 27355
mp 27343 27344 27356
= 17 3261
imp 27358 89
imp 1765 27359
imp 27360 89
imp 27361 89
all 27362
imp 8872 1196
all 27364
all 27365
imp 27366 8891
imp 27367 89
imp 27368 89
imp 262 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
all 27375
imp 27376 89
imp 1404 14139
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
imp 27377 27382
imp 880 1346
all 27384
all 27385
imp 27386 1077
imp 27387 89
imp 27388 89
imp 262 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
imp 1667 26904
imp 27398 89
imp 27399 89
all 27400
imp 27401 89
imp 27397 27402
all 27403
spec 1149 127 4129
spec 27404 17 27405
spec 27383 5 27406
mp 27322 27407 4129
= 17 14137
imp 27409 89
imp 1404 27410
imp 27411 89
imp 27412 89
all 27413
imp 27366 24097
imp 27415 89
imp 27416 89
imp 262 27417
imp 27418 89
imp 27419 89
all 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
imp 23081 1346
all 27426
all 27427
imp 27428 23100
imp 27429 89
imp 27430 89
imp 262 27431
imp 27432 89
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
all 27437
imp 27438 89
imp 2921 26904
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27439 27444
spec 26933 127 26934
spec 27445 5 27446
mp 27425 27447 4129
= 12015 1
mp 27409 4129 4129
intro 27450
intro 27451
mp 27411 4129 27452
intro 27453
dne 27454
subst 1746 17 14137 27455 9467
= 12015 13133
imp 1376 24157
imp 27458 89
imp 27459 89
imp 262 27460
imp 27461 89
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
imp 2910 24181
imp 27469 89
imp 27470 89
imp 262 27471
imp 27472 89
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 2921 2351
imp 27479 27480
imp 15910 16372
imp 27482 89
imp 27483 89
imp 262 27484
imp 27485 89
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
all 27490
imp 27491 89
imp 15921 119
imp 27492 27493
all 27494
spec 27495 5 4129
spec 27481 1 27496
= 127 283
imp 27498 89
imp 27468 27499
mp 27468 4129 4129
intro 27501
intro 27502
mp 27500 4129 27503
intro 27504
dne 27505
mp 27468 27497 27506
mp 1404 4129 4129
intro 27508
intro 27509
mp 27411 4129 27510
intro 27511
dne 27512
mp 1404 27507 27513
subst 27457 5 1 27514 13674
subst 27449 14137 17 27456 27515
mp 27498 4129 4129
intro 27517
intro 27518
mp 27500 4129 27519
intro 27520
dne 27521
subst 7793 283 17 27516 27522
mp 14541 4129 27523
intro 27524
gen 27525
mp 27414 27448 27526
intro 27527
dne 27528
mp 37 4129 27529
intro 27530
gen 27531
mp 27363 27408 27532
intro 27533
dne 27534
intro 27535
intro 27536
gen 27537
gen 27538
intro 27539
gen 27540
mp 27328 27357 27541
gen 27542
mp 1180 27311 27543
intro 27544
imp 27363 89
= 127 14137
imp 27547 89
imp 1404 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
= 142 13133
imp 27554 89
imp 2921 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
spec 27558 1 4129
= 599 1188
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
imp 1187 27566
imp 27567 89
imp 24305 27568
imp 1261 27569
all 27570
all 27571
imp 27572 24329
imp 27573 89
imp 27574 89
imp 24298 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
spec 1402 17 4129
= 1095 24353
imp 27582 89
all 27583
imp 27584 89
+ 24358 1093
= 282 27586
imp 27587 89
all 27588
imp 27589 89
imp 27590 89
imp 27585 27591
imp 27592 89
imp 834 27593
imp 1092 27594
all 27595
all 27596
imp 27597 24268
imp 27598 89
imp 27599 89
imp 24351 27600
imp 27601 89
spec 27578 5 4129
= 1183 24399
imp 27604 89
all 27605
imp 27606 89
+ 24404 1181
= 599 27608
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
imp 27607 27613
imp 27614 89
imp 24394 27615
imp 24381 27616
= 1333 24416
imp 27618 89
all 27619
imp 27620 89
+ 24421 1331
= 606 27622
imp 27623 89
all 27624
imp 27625 89
imp 27626 89
imp 27621 27627
imp 27628 89
imp 615 27629
imp 23081 27630
all 27631
spec 27632 5 4129
spec 27617 1 27633
mp 14084 27634 24448
mp 834 27635 4129
intro 27636
intro 27637
gen 27638
gen 27639
mp 27597 4129 27640
mp 24267 27641 4129
intro 27642
mp 27599 24377 27643
intro 27644
mp 27602 27603 27645
intro 27646
mp 27580 27581 27647
intro 27648
mp 1404 4129 27649
= 1020 24467
imp 27651 89
all 27652
imp 27653 89
+ 24472 1018
= 127 27655
imp 27656 89
all 27657
imp 27658 89
imp 27659 89
imp 27654 27660
imp 27661 89
spec 24521 14137 24590
mp 24492 27663 4129
= 847 24494
imp 27665 89
all 27666
imp 27667 89
+ 24499 845
= 142 27669
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 27668 27674
imp 27675 89
imp 24607 27676
imp 14651 27677
imp 14084 27594
all 27679
spec 27680 142 4129
spec 27678 1 27681
mp 14647 27682 14672
mp 24267 27683 4129
mp 27662 27664 27684
mp 27547 27650 27685
intro 27686
mp 27550 27561 27687
intro 27688
mp 27560 4129 27689
intro 27690
gen 27691
mp 24269 24283 27692
intro 27693
dne 27694
intro 27695
mp 1078 4129 24643
intro 27697
dne 27698
mp 1076 27696 27699
intro 27700
mp 883 4129 4129
intro 27702
intro 27703
mp 1078 4129 27704
intro 27705
dne 27706
mp 883 27701 27707
intro 27708
mp 1079 4129 4129
intro 27710
intro 27711
mp 1081 4129 27712
intro 27713
dne 27714
mp 1079 27709 27715
intro 27716
mp 1081 4129 24667
intro 27718
dne 27719
mp 262 27717 27720
intro 27721
mp 1082 27722 4129
mp 27553 4129 27723
intro 27724
gen 27725
mp 1084 4129 27726
intro 27727
dne 27728
mp 27546 4129 27729
intro 27730
gen 27731
mp 1087 4129 27732
intro 27733
dne 27734
intro 27735
gen 27736
gen 27737
gen 27738
mp 1150 27545 27739
intro 27740
mp 1050 4129 24775
intro 27742
dne 27743
mp 1048 24772 27744
intro 27745
mp 1036 4129 4129
intro 27747
intro 27748
mp 1050 4129 27749
intro 27750
dne 27751
mp 1036 27746 27752
intro 27753
mp 1051 4129 4129
intro 27755
intro 27756
mp 1053 4129 27757
intro 27758
dne 27759
mp 1051 27754 27760
intro 27761
mp 1053 4129 24667
intro 27763
dne 27764
mp 262 27762 27765
intro 27766
mp 1054 27767 4129
mp 24692 4129 27768
intro 27769
gen 27770
mp 1056 4129 27771
intro 27772
dne 27773
mp 24691 4129 27774
intro 27775
gen 27776
mp 1059 4129 27777
intro 27778
dne 27779
intro 27780
gen 27781
gen 27782
mp 1064 27741 27783
intro 27784
= 18303 17
spec 21863 59 4129
* 282 69
= 27788 1
* 19071 5
= 27790 1
= 27790 64
refl 18302
law 27793
subst 27792 2242 127 4129 27794
subst 27791 341 17 4129 27795
= 1 27790
* 282 70
= 19072 27798
* 19080 1
* 599 59
= 27800 27801
all 27802
spec 86 142 4129
spec 27803 5 27804
spec 27799 1 27805
subst 27797 18302 18303 27806 27794
subst 27789 18302 17 27796 27807
mp 27786 27787 27808
intro 27809
mp 21865 4129 27810
intro 27811
gen 27812
mp 344 4129 27813
intro 27814
dne 27815
mp 21840 4129 27816
intro 27817
gen 27818
mp 344 4129 27819
intro 27820
dne 27821
intro 27822
intro 27823
gen 27824
gen 27825
gen 27826
mp 1017 27785 27827
intro 27828
imp 1841 89
all 27830
imp 27831 89
imp 1003 27832
all 27833
imp 1828 89
all 27835
imp 27836 89
ind 1003
spec 27835 51 4129
mp 953 27839 4129
intro 27840
mp 27837 27838 27841
imp 16620 89
all 27843
imp 27844 89
spec 27843 58 4129
s 23528
+ 27847 1
= 27848 14089
imp 27849 89
all 27850
imp 27851 89
+ 14094 23528
= 17 27853
imp 27854 89
all 27855
imp 27856 89
imp 27857 89
imp 27852 27858
imp 27859 89
imp 27860 89
imp 16609 27861
imp 27862 89
imp 27863 89
imp 262 27864
imp 27865 89
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
imp 1855 27872
spec 999 5 4129
spec 27873 1 27874
mp 967 27875 4129
mp 997 27846 27876
intro 27877
mp 27845 4129 27878
intro 27879
gen 27880
mp 1002 4129 27881
intro 27882
dne 27883
intro 27884
gen 27885
mp 27834 27842 27886
mp 1004 27829 27887
intro 27888
* 650 142
s 27890
+ 27891 1
= 27892 14089
imp 27893 89
all 27894
imp 27895 89
+ 14094 27890
= 17 27897
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
imp 27896 27902
imp 27903 89
imp 27904 89
imp 16609 27905
imp 27906 89
imp 27907 89
imp 262 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 27913 89
all 27914
imp 27915 89
* 876 282
s 27917
+ 27918 1
= 27919 8877
imp 27920 89
all 27921
imp 27922 89
+ 8882 27917
= 17 27924
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
imp 27923 27929
imp 27930 89
imp 27931 89
imp 8875 27932
imp 27933 89
imp 27934 89
imp 262 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
= 7 468
imp 27944 89
all 27945
imp 27946 89
* 1 468
+ 27948 5
= 599 27949
imp 27950 89
all 27951
imp 27952 89
imp 27953 89
imp 27947 27954
imp 27955 89
imp 27956 281
imp 8872 27957
all 27958
all 27959
imp 27960 89
imp 27931 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
all 27967
imp 615 281
imp 23081 27969
all 27970
all 27971
imp 27972 89
imp 23099 27973
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
imp 27978 89
all 27979
imp 27980 89
* 386 17
= 810 779
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
imp 776 27987
imp 27988 89
imp 27989 281
imp 770 27990
all 27991
all 27992
imp 27993 89
imp 766 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
all 28002
all 28003
spec 802 5 4129
spec 28004 1 28005
spec 800 386 28006
spec 27981 27982 28007
* 1377 599
s 28009
+ 28010 1
= 28011 23086
imp 28012 89
all 28013
imp 28014 89
+ 23091 28009
= 17 28016
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
imp 28015 28021
imp 28022 89
imp 28023 89
imp 24111 28024
imp 28025 89
imp 28026 89
imp 262 28027
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
* 2871 606
s 28036
+ 28037 1
= 28038 2963
imp 28039 89
all 28040
imp 28041 89
+ 2968 28036
= 17 28043
imp 28044 89
all 28045
imp 28046 89
imp 28047 89
imp 28042 28048
imp 28049 89
imp 28050 89
imp 2960 28051
imp 28052 89
imp 28053 89
imp 262 28054
imp 28055 89
imp 28056 89
all 28057
imp 28058 89
imp 28059 89
all 28060
imp 28061 89
= 127 255
imp 28063 89
all 28064
imp 28065 89
imp 28066 89
imp 253 28067
imp 28068 89
= 282 931
imp 28070 89
all 28071
imp 28072 89
imp 28073 89
imp 930 28074
imp 28075 89
imp 24276 28076
imp 23081 28077
all 28078
all 28079
= 127 28016
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
imp 28015 28085
imp 28086 89
imp 28087 89
imp 28080 28088
imp 28089 89
imp 28090 89
imp 28069 28091
imp 28092 89
imp 28093 89
all 28094
imp 28095 89
spec 28060 5 4129
spec 28094 1 4129
= 247 3948
imp 28099 89
all 28100
imp 28101 89
+ 3953 51
= 142 28103
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
imp 28102 28108
imp 28109 89
= 319 876
imp 28111 89
all 28112
imp 28113 89
= 7 4913
imp 28115 89
all 28116
imp 28117 89
+ 4918 5
= 282 28119
imp 28120 89
all 28121
imp 28122 89
imp 28123 89
imp 28118 28124
imp 28125 89
imp 28126 24716
imp 11399 28127
spec 27959 0 4129
spec 28128 51 28129
spec 323 282 4129
mp 28114 28130 28131
mp 28110 28132 4129
mp 262 4129 28133
= 5 606
imp 28135 89
* 286 282
s 28137
= 926 28138
imp 28139 89
all 28140
imp 28141 89
* 1 28138
+ 28143 924
= 599 28144
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
imp 28142 28149
imp 28150 89
+ 286 1
= 28152 2871
imp 28153 89
all 28154
imp 28155 89
+ 24397 1
= 28157 3479
imp 28158 89
all 28159
imp 28160 89
* 24397 599
s 28162
= 7 28163
imp 28164 89
all 28165
imp 28166 89
* 1 28163
+ 28168 5
= 606 28169
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
imp 28167 28174
imp 28175 89
* 24397 142
s 28177
= 7 28178
imp 28179 89
all 28180
imp 28181 89
* 1 28178
+ 28183 5
= 282 28184
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
imp 28182 28189
imp 28190 89
imp 28176 28191
imp 28161 28192
imp 786 27956
imp 2957 28194
all 28195
spec 28196 6 4129
spec 28193 58 28197
= 28157 6
imp 28199 89
all 28200
imp 28201 89
imp 15477 28202
spec 190 6 4129
spec 28203 606 28204
mp 1261 28205 4129
mp 28156 28198 28206
* 386 599
s 28208
= 7 28209
imp 28210 89
all 28211
imp 28212 89
* 1 28209
+ 28214 5
= 606 28215
imp 28216 89
all 28217
imp 28218 89
imp 28219 89
imp 28213 28220
imp 28221 89
= 24396 28163
imp 28223 89
all 28224
imp 28225 89
+ 28168 20295
= 606 28227
imp 28228 89
all 28229
imp 28230 89
imp 28231 89
imp 28226 28232
imp 28233 89
imp 28222 28234
imp 20093 28235
* 286 606
s 28237
= 926 28238
imp 28239 89
all 28240
imp 28241 89
* 1 28238
+ 28243 924
= 777 28244
imp 28245 89
all 28246
imp 28247 89
imp 28248 89
imp 28242 28249
imp 28250 89
imp 786 28251
imp 2867 28252
all 28253
spec 28254 5 4129
spec 28236 1 28255
mp 1261 28256 4129
all 28196
imp 9476 820
all 28259
all 28260
= 752 3479
imp 28262 89
all 28263
imp 28264 89
imp 711 28222
imp 28265 28266
imp 28261 28267
imp 5601 786
imp 9558 28269
all 28270
all 28271
imp 27956 786
imp 2957 28273
imp 28272 28274
all 28275
* 183 1330
s 28277
= 7 28278
imp 28279 89
all 28280
imp 28281 89
* 1 28278
+ 28283 5
= 1592 28284
imp 28285 89
all 28286
imp 28287 89
imp 28288 89
imp 28282 28289
imp 28290 89
imp 28291 819
imp 598 28292
all 28293
all 28294
imp 615 819
imp 827 28296
imp 28295 28297
all 28298
all 28299
* 183 1592
s 28301
= 7 28302
imp 28303 89
all 28304
imp 28305 89
* 1 28302
+ 28307 5
= 2563 28308
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
imp 28306 28313
imp 28314 89
= 1330 608
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
imp 605 28320
imp 28321 89
imp 28315 28322
imp 598 28323
all 28324
all 28325
= 777 730
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
imp 728 28331
imp 28332 89
imp 28333 5601
imp 827 28334
imp 28326 28335
all 28336
all 28337
all 28338
* 183 2563
s 28340
= 7 28341
imp 28342 89
all 28343
imp 28344 89
* 1 28341
+ 28346 5
= 3814 28347
imp 28348 89
all 28349
imp 28350 89
imp 28351 89
imp 28345 28352
imp 28353 89
imp 28354 615
imp 598 28355
all 28356
all 28357
imp 834 28291
imp 827 28359
imp 28358 28360
all 28361
all 28362
all 28363
all 28364
= 4068 812
imp 28366 89
all 28367
imp 28368 89
imp 28369 89
imp 809 28370
imp 28371 89
imp 28372 615
imp 598 28373
all 28374
all 28375
= 2563 608
imp 28377 89
all 28378
imp 28379 89
imp 28380 89
imp 605 28381
imp 28382 89
imp 834 28383
imp 827 28384
imp 28376 28385
all 28386
all 28387
all 28388
all 28389
all 28390
spec 843 282 4129
spec 28391 142 28392
spec 28365 127 28393
spec 28339 17 28394
spec 28300 1377 28395
spec 28276 5 28396
spec 28268 1 28397
mp 28258 28398 4129
mp 8872 28399 4129
mp 281 28400 4129
mp 27956 28257 28401
mp 28151 28207 28402
intro 28403
= 25 777
imp 28405 89
all 28406
imp 28407 89
imp 2352 15477
imp 136 28409
spec 225 5 4129
spec 28410 606 28411
spec 23500 606 23501
mp 8872 28413 4129
mp 28408 28412 28414
mp 28136 28415 4129
mp 1261 28404 28416
mp 938 4129 28417
intro 28418
* 6 17
s 28420
+ 28421 1
* 14187 142
s 28423
= 28422 28424
imp 28425 89
all 28426
imp 28427 89
* 1 28424
+ 28429 28420
= 282 28430
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
imp 28428 28435
imp 28436 89
subst 2003 5 606 4129 5070
+ 5854 1
* 6981 142
s 28440
= 28439 28441
imp 28442 89
all 28443
imp 28444 89
* 1 28441
+ 28446 5853
= 282 28447
imp 28448 89
all 28449
imp 28450 89
imp 28451 89
imp 28445 28452
imp 28453 89
s 15969
= 7 28455
imp 28456 89
all 28457
imp 28458 89
* 1 28455
+ 28460 5
= 142 28461
imp 28462 89
all 28463
imp 28464 89
imp 28465 89
imp 28459 28466
imp 28467 89
= 4524 28455
imp 28469 89
all 28470
imp 28471 89
+ 28460 606
= 142 28473
imp 28474 89
all 28475
imp 28476 89
imp 28477 89
imp 28472 28478
imp 28479 89
= 3946 16414
imp 28481 89
all 28482
imp 28483 89
* 1 16414
+ 28485 777
= 282 28486
imp 28487 89
all 28488
imp 28489 89
imp 28490 89
imp 28484 28491
imp 28492 89
= 7 16414
imp 28494 89
all 28495
imp 28496 89
+ 28485 5
= 282 28498
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
imp 28497 28503
imp 28504 89
imp 28505 4373
imp 28493 28506
s 16093
= 184 28508
imp 28509 89
all 28510
imp 28511 89
* 1 28508
+ 28513 17
= 599 28514
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
imp 28512 28519
imp 28520 89
= 7 28508
imp 28522 89
all 28523
imp 28524 89
+ 28513 5
= 599 28526
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
imp 28525 28531
imp 28532 89
imp 28533 119
imp 28521 28534
all 28535
= 184 28209
imp 28537 89
all 28538
imp 28539 89
+ 28214 17
= 606 28541
imp 28542 89
all 28543
imp 28544 89
imp 28545 89
imp 28540 28546
imp 28547 89
imp 28222 119
imp 28548 28549
all 28550
all 28551
= 777 549
imp 28553 89
all 28554
imp 28555 89
imp 28556 89
imp 547 28557
imp 28558 89
= 777 704
imp 28560 89
all 28561
imp 28562 89
imp 28563 89
imp 703 28564
imp 28565 89
imp 28566 119
imp 28559 28567
all 28568
all 28569
all 28570
spec 717 127 4129
spec 28571 17 28572
spec 28552 606 28573
spec 28536 599 28574
spec 28507 1 28575
* 2871 282
s 28577
= 4524 28578
imp 28579 89
all 28580
imp 28581 89
* 1 28578
+ 28583 606
= 599 28584
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
imp 28582 28589
imp 28590 89
= 3946 2871
imp 28592 89
all 28593
imp 28594 89
= 6976 3479
imp 28596 89
all 28597
imp 28598 89
* 3479 599
s 28600
= 7 28601
imp 28602 89
all 28603
imp 28604 89
* 1 28601
+ 28606 5
= 606 28607
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 28605 28612
imp 28613 89
imp 28614 28505
imp 28599 28615
spec 28196 606 4129
spec 28616 599 28617
spec 107 1377 4129
mp 28595 28618 28619
mp 28591 28620 4129
mp 28480 28576 28621
= 184 512
imp 28623 89
all 28624
imp 28625 89
* 1 512
+ 28627 17
= 282 28628
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
imp 28626 28633
imp 28634 89
subst 28635 5 606 4129 4129
mp 28468 28622 28636
subst 28454 599 1 28637 4129
subst 28437 606 5 28438 28638
mp 938 4129 28639
intro 28640
mp 28136 28419 28641
intro 28642
dne 28643
intro 28644
intro 28645
gen 28646
gen 28647
mp 8875 4129 28648
mp 27931 28649 4129
intro 28650
mp 27934 28134 28651
intro 28652
mp 27937 28098 28653
intro 28654
mp 28096 28097 28655
intro 28656
intro 28657
mp 27960 4129 4129
intro 28659
intro 28660
mp 27962 4129 28661
intro 28662
dne 28663
mp 27960 28658 28664
intro 28665
mp 27931 4129 4129
intro 28667
intro 28668
mp 27962 4129 28669
intro 28670
dne 28671
mp 27931 28666 28672
intro 28673
mp 27963 28674 4129
mp 28062 4129 28675
intro 28676
gen 28677
mp 27965 4129 28678
intro 28679
dne 28680
mp 28035 4129 28681
intro 28682
gen 28683
mp 27968 28008 28684
intro 28685
dne 28686
intro 28687
mp 766 4129 4129
intro 28689
intro 28690
mp 957 4129 28691
intro 28692
dne 28693
mp 766 28688 28694
intro 28695
mp 956 4129 4129
intro 28697
intro 28698
mp 957 4129 28699
intro 28700
dne 28701
mp 956 28696 28702
intro 28703
mp 958 4129 4129
intro 28705
intro 28706
mp 960 4129 28707
intro 28708
dne 28709
mp 958 28704 28710
intro 28711
mp 960 4129 24667
intro 28713
dne 28714
mp 262 28712 28715
intro 28716
mp 961 28717 4129
mp 27943 4129 28718
intro 28719
gen 28720
mp 963 4129 28721
intro 28722
dne 28723
mp 27916 4129 28724
intro 28725
gen 28726
mp 966 4129 28727
intro 28728
dne 28729
intro 28730
gen 28731
gen 28732
mp 1000 27889 28733
intro 28734
= 51 255
imp 28736 89
all 28737
imp 28738 89
imp 28739 89
imp 253 28740
imp 28741 89
= 51 274
imp 28743 89
all 28744
imp 28745 89
imp 28746 89
imp 272 28747
imp 28748 89
= 51 931
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
imp 930 28754
imp 28755 89
imp 28749 28756
imp 266 28757
all 28758
all 28759
imp 28742 89
imp 28760 28761
imp 28762 89
imp 28763 89
imp 28742 28764
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
spec 951 51 4129
s 12114
= 247 28771
imp 28772 89
all 28773
imp 28774 89
* 1 28771
+ 28776 51
= 51 28777
imp 28778 89
all 28779
imp 28780 89
imp 28781 89
imp 28775 28782
imp 28783 89
* 183 51
s 28785
= 7 28786
imp 28787 89
all 28788
imp 28789 89
* 1 28786
+ 28791 5
= 51 28792
imp 28793 89
all 28794
imp 28795 89
imp 28796 89
imp 28790 28797
imp 28798 89
* 286 51
s 28800
= 926 28801
imp 28802 89
all 28803
imp 28804 89
* 1 28801
+ 28806 924
= 51 28807
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 28805 28812
imp 28813 89
imp 28799 28814
imp 266 28815
all 28816
all 28817
imp 28784 89
imp 28818 28819
imp 28820 89
imp 28821 89
imp 28784 28822
imp 28823 89
spec 28767 51 4129
+ 246 0
= 28826 28771
spec 28773 0 4129
= 28826 1
+ 51 51
= 1 28771
= 28771 1
= 1 28830
= 28830 1
+ 51 0
s 28835
= 28836 208
add0 51
law 28838
refl 28836
law 28840
subst 28837 28835 51 28839 28841
addS 51 0
law 28843
subst 28834 28836 246 28842 28844
refl 28830
law 28846
subst 28833 28830 246 28845 28847
= 28771 208
refl 28771
law 28850
subst 28849 12114 51 12127 28851
subst 28832 246 28830 28848 28852
subst 28831 28771 28830 28853 28851
+ 28830 0
add0 28830
law 28856
= 28826 4941
refl 28826
law 28859
subst 28858 246 28830 28848 28860
subst 28829 28855 28830 28857 28861
subst 28829 28830 28771 28854 28862
mp 28827 28828 28863
intro 28864
mp 28775 4129 28865
* 0 28771
+ 28867 51
= 51 28868
spec 28779 0 4129
= 1 28868
= 28868 1
+ 0 51
spec 3 51 4129
= 28868 3469
= 28867 1
* 0 28830
spec 49 28830 4129
= 28867 48
refl 28867
law 28880
subst 28879 28771 28830 28853 28881
subst 28876 28877 0 28878 28882
refl 28868
law 28884
subst 28875 28867 0 28883 28885
subst 28872 28873 51 28874 28886
subst 28871 28868 51 28887 28885
mp 28869 28870 28888
intro 28889
mp 28781 28866 28890
intro 28891
mp 28784 4129 28892
= 184 17
imp 28894 89
all 28895
imp 28896 89
spec 196 5 4129
= 2 17
imp 28899 89
all 28900
imp 28901 89
= 752 0
imp 28903 89
all 28904
imp 28905 89
imp 112 15477
imp 28906 28907
spec 24443 0 24444
spec 28908 5 28909
mp 266 28910 4129
spec 112 5 4129
mp 28902 28911 28912
mp 28897 28898 28913
intro 28914
dne 28915
intro 28916
intro 28917
gen 28918
gen 28919
mp 28818 4129 28920
mp 28784 28921 28892
intro 28922
mp 28821 28893 28923
intro 28924
mp 28824 28825 28925
intro 28926
mp 28769 28770 28927
intro 28928
mp 953 28735 28929
intro 28930
imp 1088 89
all 28932
imp 28933 89
imp 921 28934
all 28935
imp 1060 89
all 28937
imp 28938 89
ind 921
spec 28937 51 4129
mp 317 28941 12800
intro 28942
mp 28939 28940 28943
imp 14114 89
all 28945
imp 28946 89
spec 28945 1460 4129
s 12554
+ 28949 1
= 28950 14089
imp 28951 89
all 28952
imp 28953 89
+ 14094 12554
= 17 28955
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
imp 28954 28960
imp 28961 89
imp 28962 89
imp 14087 28963
imp 28964 89
imp 28965 89
imp 262 28966
imp 28967 89
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
imp 1138 28974
s 12030
+ 28976 1
= 28977 889
imp 28978 89
all 28979
imp 28980 89
+ 894 12030
= 17 28982
imp 28983 89
all 28984
imp 28985 89
imp 28986 89
imp 28981 28987
imp 28988 89
imp 28989 89
imp 14125 28990
imp 28991 89
imp 28992 89
imp 262 28993
imp 28994 89
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
all 28999
imp 29000 89
imp 1210 29001
all 29002
spec 917 17 4129
spec 29003 5 29004
spec 28975 1 29005
mp 875 29006 4129
mp 914 28948 29007
intro 29008
mp 28947 4129 29009
intro 29010
gen 29011
mp 920 4129 29012
intro 29013
dne 29014
intro 29015
gen 29016
mp 28936 28944 29017
gen 29018
mp 923 28931 29019
intro 29020
s 3357
+ 29022 1
= 29023 14089
imp 29024 89
all 29025
imp 29026 89
+ 14094 3357
= 17 29028
imp 29029 89
all 29030
imp 29031 89
imp 29032 89
imp 29027 29033
imp 29034 89
imp 29035 89
imp 14087 29036
imp 29037 89
imp 29038 89
imp 262 29039
imp 29040 89
imp 29041 89
all 29042
imp 29043 89
imp 29044 89
all 29045
imp 29046 89
s 12825
+ 29048 1
= 29049 8877
imp 29050 89
all 29051
imp 29052 89
+ 8882 12825
= 17 29054
imp 29055 89
all 29056
imp 29057 89
imp 29058 89
imp 29053 29059
imp 29060 89
imp 29061 89
imp 27366 29062
imp 29063 89
imp 29064 89
imp 262 29065
imp 29066 89
imp 29067 89
all 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 29061 27961
imp 29074 89
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
all 29079
spec 27981 2459 28007
s 12850
+ 29082 1
= 29083 23086
imp 29084 89
all 29085
imp 29086 89
+ 23091 12850
= 17 29088
imp 29089 89
all 29090
imp 29091 89
imp 29092 89
imp 29087 29093
imp 29094 89
imp 29095 89
imp 27428 29096
imp 29097 89
imp 29098 89
imp 262 29099
imp 29100 89
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
imp 2957 1608
all 29108
all 29109
s 12984
+ 29111 1
= 29112 2963
imp 29113 89
all 29114
imp 29115 89
+ 2968 12984
= 17 29117
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 29116 29122
imp 29123 89
imp 29124 89
imp 29110 29125
imp 29126 89
imp 29127 89
imp 262 29128
imp 29129 89
imp 29130 89
all 29131
imp 29132 89
imp 29133 89
all 29134
imp 29135 89
= 282 1338
imp 29137 89
all 29138
imp 29139 89
imp 29140 89
imp 1337 29141
imp 29142 89
imp 24276 29143
imp 23081 29144
all 29145
all 29146
= 127 29088
imp 29148 89
all 29149
imp 29150 89
imp 29151 89
imp 29087 29152
imp 29153 89
imp 29154 89
imp 29147 29155
imp 29156 89
imp 29157 89
imp 28069 29158
imp 29159 89
imp 29160 89
all 29161
imp 29162 89
spec 29134 5 4129
spec 29161 1 4129
= 1183 28138
imp 29166 89
all 29167
imp 29168 89
+ 28143 1181
= 599 29170
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
imp 29169 29175
imp 29176 89
spec 28193 13279 28197
mp 28156 29178 28206
= 1333 28163
imp 29180 89
all 29181
imp 29182 89
+ 28168 1331
= 606 29184
imp 29185 89
all 29186
imp 29187 89
imp 29188 89
imp 29183 29189
imp 29190 89
imp 28222 29191
imp 20093 29192
= 1595 28238
imp 29194 89
all 29195
imp 29196 89
+ 28243 1593
= 777 29198
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
imp 29197 29203
imp 29204 89
imp 786 29205
imp 2867 29206
all 29207
spec 29208 5 4129
spec 29193 1 29209
mp 1261 29210 4129
mp 27956 29211 28401
mp 29177 29179 29212
intro 29213
mp 1261 29214 28416
mp 1195 4129 29215
intro 29216
* 17 1330
s 29218
+ 29219 1
= 29220 28424
imp 29221 89
all 29222
imp 29223 89
+ 28429 29218
= 282 29225
imp 29226 89
all 29227
imp 29228 89
imp 29229 89
imp 29224 29230
imp 29231 89
= 1333 28441
imp 29233 89
all 29234
imp 29235 89
+ 28446 1331
= 282 29237
imp 29238 89
all 29239
imp 29240 89
imp 29241 89
imp 29236 29242
imp 29243 89
subst 29244 599 1 28637 4129
subst 29232 606 5 28438 29245
mp 1195 4129 29246
intro 29247
mp 28136 29217 29248
intro 29249
dne 29250
intro 29251
intro 29252
gen 29253
gen 29254
mp 27366 4129 29255
mp 29061 29256 4129
intro 29257
mp 29064 28134 29258
intro 29259
mp 29067 29165 29260
intro 29261
mp 29163 29164 29262
intro 29263
intro 29264
mp 29074 4129 28661
intro 29266
dne 29267
mp 27960 29265 29268
intro 29269
mp 29061 4129 4129
intro 29271
intro 29272
mp 29074 4129 29273
intro 29274
dne 29275
mp 29061 29270 29276
intro 29277
mp 29075 29278 4129
mp 29136 4129 29279
intro 29280
gen 29281
mp 29077 4129 29282
intro 29283
dne 29284
mp 29107 4129 29285
intro 29286
gen 29287
mp 29080 29081 29288
intro 29289
dne 29290
intro 29291
mp 865 4129 28691
intro 29293
dne 29294
mp 766 29292 29295
intro 29296
mp 863 4129 4129
intro 29298
intro 29299
mp 865 4129 29300
intro 29301
dne 29302
mp 863 29297 29303
intro 29304
mp 866 4129 4129
intro 29306
intro 29307
mp 868 4129 29308
intro 29309
dne 29310
mp 866 29305 29311
intro 29312
mp 868 4129 24667
intro 29314
dne 29315
mp 262 29313 29316
intro 29317
mp 869 29318 4129
mp 29073 4129 29319
intro 29320
gen 29321
mp 871 4129 29322
intro 29323
dne 29324
mp 29047 4129 29325
intro 29326
gen 29327
mp 874 4129 29328
intro 29329
dne 29330
intro 29331
gen 29332
gen 29333
gen 29334
mp 918 29021 29335
intro 29336
imp 5038 89
all 29338
spec 5639 5 5652
= 7 4708
imp 29341 89
all 29342
imp 29343 89
+ 4713 5
= 810 29345
imp 29346 89
all 29347
imp 29348 89
imp 29349 89
imp 29344 29350
imp 29351 89
= 7 4723
imp 29353 89
all 29354
imp 29355 89
+ 4728 5
= 606 29357
imp 29358 89
all 29359
imp 29360 89
imp 29361 89
imp 29356 29362
imp 29363 89
imp 29364 119
imp 4736 29365
* 650 606
s 29367
= 184 29368
imp 29369 89
all 29370
imp 29371 89
* 1 29368
+ 29373 17
= 777 29374
imp 29375 89
all 29376
imp 29377 89
imp 29378 89
imp 29372 29379
imp 29380 89
= 7 29368
imp 29382 89
all 29383
imp 29384 89
+ 29373 5
= 777 29386
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
imp 29385 29391
imp 29392 89
imp 29393 119
imp 29381 29394
all 29395
* 386 777
s 29397
= 184 29398
imp 29399 89
all 29400
imp 29401 89
* 1 29398
+ 29403 17
= 810 29404
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
imp 29402 29409
imp 29410 89
= 7 29398
imp 29412 89
all 29413
imp 29414 89
+ 29403 5
= 810 29416
imp 29417 89
all 29418
imp 29419 89
imp 29420 89
imp 29415 29421
imp 29422 89
imp 29423 119
imp 29411 29424
all 29425
all 29426
= 1330 549
imp 29428 89
all 29429
imp 29430 89
imp 29431 89
imp 547 29432
imp 29433 89
= 1330 704
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
imp 703 29439
imp 29440 89
imp 29441 119
imp 29434 29442
all 29443
all 29444
all 29445
spec 717 282 4129
spec 29446 142 29447
spec 29427 17 29448
spec 29396 1 29449
spec 29366 5 29450
= 752 142
imp 29452 89
all 29453
imp 29454 89
= 649 282
imp 29456 89
all 29457
imp 29458 89
imp 29352 29364
imp 29459 29460
imp 770 28269
all 29462
spec 29463 17 4129
spec 29461 1 29464
mp 29455 29465 4129
mp 5038 29466 4129
mp 24394 29451 29467
mp 24563 29468 4129
subst 29352 1 5 29469 4129
mp 5026 4129 29470
intro 29471
gen 29472
mp 29339 29340 29473
intro 29474
dne 29475
intro 29476
intro 29477
intro 29478
gen 29479
gen 29480
gen 29481
gen 29482
gen 29483
gen 29484
gen 29485
mp 844 29337 29486
intro 29487
imp 451 371
imp 332 29489
all 29490
+ 282 17
+ 29492 1
= 29493 5
imp 29494 89
all 29495
imp 29496 89
imp 29497 89
imp 29491 29498
imp 29499 89
imp 29500 89
imp 332 29501
imp 29502 89
imp 29503 89
all 29504
+ 599 127
+ 29506 1
= 29507 5
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
imp 374 29512
imp 29513 89
imp 29514 89
imp 332 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
spec 384 128 4129
spec 29520 5 29521
imp 819 281
imp 1092 29523
all 29524
all 29525
imp 29526 89
imp 1162 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 786 737
imp 770 29536
all 29537
all 29538
imp 29539 89
all 29540
imp 25106 371
imp 332 29542
all 29543
imp 819 737
imp 1092 29545
all 29546
all 29547
imp 29548 89
all 29549
imp 29550 89
imp 20258 29551
imp 29544 29552
imp 332 29553
imp 5601 737
imp 598 29555
all 29556
all 29557
imp 29558 89
all 29559
imp 29560 89
imp 25193 29561
imp 374 29562
imp 332 29563
all 29564
= 1592 608
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
imp 605 29570
imp 29571 89
imp 29572 737
imp 598 29573
all 29574
all 29575
imp 29576 89
all 29577
imp 29578 89
imp 6764 29579
imp 374 29580
imp 332 29581
all 29582
all 29583
spec 750 142 4129
spec 29584 127 29585
spec 29565 17 29586
spec 29554 1 29587
mp 332 29588 4129
mp 29491 29589 4129
= 1425 29492
imp 29591 89
all 29592
imp 29593 89
= 1584 29506
imp 29595 89
all 29596
imp 29597 89
imp 29511 20258
imp 29598 29599
imp 123 25193
imp 25157 29601
all 29602
spec 140 142 4129
spec 29603 12277 29604
spec 29600 1 29605
= 12277 12277
spec 29592 5 4129
refl 12277
law 29609
mp 29607 29608 29610
intro 29611
mp 29594 29606 29612
mp 29497 29613 4129
mp 15562 29590 29614
imp 5601 281
imp 1261 29616
all 29617
all 29618
imp 29619 89
imp 3342 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
= 649 27847
imp 29629 89
all 29630
imp 29631 89
* 1 27847
+ 29633 142
= 5 29634
imp 29635 89
all 29636
imp 29637 89
imp 29638 89
imp 29632 29639
imp 29640 89
= 142 27949
imp 29642 89
all 29643
imp 29644 89
imp 29645 89
imp 27947 29646
imp 29647 89
= 127 27949
imp 29649 89
all 29650
imp 29651 89
imp 29652 89
imp 27947 29653
imp 29654 89
imp 29648 29655
imp 1092 29656
all 29657
all 29658
imp 29659 89
imp 29641 29660
imp 29661 89
imp 29662 89
all 29663
imp 25106 503
imp 332 29665
all 29666
imp 20262 584
imp 332 29668
all 29669
* 876 142
s 29671
= 184 29672
imp 29673 89
all 29674
imp 29675 89
* 1 29672
+ 29677 17
= 5 29678
imp 29679 89
all 29680
imp 29681 89
imp 29682 89
imp 29676 29683
imp 29684 89
= 282 608
imp 29686 89
all 29687
imp 29688 89
imp 29689 89
imp 605 29690
imp 29691 89
imp 29692 622
imp 1261 29693
all 29694
all 29695
imp 29696 89
imp 29685 29697
imp 29698 89
imp 29699 89
all 29700
imp 29701 89
imp 367 29702
imp 29670 29703
imp 580 29704
imp 367 455
imp 332 29706
all 29707
= 5 24556
imp 29709 89
all 29710
imp 29711 89
imp 29712 89
imp 24555 29713
imp 29714 89
= 599 779
imp 29716 89
all 29717
imp 29718 89
imp 29719 89
imp 776 29720
imp 29721 89
= 127 779
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
imp 776 29727
imp 29728 89
imp 29722 29729
imp 598 29730
all 29731
all 29732
imp 29733 89
imp 29715 29734
imp 29735 89
imp 29736 89
all 29737
imp 29738 89
imp 451 29739
imp 29708 29740
imp 447 29741
all 29742
spec 638 1 4129
spec 637 5 29744
spec 29743 127 29745
spec 29705 17 29746
mp 328 29747 4129
mp 29667 29748 4129
= 29507 17
imp 29750 89
all 29751
imp 29752 89
= 128 29506
imp 29754 89
all 29755
imp 29756 89
+ 606 142
= 143 29758
imp 29759 89
all 29760
imp 29761 89
+ 29758 1
= 29763 5
imp 29764 89
all 29765
imp 29766 89
imp 29767 722
imp 29762 29768
spec 15565 29492 15566
spec 29769 5 29770
= 12873 29492
spec 29755 282 4129
spec 12188 282 12189
mp 29772 29773 29774
intro 29775
mp 29757 29771 29776
mp 29753 29777 4129
mp 132 29749 29778
imp 28291 281
imp 1373 29780
all 29781
all 29782
imp 29783 89
imp 13096 29784
imp 29785 89
imp 29786 89
all 29787
imp 29788 89
imp 29789 89
all 29790
imp 29791 89
spec 29790 1 4129
imp 819 29655
imp 1092 29794
all 29795
all 29796
imp 29797 89
imp 29641 29798
imp 29799 89
spec 29623 17 4129
mp 29641 4129 4129
= 282 28215
imp 29803 89
all 29804
imp 29805 89
imp 29806 89
imp 28213 29807
imp 29808 89
= 142 28215
imp 29810 89
all 29811
imp 29812 89
imp 29813 89
imp 28213 29814
imp 29815 89
imp 29809 29816
imp 11033 29817
= 282 779
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
imp 776 29823
imp 29824 89
imp 29722 29825
imp 1373 29826
all 29827
spec 29828 5 4129
spec 29818 1 29829
mp 1092 29830 4129
imp 5531 29809
imp 11033 29832
imp 28291 29722
imp 1373 29834
all 29835
spec 29836 5 4129
spec 29833 1 29837
mp 1092 29838 4129
mp 819 29839 4129
mp 29648 29831 29840
intro 29841
intro 29842
gen 29843
gen 29844
mp 29797 29802 29845
intro 29846
mp 29800 29801 29847
intro 29848
mp 29625 29793 29849
intro 29850
intro 29851
mp 29659 4129 4129
intro 29853
intro 29854
mp 29661 4129 29855
intro 29856
dne 29857
mp 29659 29852 29858
intro 29859
intro 29802
intro 29861
mp 29661 4129 29862
intro 29863
dne 29864
mp 29641 29860 29865
intro 29866
mp 29662 29867 4129
mp 29792 4129 29868
intro 29869
gen 29870
mp 29664 29779 29871
intro 29872
dne 29873
mp 29628 4129 29874
intro 29875
gen 29876
mp 29541 29615 29877
intro 29878
dne 29879
intro 29880
mp 29497 4129 4129
intro 29882
intro 29883
mp 29499 4129 29884
intro 29885
dne 29886
mp 29497 29881 29887
intro 29888
mp 29491 4129 4129
intro 29890
intro 29891
mp 29499 4129 29892
intro 29893
dne 29894
mp 29491 29889 29895
intro 29896
mp 29500 4129 4129
intro 29898
intro 29899
mp 29502 4129 29900
intro 29901
dne 29902
mp 29500 29897 29903
intro 29904
mp 332 4129 4129
intro 29906
intro 29907
mp 29502 4129 29908
intro 29909
dne 29910
mp 332 29905 29911
intro 29912
mp 29503 29913 4129
mp 29535 4129 29914
intro 29915
gen 29916
mp 29505 29522 29917
intro 29918
dne 29919
gen 29920
gen 29921
gen 29922
gen 29923
mp 803 29488 29924
intro 29925
imp 786 29655
imp 2393 29927
all 29928
all 29929
imp 29930 89
all 29931
imp 29932 89
imp 367 29933
all 29934
spec 29934 5 4129
mp 19283 29936 19308
intro 29937
= 184 648
imp 29939 89
all 29940
imp 29941 89
imp 29942 29927
all 29943
all 29944
imp 29945 89
all 29946
imp 29947 89
imp 510 29948
imp 29934 29949
all 29950
imp 266 738
all 29952
all 29953
imp 29954 89
all 29955
imp 29956 89
imp 28902 29957
ind 29934
= 0 274
imp 29960 89
all 29961
imp 29962 89
imp 29963 89
imp 272 29964
imp 29965 89
imp 27956 29966
imp 266 29967
all 29968
all 29969
spec 29955 0 4129
mp 29970 29971 28920
intro 29972
intro 29973
mp 29958 29959 29974
mp 367 4129 4129
= 184 650
imp 29977 89
all 29978
imp 29979 89
imp 819 622
imp 29980 29981
all 29982
all 29983
imp 29984 89
all 29985
imp 29986 89
imp 28222 89
all 29988
imp 786 89
all 29990
imp 29991 89
= 810 274
imp 29993 89
all 29994
imp 29995 89
imp 29996 89
imp 272 29997
imp 29998 89
imp 29999 89
all 30000
imp 30001 89
all 30002
spec 423 282 4129
spec 30003 142 30004
spec 29992 5 30005
imp 5601 29729
imp 880 30007
all 30008
all 30009
imp 30010 89
all 30011
imp 30012 89
= 5 4166
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
imp 4164 30018
imp 30019 89
imp 29825 29729
imp 770 30021
all 30022
all 30023
imp 30024 89
imp 30020 30025
imp 30026 89
imp 30027 89
all 30028
imp 25106 2444
imp 332 30030
all 30031
= 5 4043
imp 30033 89
all 30034
imp 30035 89
imp 30036 89
imp 4041 30037
imp 30038 89
= 599 812
imp 30040 89
all 30041
imp 30042 89
imp 30043 89
imp 809 30044
imp 30045 89
= 127 812
imp 30047 89
all 30048
imp 30049 89
imp 30050 89
imp 809 30051
imp 30052 89
imp 30046 30053
imp 1092 30054
all 30055
all 30056
imp 30057 89
imp 30039 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
imp 25106 30063
imp 30032 30064
imp 10709 30065
imp 367 2826
imp 332 30067
all 30068
= 5 5019
imp 30070 89
all 30071
imp 30072 89
imp 30073 89
imp 5017 30074
imp 30075 89
= 606 5594
imp 30077 89
all 30078
imp 30079 89
imp 30080 89
imp 5592 30081
imp 30082 89
= 127 5594
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
imp 5592 30088
imp 30089 89
imp 30083 30090
imp 598 30091
all 30092
all 30093
imp 30094 89
imp 30076 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
imp 20262 30100
imp 30069 30101
imp 7580 30102
all 30103
= 777 608
imp 30105 89
all 30106
imp 30107 89
imp 30108 89
imp 605 30109
imp 30110 89
imp 30111 622
imp 598 30112
all 30113
all 30114
imp 30115 89
imp 594 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
imp 367 30121
imp 587 30122
imp 580 30123
all 30124
all 30125
spec 638 5 4129
spec 30126 127 30127
spec 30104 17 30128
spec 30066 1 30129
mp 447 30130 4129
= 8 606
imp 30132 89
all 30133
imp 30134 89
imp 30135 2444
imp 332 30136
spec 30137 1 4129
mp 332 30138 4129
= 143 599
imp 30140 89
all 30141
imp 30142 89
imp 15562 123
imp 19388 30144
spec 140 1 4129
spec 139 127 30146
spec 30145 282 30147
mp 451 30148 4129
mp 30143 30149 4129
mp 20262 30139 30150
intro 30151
intro 30152
gen 30153
mp 458 30131 30154
= 2556 142
imp 30156 89
all 30157
imp 30158 89
imp 6764 123
imp 28408 30160
spec 139 599 30146
spec 30161 127 30162
= 7 4145
imp 30164 89
all 30165
imp 30166 89
+ 4150 5
= 777 30168
imp 30169 89
all 30170
imp 30171 89
imp 30172 89
imp 30167 30173
imp 30174 89
imp 30175 4143
imp 819 4706
all 30177
= 8 1330
imp 30179 89
all 30180
imp 30181 89
imp 5646 30182
all 30183
all 30184
spec 643 599 4129
spec 30185 282 30186
spec 30178 17 30187
spec 30176 1 30188
mp 28222 30189 4129
mp 30135 30163 30190
mp 30159 30191 4129
mp 451 30155 30192
imp 28291 30053
imp 14084 30194
all 30195
all 30196
imp 30197 89
all 30198
imp 30199 89
spec 30198 1 4129
imp 8620 89
= 752 606
imp 30203 89
all 30204
imp 30205 89
= 599 29416
imp 30207 89
all 30208
imp 30209 89
imp 30210 89
imp 29415 30211
imp 30212 89
= 142 29416
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
imp 29415 30218
imp 30219 89
imp 30213 30220
imp 30206 30221
= 282 5594
imp 30223 89
all 30224
imp 30225 89
imp 30226 89
imp 5592 30227
imp 30228 89
imp 30083 30229
imp 1261 30230
all 30231
spec 30232 5 4129
spec 30222 1 30233
mp 770 30234 4129
* 386 1330
s 30236
= 7 30237
imp 30238 89
all 30239
imp 30240 89
* 1 30237
+ 30242 5
= 1592 30243
imp 30244 89
all 30245
imp 30246 89
imp 30247 89
imp 30241 30248
imp 30249 89
imp 30250 30213
imp 30206 30251
imp 28315 30083
imp 1261 30253
all 30254
spec 30255 5 4129
spec 30252 1 30256
mp 770 30257 4129
mp 5601 30258 4129
mp 29825 30235 30259
intro 30260
spec 28410 282 28411
spec 23500 282 23501
mp 880 30263 4129
mp 19393 30262 30264
mp 30202 30265 4129
mp 770 30261 30266
mp 29729 4129 30267
intro 30268
* 6 777
s 30270
= 184 30271
imp 30272 89
all 30273
imp 30274 89
* 1 30271
+ 30276 17
= 142 30277
imp 30278 89
all 30279
imp 30280 89
imp 30281 89
imp 30275 30282
imp 30283 89
subst 2003 5 282 4129 5070
= 7 6848
imp 30286 89
all 30287
imp 30288 89
+ 6853 5
= 1330 30290
imp 30291 89
all 30292
imp 30293 89
imp 30294 89
imp 30289 30295
imp 30296 89
= 7 6597
imp 30298 89
all 30299
imp 30300 89
+ 6602 5
= 142 30302
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
imp 30301 30307
imp 30308 89
= 649 6848
imp 30310 89
all 30311
imp 30312 89
+ 6853 142
= 1330 30314
imp 30315 89
all 30316
imp 30317 89
imp 30318 89
imp 30313 30319
imp 30320 89
= 3330 6612
imp 30322 89
all 30323
imp 30324 89
+ 6617 282
= 1592 30326
imp 30327 89
all 30328
imp 30329 89
imp 30330 89
imp 30325 30331
imp 30332 89
= 7 6612
imp 30334 89
all 30335
imp 30336 89
+ 6617 5
= 1592 30338
imp 30339 89
all 30340
imp 30341 89
imp 30342 89
imp 30337 30343
imp 30344 89
imp 30345 7793
imp 30333 30346
= 184 6627
imp 30348 89
all 30349
imp 30350 89
+ 6632 17
= 2563 30352
imp 30353 89
all 30354
imp 30355 89
imp 30356 89
imp 30351 30357
imp 30358 89
= 7 6627
imp 30360 89
all 30361
imp 30362 89
+ 6632 5
= 2563 30364
imp 30365 89
all 30366
imp 30367 89
imp 30368 89
imp 30363 30369
imp 30370 89
imp 30371 119
imp 30359 30372
all 30373
* 386 2563
s 30375
= 184 30376
imp 30377 89
all 30378
imp 30379 89
* 1 30376
+ 30381 17
= 3814 30382
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
imp 30380 30387
imp 30388 89
= 7 30376
imp 30390 89
all 30391
imp 30392 89
+ 30381 5
= 3814 30394
imp 30395 89
all 30396
imp 30397 89
imp 30398 89
imp 30393 30399
imp 30400 89
imp 30401 119
imp 30389 30402
all 30403
all 30404
= 4068 549
imp 30406 89
all 30407
imp 30408 89
imp 30409 89
imp 547 30410
imp 30411 89
= 4068 704
imp 30413 89
all 30414
imp 30415 89
imp 30416 89
imp 703 30417
imp 30418 89
imp 30419 119
imp 30412 30420
all 30421
all 30422
all 30423
spec 717 810 4129
spec 30424 777 30425
spec 30405 282 30426
spec 30374 127 30427
spec 30347 1 30428
mp 30321 30429 4129
mp 30297 30430 4129
subst 30309 127 1 30431 4129
intro 30432
* 6 1330
s 30434
= 184 30435
imp 30436 89
all 30437
imp 30438 89
* 1 30435
+ 30440 17
= 1592 30441
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
imp 30439 30446
imp 30447 89
refl 282
law 30449
subst 2827 282 5 30285 30450
subst 30448 5 282 30451 4129
mp 30297 30433 30452
subst 30284 282 5 30285 30453
mp 29729 4129 30454
intro 30455
mp 30202 30269 30456
intro 30457
dne 30458
intro 30459
intro 30460
gen 30461
gen 30462
mp 30010 30201 30463
intro 30464
intro 30465
mp 30024 4129 4129
intro 30467
intro 30468
mp 30026 4129 30469
intro 30470
dne 30471
mp 30024 30466 30472
intro 30473
mp 30020 4129 4129
intro 30475
intro 30476
mp 30026 4129 30477
intro 30478
dne 30479
mp 30020 30474 30480
intro 30481
mp 30027 30482 4129
mp 30200 4129 30483
intro 30484
gen 30485
mp 30029 30193 30486
intro 30487
dne 30488
mp 30013 4129 30489
intro 30490
gen 30491
mp 29989 30006 30492
intro 30493
dne 30494
mp 29987 4129 30495
intro 30496
gen 30497
mp 29932 29976 30498
intro 30499
dne 30500
intro 30501
= 25 183
imp 30503 89
all 30504
imp 30505 89
imp 201 123
imp 30506 30507
spec 139 208 30146
spec 30508 17 30509
spec 117 1 4129
mp 117 30510 30511
mp 510 30512 4129
mp 367 30502 30513
intro 30514
intro 30515
gen 30516
mp 29951 29975 30517
mp 29935 29938 30518
intro 30519
intro 30520
intro 30521
gen 30522
gen 30523
gen 30524
gen 30525
mp 751 29926 30526
intro 30527
+ 557 5
= 30529 282
imp 30530 89
all 30531
imp 30532 89
imp 30533 89
imp 703 30534
imp 30535 89
+ 557 17
= 30537 282
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
imp 547 30542
imp 30543 89
= 752 4160
imp 30545 89
all 30546
imp 30547 89
* 4160 1
+ 30549 127
= 30550 599
imp 30551 89
all 30552
imp 30553 89
imp 30554 89
imp 30548 30555
imp 30556 89
= 7 4160
imp 30558 89
all 30559
imp 30560 89
+ 30549 5
= 30562 599
imp 30563 89
all 30564
imp 30565 89
imp 30566 89
imp 30561 30567
imp 30568 89
imp 30569 2351
imp 30557 30570
* 4037 1
+ 30572 17
= 30573 606
imp 30574 89
all 30575
imp 30576 89
imp 30577 89
imp 4041 30578
imp 30579 89
= 7 4037
imp 30581 89
all 30582
imp 30583 89
+ 30572 5
= 30585 606
imp 30586 89
all 30587
imp 30588 89
imp 30589 89
imp 30584 30590
imp 30591 89
imp 30592 119
imp 30580 30593
all 30594
= 674 777
imp 30596 89
all 30597
imp 30598 89
imp 30599 89
imp 673 30600
imp 30601 89
= 392 777
imp 30603 89
all 30604
imp 30605 89
imp 30606 89
imp 390 30607
imp 30608 89
imp 30609 119
imp 30602 30610
all 30611
all 30612
spec 693 142 4129
spec 30613 267 30614
spec 30595 5 30615
spec 30571 1 30616
+ 4165 5
= 599 30618
imp 30619 89
all 30620
imp 30621 89
imp 30622 89
imp 30561 30623
imp 30624 89
imp 30625 30569
* 601 1
+ 30627 5
= 30628 606
imp 30629 89
all 30630
imp 30631 89
imp 30632 89
imp 605 30633
imp 30634 89
imp 615 30635
all 30636
= 777 274
imp 30638 89
all 30639
imp 30640 89
imp 30641 89
imp 272 30642
imp 30643 89
= 406 777
imp 30645 89
all 30646
imp 30647 89
imp 30648 89
imp 272 30649
imp 30650 89
imp 30644 30651
all 30652
all 30653
spec 698 142 4129
spec 30654 127 30655
spec 30637 17 30656
spec 30626 5 30657
mp 556 30658 4129
mp 30544 30617 30659
spec 30626 1 30657
mp 711 30661 4129
mp 30536 30660 30662
intro 30663
intro 30664
gen 30665
gen 30666
gen 30667
gen 30668
gen 30669
mp 718 30528 30670
intro 30671
mp 272 4129 4129
intro 30673
intro 30674
mp 280 4129 30675
intro 30676
dne 30677
mp 272 4129 30678
mp 278 4129 4129
intro 30680
intro 30681
mp 280 4129 30682
intro 30683
dne 30684
spec 30539 1 4129
* 515 5
+ 30687 17
= 30688 1
subst 2899 142 274 4129 5804
= 30688 42
= 557 548
spec 66 268 4129
spec 30692 1 30693
refl 406
law 30695
subst 30691 405 273 30694 30696
subst 30689 274 142 30690 30697
mp 407 30686 30698
intro 30699
mp 30541 4129 30700
intro 30701
gen 30702
mp 277 30685 30703
intro 30704
dne 30705
mp 410 30679 30706
intro 30707
intro 30708
gen 30709
gen 30710
gen 30711
gen 30712
mp 699 30672 30713
intro 30714
imp 660 89
all 30716
+ 655 17
= 656 30718
= 5679 3397
imp 30720 25029
spec 20380 17 20381
spec 30721 655 30722
+ 24135 142
= 30724 1
+ 24123 127
+ 24135 127
= 30726 30727
= 752 650
imp 30729 89
all 30730
imp 30731 89
= 649 876
imp 30733 89
all 30734
imp 30735 89
+ 1112 127
= 30737 599
+ 24123 142
= 30739 599
imp 30740 219
imp 30738 30741
imp 30736 30742
= 3330 1377
imp 30744 89
all 30745
imp 30746 89
+ 1265 142
= 30748 606
* 876 1
+ 30750 282
= 30751 606
imp 30752 219
imp 30749 30753
imp 30747 30754
all 30755
= 4478 2871
imp 30757 89
all 30758
imp 30759 89
+ 1378 282
= 30761 777
* 1377 1
+ 30763 17
= 30764 777
imp 30765 219
imp 30762 30766
imp 30760 30767
all 30768
all 30769
= 649 3479
imp 30771 89
all 30772
imp 30773 89
+ 2872 127
= 30775 810
* 2871 1
+ 30777 17
= 30778 810
imp 30779 219
imp 30776 30780
imp 30774 30781
all 30782
all 30783
all 30784
all 20311
spec 668 282 4129
spec 30786 142 30787
spec 30785 17 30788
spec 30770 127 30789
spec 30756 1 30790
spec 30743 5 30791
mp 30732 30792 4129
mp 660 30793 4129
mp 657 30794 4129
mp 123 7505 30795
= 3330 876
imp 30797 89
all 30798
imp 30799 89
= 30724 599
= 30726 599
imp 30802 367
imp 30801 30803
imp 30800 30804
= 4478 1377
imp 30806 89
all 30807
imp 30808 89
+ 1265 282
= 30810 606
+ 30750 142
= 30812 606
imp 30813 219
imp 30811 30814
imp 30809 30815
all 30816
= 4524 2871
imp 30818 89
all 30819
imp 30820 89
+ 1378 599
= 30822 777
imp 30823 30766
imp 30821 30824
all 30825
all 30826
spec 30785 127 30788
spec 30827 17 30828
spec 30817 5 30829
spec 30805 1 30830
mp 654 30831 4129
mp 657 30832 4129
mp 660 30833 4129
mp 219 30796 30834
subst 2003 5 1 30835 5070
subst 3608 1 5 30836 7532
refl 30718
law 30838
subst 30728 5 1 30837 30839
= 1 30737
refl 659
law 30842
subst 30841 659 282 4129 30843
subst 10882 659 30718 30840 30844
subst 30725 282 30718 30845 4129
mp 30719 30723 30846
mp 14541 4129 30847
intro 30848
gen 30849
mp 30717 4129 30850
intro 30851
dne 30852
mp 37 4129 30853
intro 30854
gen 30855
mp 677 4129 30856
intro 30857
dne 30858
intro 30859
mp 685 4129 4129
intro 30861
intro 30862
mp 687 4129 30863
intro 30864
dne 30865
mp 685 30860 30866
intro 30867
mp 390 4129 4129
intro 30869
intro 30870
mp 687 4129 30871
intro 30872
dne 30873
mp 390 30868 30874
intro 30875
mp 688 30876 4129
intro 30877
mp 678 4129 4129
intro 30879
intro 30880
mp 680 4129 30881
intro 30882
dne 30883
mp 678 30878 30884
intro 30885
intro 22532
intro 30887
mp 680 4129 30888
intro 30889
dne 30890
mp 673 30886 30891
intro 30892
mp 681 30893 4129
intro 30894
intro 30895
gen 30896
gen 30897
gen 30898
gen 30899
mp 694 30715 30900
intro 30901
s 30724
+ 30903 1
= 30904 30724
imp 30905 89
all 30906
imp 30907 89
spec 196 656 4129
+ 30737 1
= 30910 30724
imp 30911 89
all 30912
imp 30913 89
= 30904 30737
imp 30915 89
all 30916
imp 30917 89
+ 24593 282
s 30919
+ 30920 1
+ 23805 142
= 30921 30922
imp 30923 89
all 30924
imp 30925 89
+ 30922 1
= 30927 5
imp 30928 89
all 30929
imp 30930 89
= 30921 5
imp 30932 89
all 30933
imp 30934 89
imp 30931 30935
imp 30926 30936
* 1377 142
+ 30938 599
s 30939
+ 30940 1
= 30941 17
imp 30942 89
all 30943
imp 30944 89
= 30941 5
imp 30946 89
all 30947
imp 30948 89
imp 123 30949
imp 30945 30950
all 30951
s 656
spec 140 30953 4129
spec 30952 659 30954
spec 30937 656 30955
+ 24135 650
+ 30957 1
= 30958 30737
imp 30959 89
all 30960
imp 30961 89
= 30904 30957
imp 30963 89
all 30964
imp 30965 89
+ 24593 876
= 30921 30967
imp 30968 89
all 30969
imp 30970 89
+ 30967 1
= 30972 5
imp 30973 89
all 30974
imp 30975 89
imp 30976 30935
imp 30971 30977
+ 655 648
spec 30952 30979 30954
spec 30978 659 30980
+ 24135 648
+ 30982 1
= 30983 30957
imp 30984 89
all 30985
imp 30986 89
= 30904 30982
imp 30988 89
all 30989
imp 30990 89
+ 24593 650
= 30921 30992
imp 30993 89
all 30994
imp 30995 89
+ 30992 1
= 30997 5
imp 30998 89
all 30999
imp 31000 89
imp 31001 30935
imp 30996 31002
+ 655 386
spec 30952 31004 30954
spec 31003 30979 31005
= 30953 31004
= 30903 1
imp 31008 30935
spec 125 30953 4129
spec 31009 31004 31010
= 1 30982
addS 655 127
law 31013
refl 31004
law 31015
subst 31012 31004 30953 31014 31016
mp 31007 31011 31017
mp 30991 31006 31018
+ 24135 1
= 31020 24135
imp 31021 89
all 31022
imp 31023 89
+ 24593 1
= 31025 24593
imp 31026 89
all 31027
imp 31028 89
+ 24593 5
= 30997 31030
imp 31031 89
all 31032
imp 31033 89
imp 20441 31034
imp 31029 31035
+ 30938 1
= 31037 30938
imp 31038 89
all 31039
imp 31040 89
+ 30938 17
+ 31042 1
+ 30938 5
= 31043 31044
imp 31045 89
all 31046
imp 31047 89
imp 123 31048
imp 31041 31049
all 31050
+ 28577 1
= 31052 127
imp 31053 89
all 31054
imp 31055 89
+ 28577 17
+ 31057 1
= 31058 150
imp 31059 89
all 31060
imp 31061 89
imp 123 31062
imp 31056 31063
all 31064
all 31065
spec 159 655 4129
spec 31066 655 31067
spec 31051 386 31068
spec 31036 648 31069
spec 107 655 4129
mp 31024 31070 31071
mp 654 31072 4129
mp 30987 31019 31073
mp 30966 30981 31074
+ 1112 1
= 31076 30737
imp 31077 89
all 31078
imp 31079 89
= 30958 1112
imp 31081 89
all 31082
imp 31083 89
= 30972 23805
imp 31085 89
all 31086
imp 31087 89
= 23806 5
imp 31089 89
all 31090
imp 31091 89
imp 31092 30976
imp 31088 31093
+ 30938 1377
+ 31095 1
= 31096 17
imp 31097 89
all 31098
imp 31099 89
= 31096 5
imp 31101 89
all 31102
imp 31103 89
imp 123 31104
imp 31100 31105
all 31106
spec 140 30979 4129
spec 31107 658 31108
spec 31094 659 31109
* 650 183
+ 31111 1
= 31112 1112
imp 31113 89
all 31114
imp 31115 89
= 30958 31111
imp 31117 89
all 31118
imp 31119 89
* 876 386
= 30972 31121
imp 31122 89
all 31123
imp 31124 89
+ 31121 1
= 31126 5
imp 31127 89
all 31128
imp 31129 89
imp 31130 30976
imp 31125 31131
* 648 6
spec 31107 31133 31108
spec 31132 658 31134
= 30979 31133
= 30957 1
imp 31137 30976
spec 125 30979 4129
spec 31138 31133 31139
= 1 31111
mulS 648 5
law 31142
refl 31133
law 31144
subst 31141 31133 30979 31143 31145
mp 31136 31140 31146
mp 31120 31135 31147
= 31126 1265
imp 31149 89
all 31150
imp 31151 89
imp 15477 31152
imp 14651 31153
= 4524 1377
imp 31155 89
all 31156
imp 31157 89
= 23818 1378
imp 31159 89
all 31160
imp 31161 89
imp 123 31162
imp 31158 31163
all 31164
= 3946 127
imp 31166 89
all 31167
imp 31168 89
+ 4479 1
= 31170 163
imp 31171 89
all 31172
imp 31173 89
imp 123 31174
imp 31169 31175
all 31176
all 31177
spec 172 648 4129
spec 31178 648 31179
spec 31165 6 31180
spec 31154 1 31181
mp 14647 31182 14672
mp 201 31183 4129
mp 31116 31148 31184
mp 31084 31110 31185
= 659 659
spec 31078 17 4129
mp 31187 31188 30843
intro 31189
mp 31080 31186 31190
mp 30962 31075 31191
mp 30918 30956 31192
= 659 656
= 30737 1
imp 31195 30931
spec 125 659 4129
spec 31196 656 31197
= 1 30724
refl 656
law 31200
subst 31199 656 282 4129 31201
subst 31195 282 656 31202 4129
mp 31194 31198 31203
mp 30914 31193 31204
mp 30908 30909 31205
intro 31206
imp 219 89
spec 646 1 4129
spec 645 5 31209
mp 31208 31210 4129
mp 201 31207 31211
intro 31212
dne 31213
intro 31214
intro 31215
intro 31216
gen 31217
gen 31218
gen 31219
gen 31220
gen 31221
gen 31222
mp 669 30902 31223
intro 31224
imp 3608 89
spec 225 1 4129
spec 224 5 31227
mp 219 31228 22112
imp 2351 136
spec 125 5 4129
spec 31230 1 31231
subst 3608 1 5 4129 7532
mp 119 31232 31233
mp 123 4129 31234
intro 31235
mp 31226 31229 31236
intro 31237
gen 31238
gen 31239
mp 647 31225 31240
intro 31241
+ 5 273
= 31243 142
spec 19386 273 4129
* 5 515
+ 17 31246
= 31247 1
spec 10132 273 10133
subst 31248 274 142 30690 31249
mp 31244 31245 31250
intro 31251
mp 19388 4129 31252
intro 31253
gen 31254
mp 277 30685 31255
intro 31256
dne 31257
intro 31258
gen 31259
gen 31260
gen 31261
gen 31262
mp 644 31242 31263
intro 31264
s 20335
* 31266 1
* 4160 17
s 31268
= 31267 31269
imp 31270 89
all 31271
imp 31272 89
imp 2304 31273
all 31274
imp 31275 89
all 31276
imp 219 455
imp 332 31278
all 31279
* 6 599
s 31281
* 31282 1
* 28209 17
s 31284
= 31283 31285
imp 31286 89
all 31287
imp 31288 89
imp 510 31289
all 31290
imp 31291 89
all 31292
imp 31293 89
imp 31280 31294
imp 447 31295
spec 529 17 4129
spec 31296 5 31297
mp 580 31298 4129
mp 587 31299 4129
+ 4165 127
= 5 31301
imp 31302 89
all 31303
imp 31304 89
imp 31305 89
imp 30548 31306
imp 31307 89
imp 786 29729
imp 770 31309
all 31310
all 31311
imp 31312 89
imp 31308 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
s 30687
* 514 282
+ 31320 17
* 31319 31321
+ 282 31322
= 31323 549
imp 31324 89
all 31325
imp 31326 89
imp 31327 89
imp 547 31328
imp 31329 89
* 4037 127
s 31331
* 4036 606
+ 31333 142
* 31332 31334
+ 606 31335
= 31336 608
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 605 31341
imp 31342 89
imp 615 31343
imp 598 31344
all 31345
all 31346
imp 31347 89
imp 31330 31348
imp 31349 89
s 405
* 267 142
+ 31352 5
* 31351 31353
+ 142 31354
spec 31316 31355 4129
= 25 514
imp 31357 89
all 31358
imp 31359 89
imp 136 23499
spec 190 5 4129
spec 31361 267 31362
= 143 514
imp 31364 89
all 31365
imp 31366 89
imp 15562 136
imp 20250 31368
imp 123 722
imp 1410 31370
all 31371
spec 140 5 4129
spec 31372 127 31373
spec 31369 267 31374
mp 19302 31375 4129
+ 4912 1
= 31377 514
imp 31378 89
all 31379
imp 31380 89
= 143 4912
imp 31382 89
all 31383
imp 31384 89
= 1425 4956
imp 31386 89
all 31387
imp 31388 89
+ 4956 1
= 31390 5
imp 31391 89
all 31392
imp 31393 89
imp 31394 15562
imp 31389 31395
imp 123 20258
imp 25139 31397
all 31398
spec 140 127 4129
spec 31399 3947 31400
spec 31396 267 31401
= 127 3947
spec 21983 3947 21984
= 1 4912
spec 56 127 4129
refl 3947
law 31407
subst 31405 3947 127 31406 31408
mp 31403 31404 31409
mp 31385 31402 31410
= 143 142
imp 31412 89
all 31413
imp 31414 89
= 31390 655
imp 31416 89
all 31417
imp 31418 89
imp 15562 31419
imp 16640 31420
+ 15858 1
= 31422 1112
imp 31423 89
all 31424
imp 31425 89
imp 123 31426
imp 14733 31427
all 31428
= 31422 163
imp 31430 89
all 31431
imp 31432 89
imp 123 31433
imp 580 31434
all 31435
all 31436
spec 172 51 4129
spec 31437 183 31438
spec 31429 127 31439
spec 31421 127 31440
mp 16636 31441 16649
spec 107 127 4129
mp 31415 31442 31443
mp 31381 31411 31444
mp 31367 31376 31445
mp 31360 31363 31446
mp 547 4129 31447
* 1 31353
+ 31449 142
* 31450 268
+ 31451 5
= 31355 31452
spec 31325 31450 4129
s 557
* 31455 31321
+ 282 31456
* 1 31321
+ 31458 282
* 31459 515
+ 31460 17
= 31457 31461
s 30549
* 4159 599
+ 31464 5
* 31463 31465
+ 599 31466
* 1 31465
+ 31468 599
* 31469 4160
+ 31470 5
= 31467 31471
all 31472
s 30572
* 4036 17
+ 31475 5
* 31474 31476
+ 17 31477
* 1 31476
+ 31479 17
* 31480 4037
+ 31481 5
= 31478 31482
all 31483
all 31484
spec 542 267 4129
spec 31485 142 31486
spec 31473 5 31487
spec 31462 1 31488
mp 31453 31454 31489
intro 31490
mp 31327 31448 31491
intro 31492
mp 31330 4129 31493
= 30627 31335
imp 31495 89
all 31496
imp 31497 89
* 5013 1
= 31499 5
imp 31500 89
all 31501
imp 31502 89
+ 777 5
= 31504 5019
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
imp 5017 31509
imp 31510 89
imp 31503 31511
imp 5026 31512
+ 31464 127
* 31269 31514
= 184 4708
imp 31516 89
all 31517
imp 31518 89
+ 4713 17
= 810 31520
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
imp 31519 31525
imp 31526 89
* 4708 1
= 31528 5
imp 31529 89
all 31530
imp 31531 89
+ 810 5
= 31533 31520
imp 31534 89
all 31535
imp 31536 89
imp 31537 89
imp 31519 31538
imp 31539 89
imp 31532 31540
imp 31527 31541
all 31542
* 5506 1
= 31544 5
imp 31545 89
all 31546
imp 31547 89
+ 1330 5
= 31549 5512
imp 31550 89
all 31551
imp 31552 89
imp 31553 89
imp 5510 31554
imp 31555 89
imp 31548 31556
imp 5519 31557
all 31558
all 31559
+ 1592 5
= 31561 549
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
imp 547 31566
imp 31567 89
imp 561 31568
imp 5542 31569
all 31570
all 31571
all 31572
spec 575 599 4129
spec 31573 282 31574
spec 31560 5 31575
spec 31543 1 31576
spec 31513 31515 31577
mp 615 31578 4129
= 30627 31332
imp 31580 89
all 31581
imp 31582 89
* 5621 142
s 31584
= 31499 31585
imp 31586 89
all 31587
imp 31588 89
* 31585 5
= 31499 31590
imp 31591 89
all 31592
imp 31593 89
imp 31589 31594
= 31528 17
imp 31596 89
all 31597
imp 31598 89
= 31528 69
imp 31600 89
all 31601
imp 31602 89
imp 31599 31603
all 31604
spec 352 31266 4129
spec 31605 31269 31606
spec 31595 31514 31607
* 6 606
s 31609
* 31610 1
= 31611 31585
imp 31612 89
all 31613
imp 31614 89
imp 7584 31615
spec 31616 5 4129
mp 598 31617 4129
mp 31583 31608 31618
mp 31498 31579 31619
intro 31620
intro 31621
gen 31622
gen 31623
mp 31347 31494 31624
intro 31625
mp 31350 31356 31626
intro 31627
mp 31318 4129 31628
intro 31629
gen 31630
mp 31277 31300 31631
intro 31632
dne 31633
intro 31634
intro 31635
intro 31636
gen 31637
gen 31638
gen 31639
gen 31640
mp 639 31265 31641
intro 31642
mp 547 4129 4129
intro 31644
intro 31645
mp 555 4129 31646
intro 31647
dne 31648
mp 547 4129 31649
mp 553 4129 4129
intro 31651
intro 31652
mp 555 4129 31653
intro 31654
dne 31655
= 5823 31301
imp 31657 89
all 31658
imp 31659 89
= 30549 17
imp 31661 89
all 31662
+ 4042 142
= 12317 31664
imp 31665 89
all 31666
imp 31667 89
* 8 4160
+ 31669 127
= 5823 31670
spec 31666 8 4129
* 18 4037
+ 31673 142
= 3397 31674
* 5 4160
+ 31676 127
refl 599
law 31678
subst 2547 599 31677 4129 31679
* 17 4037
+ 31681 142
+ 31682 1
= 31683 31674
* 4037 5
= 1 31685
refl 30549
law 31687
subst 31686 30549 17 4129 31688
subst 1746 17 30549 31689 9467
+ 31682 31685
= 31691 1
* 1 19006
* 5 19006
+ 283 127
+ 31694 31695
+ 5 31696
+ 14137 31697
+ 31693 31698
+ 1 31699
= 1 31674
= 31674 1
+ 31694 283
+ 5 31703
+ 14137 31704
+ 31693 31705
+ 1 31706
+ 31707 127
* 5 15268
* 17 15268
+ 31710 12015
+ 17 31711
+ 1018 31712
+ 31709 31713
+ 5 31714
+ 31715 142
= 31716 1
+ 31706 127
+ 1 31718
+ 31714 142
+ 5 31720
= 31721 8
= 31720 1
+ 31705 127
+ 31693 31724
+ 31713 142
+ 31709 31726
+ 31709 1
= 31727 31728
= 31726 1
+ 31704 127
+ 14137 31731
+ 31712 142
+ 1018 31733
+ 1018 1
= 31734 31735
= 31733 1
+ 31703 127
+ 5 31738
+ 31711 142
+ 17 31740
= 31741 25
+ 31711 1
+ 12015 1
+ 31710 31744
= 31743 31745
* 127 15274
+ 31747 5
+ 31748 1
+ 31747 8
= 31749 31750
all 31751
spec 23 31694 4129
spec 31752 283 31753
spec 31746 127 31754
refl 31739
law 31756
subst 31742 31738 31696 31755 31757
+ 31712 1
+ 17 31743
= 31759 31760
spec 10161 31703 10162
spec 31761 127 31762
subst 31737 31739 31697 31758 31763
refl 31732
law 31765
subst 31736 31731 31697 31764 31766
+ 31713 1
+ 1018 31759
= 31768 31769
+ 21161 5
+ 31771 1
+ 21161 8
= 31772 31773
all 31774
spec 23 14137 4129
spec 31775 31704 31776
spec 31770 127 31777
subst 31730 31732 31698 31767 31778
refl 31725
law 31780
subst 31729 31724 31698 31779 31781
+ 31714 1
+ 31709 31768
= 31783 31784
* 17 15274
+ 31786 5
+ 31787 1
+ 31786 8
= 31788 31789
all 31790
spec 23 31693 4129
spec 31791 31705 31792
spec 31785 127 31793
subst 31723 31725 31699 31782 31794
refl 31719
law 31796
subst 31722 31718 31699 31795 31797
+ 31715 1
+ 5 31783
= 31799 31800
spec 22 31706 10097
spec 31801 127 31802
subst 31717 31719 31700 31798 31803
= 31674 5679
= 31673 1
+ 19006 282
+ 51 31807
* 13 31808
+ 15268 599
+ 51 31810
* 4091 31811
= 31812 1
+ 31693 14137
+ 1 31814
+ 31815 31704
+ 31709 1018
+ 5 31817
+ 31818 31712
= 31819 1
+ 31814 31704
+ 1 31821
+ 31817 31712
+ 5 31823
= 31824 8
+ 31817 1
+ 31709 31735
= 31826 31827
spec 31791 14137 31792
spec 31828 31704 31829
refl 31822
law 31831
subst 31825 31821 31706 31830 31832
+ 31818 1
+ 5 31826
= 31834 31835
spec 22 31814 10097
spec 31836 31704 31837
subst 31820 31822 31707 31833 31838
* 1 31808
* 5 31808
+ 31840 31841
* 5 31811
* 17 31811
+ 31843 31844
= 31845 1
+ 31815 31841
+ 31818 31844
= 31848 31834
= 31844 1
* 5 51
* 5 31807
+ 31851 31852
* 17 31810
+ 12087 31854
= 31855 1
+ 5 31852
+ 17 31854
= 31858 25
+ 15268 1
* 17 31860
+ 31710 70
= 31861 31862
* 127 8
+ 163 341
= 31864 31865
all 31866
spec 74 5 4129
spec 31867 19006 31868
spec 31863 282 31869
refl 31857
law 31871
subst 31859 31852 31703 31870 31872
+ 1 31854
= 31855 31874
refl 31853
law 31876
subst 31875 31851 5 26848 31877
subst 31856 31857 31704 31873 31878
* 17 319
+ 12087 70
= 31880 31881
spec 31867 51 31868
spec 31882 31807 31883
subst 31850 31853 31704 31879 31884
refl 31847
law 31886
subst 31849 31841 31704 31885 31887
+ 1 31844
= 31845 31889
= 31843 1
* 1 31807
+ 52 31892
* 5 31810
+ 31851 31894
= 31895 1
+ 1 31892
+ 5 31894
= 31898 8
* 5 31860
+ 31709 59
= 31900 31901
spec 74 1 4129
spec 73 19006 31903
spec 31902 282 31904
refl 31897
law 31906
subst 31899 31892 31814 31905 31907
+ 1 31894
= 31895 31909
spec 53 1 4129
refl 31893
law 31912
subst 31910 52 1 31911 31913
subst 31896 31897 31815 31908 31914
* 5 319
+ 31851 59
= 31916 31917
spec 73 51 31903
spec 31918 31807 31919
subst 31891 31893 31815 31915 31920
refl 31842
law 31922
subst 31890 31840 31815 31921 31923
subst 31846 31847 31816 31888 31924
* 4091 1
+ 59 70
= 31926 31927
spec 80 1 4129
spec 79 5 31929
spec 31928 31808 31930
subst 31813 31842 31816 31925 31931
subst 31813 31816 31707 31839 31932
* 13 4160
* 4091 4037
= 31935 31926
= 4037 1
+ 31807 51
+ 31810 51
= 31939 1
+ 19006 10064
+ 15268 319
+ 51 31860
= 31942 31943
+ 15274 8
+ 5 15286
= 31945 31946
all 31947
spec 34 19006 4129
spec 31948 51 31949
spec 31944 282 31950
+ 19006 10106
+ 15268 10108
= 31953 31860
refl 31952
law 31955
subst 31954 10106 10064 10107 31956
+ 31810 1
+ 15268 1584
= 31958 31959
+ 15274 5
+ 31961 1
= 31962 31945
all 31963
spec 23 19006 4129
spec 31964 282 31965
spec 31960 51 31966
subst 31940 31952 31941 31957 31967
subst 31940 31941 31808 31951 31968
s 31807
= 1 31939
+ 31807 0
s 31972
+ 31810 0
s 31974
= 31975 208
add0 31807
law 31977
refl 31973
law 31979
subst 31976 31972 31807 31978 31980
addS 31807 0
law 31982
subst 31940 31973 31970 31981 31983
refl 31938
law 31985
subst 31971 31938 31970 31984 31986
= 4037 208
= 4036 1
* 11445 282
* 10064 599
= 31991 1
+ 282 19006
spec 5826 19006 5827
+ 4956 19006
+ 4897 15268
+ 1 15268
= 31996 31997
spec 56 282 4129
refl 31995
law 32000
subst 31998 4956 282 31999 32001
* 10064 1
+ 55 1364
= 32003 32004
spec 12153 142 12154
spec 32005 282 32006
subst 31992 31995 31993 32002 32007
subst 31992 31993 31807 31994 32008
= 4036 13133
refl 4159
law 32011
subst 32010 648 11445 15384 32012
subst 31989 31990 31807 32009 32013
refl 4160
law 32015
subst 31988 4159 31807 32014 32016
subst 31937 31970 31938 31987 32017
subst 31937 31938 31808 31969 32018
refl 31934
law 32020
subst 31936 4160 31808 32019 32021
= 31673 4042
refl 31669
law 32024
subst 32023 8 13 10134 32025
subst 31806 31934 31809 32022 32026
subst 31806 31809 31707 31933 32027
refl 31670
law 32029
subst 31805 31669 31707 32028 32030
subst 31702 31708 31700 31804 32031
subst 31701 31670 31700 32032 32030
+ 31697 31815
+ 12015 142
+ 31710 32035
+ 17 32036
+ 32037 31818
= 32038 1
+ 14137 31696
+ 31693 32040
+ 1 32041
+ 5 32042
+ 1018 32036
+ 31709 32044
+ 5 32045
+ 17 32046
= 32047 1
+ 5 32041
+ 1 32049
+ 17 32045
+ 5 32051
= 32052 8
= 32051 1
+ 5 32040
+ 31693 32055
+ 17 32044
+ 31709 32057
= 32058 31728
+ 17 31735
+ 1018 25
= 32060 32061
spec 10088 14137 10089
spec 32062 31696 32063
refl 32056
law 32065
subst 32059 32055 31698 32064 32066
+ 17 31728
+ 31709 25
= 32068 32069
spec 10088 31693 10089
spec 32070 32040 32071
subst 32054 32056 31699 32067 32072
refl 32050
law 32074
subst 32053 32049 31699 32073 32075
spec 32 32041 10181
subst 32048 32050 31700 32076 32077
+ 31696 31815
+ 5 32079
+ 32036 31818
+ 17 32081
= 32082 25
= 32081 1
+ 14137 31695
+ 31693 32085
+ 1 32086
+ 31694 32087
+ 1018 32035
+ 31709 32089
+ 5 32090
+ 31710 32091
= 32092 1
+ 31694 32086
+ 1 32094
+ 31710 32090
+ 5 32096
= 32097 8
= 32096 1
+ 31694 32085
+ 31693 32100
+ 31710 32089
+ 31709 32102
= 32103 31728
+ 31710 31735
+ 31710 1
+ 1018 32106
= 32105 32107
+ 31747 1
+ 5 32109
= 31750 32110
all 32111
spec 34 31694 4129
spec 32112 14137 32113
spec 32108 31695 32114
refl 32101
law 32116
subst 32104 32100 32040 32115 32117
+ 31710 31728
+ 31709 32106
= 32119 32120
spec 32112 31693 32113
spec 32121 32085 32122
subst 32099 32101 32041 32118 32123
refl 32095
law 32125
subst 32098 32094 32041 32124 32126
+ 31710 8
+ 5 32106
= 32128 32129
spec 32112 1 32113
spec 32130 32086 32131
subst 32093 32095 32042 32127 32132
+ 31695 31815
+ 31694 32134
+ 32035 31818
+ 31710 32136
= 32137 32106
= 32136 1
+ 14137 127
+ 31693 32140
+ 1 32141
+ 283 32142
+ 1018 142
+ 31709 32144
+ 5 32145
+ 12015 32146
= 32147 1
+ 283 32141
+ 1 32149
+ 12015 32145
+ 5 32151
= 32152 8
= 32151 1
+ 283 32140
+ 31693 32155
+ 12015 32144
+ 31709 32157
= 32158 31728
+ 12015 31735
+ 1018 31744
= 32160 32161
+ 12030 8
+ 5 12241
= 32163 32164
all 32165
spec 34 283 4129
spec 32166 14137 32167
spec 32162 127 32168
refl 32156
law 32170
subst 32159 32155 32085 32169 32171
+ 12015 31728
+ 31709 31744
= 32173 32174
spec 32166 31693 32167
spec 32175 32140 32176
subst 32154 32156 32086 32172 32177
refl 32150
law 32179
subst 32153 32149 32086 32178 32180
+ 12015 8
+ 5 31744
= 32182 32183
spec 32166 1 32167
spec 32184 32141 32185
subst 32148 32150 32087 32181 32186
+ 127 31815
+ 283 32188
+ 142 31818
+ 12015 32190
= 32191 31744
= 32190 1
+ 127 31814
+ 1 32194
+ 142 31817
+ 5 32196
= 32197 8
= 32196 1
+ 127 14137
+ 31693 32200
+ 142 1018
+ 31709 32202
= 32203 31728
spec 11497 14137 11498
refl 32201
law 32206
subst 32204 32200 32140 32205 32207
+ 142 31728
+ 31709 143
= 32209 32210
spec 5817 31693 5818
spec 32211 14137 32212
subst 32199 32201 32141 32208 32213
refl 32195
law 32215
subst 32198 32194 32141 32214 32216
spec 5817 1 5818
spec 12228 31814 32218
subst 32193 32195 32142 32217 32219
refl 32189
law 32221
subst 32192 32188 32142 32220 32222
+ 32035 1
+ 12015 143
= 32224 32225
+ 12030 5
+ 32227 1
= 32228 32163
all 32229
spec 23 283 4129
spec 32230 127 32231
spec 32226 31815 32232
subst 32139 32189 32143 32223 32233
subst 32139 32143 32087 32187 32234
refl 32135
law 32236
subst 32138 32134 32087 32235 32237
+ 32036 1
+ 31710 32224
= 32239 32240
spec 31752 31695 31753
spec 32241 31815 32242
subst 32084 32135 32088 32238 32243
subst 32084 32088 32042 32133 32244
refl 32080
law 32246
subst 32083 32079 32042 32245 32247
+ 32037 1
+ 17 32239
= 32249 32250
spec 10161 31696 10162
spec 32251 31815 32252
subst 32039 32080 32043 32248 32253
subst 32039 32043 31700 32078 32254
+ 31697 30549
+ 32037 31685
= 32257 32249
= 31685 1
* 31808 1
* 31811 5
= 32261 1
* 31807 1
+ 55 32263
* 31810 5
+ 248 32265
= 32266 1
+ 1 32263
+ 5 32265
= 32269 8
= 32265 1
+ 26412 1364
* 15268 5
+ 32273 19080
= 32274 1
+ 31693 1364
+ 31709 19080
= 32277 31728
= 1635 13133
spec 66 282 4129
spec 32279 1 32280
refl 32276
law 32282
subst 32278 1364 14137 32281 32283
= 32274 22132
= 32273 1
* 142 14137
* 282 1018
= 32288 1
* 3261 282
* 283 1
* 5 1364
= 32291 32292
spec 85 142 13864
spec 32293 282 32294
* 1509 282
* 2210 599
= 32297 13133
spec 26383 1 26384
refl 32296
law 32300
subst 32298 1509 3261 32299 32301
= 1 32297
spec 27803 1 27804
spec 18307 282 32304
subst 32303 32296 32287 32305 32301
subst 32289 32296 32290 32302 32306
subst 32289 32290 31693 32295 32307
* 282 19080
= 32309 1364
refl 26413
law 32311
subst 32310 1364 14137 32281 32312
* 15268 1
* 282 1635
= 32314 32315
spec 27803 282 27804
spec 32316 1 32317
subst 32286 26413 32287 32313 32318
subst 32286 32287 31693 32308 32319
refl 32272
law 32321
subst 32285 26412 31693 32320 32322
subst 32275 32276 31814 32284 32323
* 31810 1
+ 32314 1635
= 32325 32326
* 31961 1
* 15274 1
+ 32329 59
= 32328 32330
all 32331
spec 80 19006 4129
spec 32332 282 32333
spec 32327 1 32334
subst 32271 32272 31814 32324 32335
refl 32268
law 32337
subst 32270 32263 31814 32336 32338
+ 1 32265
= 32266 32340
refl 32264
law 32342
subst 32341 55 1 12768 32343
subst 32267 32268 31815 32339 32344
* 31811 1
+ 55 32325
= 32346 32347
spec 12153 31807 12154
spec 32348 1 32349
subst 32262 32264 31815 32345 32350
= 31685 64
subst 32352 4160 31808 32019 31688
subst 32259 32260 31815 32351 32353
refl 32256
law 32355
subst 32258 30549 31815 32354 32356
+ 1 31685
= 31691 32358
= 31682 1
= 31682 5679
= 31681 1
= 31681 70
refl 31676
law 32364
subst 32363 4160 31808 32019 32365
subst 32362 31841 31704 31885 32366
refl 31677
law 32368
subst 32361 31676 31704 32367 32369
subst 32360 31731 31697 31764 32370
+ 31677 30549
refl 32372
law 32373
subst 32359 31677 31697 32371 32374
subst 31692 32256 32034 32357 32375
subst 31692 32034 31700 32255 32376
subst 31692 31700 31670 32033 32377
subst 31684 30549 17 31690 32378
subst 31675 31677 599 31680 32379
mp 31671 31672 32380
intro 32381
mp 31668 4129 32382
intro 32383
gen 32384
mp 31663 4129 32385
intro 32386
dne 32387
mp 31660 4129 32388
intro 32389
gen 32390
mp 552 31656 32391
intro 32392
dne 32393
mp 566 31650 32394
intro 32395
intro 32396
intro 32397
gen 32398
gen 32399
gen 32400
gen 32401
gen 32402
mp 576 31643 32403
intro 32404
* 753 2337
+ 127 32406
= 32407 1
* 127 127
* 17 32409
* 1 32410
+ 17 2464
+ 5 32412
+ 32411 32413
+ 18258 32414
+ 13858 32415
+ 64 32416
* 5 2337
+ 32418 127
* 32419 648
+ 32420 17
= 1 32421
= 32421 1
+ 32411 32412
+ 18258 32424
+ 13858 32425
+ 64 32426
+ 32427 5
* 5 2459
* 142 142
* 127 32430
* 5 32431
+ 127 12769
+ 32432 32433
+ 18260 32434
+ 32429 32435
+ 13847 32436
+ 32437 17
= 32438 1
+ 32426 5
+ 64 32440
+ 32436 17
+ 13847 32442
+ 13847 1
= 32443 32444
= 32442 1
+ 32425 5
+ 13858 32447
+ 32435 17
+ 32429 32449
+ 32429 1
= 32450 32451
= 32449 1
+ 32424 5
+ 18258 32454
+ 32434 17
+ 18260 32456
+ 18260 1
= 32457 32458
= 32456 1
+ 32412 5
+ 32411 32461
+ 32433 17
+ 32432 32463
+ 32432 1
= 32464 32465
= 32463 1
+ 5 2464
+ 17 32468
+ 127 25
+ 17 128
= 32470 32471
spec 12229 5 12230
spec 32472 2464 32473
+ 2464 5
+ 17 32475
+ 12769 17
+ 127 32477
= 32478 128
+ 12769 1
+ 1 12769
= 32480 32481
spec 15 2464 4129
spec 32482 5 32483
refl 32476
law 32485
subst 32479 32475 32468 32484 32486
+ 32433 1
+ 127 32480
= 32488 32489
spec 12280 2464 12281
spec 32490 5 32491
subst 32467 32476 32469 32487 32492
subst 32467 32469 32413 32474 32493
refl 32462
law 32495
subst 32466 32461 32413 32494 32496
+ 32434 1
+ 32432 32488
= 32498 32499
* 282 282
* 142 32501
* 17 32502
+ 32503 5
+ 32504 1
+ 32503 8
= 32505 32506
all 32507
spec 23 32411 4129
spec 32508 32412 32509
spec 32500 5 32510
subst 32460 32462 32414 32497 32511
refl 32455
law 32513
subst 32459 32454 32414 32512 32514
+ 32435 1
+ 18260 32498
= 32516 32517
* 17 19006
+ 32519 5
+ 32520 1
+ 32519 8
= 32521 32522
all 32523
spec 23 18258 4129
spec 32524 32424 32525
spec 32518 5 32526
subst 32453 32455 32415 32515 32527
refl 32448
law 32529
subst 32452 32447 32415 32528 32530
+ 32436 1
+ 32429 32516
= 32532 32533
* 17 884
+ 32535 5
+ 32536 1
+ 32535 8
= 32537 32538
all 32539
spec 23 13858 4129
spec 32540 32425 32541
spec 32534 5 32542
subst 32446 32448 32416 32531 32543
refl 32441
law 32545
subst 32445 32440 32416 32544 32546
+ 32437 1
+ 13847 32532
= 32548 32549
+ 32475 1
+ 2464 8
= 32551 32552
all 32553
spec 23 64 4129
spec 32554 32426 32555
spec 32550 5 32556
subst 32439 32441 32417 32547 32557
= 32421 42
= 32420 1
+ 18258 17
+ 64 32561
* 32562 11475
+ 18260 127
+ 13847 32564
* 32565 11445
= 32566 1
+ 64 13858
+ 32568 32425
+ 13847 32429
+ 32570 1
+ 13847 32451
= 32571 32572
spec 32554 13858 32555
spec 32573 32425 32574
* 64 11475
* 32561 11475
+ 32576 32577
* 13847 11445
* 32564 11445
+ 32579 32580
= 32581 1
+ 32568 32577
+ 32570 32580
= 32584 32571
= 32580 1
+ 18258 32411
+ 32587 32412
+ 18260 32432
+ 32589 1
+ 18260 32465
= 32590 32591
spec 32524 32411 32525
spec 32592 32412 32593
* 18258 11475
* 17 11475
+ 32595 32596
* 18260 11445
* 127 11445
+ 32598 32599
= 32600 1
+ 32587 32596
+ 32589 32599
= 32603 32590
= 32599 1
+ 12087 2464
+ 12089 12769
= 32607 32481
refl 32606
law 32609
subst 32608 12087 17 12093 32610
spec 12099 127 12105
subst 32605 32606 32412 32611 32612
refl 32602
law 32614
subst 32604 32596 32412 32613 32615
+ 1 32599
= 32600 32617
= 32598 1
* 18258 51
* 18258 127
+ 32620 32621
* 18260 51
* 18260 142
+ 32623 32624
= 32625 1
+ 18258 32621
+ 18260 32624
= 32628 32458
= 32624 1
* 2464 127
* 1 32631
* 12769 142
* 5 32633
= 32634 59
spec 19254 127 19255
refl 32632
law 32637
subst 32635 32631 32410 32636 32638
* 18260 1
* 5 19252
= 32640 32641
spec 85 2464 13864
spec 32642 127 32643
subst 32630 32632 32411 32639 32644
refl 32627
law 32646
subst 32629 32621 32411 32645 32647
+ 1 32624
= 32625 32649
spec 53 18258 4129
refl 32622
law 32652
subst 32650 32620 18258 32651 32653
subst 32626 32627 32587 32648 32654
* 18260 319
+ 32623 32640
= 32656 32657
* 32519 8
* 32519 5
* 32519 1
+ 32660 32661
= 32659 32662
all 32663
spec 74 18258 4129
spec 32664 51 32665
spec 32658 127 32666
subst 32619 32622 32587 32655 32667
refl 32597
law 32669
subst 32618 32595 32587 32668 32670
subst 32601 32602 32588 32616 32671
* 32564 1
+ 32640 341
= 32673 32674
* 32520 1
+ 32661 59
= 32676 32677
all 32678
spec 80 18258 4129
spec 32679 17 32680
spec 32675 11475 32681
subst 32586 32597 32588 32672 32682
subst 32586 32588 32425 32594 32683
refl 32583
law 32685
subst 32585 32577 32425 32684 32686
+ 1 32580
= 32581 32688
= 32579 1
* 64 51
+ 32691 13707
* 13847 51
+ 32693 13848
= 32694 1
+ 64 13707
+ 13847 13848
= 32697 32444
refl 32696
law 32699
subst 32698 13707 13858 13866 32700
+ 1 13848
= 32694 32702
spec 53 64 4129
refl 32692
law 32705
subst 32703 32691 64 32704 32706
subst 32695 32696 32568 32701 32707
* 13847 319
+ 32693 13861
= 32709 32710
* 2464 8
* 2464 5
+ 32713 19220
= 32712 32714
all 32715
spec 74 64 4129
spec 32716 51 32717
spec 32711 127 32718
subst 32690 32692 32568 32708 32719
refl 32578
law 32721
subst 32689 32576 32568 32720 32722
subst 32582 32583 32569 32687 32723
* 32565 1
+ 13861 32673
= 32725 32726
* 32475 1
+ 19220 59
= 32728 32729
all 32730
spec 80 64 4129
spec 32731 32561 32732
spec 32727 11475 32733
subst 32567 32578 32569 32724 32734
subst 32567 32569 32427 32575 32735
* 32562 386
* 32565 648
= 32738 32725
refl 32737
law 32740
subst 32739 386 11475 23773 32741
* 1 648
= 32420 32743
= 32419 1
+ 64 18258
+ 32746 17
+ 13847 18260
+ 32748 1
+ 13847 32458
= 32749 32750
spec 32554 18258 32555
spec 32751 17 32752
= 32419 3397
= 32418 1
* 1 32468
* 5 25
+ 13847 59
= 32757 32758
spec 73 5 31903
spec 32759 2464 32760
= 32418 59
= 2337 1
= 2337 42
refl 532
law 32765
subst 32764 436 2464 14365 32766
subst 32763 32475 32468 32484 32767
refl 535
law 32769
subst 32762 532 32468 32768 32770
subst 32755 32756 32746 32761 32771
refl 536
law 32773
subst 32754 535 32746 32772 32774
subst 32745 32747 32562 32753 32775
refl 537
law 32777
subst 32744 536 32562 32776 32778
subst 32560 32737 32563 32742 32779
subst 32560 32563 32427 32736 32780
refl 538
law 32782
subst 32559 537 32427 32781 32783
subst 32423 32428 32417 32558 32784
subst 32422 538 32417 32785 32783
+ 32411 32468
+ 18258 32787
+ 13858 32788
+ 64 32789
+ 17 32790
+ 17 12769
+ 32432 32792
+ 18260 32793
+ 32429 32794
+ 13847 32795
+ 127 32796
= 32797 1
+ 17 32789
+ 64 32799
+ 127 32795
+ 13847 32801
= 32802 32444
= 32801 1
+ 17 32788
+ 13858 32805
+ 127 32794
+ 32429 32807
= 32808 32451
= 32807 1
+ 17 32787
+ 18258 32811
+ 127 32793
+ 18260 32813
= 32814 32458
= 32813 1
+ 32411 32469
+ 127 32792
+ 32432 32818
= 32819 32465
refl 32817
law 32821
subst 32820 32469 32413 32474 32822
+ 127 32465
+ 32432 128
= 32824 32825
spec 12229 32411 12230
spec 32826 32468 32827
subst 32816 32817 32414 32823 32828
refl 32812
law 32830
subst 32815 32811 32414 32829 32831
+ 127 32458
+ 18260 128
= 32833 32834
spec 12229 18258 12230
spec 32835 32787 32836
subst 32810 32812 32415 32832 32837
refl 32806
law 32839
subst 32809 32805 32415 32838 32840
+ 127 32451
+ 32429 128
= 32842 32843
spec 12229 13858 12230
spec 32844 32788 32845
subst 32804 32806 32416 32841 32846
refl 32800
law 32848
subst 32803 32799 32416 32847 32849
+ 127 32444
+ 13847 128
= 32851 32852
spec 12229 64 12230
spec 32853 32789 32854
subst 32798 32800 32417 32850 32855
= 32407 128
= 32406 1
+ 1 1139
+ 51 32859
* 32860 32468
+ 5 13851
+ 51 32862
* 32863 32792
= 32864 1
+ 13858 32587
+ 64 32866
+ 32468 32867
+ 32429 32589
+ 13847 32869
+ 32792 32870
= 32871 1
+ 32411 2464
+ 18258 32873
+ 13858 32874
+ 64 32875
+ 5 32876
+ 32432 12769
+ 18260 32878
+ 32429 32879
+ 13847 32880
+ 17 32881
= 32882 1
+ 5 32875
+ 64 32884
+ 17 32880
+ 13847 32886
= 32887 32444
= 32886 1
+ 5 32874
+ 13858 32890
+ 17 32879
+ 32429 32892
= 32893 32451
= 32892 1
+ 5 32873
+ 18258 32896
+ 17 32878
+ 18260 32898
= 32899 32458
+ 17 32465
+ 32432 25
= 32901 32902
spec 10088 32411 10089
spec 32903 2464 32904
refl 32897
law 32906
subst 32900 32896 32787 32905 32907
+ 17 32458
+ 18260 25
= 32909 32910
spec 10088 18258 10089
spec 32911 32873 32912
subst 32895 32897 32788 32908 32913
refl 32891
law 32915
subst 32894 32890 32788 32914 32916
+ 17 32451
+ 32429 25
= 32918 32919
spec 10088 13858 10089
spec 32920 32874 32921
subst 32889 32891 32789 32917 32922
refl 32885
law 32924
subst 32888 32884 32789 32923 32925
+ 17 32444
+ 13847 25
= 32927 32928
spec 10088 64 10089
spec 32929 32875 32930
subst 32883 32885 32790 32926 32931
+ 2464 32867
+ 5 32933
+ 12769 32870
+ 17 32935
= 32936 25
= 32935 1
+ 2464 32866
+ 64 32939
+ 12769 32869
+ 13847 32941
= 32942 32444
= 32941 1
+ 2464 32587
+ 13858 32945
+ 12769 32589
+ 32429 32947
= 32948 32451
= 32947 1
+ 2464 32411
+ 18258 32951
+ 12769 32432
+ 18260 32953
= 32954 32458
spec 32482 32411 32483
refl 32952
law 32957
subst 32955 32951 32873 32956 32958
+ 12769 32458
+ 18260 32480
= 32960 32961
+ 19006 8
+ 19006 1
+ 5 32964
= 32963 32965
all 32966
spec 34 2464 4129
spec 32967 18258 32968
spec 32962 32411 32969
subst 32950 32952 32874 32959 32970
refl 32946
law 32972
subst 32949 32945 32874 32971 32973
+ 12769 32451
+ 32429 32480
= 32975 32976
spec 32967 13858 32968
spec 32977 32587 32978
subst 32944 32946 32875 32974 32979
refl 32940
law 32981
subst 32943 32939 32875 32980 32982
+ 12769 32444
+ 13847 32480
= 32984 32985
spec 32967 64 32968
spec 32986 32866 32987
subst 32938 32940 32876 32983 32988
refl 32934
law 32990
subst 32937 32933 32876 32989 32991
+ 32792 1
+ 17 32480
= 32993 32994
spec 10161 2464 10162
spec 32995 32867 32996
subst 32872 32934 32877 32992 32997
subst 32872 32877 32790 32932 32998
* 51 32468
* 32859 32468
+ 33000 33001
* 51 32792
* 32862 32792
+ 33003 33004
= 33005 1
+ 32468 33001
+ 32792 33004
= 33008 32993
= 33004 1
+ 13858 32411
+ 32746 33011
+ 32429 32432
+ 32748 33013
= 33014 1
+ 18258 33011
+ 64 33016
+ 18260 33013
+ 13847 33018
= 33019 32444
+ 18260 32451
+ 32429 32458
= 33021 33022
+ 32519 1
+ 5 33024
= 32522 33025
all 33026
spec 34 18258 4129
spec 33027 13858 33028
spec 33023 32411 33029
refl 33017
law 33031
subst 33020 33016 32866 33030 33032
spec 32751 33011 32752
subst 33015 33017 32867 33033 33034
* 1139 32468
+ 32756 33036
* 5 32792
* 13851 32792
+ 33038 33039
= 33040 1
+ 32746 33036
+ 32748 33039
= 33043 32749
= 33039 1
* 1139 5
* 1139 2464
+ 33046 33047
* 13851 17
* 13851 12769
+ 33049 33050
= 33051 1
+ 13858 33047
+ 32429 33050
= 33054 32451
= 33050 1
* 127 2464
* 1 33057
* 142 12769
* 5 33059
= 33060 59
= 33059 1
* 436 127
* 2336 142
= 33064 3261
refl 33063
law 33066
subst 33065 436 2464 14365 33067
= 1 33064
* 142 341
= 19201 33070
spec 18308 17 18309
spec 33071 127 33072
subst 33069 33063 33057 33073 33067
subst 33062 33063 32631 33068 33074
subst 33062 32631 32410 32636 33075
refl 33058
law 33077
subst 33061 33057 32410 33076 33078
spec 18291 2464 18292
subst 33056 33058 32411 33079 33080
refl 33053
law 33082
subst 33055 33047 32411 33081 33083
+ 1 33050
= 33051 33085
= 33049 1
* 5 161
= 33088 59
refl 17318
law 33090
subst 33089 163 13857 23601 33091
spec 18291 5 18292
subst 33087 17318 13858 33092 33093
refl 33048
law 33095
subst 33086 33046 13858 33094 33096
subst 33052 33053 33011 33084 33097
* 13851 25
+ 33049 18289
= 33099 33100
* 2454 8
* 2454 5
* 2454 1
+ 33103 33104
= 33102 33105
all 33106
spec 74 1139 4129
spec 33107 5 33108
spec 33101 2464 33109
subst 33045 33048 33011 33098 33110
refl 33042
law 33112
subst 33044 33036 33011 33111 33113
+ 1 33039
= 33040 33115
refl 33037
law 33117
subst 33116 32756 32746 32761 33118
subst 33041 33042 33012 33114 33119
* 32862 1
+ 59 18289
= 33121 33122
spec 79 1139 31929
spec 33123 32468 33124
subst 33010 33037 33012 33120 33125
subst 33010 33012 32867 33035 33126
refl 33007
law 33128
subst 33009 33001 32867 33127 33129
+ 1 33004
= 33005 33131
= 33003 1
* 51 2464
+ 248 33134
* 51 12769
+ 15858 33136
= 33137 1
+ 5 33134
+ 17 33136
= 33140 25
spec 56 2464 4129
refl 33139
law 33143
subst 33141 33134 2464 33142 33144
+ 1 33136
= 33137 33146
refl 33135
law 33148
subst 33147 248 5 23748 33149
subst 33138 33139 32468 33145 33150
* 51 25
+ 15858 55
= 33152 33153
spec 12138 5 12139
spec 33154 2464 33155
subst 33133 33135 32468 33151 33156
refl 33002
law 33158
subst 33132 33000 32468 33157 33159
subst 33006 33007 32868 33130 33160
* 32863 1
+ 55 33121
= 33162 33163
spec 12153 32859 12154
spec 33164 32468 33165
subst 32865 33002 32868 33161 33166
subst 32865 32868 32790 32999 33167
* 32860 532
* 32863 2337
= 33170 33162
refl 33169
law 33172
subst 33171 532 32468 32768 33173
* 1 2337
= 32406 33175
= 753 1
+ 32859 51
+ 32862 51
= 33179 1
+ 51 1139
+ 1 33181
spec 10073 1139 10075
+ 1139 51
+ 1 33184
+ 13851 51
+ 5 33186
= 33187 8
+ 13851 1
+ 1 13851
= 33189 33190
spec 15 1139 4129
spec 33191 51 33192
refl 33185
law 33194
subst 33188 33184 33181 33193 33195
+ 32862 1
+ 5 33189
= 33197 33198
spec 22 1139 10097
spec 33199 51 33200
subst 33180 33185 33182 33196 33201
subst 33180 33182 32860 33183 33202
s 32859
= 1 33179
+ 32859 0
s 33206
+ 32862 0
s 33208
= 33209 208
add0 32859
law 33211
refl 33207
law 33213
subst 33210 33206 32859 33212 33214
addS 32859 0
law 33216
subst 33180 33207 33204 33215 33217
refl 33178
law 33219
subst 33205 33178 33204 33218 33220
= 753 208
= 655 1
* 11445 5
= 33224 1
+ 248 2242
= 33226 1
+ 1 341
+ 5 2242
= 33229 8
refl 33228
law 33231
subst 33230 341 1139 18297 33232
+ 1 2242
= 33226 33234
refl 12148
law 33236
subst 33235 55 1 12768 33237
subst 33227 33228 32859 33233 33238
spec 23755 1 23756
subst 33225 12148 32859 33239 33240
= 655 64
refl 391
law 33243
subst 33242 386 11475 23773 33244
subst 33223 12147 32859 33241 33245
refl 531
law 33247
subst 33222 391 32859 33246 33248
subst 33177 33204 33178 33221 33249
subst 33177 33178 32860 33203 33250
refl 533
law 33252
subst 33176 531 32860 33251 33253
subst 32858 33169 32861 33174 33254
subst 32858 32861 32790 33168 33255
refl 534
law 33257
subst 32857 533 32790 33256 33258
subst 32408 32791 32417 32856 33259
subst 32408 32417 538 32786 33260
gen 33261
gen 33262
gen 33263
gen 33264
mp 543 32405 33265
intro 33266
imp 510 31273
all 33268
imp 33269 89
all 33270
imp 33271 89
imp 219 33272
all 33273
spec 33273 1 4129
mp 107 33275 23056
intro 33276
imp 390 31273
all 33278
imp 33279 89
all 33280
imp 33281 89
imp 466 33282
imp 33273 33283
all 33284
imp 22787 521
all 33286
imp 33287 89
all 33288
imp 33289 89
imp 112 33290
ind 33273
s 20271
* 33293 1
* 268 0
s 33295
= 33294 33296
imp 33297 89
all 33298
imp 33299 89
imp 22787 33300
all 33301
spec 33288 0 4129
mp 33302 33303 22801
intro 33304
intro 33305
mp 33291 33292 33306
spec 30508 5 30509
mp 117 33308 30511
mp 466 33309 4129
mp 219 4129 33310
* 4037 17
s 33312
= 31283 33313
imp 33314 89
all 33315
imp 33316 89
imp 19401 33317
all 33318
imp 33319 89
all 33320
imp 33321 89
* 471 5
= 33323 31463
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
all 33328
* 601 5
= 33330 31474
imp 33331 89
all 33332
imp 33333 89
imp 33334 89
all 33335
imp 33336 89
imp 2304 33337
imp 31415 33338
imp 30032 33339
imp 10709 33340
imp 20262 2826
imp 332 33342
all 33343
* 772 5
s 31499
= 33345 33346
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
all 33351
imp 33352 89
imp 466 33353
imp 19388 33354
imp 33344 33355
imp 7580 33356
all 33357
imp 451 2546
imp 332 33359
all 33360
* 805 5
* 29398 1
s 33363
= 33362 33364
imp 33365 89
all 33366
imp 33367 89
imp 33368 89
all 33369
imp 33370 89
imp 466 33371
imp 462 33372
imp 33361 33373
imp 8619 33374
all 33375
all 33376
spec 487 127 4129
spec 33377 17 33378
spec 33358 17 33379
spec 33341 5 33380
mp 447 33381 4129
mp 458 33382 4129
spec 107 17 4129
mp 19286 33383 33384
mp 827 33385 4129
* 5621 17
s 33387
= 31611 33388
imp 33389 89
all 33390
imp 33391 89
imp 22516 33392
all 33393
imp 33394 89
all 33395
imp 33396 89
= 7 876
imp 33398 89
all 33399
imp 33400 89
* 30271 1
* 6597 17
s 33403
= 33402 33404
imp 33405 89
all 33406
imp 33407 89
imp 33401 33408
all 33409
imp 33410 89
all 33411
imp 33412 89
* 142 33388
+ 33414 17
* 5621 33415
s 33416
= 31611 33417
imp 33418 89
all 33419
imp 33420 89
imp 22516 33421
all 33422
* 17 31463
+ 33424 1
spec 33411 33425 4129
* 805 1
= 33427 5
imp 33428 89
all 33429
imp 33430 89
s 31685
* 31332 33432
* 127 33432
+ 33434 5
* 4037 33435
s 33436
= 1 33417
* 5621 1
s 33439
* 142 33440
+ 33441 1
* 5621 33442
s 33443
* 31585 33440
= 33444 33445
* 6597 1
s 33447
* 5 33448
+ 33449 1
* 6597 33450
s 33451
* 6597 5
s 33453
* 33454 33448
= 33452 33455
all 33456
spec 498 4037 4129
spec 33457 127 33458
spec 33446 5 33459
refl 33437
law 33461
subst 33438 33437 33433 33460 33462
imp 1897 89
* 31585 33388
= 31611 33465
imp 33466 89
all 33467
imp 33468 89
* 6597 282
s 33470
= 33427 33471
imp 33472 89
all 33473
imp 33474 89
* 33471 5
= 33427 33476
imp 33477 89
all 33478
imp 33479 89
imp 33475 33480
= 31544 17
imp 33482 89
all 33483
imp 33484 89
= 31544 69
imp 33486 89
all 33487
imp 33488 89
imp 33485 33489
all 33490
* 208 599
s 33492
spec 352 33493 4129
spec 33491 31332 33494
spec 33481 33432 33495
= 33402 33471
imp 33497 89
all 33498
imp 33499 89
imp 7584 33500
spec 33501 1 4129
spec 224 142 31227
spec 354 142 19402
mp 22516 33504 4129
mp 25106 33503 33505
mp 33464 33506 4129
mp 2345 33502 33507
mp 31615 33496 33508
mp 33469 4129 33509
intro 33510
* 6597 127
s 33512
* 33471 33513
= 33402 33514
imp 33515 89
all 33516
imp 33517 89
subst 3608 1 142 4129 7532
* 876 777
s 33520
* 33521 1
= 33522 5
imp 33523 89
all 33524
imp 33525 89
* 33432 31332
= 1 33465
* 31585 1
* 1 31585
= 33529 33530
spec 66 31332 4129
spec 33531 33432 33532
refl 33433
law 33534
subst 33528 33433 33527 33533 33535
* 29368 1
= 33537 33388
imp 33538 89
all 33539
imp 33540 89
= 33522 33513
imp 33542 89
all 33543
imp 33544 89
* 33513 5
= 33522 33546
imp 33547 89
all 33548
imp 33549 89
imp 33545 33550
* 1377 810
s 33552
* 33553 1
= 33554 17
imp 33555 89
all 33556
imp 33557 89
= 33554 69
imp 33559 89
all 33560
imp 33561 89
imp 33558 33562
all 33563
spec 352 4723 4129
spec 33564 33432 33565
spec 33551 31332 33566
* 4723 17
= 33568 33432
spec 33539 17 4129
mp 33569 33570 4129
intro 33571
mp 33541 33567 33572
subst 33526 33527 33433 33536 33573
subst 33518 142 1 33519 33574
mp 33469 4129 33575
intro 33576
mp 33464 33511 33577
intro 33578
dne 33579
subst 33431 33433 33437 33463 33580
intro 33581
gen 33582
mp 33423 33426 33583
intro 33584
mp 33413 4129 33585
intro 33586
gen 33587
mp 33326 4129 33588
intro 33589
dne 33590
mp 33397 4129 33591
intro 33592
gen 33593
mp 33329 33386 33594
intro 33595
dne 33596
mp 33322 4129 33597
intro 33598
gen 33599
mp 33271 33311 33600
intro 33601
dne 33602
intro 33603
intro 33604
gen 33605
mp 33285 33307 33606
mp 33274 33277 33607
intro 33608
intro 33609
gen 33610
gen 33611
mp 530 33267 33612
intro 33613
* 17 23557
+ 33615 5
* 127 33616
s 33617
= 33618 1
* 17 17
* 5 33620
* 1 33621
+ 1460 13847
+ 33622 33623
+ 51 33624
s 436
* 33626 23557
= 1 33627
= 33627 1
+ 51 13847
+ 51 1460
* 33630 33631
+ 51 2464
* 33633 23591
= 33634 1
+ 33622 13847
+ 33631 33636
* 5 32410
+ 33638 2464
+ 23591 33639
= 33640 1
+ 1460 33636
+ 51 33642
+ 13857 33639
+ 51 33644
= 33645 319
+ 33638 1
+ 13857 33647
+ 13857 1
+ 33638 33649
= 33648 33650
+ 2459 8
+ 5 23595
= 33652 33653
all 33654
spec 34 1460 4129
spec 33655 33622 33656
spec 33651 13847 33657
refl 33643
law 33659
subst 33646 33642 33624 33658 33660
+ 23591 1
+ 51 33649
= 33662 33663
spec 12071 1460 12072
spec 33664 33636 33665
subst 33641 33643 33625 33661 33666
* 51 33631
* 13847 33631
+ 33668 33669
* 51 23591
* 2464 23591
+ 33671 33672
= 33673 1
+ 33631 33669
+ 23591 33672
= 33676 33662
= 33672 1
+ 13847 33622
+ 2464 1
+ 1 2464
= 33680 33681
spec 15 13847 4129
spec 33682 33622 33683
* 13847 1460
+ 32693 33685
* 2464 51
* 2464 13857
+ 33687 33688
= 33689 1
+ 13847 33685
+ 2464 33688
= 33692 33680
= 33688 1
* 1 33620
* 5 33695
* 5 32409
* 17 33697
= 33698 1
* 64 33620
spec 13863 33620 13865
* 59 33620
* 69 32409
* 1 32409
= 33703 33704
refl 33702
law 33706
subst 33705 59 64 13872 33707
= 1 33703
spec 84 33620 13882
subst 33709 33702 33696 33710 33707
subst 33699 33702 33700 33708 33711
subst 33699 33700 33622 33701 33712
* 17 1460
* 5 33714
* 127 13857
* 17 33716
= 33717 70
= 33716 1
* 1460 17
spec 19229 17 19230
* 70 17
* 163 127
= 33723 1139
refl 33722
law 33725
subst 33724 70 1460 18864 33726
= 1 33723
spec 13879 17 19241
subst 33728 33722 33714 33729 33726
subst 33719 33722 33720 33727 33730
subst 33719 33720 33695 33721 33731
refl 33715
law 33733
subst 33718 33714 33695 33732 33734
spec 21165 1460 21166
subst 33694 33715 33696 33735 33736
subst 33694 33696 33622 33713 33737
refl 33691
law 33739
subst 33693 33685 33622 33738 33740
+ 1 33688
= 33689 33742
spec 53 13847 4129
refl 33686
law 33745
subst 33743 32693 13847 33744 33746
subst 33690 33691 33679 33741 33747
* 2464 319
+ 33687 19220
= 33749 33750
* 12769 8
+ 19221 19252
= 33752 33753
all 33754
spec 74 13847 4129
spec 33755 51 33756
spec 33751 1460 33757
subst 33678 33686 33679 33748 33758
subst 33678 33679 33636 33684 33759
refl 33675
law 33761
subst 33677 33669 33636 33760 33762
+ 1 33672
= 33673 33764
= 33671 1
* 51 1460
+ 12114 33767
* 51 13857
+ 12114 33769
= 33770 1
+ 51 33767
+ 51 33769
= 33773 319
spec 56 1460 4129
refl 33772
law 33776
subst 33774 33767 1460 33775 33777
+ 1 33769
= 33770 33779
refl 33768
law 33781
subst 33780 12114 51 12127 33782
subst 33771 33772 33631 33778 33783
spec 12134 1460 12140
subst 33766 33768 33631 33784 33785
refl 33670
law 33787
subst 33765 33668 33631 33786 33788
subst 33674 33675 33637 33763 33789
* 33633 1
+ 55 19220
= 33791 33792
spec 12153 13847 12154
spec 33793 33631 33794
subst 33635 33670 33637 33790 33795
subst 33635 33637 33625 33667 33796
* 33630 489
* 33633 23557
= 33799 33791
= 23557 1
+ 1460 51
+ 1 13857
= 33649 33803
spec 15 1460 4129
spec 33804 51 33805
s 1460
= 1 23594
= 23594 1
+ 1460 0
s 33810
= 23612 208
add0 1460
law 33813
refl 33811
law 33815
subst 33812 33810 1460 33814 33816
addS 1460 0
law 33818
subst 33809 33811 33807 33817 33819
refl 33802
law 33821
subst 33808 33802 33807 33820 33822
= 23557 208
refl 489
law 33825
subst 33824 70 1460 18864 33826
subst 33801 33807 33802 33823 33827
subst 33801 33802 33631 33806 33828
refl 33798
law 33830
subst 33800 489 33631 33829 33831
* 1 23557
= 33627 33833
= 33626 1
+ 13847 51
spec 33682 51 33683
s 13847
+ 2464 51
= 1 33839
= 33839 1
+ 13847 0
s 33842
s 14369
= 33844 208
add0 13847
law 33846
refl 33843
law 33848
subst 33845 33842 13847 33847 33849
addS 13847 0
law 33851
subst 33841 33843 33838 33850 33852
refl 33836
law 33854
subst 33840 33836 33838 33853 33855
= 33626 208
refl 494
law 33858
subst 33857 69 13847 18754 33859
subst 33835 33838 33836 33856 33860
subst 33835 33836 33630 33837 33861
refl 495
law 33863
subst 33834 494 33630 33862 33864
subst 33629 33798 33632 33832 33865
subst 33629 33632 33625 33797 33866
subst 33628 495 33625 33867 33864
+ 33624 51
+ 13857 2464
+ 33638 33870
+ 33871 51
= 33872 1
+ 51 33623
+ 33622 33874
+ 33638 319
+ 51 33647
= 33876 33877
* 17 32431
+ 33879 8
+ 33879 1
+ 5 33881
= 33880 33882
all 33883
spec 34 33622 4129
spec 33884 51 33885
spec 33878 33623 33886
+ 33623 51
+ 33622 33888
+ 33870 51
+ 33638 33890
= 33891 33647
= 33890 1
+ 1460 33630
+ 13857 319
= 33895 33663
spec 33655 51 33656
spec 33896 13847 33897
+ 1460 33836
+ 13857 33839
= 33900 33649
refl 33899
law 33902
subst 33901 33836 33630 33837 33903
+ 33870 1
+ 13857 33680
= 33905 33906
+ 2459 5
+ 33908 1
= 33909 33652
all 33910
spec 23 1460 4129
spec 33911 13847 33912
spec 33907 51 33913
subst 33893 33899 33894 33904 33914
subst 33893 33894 33874 33898 33915
refl 33889
law 33917
subst 33892 33888 33874 33916 33918
+ 33871 1
+ 33638 33905
= 33920 33921
+ 33879 5
+ 33923 1
= 33924 33880
all 33925
spec 23 33622 4129
spec 33926 33623 33927
spec 33922 51 33928
subst 33873 33889 33875 33919 33929
subst 33873 33875 33625 33887 33930
s 33624
= 1 33872
+ 33624 0
s 33934
+ 33871 0
s 33936
= 33937 208
add0 33624
law 33939
refl 33935
law 33941
subst 33938 33934 33624 33940 33942
addS 33624 0
law 33944
subst 33873 33935 33932 33943 33945
refl 33869
law 33947
subst 33933 33869 33932 33946 33948
= 33618 208
= 33617 1
* 1 13847
+ 33952 5
+ 1 33953
* 17 33954
+ 18255 17
+ 5 33956
* 127 33957
= 33958 1
* 17 33953
+ 70 33960
* 127 33956
+ 163 33962
= 33963 1
+ 1460 33960
+ 13857 33962
= 33966 33649
= 33962 1
* 17 33952
+ 33969 69
* 127 18255
+ 33971 436
= 33972 1
+ 33622 69
+ 33638 436
= 33975 33647
refl 33974
law 33977
subst 33976 69 13847 18754 33978
+ 1 436
= 33972 33980
= 33971 1
* 17 13847
* 1 33983
* 5 33057
= 33985 59
= 33057 1
* 13847 17
spec 21165 17 21166
* 69 17
= 33063 1139
refl 33990
law 33992
subst 33991 69 13847 18754 33993
= 1 33063
spec 21175 17 21176
subst 33995 33990 33983 33996 33993
subst 33987 33990 33988 33994 33997
subst 33987 33988 33621 33989 33998
refl 33984
law 34000
subst 33986 33983 33621 33999 34001
* 1460 13847
spec 19229 13847 19230
* 70 13847
* 163 2464
= 34006 18258
refl 34005
law 34008
subst 34007 70 1460 18864 34009
= 1 34006
spec 13879 13847 19241
subst 34011 34005 33969 34012 34009
subst 33982 34005 34003 34010 34013
subst 33982 34003 33984 34004 34014
subst 33982 33984 33622 34002 34015
refl 33970
law 34017
subst 33981 33969 33622 34016 34018
subst 33973 33974 33636 33979 34019
+ 18255 1
* 127 34021
+ 33971 341
= 34022 34023
spec 12103 33952 12104
spec 34024 5 34025
subst 33968 33970 33636 34020 34026
refl 33965
law 34028
subst 33967 33960 33636 34027 34029
+ 1 33962
= 33963 34031
refl 33961
law 34033
subst 34032 70 1460 18864 34034
subst 33964 33965 33642 34030 34035
spec 12103 1 12104
spec 31866 33953 34037
subst 33959 33961 33642 34036 34038
subst 33959 33642 33624 33658 34039
= 33617 341
= 33616 1
+ 33953 1
+ 33956 5
= 34044 1
+ 33952 13
+ 18255 8
+ 5 34021
= 34047 34048
* 17 12769
+ 34050 8
+ 34050 1
+ 5 34052
= 34051 34053
all 34054
spec 34 33952 4129
spec 34055 1 34056
spec 34049 5 34057
+ 33952 8
+ 18255 18
= 34060 34021
refl 34059
law 34062
subst 34061 8 13 10134 34063
+ 33956 1
+ 18255 25
= 34065 34066
+ 34050 5
+ 34068 1
= 34069 34051
all 34070
spec 23 33952 4129
spec 34071 5 34072
spec 34067 1 34073
subst 34045 34059 34046 34064 34074
subst 34045 34046 33954 34058 34075
= 33616 13
= 33615 1
* 5 33631
* 17 23591
= 34080 1
+ 5 33952
spec 10132 33952 10133
* 5 1460
+ 31851 34084
* 17 13857
+ 12087 34086
= 34087 1
+ 5 34084
+ 17 34086
= 34090 25
= 34086 1
* 64 17
spec 13863 17 13865
* 59 17
* 69 127
= 34096 1139
refl 34095
law 34098
subst 34097 59 64 13872 34099
= 1 34096
spec 84 17 13882
subst 34101 34095 34084 34102 34099
subst 34092 34095 34093 34100 34103
subst 34092 34093 33952 34094 34104
refl 34089
law 34106
subst 34091 34084 33952 34105 34107
+ 1 34086
= 34087 34109
refl 34085
law 34111
subst 34110 31851 5 26848 34112
subst 34088 34089 34082 34108 34113
spec 31882 1460 31883
subst 34081 34085 34082 34114 34115
subst 34081 34082 33953 34083 34116
= 33615 70
refl 490
law 34119
subst 34118 489 33631 33829 34120
subst 34078 34079 33953 34117 34121
refl 491
law 34123
subst 34077 490 33953 34122 34124
subst 34042 34043 33954 34076 34125
refl 492
law 34127
subst 34041 491 33954 34126 34128
subst 33951 33955 33624 34040 34129
refl 493
law 34131
subst 33950 492 33624 34130 34132
subst 33619 33932 33869 33949 34133
subst 33619 33869 33625 33931 34134
subst 33619 33625 495 33868 34135
gen 34136
gen 34137
gen 34138
mp 499 33614 34139
intro 34140
* 28209 5
* 4723 1
s 34143
= 34142 34144
imp 34145 89
all 34146
imp 34147 89
imp 34148 89
all 34149
imp 34150 89
= 58 282
imp 34152 89
all 34153
spec 30031 208 4129
spec 323 1 4129
mp 323 34155 34156
= 128 142
imp 34158 89
all 34159
imp 34160 89
spec 15469 127 15482
+ 208 5
= 34163 17
spec 508 5 4129
+ 6 17
= 34166 1
+ 51 13
+ 183 5
= 1 34169
= 34169 1
+ 12023 5
= 34172 1
+ 51 18
= 34174 319
refl 10072
law 34176
subst 34175 8 13 10134 34177
+ 12023 1
= 34179 10083
spec 12071 5 12072
spec 34180 1 34181
subst 34173 10072 34168 34178 34182
= 34169 13
= 183 1
spec 10132 51 10133
= 1 12187
= 12187 1
= 12194 208
refl 22955
law 34190
subst 34189 4942 5 20957 34191
addS 5 0
law 34193
subst 34188 22955 6 34192 34194
refl 22951
law 34196
subst 34187 22951 6 34195 34197
subst 34185 22951 12068 34186 34198
refl 7
law 34200
subst 34184 6 12068 34199 34201
subst 34171 12069 34168 34183 34202
subst 34170 7 34168 34203 34201
+ 319 5
spec 12071 1 12072
spec 12070 5 34206
= 34166 42
refl 34163
law 34209
subst 34208 208 319 22973 34210
subst 34167 34205 34168 34207 34211
subst 34167 34168 7 34204 34212
subst 34167 7 17 4129 34213
mp 34164 34165 34214
intro 34215
mp 510 34162 34216
mp 34161 34217 4129
mp 2304 34157 34218
* 4145 5
s 33537
= 34220 34221
imp 34222 89
all 34223
imp 34224 89
imp 34225 89
all 34226
imp 34227 89
* 28209 1
* 28208 28208
* 28208 34230
s 34231
= 34229 34232
imp 34233 89
all 34234
= 319 28208
imp 34236 89
all 34237
imp 34238 89
spec 434 467 4129
spec 16646 282 16647
mp 16636 34241 16649
mp 7580 34242 4129
mp 34239 34240 34243
* 4006 5
s 33522
= 34245 34246
imp 34247 89
all 34248
imp 34249 89
imp 34250 89
all 34251
imp 34252 89
* 648 4144
* 23518 34254
+ 34255 5
* 4145 34256
= 34257 34221
imp 34258 89
all 34259
imp 34260 89
* 386 28208
* 20295 34262
+ 34263 1
spec 34251 34264 4129
* 28209 34264
* 4723 34263
s 34267
= 34266 34268
spec 34259 34263 4129
= 34257 1
* 28209 34263
+ 34272 34229
* 4145 34255
+ 34274 34220
= 34275 1
+ 34272 34232
* 4144 4144
* 4144 34278
s 34279
+ 34274 34280
= 34281 1
* 600 34263
s 34283
+ 34272 34284
* 5012 34255
s 34286
+ 34274 34287
= 34288 1
+ 28209 600
* 34290 34263
s 34291
+ 4145 5012
* 34293 34255
s 34294
* 1 34255
s 34296
= 34295 34297
= 1 29368
= 29368 1
+ 386 183
* 34301 599
s 34302
+ 648 386
* 34304 606
s 34305
= 34306 1
+ 28208 600
s 34308
= 1 34293
+ 4145 1
+ 4144 1
s 34312
= 34311 34313
spec 11 28208 4129
spec 34314 600 34315
refl 34290
law 34317
subst 34310 34290 34309 34316 34318
= 34306 208
* 34304 1
+ 658 391
= 34321 34322
+ 650 5
* 34324 1
+ 24123 59
= 34325 34326
all 34327
spec 80 386 4129
spec 34328 183 34329
spec 34323 599 34330
refl 34303
law 34332
subst 34320 34302 34308 34331 34333
subst 34307 34309 34290 34319 34334
s 12007
= 29368 34336
+ 386 17
s 34338
= 1 34304
addS 386 17
law 34341
refl 34301
law 34343
subst 34340 34301 34339 34342 34344
= 650 208
+ 648 127
= 1 34347
refl 34338
law 34349
subst 34348 34338 142 4129 34350
refl 648
law 34352
subst 34346 142 34338 34351 34353
subst 15367 34339 34301 34345 34354
refl 4723
law 34356
subst 34337 648 34301 34355 34357
subst 34300 34303 34290 34335 34358
subst 34299 4723 34290 34359 34357
refl 34292
law 34361
subst 34298 34290 4723 34360 34362
+ 34272 34283
s 34364
+ 34274 34286
s 34366
= 34367 208
= 1 34294
* 34293 1
* 4145 1
* 5012 1
+ 34371 34372
= 34370 34373
+ 4006 5
* 34375 1
* 4006 1
+ 34377 59
= 34376 34378
all 34379
spec 80 28209 4129
spec 34380 600 34381
spec 34374 34263 34382
refl 34291
law 34384
subst 34369 34291 34364 34383 34385
refl 34365
law 34387
subst 34368 34364 34291 34386 34388
addS 34272 34283
law 34390
subst 34289 34365 34292 34389 34391
subst 34289 34292 34268 34363 34392
+ 34274 208
= 34281 34394
= 1 34286
= 34286 1
* 183 20295
* 599 34262
* 34398 34399
* 606 34254
* 1 34401
= 34402 34279
* 386 23518
= 1 34404
= 34404 1
* 386 924
* 648 27982
= 34408 658
refl 34407
law 34410
subst 34409 924 599 4129 34411
+ 18255 13857
+ 13847 34413
+ 5 34414
= 1 34408
= 34408 1
+ 5 13847
* 11475 34418
* 11445 32412
= 34420 1
+ 34418 34413
+ 32412 1
+ 17 33680
= 34423 34424
spec 10161 13847 10162
spec 34425 34413 34426
* 51 34418
* 127 34418
+ 34428 34429
* 51 32412
* 142 32412
+ 34431 34432
= 34433 1
+ 34418 34429
+ 32412 34432
= 34436 34423
= 34432 1
+ 13857 18255
spec 23597 18255 23598
* 127 13847
+ 163 34441
* 142 2464
+ 161 34443
= 34444 1
+ 13857 34441
+ 2459 34443
= 34447 23595
= 34443 1
* 5 436
* 17 2336
= 34451 70
refl 34450
law 34453
subst 34452 436 2464 14365 34454
* 13857 17
spec 18321 17 18322
* 163 17
* 161 127
= 34459 1139
refl 34458
law 34461
subst 34460 163 13857 23601 34462
= 1 34459
spec 26400 17 26401
subst 34464 34458 34441 34465 34462
subst 34449 34458 34456 34463 34466
subst 34449 34456 34450 34457 34467
subst 34449 34450 18255 34455 34468
refl 34446
law 34470
subst 34448 34441 18255 34469 34471
+ 1 34443
= 34444 34473
refl 34442
law 34475
subst 34474 163 13857 23601 34476
subst 34445 34446 34439 34472 34477
* 142 25
+ 161 1509
= 34479 34480
* 282 8
+ 2210 1364
= 34482 34483
all 34484
spec 74 127 4129
spec 34485 5 34486
spec 34481 13847 34487
subst 34438 34442 34439 34478 34488
subst 34438 34439 34413 34440 34489
refl 34435
law 34491
subst 34437 34429 34413 34490 34492
+ 1 34432
= 34433 34494
= 34431 1
* 51 13847
+ 248 34497
+ 15858 33134
= 34499 1
+ 5 34497
+ 17 33134
= 34502 25
spec 56 13847 4129
refl 34501
law 34505
subst 34503 34497 13847 34504 34506
+ 1 33134
= 34499 34508
refl 34498
law 34510
subst 34509 248 5 23748 34511
subst 34500 34501 34418 34507 34512
spec 33154 13847 33155
subst 34496 34498 34418 34513 34514
refl 34430
law 34516
subst 34495 34428 34418 34515 34517
subst 34434 34435 34422 34493 34518
spec 23755 34418 23756
subst 34421 34430 34422 34519 34520
subst 34421 34422 34415 34427 34521
* 11475 924
* 11445 27982
= 34524 23753
= 27982 1
* 12023 5
* 11475 17
= 34528 1
+ 248 69
+ 15858 436
= 34531 1
+ 5 69
+ 17 436
= 34534 25
refl 34533
law 34536
subst 34535 69 13847 18754 34537
= 34531 33980
refl 34530
law 34540
subst 34539 248 5 23748 34541
subst 34532 34533 34418 34538 34542
spec 12149 5 12155
subst 34529 34530 34418 34543 34544
= 27982 1460
refl 924
law 34547
subst 34546 183 12023 12209 34548
subst 34526 34527 34418 34545 34549
refl 34523
law 34551
subst 34525 924 34418 34550 34552
* 1 27982
= 34408 34554
subst 34555 386 11475 23773 34411
subst 34417 34523 34419 34553 34556
subst 34417 34419 34415 34522 34557
subst 34416 34407 34415 34558 34411
* 12023 23731
+ 17 2459
* 11475 34561
= 34562 1
+ 13847 18255
+ 23731 34564
+ 2464 34050
+ 34561 34566
= 34567 1
+ 13857 34564
+ 5 34569
+ 2459 34566
+ 17 34571
= 34572 25
= 34571 1
+ 13847 34439
+ 2459 34050
+ 2464 34576
= 34577 33680
refl 34575
law 34579
subst 34578 34439 34413 34440 34580
+ 2459 33680
+ 2464 23595
= 34582 34583
+ 884 8
+ 884 1
+ 5 34586
= 34585 34587
all 34588
spec 34 13857 4129
spec 34589 13847 34590
spec 34584 18255 34591
subst 34574 34575 34414 34581 34592
refl 34570
law 34594
subst 34573 34569 34414 34593 34595
+ 34561 1
+ 17 23595
= 34597 34598
spec 10161 13857 10162
spec 34599 34564 34600
subst 34568 34570 34415 34596 34601
* 51 23731
* 17 23731
+ 34603 34604
* 51 34561
* 127 34561
+ 34606 34607
= 34608 1
+ 23731 34604
+ 34561 34607
= 34611 34597
= 34607 1
+ 69 34086
* 127 2459
+ 436 34615
= 34616 1
+ 13847 34086
+ 2464 34615
= 34619 33680
= 34615 1
* 13847 127
spec 21165 127 21166
* 436 142
= 34624 3261
refl 34096
law 34626
subst 34625 69 13847 18754 34627
= 1 34624
spec 21175 127 21176
subst 34629 34096 34086 34630 34627
subst 34621 34096 34622 34628 34631
subst 34621 34622 18255 34623 34632
refl 34618
law 34634
subst 34620 34086 18255 34633 34635
+ 1 34615
= 34616 34637
refl 34614
law 34639
subst 34638 69 13847 18754 34640
subst 34617 34618 34564 34636 34641
* 127 25
+ 436 341
= 34643 34644
spec 12103 5 12104
spec 34645 13857 34646
subst 34613 34614 34564 34642 34647
refl 34610
law 34649
subst 34612 34604 34564 34648 34650
+ 1 34607
= 34608 34652
= 34606 1
+ 248 33769
* 51 2459
+ 15858 34656
= 34657 1
+ 5 33769
+ 17 34656
= 34660 25
spec 56 13857 4129
refl 34659
law 34663
subst 34661 33769 13857 34662 34664
+ 1 34656
= 34657 34666
refl 34655
law 34668
subst 34667 248 5 23748 34669
subst 34658 34659 23731 34665 34670
spec 33154 13857 33155
subst 34654 34655 23731 34671 34672
refl 34605
law 34674
subst 34653 34603 23731 34673 34675
subst 34609 34610 34565 34651 34676
spec 12149 23731 12155
subst 34563 34605 34565 34677 34678
subst 34563 34565 34415 34602 34679
* 12023 20295
* 11475 23518
= 34682 12147
refl 34681
law 34684
subst 34683 20295 23731 23777 34685
* 1 23518
= 34404 34687
refl 34398
law 34689
subst 34688 183 12023 12209 34690
subst 34406 34681 34560 34686 34691
subst 34406 34560 34415 34680 34692
subst 34406 34415 34407 34559 34693
subst 34406 34407 28208 34412 34694
subst 34405 34398 28208 34695 34690
* 4144 1
= 34697 34279
= 1 34401
= 34401 1
* 599 386
* 34701 28208
* 606 648
* 34703 4144
* 1 4144
= 34704 34705
spec 15328 386 15329
refl 34702
law 34708
subst 34706 34701 28208 34707 34709
= 1 34704
* 34703 1
* 606 658
= 34712 34713
spec 21071 386 21072
spec 34714 28208 34715
subst 34711 34702 34399 34716 34709
subst 34700 34702 34230 34710 34717
refl 34399
law 34719
subst 34699 34399 34230 34718 34720
refl 34231
law 34722
subst 34698 34230 34399 34721 34723
subst 34403 28208 34398 34696 34724
* 23518 1
* 5012 34726
* 34404 2601
= 34727 34728
* 4707 59
* 655 8706
= 34730 34731
all 34732
* 24135 59
* 1112 70
= 34734 34735
all 34736
all 34737
spec 442 183 4129
spec 34738 599 34739
spec 34733 20295 34740
spec 34729 34262 34741
subst 34397 34400 34231 34725 34742
refl 34283
law 34744
subst 34396 34283 34231 34743 34745
refl 34277
law 34747
subst 34395 34231 34283 34746 34748
subst 34282 34285 34268 34393 34749
+ 34274 1
= 34275 34751
refl 34273
law 34753
subst 34752 34229 34232 4129 34754
subst 34276 34277 34268 34750 34755
+ 34255 1
* 4145 34757
+ 34274 34371
= 34758 34759
* 4006 8
+ 34245 34377
= 34761 34762
all 34763
spec 74 28209 4129
spec 34764 34263 34765
spec 34760 1 34766
subst 34271 34273 34268 34756 34767
mp 34269 34270 34768
intro 34769
mp 34261 34265 34770
intro 34771
mp 34253 4129 34772
intro 34773
gen 34774
mp 34235 34244 34775
intro 34776
dne 34777
mp 34228 4129 34778
intro 34779
gen 34780
mp 34154 34219 34781
intro 34782
dne 34783
mp 34151 4129 34784
intro 34785
gen 34786
mp 465 4129 34787
intro 34788
dne 34789
intro 34790
intro 34791
intro 34792
intro 34793
gen 34794
gen 34795
gen 34796
gen 34797
mp 488 34141 34798
intro 34799
* 2336 69
= 34801 1
* 127 83
* 127 69
* 142 34804
= 34805 1
* 127 13862
* 161 163
= 1 34808
spec 26400 70 26401
refl 438
law 34811
subst 34809 438 34807 34810 34812
= 34805 1509
= 34804 1
* 17 163
= 1 34816
= 34816 1
= 34816 70
refl 13862
law 34820
subst 34819 70 1460 18864 34821
subst 34818 34084 33952 34105 34822
subst 34817 13862 33952 34823 34821
* 17 64
= 34441 1
= 34450 59
refl 2697
law 34828
subst 34827 69 13847 18754 34829
* 1460 5
spec 19229 5 19230
* 70 5
= 34458 1460
refl 34833
law 34835
subst 34834 70 1460 18864 34836
= 1 34458
spec 13879 5 19241
subst 34838 34833 34825 34839 34836
subst 34826 34833 34831 34837 34840
subst 34826 34831 2697 34832 34841
subst 34826 2697 33952 34830 34842
= 34804 341
refl 83
law 34845
subst 34844 59 64 13872 34846
subst 34815 34825 33952 34843 34847
subst 34815 33952 13862 34824 34848
refl 34803
law 34850
subst 34814 83 13862 34849 34851
subst 34806 34807 438 34813 34852
spec 33071 59 33072
subst 34802 34803 438 34853 34854
gen 34855
gen 34856
gen 34857
gen 34858
mp 443 34800 34859
intro 34860
* 17 33620
s 34862
= 1856 34863
imp 34864 89
all 34865
imp 34866 89
s 59
* 6 34868
= 34869 429
spec 34865 34868 4129
s 64
* 208 34872
* 1 1
* 1 34874
s 34875
= 34873 34876
* 6 5
s 34878
* 14187 34879
= 34880 1
+ 34874 34875
+ 34874 34882
+ 34874 34883
+ 1 34884
+ 1 34885
+ 1 34886
+ 51 34887
+ 51 34888
* 208 208
* 208 34890
s 34891
* 6 6
* 6 34893
s 34894
= 1 34895
= 34895 1
+ 34888 51
+ 427 428
+ 427 34899
+ 427 34900
+ 5 34901
+ 5 34902
+ 5 34903
+ 51 34904
+ 34905 51
= 34906 1
+ 34887 51
+ 51 34908
+ 34904 51
+ 51 34910
= 34911 319
= 34910 1
+ 51 34886
+ 1 34914
spec 10073 34886 10075
+ 34886 51
+ 1 34917
+ 34903 51
+ 5 34919
= 34920 8
= 34919 1
+ 51 34885
+ 1 34923
spec 10073 34885 10075
+ 34885 51
+ 1 34926
+ 34902 51
+ 5 34928
= 34929 8
= 34928 1
+ 51 34884
+ 1 34932
spec 10073 34884 10075
+ 34884 51
+ 1 34935
+ 34901 51
+ 5 34937
= 34938 8
= 34937 1
+ 51 34883
+ 34874 34941
+ 427 319
+ 427 1
+ 51 34944
= 34943 34945
+ 33620 8
+ 33620 1
+ 5 34948
= 34947 34949
all 34950
spec 34 34874 4129
spec 34951 51 34952
spec 34946 34883 34953
+ 34883 51
+ 34874 34955
+ 34900 51
+ 427 34957
= 34958 34944
= 34957 1
+ 51 34882
+ 34874 34961
spec 34946 34882 34953
+ 34882 51
+ 34874 34964
+ 34899 51
+ 427 34966
= 34967 34944
= 34966 1
+ 51 34875
+ 34874 34970
spec 34946 34875 34953
+ 34875 51
+ 34874 34973
+ 428 51
+ 427 34975
= 34976 34944
+ 428 1
+ 1 428
= 34978 34979
spec 15 34875 4129
spec 34980 51 34981
refl 34974
law 34983
subst 34977 34973 34970 34982 34984
+ 34899 1
+ 427 34978
= 34986 34987
+ 33620 5
+ 34989 1
= 34990 34947
all 34991
spec 23 34874 4129
spec 34992 34875 34993
spec 34988 51 34994
subst 34969 34974 34971 34985 34995
subst 34969 34971 34961 34972 34996
refl 34965
law 34998
subst 34968 34964 34961 34997 34999
+ 34900 1
+ 427 34986
= 35001 35002
spec 34992 34882 34993
spec 35003 51 35004
subst 34960 34965 34962 35000 35005
subst 34960 34962 34941 34963 35006
refl 34956
law 35008
subst 34959 34955 34941 35007 35009
+ 34901 1
+ 427 35001
= 35011 35012
spec 34992 34883 34993
spec 35013 51 35014
subst 34940 34956 34942 35010 35015
subst 34940 34942 34932 34954 35016
refl 34936
law 35018
subst 34939 34935 34932 35017 35019
+ 34902 1
+ 5 35011
= 35021 35022
spec 22 34884 10097
spec 35023 51 35024
subst 34931 34936 34933 35020 35025
subst 34931 34933 34923 34934 35026
refl 34927
law 35028
subst 34930 34926 34923 35027 35029
+ 34903 1
+ 5 35021
= 35031 35032
spec 22 34885 10097
spec 35033 51 35034
subst 34922 34927 34924 35030 35035
subst 34922 34924 34914 34925 35036
refl 34918
law 35038
subst 34921 34917 34914 35037 35039
+ 34904 1
+ 5 35031
= 35041 35042
spec 22 34886 10097
spec 35043 51 35044
subst 34913 34918 34915 35040 35045
subst 34913 34915 34888 34916 35046
refl 34909
law 35048
subst 34912 34908 34888 35047 35049
+ 34905 1
+ 51 35041
= 35051 35052
spec 12071 34887 12072
spec 35053 51 35054
subst 34907 34909 34889 35050 35055
s 34888
= 1 34906
+ 34888 0
s 35059
+ 34905 0
s 35061
= 35062 208
add0 34888
law 35064
refl 35060
law 35066
subst 35063 35059 34888 35065 35067
addS 34888 0
law 35069
subst 34907 35060 35057 35068 35070
refl 34898
law 35072
subst 35058 34898 35057 35071 35073
= 34895 208
= 34894 1
+ 1 34874
+ 1 35077
+ 51 35078
* 319 35079
+ 5 427
+ 5 35081
+ 51 35082
* 12068 35083
= 35084 1
+ 1 34883
+ 35079 35086
+ 5 34900
+ 35083 35088
= 35089 1
+ 35078 35086
+ 51 35091
+ 35082 35088
+ 51 35093
= 35094 319
= 35093 1
+ 35077 35086
+ 1 35097
+ 35081 35088
+ 5 35099
= 35100 8
= 35099 1
+ 34874 35086
+ 1 35103
+ 427 35088
+ 5 35105
= 35106 8
+ 427 8
+ 5 34944
= 35108 35109
spec 34951 1 34952
spec 35110 34883 35111
refl 35104
law 35113
subst 35107 35103 34885 35112 35114
+ 35081 1
= 35116 35109
spec 22 34874 10097
spec 35117 35086 35118
subst 35102 35104 34886 35115 35119
refl 35098
law 35121
subst 35101 35097 34886 35120 35122
+ 35082 1
+ 5 35116
= 35124 35125
spec 22 35077 10097
spec 35126 35086 35127
subst 35096 35098 34887 35123 35128
refl 35092
law 35130
subst 35095 35091 34887 35129 35131
+ 35083 1
+ 51 35124
= 35133 35134
spec 12071 35078 12072
spec 35135 35086 35136
subst 35090 35092 34888 35132 35137
* 51 35079
* 1 35079
+ 35139 35140
* 51 35083
* 5 35083
+ 35142 35143
= 35144 1
+ 35079 35140
+ 35083 35143
= 35147 35133
= 35143 1
* 1 35078
+ 52 35150
* 5 35082
+ 31851 35152
= 35153 1
+ 1 35150
+ 5 35152
= 35156 8
= 35152 1
* 1 35077
+ 34874 35159
* 5 35081
+ 427 35161
= 35162 34944
* 5 8
+ 427 59
= 35164 35165
spec 73 1 31903
spec 35166 34874 35167
refl 35160
law 35169
subst 35163 35159 34882 35168 35170
spec 35166 35077 35167
subst 35158 35160 34883 35171 35172
refl 35155
law 35174
subst 35157 35150 34883 35173 35175
+ 1 35152
= 35153 35177
refl 35151
law 35179
subst 35178 52 1 31911 35180
subst 35154 35155 35086 35176 35181
spec 31918 35078 31919
subst 35149 35151 35086 35182 35183
refl 35146
law 35185
subst 35148 35140 35086 35184 35186
+ 1 35143
= 35144 35188
= 35142 1
* 51 35078
+ 12114 35191
* 51 35082
+ 12114 35193
= 35194 1
+ 51 35191
+ 51 35193
= 35197 319
= 35193 1
* 51 35077
+ 55 35200
* 51 35081
+ 248 35202
= 35203 1
+ 1 35200
+ 5 35202
= 35206 8
= 35202 1
* 51 34874
+ 55 35209
* 51 427
+ 248 35211
= 35212 1
+ 1 35209
+ 5 35211
= 35215 8
spec 56 34874 4129
refl 35214
law 35218
subst 35216 35209 34874 35217 35219
+ 1 35211
= 35212 35221
refl 35210
law 35223
subst 35222 55 1 12768 35224
subst 35213 35214 35077 35220 35225
spec 12138 1 12139
spec 12137 34874 35227
subst 35208 35210 35077 35226 35228
refl 35205
law 35230
subst 35207 35200 35077 35229 35231
+ 1 35202
= 35203 35233
refl 35201
law 35235
subst 35234 55 1 12768 35236
subst 35204 35205 35078 35232 35237
spec 12137 35077 35227
subst 35199 35201 35078 35238 35239
refl 35196
law 35241
subst 35198 35191 35078 35240 35242
+ 1 35193
= 35194 35244
refl 35192
law 35246
subst 35245 12114 51 12127 35247
subst 35195 35196 35079 35243 35248
spec 12134 35078 12140
subst 35190 35192 35079 35249 35250
refl 35141
law 35252
subst 35189 35139 35079 35251 35253
subst 35145 35146 35087 35187 35254
spec 12153 1 12154
spec 12152 35079 35256
subst 35085 35141 35087 35255 35257
subst 35085 35087 34888 35138 35258
* 319 34890
* 12068 34893
= 35261 12150
= 34893 1
* 319 319
* 12068 12068
= 35265 1
+ 319 35077
spec 12070 35077 34206
* 1 319
+ 12132 35269
* 51 12068
* 5 12068
+ 35271 35272
= 35273 1
+ 319 35269
+ 12068 35272
= 35276 12069
= 35272 1
+ 52 34874
+ 31851 427
+ 1 427
= 35280 35281
refl 35279
law 35283
subst 35282 52 1 31911 35284
spec 31918 1 31919
subst 35278 35279 35077 35285 35286
refl 35275
law 35288
subst 35277 35269 35077 35287 35289
+ 1 35272
= 35273 35291
= 35271 1
+ 12114 248
= 35294 1
+ 51 55
+ 51 248
= 35297 319
refl 35296
law 35299
subst 35298 55 1 12768 35300
+ 1 248
= 35294 35302
refl 12133
law 35304
subst 35303 12114 51 12127 35305
subst 35295 35296 319 35301 35306
spec 12134 1 12140
subst 35293 12133 319 35307 35308
refl 35270
law 35310
subst 35292 12132 319 35309 35311
subst 35274 35275 35267 35290 35312
spec 12152 319 35256
subst 35266 35270 35267 35313 35314
subst 35266 35267 35079 35268 35315
* 319 208
* 12068 6
= 35318 12150
refl 35317
law 35320
subst 35319 208 319 22973 35321
* 1 6
= 34893 35323
refl 34890
law 35325
subst 35324 208 319 22973 35326
subst 35263 35317 35264 35322 35327
subst 35263 35264 35079 35316 35328
refl 35260
law 35330
subst 35262 34890 35079 35329 35331
* 1 34893
= 34894 35333
refl 34891
law 35335
subst 35334 208 319 22973 35336
subst 35076 35260 35080 35332 35337
subst 35076 35080 34888 35259 35338
refl 34892
law 35340
subst 35075 34891 34888 35339 35341
subst 34897 35057 34898 35074 35342
subst 34897 34898 34889 35056 35343
subst 34896 34892 34889 35344 35341
+ 51 319
+ 51 35077
* 35346 35347
+ 51 12068
+ 51 35081
* 35349 35350
= 35351 1
+ 1 35086
+ 51 35353
+ 35347 35354
+ 5 35088
+ 51 35356
+ 35350 35357
= 35358 1
+ 35077 35354
+ 51 35360
+ 35081 35357
+ 51 35362
= 35363 319
= 35362 1
+ 34874 35354
+ 1 35366
+ 427 35357
+ 5 35368
= 35369 8
= 35368 1
+ 34874 35353
+ 51 35372
+ 427 35356
+ 51 35374
= 35375 319
= 35374 1
spec 35110 35086 35111
subst 35377 35104 34886 35115 35378
refl 35373
law 35380
subst 35376 35372 34886 35379 35381
spec 34946 35353 34953
subst 35371 35373 34914 35382 35383
refl 35367
law 35385
subst 35370 35366 34914 35384 35386
spec 35117 35354 35118
subst 35365 35367 34915 35387 35388
subst 35365 34915 34888 34916 35389
refl 35361
law 35391
subst 35364 35360 34888 35390 35392
+ 35350 1
+ 51 35116
= 35394 35395
spec 12071 35077 12072
spec 35396 35354 35397
subst 35359 35361 34889 35393 35398
* 51 35347
* 319 35347
+ 35400 35401
* 51 35350
* 12068 35350
+ 35403 35404
= 35405 1
+ 35347 35401
+ 35350 35404
= 35408 35394
= 35404 1
+ 1 34882
+ 35347 35411
+ 5 34899
+ 35350 35413
= 35414 1
+ 35077 35411
+ 51 35416
+ 35081 35413
+ 51 35418
= 35419 319
= 35418 1
+ 34874 35411
+ 1 35422
+ 427 35413
+ 5 35424
= 35425 8
spec 35110 34882 35111
refl 35423
law 35428
subst 35426 35422 35086 35427 35429
spec 35117 35411 35118
subst 35421 35423 35353 35430 35431
refl 35417
law 35433
subst 35420 35416 35353 35432 35434
spec 35396 35411 35397
subst 35415 35417 35354 35435 35436
* 1 35347
+ 35400 35438
* 5 35350
+ 35403 35440
= 35441 1
+ 35347 35438
+ 35350 35440
= 35444 35394
= 35440 1
+ 52 35159
+ 31851 35161
= 35448 1
+ 1 35159
+ 5 35161
= 35451 8
refl 35450
law 35453
subst 35452 35159 34882 35168 35454
+ 1 35161
= 35448 35456
refl 35447
law 35458
subst 35457 52 1 31911 35459
subst 35449 35450 35411 35455 35460
spec 31918 35077 31919
subst 35446 35447 35411 35461 35462
refl 35443
law 35464
subst 35445 35438 35411 35463 35465
+ 1 35440
= 35441 35467
= 35403 1
+ 12114 35200
+ 12114 35202
= 35471 1
+ 51 35200
+ 51 35202
= 35474 319
refl 35473
law 35476
subst 35475 35200 35077 35229 35477
= 35471 35233
refl 35470
law 35480
subst 35479 12114 51 12127 35481
subst 35472 35473 35347 35478 35482
spec 12134 35077 12140
subst 35469 35470 35347 35483 35484
refl 35439
law 35486
subst 35468 35400 35347 35485 35487
subst 35442 35443 35412 35466 35488
spec 12152 35347 35256
subst 35410 35439 35412 35489 35490
subst 35410 35412 35354 35437 35491
refl 35407
law 35493
subst 35409 35401 35354 35492 35494
+ 1 35404
= 35405 35496
refl 35402
law 35498
subst 35497 35400 35347 35485 35499
subst 35406 35407 35355 35495 35500
* 35349 1
+ 55 12150
= 35502 35503
spec 12153 319 12154
spec 35504 35347 35505
subst 35352 35402 35355 35501 35506
subst 35352 35355 34889 35399 35507
* 208 1
s 35509
* 35346 35510
* 35349 34879
= 35512 35502
= 34879 1
+ 35077 51
+ 35081 51
= 35516 1
+ 51 34874
+ 1 35518
spec 10073 34874 10075
+ 34874 51
+ 1 35521
+ 427 51
+ 5 35523
= 35524 8
= 34944 35281
spec 15 34874 4129
spec 35526 51 35527
refl 35522
law 35529
subst 35525 35521 35518 35528 35530
spec 35117 51 35118
subst 35517 35522 35519 35531 35532
subst 35517 35519 35347 35520 35533
s 35077
= 1 35516
+ 35077 0
s 35537
+ 35081 0
s 35539
= 35540 208
add0 35077
law 35542
refl 35538
law 35544
subst 35541 35537 35077 35543 35545
addS 35077 0
law 35547
subst 35517 35538 35535 35546 35548
refl 35515
law 35550
subst 35536 35515 35535 35549 35551
= 34879 208
= 34878 1
* 319 1
* 12068 5
= 35556 1
+ 55 34874
+ 248 427
= 35559 35281
refl 35558
law 35561
subst 35560 55 1 12768 35562
spec 12152 1 35256
subst 35557 35558 35077 35563 35564
= 34878 64
refl 35509
law 35567
subst 35566 208 319 22973 35568
subst 35554 35555 35077 35565 35569
refl 35510
law 35571
subst 35553 35509 35077 35570 35572
subst 35514 35535 35515 35552 35573
subst 35514 35515 35347 35534 35574
refl 35511
law 35576
subst 35513 35510 35347 35575 35577
* 1 34879
= 34880 35579
s 208
= 14187 1
+ 319 51
+ 12068 51
= 35584 1
+ 51 3469
+ 51 22951
= 35587 319
refl 35586
law 35589
subst 35588 3469 319 22950 35590
spec 12070 51 34206
subst 35585 35586 35346 35591 35592
s 319
= 1 35584
+ 319 0
s 35596
+ 12068 0
s 35598
= 35599 208
add0 319
law 35601
refl 35597
law 35603
subst 35600 35596 319 35602 35604
addS 319 0
law 35606
subst 35585 35597 35594 35605 35607
refl 35583
law 35609
subst 35595 35583 35594 35608 35610
= 14187 208
refl 35581
law 35613
subst 35612 208 319 22973 35614
subst 35582 35594 35583 35611 35615
subst 35582 35583 35346 35593 35616
* 35581 35510
refl 35618
law 35619
subst 35580 35581 35346 35617 35620
subst 34881 35511 35348 35578 35621
subst 34881 35348 34889 35508 35622
subst 34881 34889 34892 35345 35623
subst 34877 208 5 22485 35624
mp 34870 34871 35625
intro 35626
mp 34867 4129 35627
intro 35628
gen 35629
mp 211 22478 35630
intro 35631
dne 35632
intro 35633
gen 35634
mp 435 34861 35635
intro 35636
spec 213 1 4129
mp 207 35638 15526
intro 35639
gen 35640
mp 426 35637 35641
intro 35642
imp 413 89
all 35644
= 30529 17
imp 35646 89
all 35647
imp 35648 89
imp 35649 89
imp 703 35650
imp 35651 89
imp 35652 89
all 35653
imp 35654 89
* 208 5
spec 403 35656 4129
spec 35655 17 35657
imp 711 89
all 35659
imp 35660 89
spec 35659 1 4129
imp 30536 711
* 468 1
+ 35664 5
= 35665 599
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 27947 35670
imp 35671 89
imp 35672 27956
all 35673
= 406 606
imp 35675 89
all 35676
imp 35677 89
imp 35678 89
imp 272 35679
imp 35680 89
= 606 274
imp 35682 89
all 35683
imp 35684 89
imp 35685 89
imp 272 35686
imp 35687 89
imp 35681 35688
all 35689
all 35690
spec 417 127 4129
spec 35691 17 35692
spec 35674 5 35693
spec 35663 1 35694
mp 413 35695 4129
mp 281 35662 35696
intro 35697
mp 35661 4129 35698
intro 35699
gen 35700
mp 35645 35658 35701
intro 35702
dne 35703
gen 35704
gen 35705
gen 35706
mp 424 35643 35707
intro 35708
mp 412 4129 30675
intro 35710
dne 35711
mp 272 4129 35712
mp 410 4129 4129
intro 35714
intro 35715
mp 412 4129 35716
intro 35717
dne 35718
spec 551 1 4129
= 1 30688
subst 35721 406 142 4129 30696
subst 9239 406 274 30697 35722
mp 275 35720 35723
intro 35724
mp 553 4129 35725
intro 35726
gen 35727
mp 409 35719 35728
intro 35729
dne 35730
mp 278 35713 35731
intro 35732
intro 35733
gen 35734
gen 35735
gen 35736
gen 35737
mp 418 35709 35738
intro 35739
= 392 183
imp 35741 89
all 35742
imp 35743 89
imp 35744 89
imp 390 35745
imp 35746 89
imp 35747 89
all 35748
imp 35749 89
imp 402 35750
all 35751
= 22490 0
imp 35753 89
all 35754
imp 35755 89
imp 35756 89
imp 22489 35757
imp 35758 89
imp 35759 89
all 35760
imp 35761 89
ind 402
+ 58 0
= 35764 0
imp 35765 89
all 35766
imp 35767 89
imp 35768 89
imp 323 35769
imp 35770 89
spec 35760 0 4129
mp 323 4129 34156
* 208 0
+ 35774 0
= 35775 0
spec 35766 0 4129
* 6 0
+ 35778 0
= 35779 1
mul0 208
law 35781
add0 35774
law 35783
subst 35780 35774 0 35782 35784
mp 35776 35777 35785
intro 35786
mp 35768 35773 35787
intro 35788
mp 35771 35772 35789
intro 35790
mp 35762 35763 35791
+ 658 5
= 35793 386
imp 35794 89
all 35795
imp 35796 89
imp 35797 89
imp 19401 35798
imp 35799 89
imp 35800 89
all 35801
imp 35802 89
mp 396 4129 4129
intro 35804
intro 35805
mp 398 4129 35806
intro 35807
dne 35808
+ 24123 5
= 35810 648
imp 35811 89
all 35812
imp 35813 89
imp 35814 89
imp 22516 35815
imp 35816 89
imp 35817 89
all 35818
imp 35819 89
= 6 386
imp 35821 89
= 28152 648
imp 35823 89
all 35824
imp 35825 89
+ 658 183
= 35827 386
imp 35828 89
all 35829
imp 35830 89
imp 35831 89
imp 35826 35832
imp 35833 89
spec 35818 6 4129
imp 34185 89
= 28157 5
imp 35837 89
all 35838
imp 35839 89
imp 35836 35840
imp 15477 35841
spec 225 6 4129
spec 35842 386 35843
mp 29942 35844 4129
mp 35822 35845 4129
mp 35826 4129 35846
+ 391 6
= 35848 183
spec 35829 1 4129
+ 655 183
= 35851 1
s 392
s 30718
= 35854 208
refl 35853
law 35856
subst 35855 392 17 4129 35857
addS 391 5
law 35859
subst 35852 35853 183 35858 35860
mp 35849 35850 35861
intro 35862
mp 35831 35847 35863
intro 35864
mp 35834 35835 35865
intro 35866
mp 35820 4129 35867
intro 35868
+ 658 0
= 35870 386
imp 35871 89
all 35872
imp 35873 89
imp 35874 89
imp 16640 35875
imp 35876 89
spec 35818 0 4129
spec 323 127 4129
mp 16640 4129 35879
* 386 208
+ 35881 0
= 35882 183
spec 35872 208 4129
+ 31133 0
= 35885 1
+ 391 386
= 30979 1
+ 64 1
+ 64 183
= 35889 35890
= 1 648
= 1 183
refl 6
law 35894
subst 35893 6 386 4129 35895
refl 386
law 35897
subst 35892 386 6 35896 35898
+ 58 6
refl 35900
law 35901
subst 35891 6 386 35899 35902
subst 35888 35848 183 35861 35903
mulS 386 1
law 35905
add0 35881
law 35907
subst 35886 35881 35887 35906 35908
subst 35886 35887 183 35904 35909
mp 35883 35884 35910
intro 35911
mp 35874 35880 35912
intro 35913
mp 35877 35878 35914
intro 35915
mp 35820 4129 35916
intro 35917
mp 35822 35869 35918
intro 35919
dne 35920
mp 35820 4129 35921
intro 35922
gen 35923
mp 395 35809 35924
intro 35925
dne 35926
intro 35927
mp 398 4129 30871
intro 35929
dne 35930
mp 390 35928 35931
mp 35803 4129 35932
intro 35933
gen 35934
mp 401 4129 35935
intro 35936
dne 35937
intro 35938
gen 35939
mp 35752 35792 35940
gen 35941
mp 404 35740 35942
intro 35943
= 8 386
imp 35945 89
all 35946
imp 35947 89
imp 35948 371
imp 332 35949
all 35950
imp 35951 375
imp 35952 89
imp 35953 89
imp 332 35954
imp 35955 89
imp 35956 89
all 35957
imp 35958 89
imp 383 35959
all 35960
imp 2149 371
imp 332 35962
all 35963
imp 35964 215
imp 35965 89
imp 35966 89
imp 332 35967
imp 35968 89
imp 35969 89
all 35970
imp 35971 89
ind 383
= 59 183
imp 35974 89
all 35975
imp 35976 89
imp 2149 35977
imp 332 35978
all 35979
imp 117 89
imp 35980 35981
imp 35982 89
imp 35983 89
imp 323 35984
imp 35985 89
spec 35970 208 4129
= 319 0
imp 35988 89
all 35989
imp 35990 89
spec 196 0 4129
spec 8640 1 8641
spec 8639 0 35993
mp 332 35994 4129
mp 2149 35995 4129
mp 35991 35992 35996
intro 35997
dne 35998
intro 35999
intro 36000
gen 36001
mp 35980 4129 36002
mp 117 36003 30511
intro 36004
mp 35983 35773 36005
intro 36006
mp 35986 35987 36007
intro 36008
mp 35972 35973 36009
= 8 648
imp 36011 89
all 36012
imp 36013 89
imp 36014 371
imp 332 36015
all 36016
imp 722 89
imp 36017 36018
imp 36019 89
imp 36020 89
imp 332 36021
imp 36022 89
imp 36023 89
all 36024
imp 36025 89
* 5 183
= 319 36027
imp 36028 89
all 36029
imp 36030 89
* 17 386
= 59 36032
imp 36033 89
all 36034
imp 36035 89
imp 35948 36036
imp 332 36037
all 36038
= 128 36027
imp 36040 89
all 36041
imp 36042 89
imp 36043 89
imp 36039 36044
imp 36045 89
imp 36046 89
imp 36031 36047
imp 36048 89
spec 36024 35323 4129
spec 338 6 14158
mp 332 36051 4129
spec 323 5 4129
mp 20554 36052 36053
mp 36031 4129 36054
imp 35893 89
spec 18765 183 18767
imp 451 503
imp 332 36058
spec 36059 1 4129
mp 332 36060 4129
spec 354 17 19402
spec 224 183 31227
mp 35948 36063 4129
mp 36056 36064 4129
mp 390 36062 36065
mp 367 36061 36066
mp 371 36057 36067
mp 36036 4129 36068
intro 36069
= 64 36027
spec 36034 5 4129
= 1460 36032
subst 3608 1 183 4129 7532
* 1 386
= 391 36075
spec 66 183 4129
spec 36076 5 36077
subst 36073 183 1 36074 36078
mp 36071 36072 36079
intro 36080
mp 36036 4129 36081
intro 36082
mp 36056 36070 36083
intro 36084
dne 36085
intro 36086
intro 36087
gen 36088
mp 36039 4129 36089
= 8 36027
imp 36091 89
all 36092
imp 36093 89
spec 15565 1 15566
spec 31371 35323 36095
mp 136 36096 4129
spec 362 1 4129
spec 361 6 36098
mp 20554 36099 36053
mp 36094 36097 36100
mp 36043 36090 36101
intro 36102
mp 36046 36055 36103
intro 36104
mp 36049 36050 36105
intro 36106
intro 36107
mp 136 4129 4129
intro 36109
intro 36110
mp 376 4129 36111
intro 36112
dne 36113
mp 136 36108 36114
intro 36115
mp 374 4129 4129
intro 36117
intro 36118
mp 376 4129 36119
intro 36120
dne 36121
mp 374 36116 36122
intro 36123
mp 377 4129 4129
intro 36125
intro 36126
mp 379 4129 36127
intro 36128
dne 36129
mp 377 36124 36130
intro 36131
mp 379 4129 29908
intro 36133
dne 36134
mp 332 36132 36135
intro 36136
mp 380 36137 4129
mp 36026 4129 36138
intro 36139
gen 36140
mp 382 4129 36141
intro 36142
dne 36143
intro 36144
gen 36145
mp 35961 36010 36146
gen 36147
mp 385 35944 36148
intro 36149
+ 12087 1
= 36151 69
imp 36152 89
all 36153
imp 36154 89
= 25 12087
imp 36156 89
all 36157
imp 36158 89
= 128 12089
imp 36160 89
all 36161
imp 36162 89
+ 12089 1
= 36164 5
imp 36165 89
all 36166
imp 36167 89
imp 36168 136
imp 36163 36169
spec 31372 31851 31373
spec 36170 59 36171
= 5 31851
spec 31230 31851 31231
= 1 12087
refl 31851
law 36176
subst 36175 31851 5 26848 36177
mp 36173 36174 36178
mp 36159 36172 36179
= 36164 163
imp 36181 89
all 36182
imp 36183 89
imp 332 36184
imp 19286 36185
= 162 2242
imp 36187 89
all 36188
imp 36189 89
imp 123 36190
imp 31415 36191
all 36192
= 19832 163
imp 36194 89
all 36195
imp 36196 89
imp 123 36197
imp 20254 36198
all 36199
all 36200
spec 172 5 4129
spec 36201 5 36202
spec 36193 51 36203
spec 36186 1 36204
mp 19283 36205 19308
mp 332 36206 4129
mp 36155 36180 36207
intro 36208
gen 36209
gen 36210
mp 363 36150 36211
intro 36212
+ 12187 1
= 36214 22951
imp 36215 89
all 36216
imp 36217 89
= 12278 18
imp 36219 89
all 36220
imp 36221 89
imp 36222 1410
all 36223
spec 181 5 4129
spec 36224 1 36225
spec 179 51 36226
= 184 22951
imp 36228 89
all 36229
imp 36230 89
= 36214 183
imp 36232 89
all 36233
imp 36234 89
+ 11268 1
= 36236 386
imp 36237 89
all 36238
imp 36239 89
= 36236 5
imp 36241 89
all 36242
imp 36243 89
imp 15477 36244
imp 36240 36245
+ 11435 1
= 36247 17
imp 36248 89
all 36249
imp 36250 89
= 36247 5
imp 36252 89
all 36253
imp 36254 89
imp 123 36255
imp 36251 36256
all 36257
spec 140 22951 4129
spec 36258 6 36259
spec 36246 3469 36260
= 22951 6
imp 34188 36244
spec 125 22951 4129
spec 36263 6 36264
subst 35893 6 12068 34199 35895
subst 34188 12068 6 36266 34186
mp 36262 36265 36267
mp 36235 36261 36268
= 7 22951
imp 36270 89
all 36271
imp 36272 89
imp 201 15477
imp 20270 36274
spec 24443 208 24444
spec 36275 3469 36276
mp 188 36277 4129
= 208 3469
spec 22944 3469 22945
subst 22952 3469 319 22950 22964
subst 22943 319 3469 36281 22973
mp 36279 36280 36282
mp 36273 36278 36283
mp 36231 36269 36284
mp 36218 36227 36285
intro 36286
gen 36287
gen 36288
mp 356 36213 36289
intro 36290
= 1509 436
imp 36292 89
all 36293
imp 36294 89
* 127 64
= 36296 69
spec 36293 64 4129
* 142 13847
= 36299 1
* 341 5
* 2242 17
= 36302 1460
refl 36301
law 36304
subst 36303 341 17 4129 36305
= 1 36302
spec 18304 5 18310
subst 36307 36301 36296 36308 36305
subst 36300 36301 69 36306 36309
mp 36297 36298 36310
intro 36311
mp 36295 4129 36312
intro 36313
gen 36314
mp 344 4129 36315
intro 36316
dne 36317
intro 36318
gen 36319
gen 36320
gen 36321
mp 353 36291 36322
intro 36323
+ 12114 1
= 36325 69
imp 36326 89
all 36327
imp 36328 89
= 319 12114
imp 36330 89
all 36331
imp 36332 89
= 36325 5
imp 36334 89
all 36335
imp 36336 89
imp 36337 332
imp 36333 36338
spec 8640 12114 8641
spec 36339 59 36340
= 51 12114
= 51 1
imp 36343 332
spec 125 51 4129
spec 36344 12114 36345
= 1 12114
refl 12114
law 36348
subst 36347 12114 51 12127 36349
mp 36342 36346 36350
mp 36333 36341 36351
= 36325 163
imp 36353 89
all 36354
imp 36355 89
imp 332 36356
imp 580 36357
= 31422 2242
imp 36359 89
all 36360
imp 36361 89
imp 123 36362
imp 447 36363
all 36364
spec 31437 5 31438
spec 36365 51 36366
spec 36358 1 36367
mp 328 36368 4129
mp 332 36369 4129
mp 36329 36352 36370
intro 36371
intro 36372
gen 36373
gen 36374
mp 340 36324 36375
intro 36376
gen 20560
mp 324 36377 36378
intro 36379
s 13851
+ 36381 1
= 36382 288
imp 36383 89
all 36384
imp 36385 89
+ 293 13851
= 51 36387
imp 36388 89
all 36389
imp 36390 89
imp 36391 89
imp 36386 36392
imp 36393 89
imp 28749 36394
imp 266 36395
all 36396
all 36397
imp 36398 28761
imp 36399 89
imp 36400 89
imp 28742 36401
imp 36402 89
imp 36403 89
all 36404
imp 36405 89
spec 315 51 4129
+ 23607 1
= 36408 28801
imp 36409 89
all 36410
imp 36411 89
+ 28806 13857
= 51 36413
imp 36414 89
all 36415
imp 36416 89
imp 36417 89
imp 36412 36418
imp 36419 89
imp 28799 36420
imp 266 36421
all 36422
all 36423
imp 36424 28819
imp 36425 89
imp 36426 89
imp 28784 36427
imp 36428 89
spec 36404 51 4129
mp 36424 4129 28920
mp 28784 36431 28892
intro 36432
mp 36426 28893 36433
intro 36434
mp 36429 36430 36435
intro 36436
mp 36406 36407 36437
intro 36438
gen 36439
mp 318 36380 36440
intro 36441
imp 132 89
= 236 235
= 235 26366
imp 36445 19451
imp 34161 36446
= 26366 236
imp 36448 1691
imp 1410 36449
all 36450
spec 241 5 4129
spec 36451 17 36452
spec 36447 1 36453
imp 36018 451
spec 221 17 4129
spec 36455 5 36456
mp 36443 36457 4129
mp 462 36454 36458
* 127 6
= 1 36460
refl 235
law 36462
subst 36461 235 236 4129 36463
mp 36444 36459 36464
subst 2003 5 17 36465 5070
mp 37 4129 36466
intro 36467
= 26366 235
imp 36469 14541
imp 147 36470
* 142 208
= 36472 236
imp 36473 15762
imp 15558 36474
all 36475
spec 241 17 4129
spec 36476 5 36477
spec 36471 1 36478
mp 132 36479 4129
mp 237 36480 4129
mp 37 4129 36481
intro 36482
mp 36443 36468 36483
intro 36484
dne 36485
intro 36486
gen 36487
gen 36488
gen 36489
mp 245 36442 36490
intro 36491
= 35323 0
= 142 143
= 1 15370
refl 12195
law 36496
subst 36495 12195 127 19785 36497
subst 36494 0 1 7541 36498
subst 7793 128 17 4129 36499
intro 36500
= 35889 0
= 32444 0
imp 36503 206
spec 233 64 4129
spec 36504 1 36505
+ 13847 5
= 36507 1
= 1 36027
mulS 1 5
law 36510
refl 35323
law 36512
subst 36509 35323 35889 36511 36513
subst 36508 35323 0 4129 36514
mp 36502 36506 36515
mp 206 36501 36516
intro 36517
+ 36460 35323
+ 36460 0
= 36519 36520
+ 1 36027
= 36522 4941
= 36027 0
imp 36523 36524
+ 1 36032
= 36526 13
= 36032 5
imp 36527 36528
all 36529
spec 46 35323 4129
spec 36530 0 36531
spec 36525 36460 36532
* 142 183
+ 36534 36027
= 36535 1
* 128 6
* 12277 183
= 36538 1
* 17 6
* 127 183
= 36541 1
+ 36534 0
= 1 36543
add0 36460
law 36545
refl 36520
law 36547
subst 36544 36520 36460 36546 36548
= 1 36534
refl 36460
law 36551
subst 36550 36460 36540 4129 36552
subst 36542 36460 36520 36549 36553
* 1 183
= 36538 36555
refl 36537
law 36557
subst 36556 128 17 4129 36558
subst 36539 36540 36520 36554 36559
+ 13857 127
+ 64 36561
+ 1 36562
= 1 36538
* 3397 12068
* 12806 12023
= 36566 1
+ 1 64
+ 36568 36561
+ 34418 1
+ 5 32444
= 36570 36571
spec 22 64 10097
spec 36572 36561 36573
* 1 12068
* 127 12068
+ 36575 36576
* 5 12023
* 142 12023
+ 36578 36579
= 36580 1
+ 36568 36576
+ 34418 36579
= 36583 36570
= 36579 1
+ 127 13857
spec 11497 13857 11498
+ 12089 163
+ 18810 161
= 36589 1
+ 127 163
+ 142 161
= 36592 143
refl 36591
law 36594
subst 36593 163 13857 23601 36595
= 36589 23746
spec 53 127 4129
refl 36588
law 36599
subst 36597 12089 127 36598 36600
subst 36590 36591 36586 36596 36601
* 142 319
+ 18810 1509
= 36603 36604
spec 34485 51 34486
spec 36605 5 36606
subst 36585 36588 36586 36602 36607
subst 36585 36586 36561 36587 36608
refl 36582
law 36610
subst 36584 36576 36561 36609 36611
+ 1 36579
= 36580 36613
= 36578 1
+ 52 64
+ 31851 13847
+ 1 13847
= 36617 36618
refl 36616
law 36620
subst 36619 52 1 31911 36621
spec 31918 5 31919
subst 36615 36616 36568 36622 36623
refl 36577
law 36625
subst 36614 36575 36568 36624 36626
subst 36581 36582 36569 36612 36627
* 12806 1
+ 59 1509
= 36629 36630
spec 79 127 31929
spec 36631 12068 36632
subst 36567 36577 36569 36628 36633
subst 36567 36569 36563 36574 36634
* 3397 6
* 12806 183
= 36637 36629
refl 36636
law 36639
subst 36638 6 12068 34199 36640
spec 11497 1 11498
subst 36556 128 3397 36642 36558
subst 36539 36636 36565 36641 36643
subst 36539 36565 36563 36635 36644
subst 36564 36537 36563 36645 36558
+ 36561 36568
+ 2459 142
+ 36648 34418
= 36649 1
+ 64 127
+ 1 36651
+ 13857 36652
+ 13847 142
+ 5 36654
+ 2459 36655
= 36656 1
+ 13857 36651
+ 1 36658
+ 2459 36654
+ 5 36660
= 36661 8
+ 2459 32444
+ 13847 23595
= 36663 36664
spec 34589 64 34590
spec 36665 127 36666
refl 36659
law 36668
subst 36662 36658 36562 36667 36669
spec 34589 1 34590
spec 33654 36651 36671
subst 36657 36659 36563 36670 36672
+ 127 36568
+ 13857 36674
+ 142 34418
+ 2459 36676
= 36677 23595
= 36676 1
+ 127 64
+ 1 36680
+ 142 13847
+ 5 36682
= 36683 8
spec 11497 64 11498
refl 36681
law 36686
subst 36684 36680 36651 36685 36687
spec 12228 64 32218
subst 36679 36681 36652 36688 36689
refl 36675
law 36691
subst 36678 36674 36652 36690 36692
+ 36648 1
+ 2459 143
= 36694 36695
+ 884 5
+ 36697 1
= 36698 34585
all 36699
spec 23 13857 4129
spec 36700 127 36701
spec 36696 36568 36702
subst 36650 36675 36653 36693 36703
subst 36650 36653 36563 36673 36704
+ 36561 35323
+ 36648 36027
= 36707 36694
= 36027 1
= 36027 59
subst 36710 6 12068 34199 36513
subst 36709 36575 36568 36624 36711
refl 36706
law 36713
subst 36708 35323 36568 36712 36714
= 36535 36522
= 36534 1
= 36534 1509
subst 36718 6 12068 34199 36552
subst 36717 36576 36561 36609 36719
refl 36519
law 36721
subst 36716 36460 36561 36720 36722
subst 36536 36706 36647 36715 36723
subst 36536 36647 36563 36705 36724
subst 36536 36563 36537 36646 36725
subst 36536 36537 36520 36560 36726
mp 36521 36533 36727
mp 36493 36518 36728
mp 14541 4129 36729
intro 36730
gen 36731
mp 131 4129 36732
intro 36733
dne 36734
intro 36735
intro 36736
gen 36737
gen 36738
gen 36739
mp 242 36492 36740
intro 36741
+ 5 208
= 36743 0
= 208 0
imp 36744 36745
imp 232 36746
all 36747
= 4941 0
imp 36749 1549
ind 232
mp 36750 36751 15841
= 9 0
nz 8
law 36754
s 18
= 36756 1
+ 17 6
= 1 36758
addS 5 1
law 36760
refl 36743
law 36762
subst 36759 36743 9 36761 36763
subst 36757 36743 0 4129 36764
mp 36753 36755 36765
intro 36766
dne 36767
intro 36768
intro 36769
gen 36770
mp 36748 36752 36771
gen 36772
mp 234 36742 36773
intro 36774
spec 24443 1 24444
spec 15479 5 36776
spec 28410 1 28411
mp 123 36778 4129
mp 202 36779 4129
mp 201 36777 36780
mp 219 36781 4129
mp 28897 28898 36782
intro 36783
dne 36784
intro 36785
intro 36786
gen 36787
gen 36788
mp 230 36775 36789
intro 36790
mp 207 35638 4129
spec 1975 1 4129
+ 648 5
= 36794 1
= 1 148
refl 150
law 36797
subst 36796 150 17 4129 36798
subst 1746 17 150 36799 9467
= 36794 143
+ 51 3397
+ 127 208
+ 142 6
= 1 36804
= 36804 1
+ 142 12068
= 36807 1
+ 51 12277
= 36809 319
refl 12224
law 36811
subst 36810 128 3397 36642 36812
spec 11449 1 11450
subst 36808 12224 36802 36813 36814
= 36804 143
refl 36803
law 36817
subst 36816 208 319 22973 36818
subst 36806 12223 36802 36815 36819
subst 36805 36803 36802 36820 36818
+ 11475 1
+ 11445 5
= 36823 1
+ 11445 1
= 36825 11448
spec 12071 127 12072
spec 36826 1 36827
subst 36824 12224 36802 36813 36828
= 36794 13
refl 752
law 36831
subst 36830 386 11475 23773 36832
subst 36795 36822 36802 36829 36833
subst 36795 36802 36803 36821 36834
subst 36801 208 5 22485 36835
subst 36795 150 17 36800 36836
mp 15470 36793 36837
intro 36838
mp 1977 4129 36839
intro 36840
gen 36841
mp 211 36792 36842
intro 36843
dne 36844
mp 15473 4129 36845
intro 36846
= 127 128
subst 36848 0 1 7541 26883
subst 5472 25 5 4129 36849
mp 37 4129 36850
intro 36851
dne 36852
mp 15473 4129 36853
intro 36854
mp 207 36847 36855
intro 36856
dne 36857
mp 15473 4129 36858
intro 36859
gen 36860
mp 122 4129 36861
intro 36862
dne 36863
intro 36864
intro 36865
gen 36866
gen 36867
mp 226 36791 36868
intro 36869
imp 201 89
= 8 183
imp 36872 89
all 36873
imp 36874 89
imp 36871 36875
all 36876
imp 221 36877
all 36878
imp 112 89
imp 36880 2149
all 36881
ind 221
mp 112 4129 15577
intro 36884
dne 36885
intro 36886
gen 36887
mp 36882 36883 36888
spec 190 1 4129
spec 189 17 36890
spec 36455 1 4129
imp 722 20234
spec 190 17 4129
spec 36893 1 36894
mp 136 36895 4129
subst 11255 208 5 22485 36896
mp 15473 4129 36897
intro 36898
mp 375 36892 36899
mp 367 36891 36900
subst 36014 208 5 22485 36901
mp 19317 4129 36902
intro 36903
gen 36904
mp 211 36792 36905
intro 36906
dne 36907
mp 36875 4129 36908
intro 36909
spec 112 6 4129
subst 35948 0 1 7541 36911
mp 36875 4129 36912
intro 36913
mp 207 36910 36914
intro 36915
dne 36916
intro 36917
gen 36918
intro 36919
gen 36920
mp 36879 36889 36921
mp 222 36870 36922
intro 36923
imp 36745 89
= 6 208
imp 36926 89
all 36927
imp 36928 89
imp 36925 36929
imp 213 36930
all 36931
= 0 208
imp 36933 89
all 36934
imp 36935 89
imp 1562 36936
ind 213
dne 25576
intro 36939
mp 36937 36938 36940
= 208 208
spec 36927 1 4129
refl 208
law 36944
mp 36942 36943 36945
intro 36946
intro 36947
intro 36948
gen 36949
mp 36932 36941 36950
mp 214 36924 36951
intro 36952
mp 201 36777 4129
spec 124 5 7431
subst 2003 5 1 4129 5070
mp 3608 36955 36956
mp 219 36954 36957
mp 28897 28898 36958
intro 36959
intro 36960
gen 36961
gen 36962
mp 205 36953 36963
intro 36964
nz 1
law 36966
= 36743 4942
+ 1 6
= 36969 4941
= 6 0
imp 36970 36971
= 8908 13
= 183 5
imp 36973 36974
all 36975
spec 46 208 4129
spec 36976 0 36977
spec 36972 5 36978
= 36758 1
= 1 12193
refl 4942
law 36982
subst 36981 4942 5 20957 36983
subst 34171 5 4942 36984 4129
+ 17 12068
= 36986 1
spec 10084 1 10090
subst 36987 10072 34168 34178 36988
= 36758 25
subst 36990 208 319 22973 36763
subst 36980 10071 34168 36989 36991
subst 36980 34168 7 34204 36992
subst 36980 7 4942 36985 36993
mp 36968 36979 36994
mp 36745 36967 36995
mp 89 4129 36996
intro 36997
gen 36998
mp 194 4129 36999
intro 37000
dne 37001
intro 37002
gen 37003
mp 197 36965 37004
intro 37005
spec 20268 1 4129
+ 386 5
= 37008 208
= 1 150
refl 25
law 37011
subst 37010 25 5 4129 37012
subst 2003 5 25 37013 5070
= 37008 1
+ 51 42
s 25
s 150
= 1 37018
= 37018 1
+ 42 51
+ 7616 51
= 37022 1
+ 1 12023
spec 10073 17 10075
+ 1 12187
+ 5 11268
= 37027 8
refl 37026
law 37029
subst 37028 12187 12023 12190 37030
+ 7616 1
= 37032 10086
spec 22 17 10097
spec 37033 51 37034
subst 37023 37026 37024 37031 37035
subst 37023 37024 37016 37025 37036
s 42
= 1 37022
+ 42 0
s 37040
+ 7616 0
s 37042
= 37043 208
add0 42
law 37045
refl 37041
law 37047
subst 37044 37040 42 37046 37048
addS 42 0
law 37050
subst 37023 37041 37038 37049 37051
refl 37021
law 37053
subst 37039 37021 37038 37052 37054
= 37018 208
refl 37017
law 37057
subst 37056 25 42 21433 37058
subst 37020 37038 37021 37055 37059
subst 37020 37021 37016 37037 37060
subst 37019 37017 37016 37061 37058
+ 11475 5
= 37063 1
+ 51 150
= 37065 319
refl 10083
law 37067
subst 37066 25 42 21433 37068
= 36822 12224
spec 12071 17 12072
spec 37070 1 37071
subst 37064 10083 37016 37069 37072
= 37008 13
refl 184
law 37075
subst 37074 183 12023 12209 37076
subst 37015 34179 37016 37073 37077
subst 37015 37016 37017 37062 37078
subst 37009 25 5 37014 37079
mp 185 37007 37080
intro 37081
mp 20270 4129 37082
intro 37083
gen 37084
mp 122 4129 37085
intro 37086
dne 37087
intro 37088
gen 37089
gen 37090
mp 191 37006 37091
intro 37092
spec 145 1 4129
+ 128 5
= 37095 18
= 12278 128
= 12277 127
imp 37097 37098
= 29493 8
= 29492 5
imp 37100 37101
all 37102
spec 40 128 4129
spec 37103 17 37104
spec 37099 5 37105
+ 12277 17
= 37107 1
+ 1 7616
+ 148 5
= 1 37110
= 37110 1
+ 7791 5
= 37113 1
+ 5 3397
spec 32 127 10181
+ 17 12277
= 37117 25
refl 10086
law 37119
subst 37118 128 3397 36642 37120
+ 7791 1
= 37122 5812
spec 10161 127 10162
spec 37123 1 37124
subst 37114 10086 37115 37121 37125
subst 37114 37115 37109 37116 37126
= 37110 13
refl 174
law 37129
subst 37128 150 7616 21706 37130
subst 37112 37032 37109 37127 37131
subst 37111 174 37109 37132 37130
+ 3397 5
+ 12806 17
= 37135 1
+ 1 150
+ 5 148
= 37138 8
refl 37137
law 37140
subst 37139 150 7616 21706 37141
+ 12806 1
= 37143 12227
spec 22 127 10097
spec 37144 5 37145
subst 37136 37137 37109 37142 37146
= 37107 42
refl 37095
law 37149
subst 37148 128 3397 36642 37150
subst 37108 37134 37109 37147 37151
subst 37108 37109 174 37133 37152
subst 37108 174 18 4129 37153
mp 37096 37106 37154
mp 129 37094 37155
intro 37156
mp 147 4129 37157
intro 37158
gen 37159
mp 177 4129 37160
intro 37161
dne 37162
intro 37163
gen 37164
gen 37165
gen 37166
mp 182 37093 37167
intro 37168
= 23679 161
imp 37170 89
all 37171
imp 37172 89
= 23691 1219
imp 37174 89
all 37175
imp 37176 89
+ 13857 1509
+ 1219 37178
= 37179 161
spec 37175 37178 4129
+ 2459 64
+ 8668 37182
= 37183 1139
= 1 5823
refl 562
law 37186
subst 37185 562 142 4129 37187
subst 2899 142 562 37188 5804
* 5823 5
+ 2459 37190
+ 8668 37191
* 5823 1
= 37192 37193
= 1 12277
refl 128
law 37196
subst 37195 128 17 4129 37197
subst 1746 17 128 37198 9467
= 37192 1
+ 13857 884
+ 14137 37201
+ 64 37202
* 562 128
* 5823 12277
= 1 37205
= 37205 1
* 5798 3397
* 5800 12806
= 37209 1
+ 64 13857
+ 14137 884
+ 37211 37212
+ 13847 2459
+ 1018 3357
+ 37214 37215
= 37216 1
+ 13857 37212
+ 64 37218
+ 2459 37215
+ 13847 37220
= 37221 32444
+ 2459 31735
+ 1018 23595
= 37223 37224
spec 34589 14137 34590
spec 37225 884 37226
refl 37219
law 37228
subst 37222 37218 37202 37227 37229
+ 37214 1
= 37231 36664
spec 32554 13857 32555
spec 37232 37212 37233
subst 37217 37219 37203 37230 37234
* 5 3397
* 282 3397
+ 37236 37237
* 17 12806
* 599 12806
+ 37239 37240
= 37241 1
+ 37211 37237
+ 37214 37240
= 37244 37231
= 37240 1
+ 1364 1219
+ 19080 8668
= 37248 1
+ 14137 1219
+ 1018 8668
= 37251 31735
spec 32279 127 32280
refl 37250
law 37254
subst 37252 1219 884 37253 37255
+ 1 8668
= 37248 37257
refl 37247
law 37259
subst 37258 1364 14137 32281 37260
subst 37249 37250 37212 37256 37261
* 599 8
+ 19080 1635
= 37263 37264
spec 22163 1 22164
spec 37265 127 37266
subst 37246 37247 37212 37262 37267
refl 37243
law 37269
subst 37245 37237 37212 37268 37270
+ 1 37240
= 37241 37272
= 37239 1
+ 59 13857
+ 69 2459
= 37276 23596
refl 37275
law 37278
subst 37277 59 64 13872 37279
spec 31867 1 31868
spec 72 127 37281
subst 37274 37275 37211 37280 37282
refl 37238
law 37284
subst 37273 37236 37211 37283 37285
subst 37242 37243 37213 37271 37286
* 5800 1
+ 70 1635
= 37288 37289
* 150 1
+ 341 59
= 37291 37292
all 37293
spec 80 5 4129
spec 37294 282 37295
spec 37290 3397 37296
subst 37210 37238 37213 37287 37297
subst 37210 37213 37203 37235 37298
* 5798 128
* 5800 12277
= 37301 37288
refl 37300
law 37303
subst 37302 128 3397 36642 37304
* 1 12277
= 37205 37306
refl 37204
law 37308
subst 37307 562 5798 5828 37309
subst 37207 37300 37208 37305 37310
subst 37207 37208 37203 37299 37311
subst 37206 37204 37203 37312 37309
+ 14137 13857
+ 64 37314
+ 884 37315
+ 1018 2459
+ 13847 37317
+ 3357 37318
= 37319 1
+ 884 37314
+ 64 37321
+ 3357 37317
+ 13847 37323
= 37324 32444
= 37323 1
+ 884 13857
+ 14137 37327
+ 3357 2459
+ 1018 37329
= 37330 31735
+ 3357 1
+ 1 3357
= 37332 37333
spec 15 884 4129
spec 37334 13857 37335
refl 37328
law 37337
subst 37331 37327 37201 37336 37338
+ 3357 31735
+ 1018 37332
= 37340 37341
+ 12825 8
+ 12825 1
+ 5 37344
= 37343 37345
all 37346
spec 34 884 4129
spec 37347 14137 37348
spec 37342 13857 37349
subst 37326 37328 37202 37339 37350
refl 37322
law 37352
subst 37325 37321 37202 37351 37353
+ 3357 32444
+ 13847 37332
= 37355 37356
spec 37347 64 37348
spec 37357 37314 37358
subst 37320 37322 37203 37354 37359
* 562 1
+ 13857 37361
+ 884 37362
+ 3357 37191
= 37364 37332
= 37191 1
+ 64 14137
+ 13857 37367
+ 13847 1018
+ 2459 37369
= 37370 1
+ 13857 14137
+ 64 37372
+ 2459 1018
+ 13847 37374
= 37375 32444
spec 23597 14137 23598
refl 37373
law 37378
subst 37376 37372 37314 37377 37379
spec 36665 14137 36666
subst 37371 37373 37315 37380 37381
= 37191 23595
= 37190 1
* 5798 1
* 5800 5
= 37386 1
+ 59 1364
+ 69 19080
= 37389 1
+ 64 1364
+ 13847 19080
= 37392 32444
refl 37391
law 37394
subst 37393 1364 14137 32281 37395
= 37389 22132
refl 37388
law 37398
subst 37397 59 64 13872 37399
subst 37390 37391 37367 37396 37400
spec 37290 1 37296
subst 37387 37388 37367 37401 37402
= 37190 64
refl 37361
law 37405
subst 37404 562 5798 5828 37406
subst 37384 37385 37367 37403 37407
refl 37362
law 37409
subst 37383 37361 37367 37408 37410
subst 37366 37368 37315 37382 37411
refl 37363
law 37413
subst 37365 37362 37315 37412 37414
+ 1 37191
= 37192 37416
+ 1219 37362
refl 37418
law 37419
subst 37417 1219 884 37253 37420
subst 37200 37363 37316 37415 37421
subst 37200 37316 37203 37360 37422
subst 37200 37203 37204 37313 37423
subst 37194 128 17 37199 37424
subst 37184 562 142 37189 37425
mp 37180 37181 37426
intro 37427
mp 37177 4129 37428
intro 37429
gen 37430
mp 131 4129 37431
intro 37432
dne 37433
mp 37173 4129 37434
intro 37435
gen 37436
mp 146 4129 37437
intro 37438
dne 37439
intro 37440
intro 37441
gen 37442
gen 37443
gen 37444
gen 37445
mp 173 37169 37446
intro 37447
+ 15900 1
= 37449 148
imp 37450 89
all 37451
imp 37452 89
+ 1222 1
= 37454 15900
imp 37455 89
all 37456
imp 37457 89
+ 15900 8
= 37459 148
spec 37456 8 4129
+ 1222 18
= 37462 3397
+ 5823 1
= 37462 37464
= 37462 1
+ 1 5809
+ 562 128
+ 5823 12277
= 1 37469
= 37469 1
+ 5798 3397
+ 5800 12806
= 37473 1
+ 1 5793
+ 5 37475
spec 32 5793 10181
+ 282 3397
+ 5 37478
+ 599 12806
+ 17 37480
= 37481 25
= 37480 1
+ 1 15900
+ 5 1222
= 37485 8
spec 5826 127 5827
refl 37484
law 37488
subst 37486 15900 5793 37487 37489
+ 606 8
+ 5 2556
= 37491 37492
all 37493
spec 34 282 4129
spec 37494 1 37495
spec 11490 127 37496
subst 37483 37484 37475 37490 37497
refl 37479
law 37499
subst 37482 37478 37475 37498 37500
spec 10159 3397 10163
subst 37474 37479 37476 37501 37502
subst 37474 37476 37467 37477 37503
+ 5798 128
+ 5800 12277
= 37506 10157
refl 37505
law 37508
subst 37507 128 3397 36642 37509
+ 1 12277
= 37469 37511
refl 37468
law 37513
subst 37512 562 5798 5828 37514
subst 37471 37505 37472 37510 37515
subst 37471 37472 37467 37504 37516
subst 37470 37468 37467 37517 37514
+ 5793 13
+ 5795 4091
= 37520 1
+ 127 10058
+ 142 10142
= 37523 1
+ 1 5799
+ 5 5801
= 37526 8
refl 37525
law 37528
subst 37527 5799 5809 5820 37529
spec 12228 5798 32218
subst 37524 37525 37467 37530 37531
+ 282 13
+ 127 37533
+ 599 4091
+ 142 37535
= 37536 143
= 37535 1
+ 1 562
+ 5 5823
= 37540 8
refl 37539
law 37542
subst 37541 562 5798 5828 37543
spec 11490 5 37496
subst 37538 37539 10058 37544 37545
refl 37534
law 37547
subst 37537 37533 10058 37546 37548
spec 5834 13 5839
subst 37521 37534 37522 37549 37550
subst 37521 37522 37467 37532 37551
+ 5793 8
+ 5795 18
= 37554 5832
refl 37553
law 37556
subst 37555 8 13 10134 37557
+ 1 18
= 37462 37559
refl 37459
law 37561
subst 37560 15900 5793 37487 37562
subst 37466 37553 37519 37558 37563
subst 37466 37519 37467 37552 37564
subst 37466 37467 37468 37518 37565
subst 37465 128 17 37199 37566
subst 37463 562 142 37189 37567
mp 37460 37461 37568
intro 37569
mp 37458 4129 37570
intro 37571
gen 37572
mp 131 4129 37573
intro 37574
dne 37575
mp 37453 4129 37576
intro 37577
gen 37578
mp 146 4129 37579
intro 37580
dne 37581
intro 37582
intro 37583
gen 37584
gen 37585
gen 37586
gen 37587
mp 160 37448 37588
intro 37589
= 12226 17
spec 20252 8 4129
+ 282 18
= 37593 1
= 37593 13
= 1 29492
subst 37596 12277 127 4129 29610
subst 1897 127 12277 37597 10055
+ 1 12806
+ 29492 5
= 1 37600
= 37600 1
+ 12873 5
= 37603 1
+ 5 5679
spec 32 142 10181
+ 17 562
= 37607 25
spec 11455 1 11456
refl 12227
law 37610
subst 37608 143 5679 37609 37611
+ 12873 1
+ 17 1425
= 37613 37614
spec 10161 142 10162
spec 37615 1 37616
subst 37604 12227 37605 37612 37617
subst 37604 37605 37599 37606 37618
= 37600 13
spec 11455 5 11456
refl 12278
law 37622
subst 37620 12277 12806 37621 37623
subst 37602 37143 37599 37619 37624
subst 37601 12278 37599 37625 37623
+ 142 13
+ 282 4091
= 37628 1
+ 5 29492
= 37630 8
refl 37511
law 37632
subst 37631 12277 12806 37621 37633
spec 11491 1 11492
spec 5816 5 37635
subst 37629 37511 37599 37634 37636
= 37593 1425
refl 12226
law 37639
subst 37638 8 13 10134 37640
subst 37594 37627 37599 37637 37641
subst 37594 37599 12278 37626 37642
subst 37595 12277 127 37598 37643
subst 37594 128 17 37199 37644
mp 37591 37592 37645
intro 37646
mp 20254 4129 37647
intro 37648
gen 37649
mp 131 4129 37650
intro 37651
dne 37652
mp 1410 4129 37653
intro 37654
gen 37655
mp 131 4129 37656
intro 37657
dne 37658
intro 37659
intro 37660
gen 37661
gen 37662
gen 37663
mp 141 37590 37664
intro 37665
= 4942 1
spec 121 0 4129
= 12193 1
subst 37669 5 1 4129 20957
mp 37667 37668 37670
intro 37671
intro 37672
gen 37673
gen 37674
mp 126 37666 37675
intro 37676
= 3469 208
spec 115 51 4129
= 1 6
subst 37680 208 319 22973 36945
subst 22953 319 208 37681 22950
mp 37678 37679 37682
intro 37683
gen 37684
mp 118 37677 37685
intro 37686
spec 110 1 4129
mp 3 37688 19976
intro 37689
gen 37690
mp 113 37687 37691
intro 37692
= 4941 1
spec 105 0 4129
mp 37694 37695 5077
intro 37696
gen 37697
mp 108 37693 37698
intro 37699
* 1 0
= 37701 0
spec 100 0 4129
mul0 1
law 37704
mp 37702 37703 37705
intro 37706
gen 37707
mp 103 37700 37708
intro 37709
spec 95 1 4129
mp 56 37711 12768
intro 37712
gen 37713
mp 98 37710 37714
intro 37715
spec 90 51 4129
mp 53 37717 31911
intro 37718
gen 37719
mp 93 37716 37720
intro 37721
* 69 208
* 17 236
= 37723 37724
imp 84 37725
all 37726
* 59 0
* 5 37701
= 37728 37729
ind 84
* 69 0
= 37732 1
= 9012 70
= 1 20520
refl 37701
law 37736
subst 37735 37701 0 37705 37737
refl 20520
law 37739
subst 37734 0 37701 37738 37740
= 1 9012
mul0 5
law 37743
subst 37742 20520 0 37744 37740
subst 11400 20520 37729 37741 37745
mul0 59
law 37747
subst 37733 0 37729 37746 37748
mp 37730 37731 37749
* 436 6
= 37751 1
+ 82 69
* 436 5
+ 37754 436
= 37755 1
+ 83 69
+ 34804 436
= 37758 1
+ 59 5
* 17 37760
+ 69 17
* 127 37762
= 37763 341
= 1 36540
mulS 5 1
law 37766
refl 236
law 37768
subst 37765 236 37760 37767 37769
refl 37761
law 37771
subst 37764 37760 236 37770 37772
= 1 37763
* 127 2087
+ 34804 341
= 37775 37776
spec 12103 59 12104
spec 37777 5 37778
subst 37774 37761 37757 37779 37772
subst 37759 37761 37724 37773 37780
= 37755 33980
refl 37753
law 37783
subst 37782 82 83 4129 37784
subst 37756 37757 37724 37781 37785
mulS 69 1
law 37787
subst 37752 37753 37724 37786 37788
intro 37789
gen 37790
mp 37727 37750 37791
gen 37792
gen 37793
mp 87 37722 37794
intro 37795
* 2654 5
= 37797 1
* 1 18
* 5 2654
= 37800 1
+ 1460 64
+ 13857 13847
= 37803 1
+ 70 64
+ 163 13847
= 37806 3708
spec 66 1 4129
spec 65 5 37808
refl 37805
law 37810
subst 37807 64 59 37809 37811
= 37803 36618
spec 65 17 37808
refl 37802
law 37815
subst 37813 1460 70 37814 37816
subst 37804 37805 77 37812 37817
* 5 128
+ 13857 59
= 37819 37820
spec 73 17 31903
spec 37821 5 37822
subst 37801 37802 77 37818 37823
* 2654 1
* 1 2654
= 37825 37826
spec 66 18 4129
spec 37827 1 37828
subst 37798 37799 77 37824 37829
gen 37830
gen 37831
gen 37832
mp 81 37796 37833
intro 37834
* 17 36743
+ 69 235
= 37836 37837
imp 72 37838
all 37839
* 5 4941
+ 59 20520
= 37841 37842
ind 72
* 17 4942
= 37845 1
= 69 1
+ 59 0
+ 69 0
= 37849 2087
refl 37848
law 37851
subst 37850 0 20520 37745 37852
= 1 37849
add0 59
law 37855
subst 37854 37848 59 37856 37852
subst 37847 37848 37842 37853 37857
= 37845 70
refl 37841
law 37860
subst 37859 4941 1 5077 37861
subst 37846 59 37842 37858 37862
mp 37843 37844 37863
* 127 36758
= 37865 1
* 17 9
* 127 36756
= 37868 1
+ 68 17
* 127 18
+ 37871 127
= 37872 1
+ 71 17
+ 436 163
+ 37875 127
= 37876 1
+ 70 17
+ 69 37878
+ 163 127
+ 436 37880
= 37881 2305
mulS 17 1
law 37883
subst 36461 235 37878 37884 36463
refl 37879
law 37886
subst 37882 37878 235 37885 37887
+ 37875 1
+ 436 3708
= 37889 37890
+ 15497 1
+ 2336 8
= 37892 37893
all 37894
spec 23 69 4129
spec 37895 70 37896
spec 37891 17 37897
subst 37877 37879 37837 37888 37898
= 37872 3397
refl 37870
law 37901
subst 37900 68 71 4129 37902
subst 37873 37874 37837 37899 37903
mulS 17 8
law 37905
subst 37869 37870 37837 37904 37906
= 37865 341
refl 37836
law 37909
subst 37908 36743 9 36761 37910
subst 37866 37867 37837 37907 37911
intro 37912
gen 37913
mp 37840 37864 37914
gen 37915
gen 37916
mp 75 37835 37917
intro 37918
= 236 35656
imp 65 37920
all 37921
= 37701 48
ind 65
= 20520 1
subst 7561 48 0 7559 7563
subst 37925 0 48 37926 37705
mp 37923 37924 37927
= 36540 1
= 37762 1
+ 64 5
= 1 28420
spec 62 1 4129
spec 61 5 37933
refl 35656
law 37935
subst 37932 35656 37931 37934 37936
= 37762 42
refl 37760
law 37939
subst 37938 59 64 4129 37940
subst 37930 37931 35656 37937 37941
subst 37929 37760 35656 37942 37767
intro 37943
gen 37944
mp 37922 37928 37945
gen 37946
mp 67 37919 37947
intro 37948
* 6 208
+ 236 208
= 37950 37951
imp 61 37952
all 37953
+ 37701 0
= 35774 37955
ind 61
= 35778 1
+ 20520 0
= 1 37959
add0 37701
law 37961
refl 37955
law 37963
subst 37960 37955 37701 37962 37964
subst 11400 37701 37955 37965 37738
subst 37958 0 37955 37966 35782
mp 37956 37957 37967
* 183 6
= 37969 1
+ 924 183
= 37971 1
+ 60 6
+ 69 5
+ 37974 183
= 37975 1
+ 60 5
s 37977
+ 37974 17
s 37979
= 37980 1
+ 37760 1
s 37982
+ 37762 5
s 37984
= 37985 1
+ 37760 208
+ 37762 6
= 37988 36969
refl 37987
law 37990
subst 37989 37760 236 37770 37991
= 1 37988
addS 37760 1
law 37994
subst 37993 37987 37983 37995 37991
subst 37986 37987 37951 37992 37996
= 37980 208
+ 37974 1
+ 2087 5
= 37999 38000
+ 532 1
+ 2305 5
= 38002 38003
all 38004
spec 29 59 4129
spec 38005 1 38006
spec 38001 5 38007
refl 37978
law 38009
subst 37998 37977 37982 38008 38010
subst 37981 37983 37951 37997 38011
addS 60 5
law 38013
subst 37976 37978 37951 38012 38014
= 37971 8908
subst 38016 58 60 4129 35902
subst 37972 37973 37951 38015 38017
mulS 6 1
law 38019
subst 37970 35900 37951 38018 38020
intro 38021
gen 38022
mp 37954 37968 38023
gen 38024
mp 63 37949 38025
intro 38026
* 51 208
= 38028 208
imp 56 38029
all 38030
* 51 0
= 38032 0
ind 56
mul0 51
law 38035
mp 38033 38034 38036
* 51 6
= 38038 1
+ 55 51
+ 248 51
= 38041 1
+ 55 0
s 38043
+ 248 0
s 38045
= 38046 1
subst 22966 55 1 4129 22968
= 38046 208
add0 55
law 38050
refl 38044
law 38052
subst 38049 38043 55 38051 38053
subst 38047 22939 208 38048 38054
addS 55 0
law 38056
subst 38042 38044 208 38055 38057
mulS 51 1
law 38059
subst 38039 38040 208 38058 38060
intro 38061
gen 38062
mp 38031 38037 38063
mp 57 38027 38064
intro 38065
= 31851 1
+ 37701 1
+ 20520 5
= 38069 1
= 38069 13
refl 38068
law 38072
subst 38071 37701 0 37705 38073
subst 38070 2 1 19976 38074
mulS 1 0
law 38076
subst 38067 38068 1 38075 38077
gen 38078
mp 54 38066 38079
intro 38080
* 0 208
= 38082 0
imp 49 38083
all 38084
* 0 0
= 38086 0
ind 49
mul0 0
law 38089
mp 38087 38088 38090
* 0 6
= 38092 1
+ 48 0
+ 7560 0
= 38095 1
add0 48
law 38097
subst 38096 48 0 4129 38098
mulS 0 1
law 38100
subst 38093 38094 0 38099 38101
intro 38102
gen 38103
mp 38085 38091 38104
mp 50 38081 38105
intro 38106
= 128 25
imp 38108 14541
= 143 8
imp 38110 15762
all 38111
spec 40 17 4129
spec 38112 5 38113
spec 38109 1 38114
= 150 1
= 7616 1
spec 14 5 22949
subst 38117 13 8 38118 4129
subst 38116 42 8 38119 21433
mp 36 38115 38120
intro 38121
gen 38122
gen 38123
gen 38124
mp 47 38107 38125
intro 38126
+ 17 208
= 38128 36743
imp 38129 37
imp 38 38130
all 38131
= 4942 4941
imp 38133 119
ind 38
subst 37669 4941 1 5077 4129
subst 2351 4942 1 38136 36984
intro 38137
mp 38134 38135 38138
= 37017 9
inj 25 8
law 38141
+ 127 6
= 38143 1
subst 38144 36743 9 36761 4129
= 1 38143
addS 17 1
law 38147
refl 38128
law 38149
subst 38146 38128 37017 38148 38150
subst 37020 38128 9 38145 38151
mp 38140 38142 38152
mp 36 4129 38153
intro 38154
intro 38155
gen 38156
mp 38132 38139 38157
gen 38158
gen 38159
mp 41 38127 38160
intro 38161
+ 127 18
= 38163 1
+ 2654 5
= 38165 1
+ 5654 1
= 38167 32471
spec 10161 17 10162
spec 38168 1 38169
= 38165 13
spec 12188 5 12189
refl 19
law 38173
subst 38171 18 4091 38172 38174
subst 38166 10095 31 38170 38175
= 1 38165
+ 2654 1
= 38178 32470
spec 12280 5 12281
spec 38179 1 38180
subst 38177 19 20 38181 38174
subst 38164 19 31 38176 38182
gen 38183
gen 38184
gen 38185
mp 35 38162 38186
intro 38187
+ 17 13
+ 150 17
= 1 38190
spec 12280 1 12281
spec 10160 5 38192
refl 26
law 38194
subst 38191 26 38189 38193 38195
= 38163 128
refl 20
law 38198
subst 38197 8 13 10134 38199
subst 38164 38189 26 38196 38200
subst 38166 20 26 38201 38181
gen 38202
gen 38203
gen 38204
mp 30 38188 38205
intro 38206
+ 18 208
+ 17 36743
= 38208 38209
imp 21 38210
all 38211
+ 8 0
+ 5 4941
= 38213 38214
ind 21
+ 18 0
= 38217 1
= 18 25
subst 38219 1 4941 5078 16711
add0 8
law 38221
subst 38218 8 38214 38220 38222
mp 38215 38216 38223
+ 2654 6
= 38225 1
s 19
s 38165
= 38228 1
s 20
s 38163
= 38231 1
+ 17 9
+ 127 36756
= 38234 128
refl 38233
law 38236
subst 38235 9 36743 36764 38237
= 1 38234
addS 17 8
law 38240
subst 38239 38233 38230 38241 38237
subst 38232 38233 38209 38238 38242
= 38228 208
refl 38227
law 38245
subst 38244 19 20 4129 38246
subst 38229 38230 38209 38243 38247
addS 18 1
law 38249
subst 38226 38227 38209 38248 38250
intro 38251
gen 38252
mp 38212 38224 38253
gen 38254
gen 38255
mp 24 38207 38256
intro 38257
= 36743 34163
imp 14 38259
all 38260
= 4941 2
ind 14
= 1 21885
refl 2
law 38265
subst 38264 2 1 19976 38266
subst 37667 1 2 38267 5077
mp 38262 38263 38268
s 13
= 1 34166
spec 11 1 4129
spec 10 5 38272
subst 38271 34163 38270 38273 34210
= 36756 208
refl 9
law 38276
subst 38275 8 13 4129 38277
subst 36757 38270 34163 38274 38278
subst 36980 9 34163 38279 36761
intro 38280
gen 38281
mp 38261 38269 38282
gen 38283
mp 16 38258 38284
intro 38285
+ 6 208
s 36743
= 38287 38288
imp 10 38289
all 38290
+ 208 0
= 38292 22954
ind 10
+ 6 0
= 38295 1
subst 36926 1 4941 5078 36945
add0 208
law 38298
subst 38296 208 22954 38297 38299
mp 38293 38294 38300
+ 183 6
= 38302 1
s 7
s 34169
= 38305 1
s 9
s 36756
= 38308 208
refl 38307
law 38310
subst 38309 9 36743 36764 38311
= 38305 208
refl 38304
law 38314
subst 38313 7 9 4129 38315
subst 38306 38307 38288 38312 38316
addS 6 1
law 38318
subst 38303 38304 38288 38317 38319
intro 38320
gen 38321
mp 38291 38301 38322
gen 38323
mp 12 38286 38324
intro 38325
+ 0 208
= 38327 208
imp 3 38328
all 38329
+ 0 0
= 38331 0
ind 3
mp 38332 38333 16707
+ 0 6
= 38335 1
s 2
s 21885
= 38338 208
refl 38337
law 38340
subst 38339 2 1 4129 38341
addS 0 1
law 38343
subst 38336 38337 208 38342 38344
intro 38345
gen 38346
mp 38330 38334 38347
mp 4 38326 38348"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0)))) → False)) → False) → (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n9 = 0) → (n3 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n9) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n9 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + n1)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((n0 = 0) → (n11 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n0) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → ((((n0 * n11) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n12 + n11)) → False)) → False))))))))))) → (n3 = n4))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0))))) → ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n9)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n9 = 0) → (n3 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n11)))))))) ∧ ((n11 * n10) = n9))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n9 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0))))) → False) → (n3 = 0))))) → (((∃ n9 : Nat, (((Nat.succ n1) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + n1)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → ((((n0 = 0) → (n11 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n0)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n0)) ∧ (((n0 * n11) + n14) = n10))))) ∧ (n13 = (n12 + n11))))))))))))) → (n3 = n4)))))))))))))))))))) :=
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
