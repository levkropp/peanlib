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
= 23 0
imp 142 8
all 143
imp 144 8
imp 145 104
all 146
all 147
imp 21 8
imp 148 149
imp 150 8
imp 151 8
imp 21 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 8
all 158
imp 159 8
= 23 1
imp 161 8
all 162
imp 163 8
imp 164 104
all 165
all 166
* 48 4
s 168
= 3 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 0
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 167 183
imp 184 8
imp 185 8
imp 21 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n7
= 23 195
imp 196 8
all 197
imp 198 8
imp 199 104
all 200
all 201
+ 110 2
v n5
s 204
* 205 4
s 206
= 203 207
imp 208 8
all 209
imp 210 8
* 2 207
+ 212 38
= 12 213
imp 214 8
all 215
imp 216 8
imp 217 8
imp 211 218
imp 219 8
imp 220 8
imp 202 221
imp 222 8
imp 223 8
imp 21 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 229 8
all 230
imp 231 8
= 49 6
imp 233 8
all 234
imp 235 8
+ 13 1
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 236 242
imp 243 8
* 22 4
s 245
+ 246 2
= 247 72
imp 248 8
all 249
imp 250 8
+ 77 245
= 38 252
imp 253 8
all 254
imp 255 8
imp 256 8
imp 251 257
imp 258 8
imp 47 259
imp 199 260
all 261
all 262
= 109 207
imp 264 8
all 265
imp 266 8
+ 212 31
= 12 268
imp 269 8
all 270
imp 271 8
imp 272 8
imp 267 273
imp 274 8
imp 275 8
imp 263 276
imp 277 8
imp 278 8
imp 244 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
s 48
+ 12 288
= 30 289
imp 290 8
all 291
imp 292 8
= 23 204
imp 294 8
all 295
imp 296 8
imp 297 104
all 298
all 299
s 205
+ 301 2
* 108 4
s 303
= 302 304
imp 305 8
all 306
imp 307 8
* 2 304
+ 309 205
= 12 310
imp 311 8
all 312
imp 313 8
imp 314 8
imp 308 315
imp 316 8
imp 317 8
imp 300 318
imp 319 8
imp 320 8
imp 21 321
imp 322 8
imp 323 8
all 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 329 8
imp 293 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 287 335
imp 232 336
all 337
all 338
all 339
imp 340 8
imp 194 341
imp 342 8
imp 343 8
imp 160 344
imp 345 8
imp 28 260
all 347
all 348
imp 349 126
imp 350 8
imp 351 8
imp 244 352
imp 353 8
imp 354 8
all 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
all 363
= 23 205
imp 365 8
all 366
imp 367 8
imp 368 104
all 369
all 370
s 110
+ 372 2
s 108
* 374 4
s 375
= 373 376
imp 377 8
all 378
imp 379 8
* 2 376
+ 381 110
= 12 382
imp 383 8
all 384
imp 385 8
imp 386 8
imp 380 387
imp 388 8
imp 389 8
imp 371 390
imp 391 8
imp 392 8
imp 21 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
= 30 12
imp 402 8
all 403
imp 404 8
s 24
= 23 406
imp 407 8
all 408
imp 409 8
imp 410 104
all 411
all 412
* 372 4
s 414
= 109 415
imp 416 8
all 417
imp 418 8
* 2 415
+ 420 31
= 12 421
imp 422 8
all 423
imp 424 8
imp 425 8
imp 419 426
imp 427 8
imp 428 8
imp 413 429
imp 430 8
imp 431 8
imp 21 432
imp 433 8
imp 434 8
all 435
imp 436 8
imp 437 8
all 438
imp 439 8
+ 4 2
= 441 38
imp 442 8
all 443
imp 444 8
imp 440 445
all 446
imp 405 447
all 448
imp 449 8
imp 401 450
imp 451 8
= 49 4
imp 453 8
all 454
imp 455 8
= 54 12
imp 457 8
all 458
imp 459 8
= 2 4
imp 60 461
imp 460 462
all 463
imp 464 8
imp 456 465
imp 466 8
= 203 304
imp 468 8
all 469
imp 470 8
+ 309 38
= 12 472
imp 473 8
all 474
imp 475 8
imp 476 8
imp 471 477
imp 478 8
imp 479 8
imp 300 480
imp 481 8
imp 482 8
imp 21 483
imp 484 8
imp 485 8
all 486
imp 487 8
imp 488 8
all 489
imp 490 8
imp 491 8
imp 467 492
imp 493 8
imp 452 494
imp 494 452
imp 496 8
imp 495 497
imp 498 8
all 499
all 500
= 30 38
imp 502 8
all 503
imp 504 8
imp 494 8
imp 505 506
imp 507 8
imp 508 8
all 509
imp 510 8
imp 405 511
imp 232 512
all 513
all 514
all 515
imp 452 8
all 517
imp 518 8
all 519
= 302 415
imp 521 8
all 522
imp 523 8
+ 420 205
= 12 525
imp 526 8
all 527
imp 528 8
imp 529 8
imp 524 530
imp 531 8
imp 532 8
imp 413 533
imp 534 8
imp 535 8
imp 21 536
imp 537 8
imp 538 8
all 539
imp 540 8
imp 541 8
all 542
imp 543 8
= 30 31
imp 545 8
all 546
imp 547 8
= 441 204
imp 549 8
all 550
imp 551 8
imp 440 552
all 553
imp 548 554
all 555
imp 556 8
imp 544 557
imp 558 8
= 302 376
imp 560 8
all 561
imp 562 8
+ 381 205
= 12 564
imp 565 8
all 566
imp 567 8
imp 568 8
imp 563 569
imp 570 8
imp 571 8
imp 371 572
imp 573 8
imp 574 8
imp 21 575
imp 576 8
imp 577 8
all 578
imp 579 8
imp 580 8
all 581
imp 582 8
imp 405 554
all 584
imp 585 8
imp 583 586
imp 587 8
= 4 2
imp 588 589
imp 559 590
all 591
all 592
all 593
+ 12 48
+ 595 2
= 596 4
imp 597 8
all 598
imp 599 8
imp 452 600
all 601
all 602
imp 603 8
imp 594 604
imp 605 8
imp 606 8
imp 520 607
imp 608 8
imp 609 8
imp 516 610
imp 611 8
imp 612 8
imp 501 613
imp 614 8
imp 615 8
imp 364 616
imp 617 8
imp 618 8
imp 346 619
imp 620 8
imp 621 8
imp 141 622
imp 623 8
= 23 288
imp 625 8
all 626
imp 627 8
imp 628 104
all 629
all 630
s 288
* 632 4
s 633
= 49 634
imp 635 8
all 636
imp 637 8
* 2 634
+ 639 1
= 12 640
imp 641 8
all 642
imp 643 8
imp 644 8
imp 638 645
imp 646 8
imp 647 8
imp 631 648
imp 649 8
imp 650 8
imp 21 651
imp 652 8
imp 653 8
all 654
imp 655 8
imp 656 8
all 657
imp 658 8
= 30 48
imp 660 8
all 661
imp 662 8
= 441 0
imp 664 8
all 665
imp 666 8
imp 440 667
all 668
imp 663 669
all 670
imp 671 8
imp 659 672
imp 673 8
= 23 632
imp 675 8
all 676
imp 677 8
imp 678 104
all 679
all 680
+ 288 2
s 632
* 683 4
s 684
= 682 685
imp 686 8
all 687
imp 688 8
* 2 685
+ 690 48
= 12 691
imp 692 8
all 693
imp 694 8
imp 695 8
imp 689 696
imp 697 8
imp 698 8
imp 681 699
imp 700 8
imp 701 8
imp 21 702
imp 703 8
imp 704 8
all 705
imp 706 8
imp 707 8
all 708
imp 709 8
= 30 288
imp 711 8
all 712
imp 713 8
= 441 1
imp 715 8
all 716
imp 717 8
imp 440 718
all 719
imp 714 720
all 721
imp 722 8
imp 710 723
imp 724 8
s 683
= 23 726
imp 727 8
all 728
imp 729 8
imp 730 104
all 731
all 732
+ 632 2
s 726
* 735 4
s 736
= 734 737
imp 738 8
all 739
imp 740 8
* 2 737
+ 742 288
= 12 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 741 748
imp 749 8
imp 750 8
imp 733 751
imp 752 8
imp 753 8
imp 21 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
= 30 683
imp 763 8
all 764
imp 765 8
= 441 48
imp 767 8
all 768
imp 769 8
imp 440 770
all 771
imp 766 772
all 773
imp 774 8
imp 762 775
imp 776 8
s 735
= 23 778
imp 779 8
all 780
imp 781 8
imp 782 104
all 783
all 784
+ 683 2
s 778
* 787 4
s 788
= 786 789
imp 790 8
all 791
imp 792 8
* 2 789
+ 794 632
= 12 795
imp 796 8
all 797
imp 798 8
imp 799 8
imp 793 800
imp 801 8
imp 802 8
imp 785 803
imp 804 8
imp 805 8
imp 21 806
imp 807 8
imp 808 8
all 809
imp 810 8
imp 811 8
all 812
imp 813 8
= 30 735
imp 815 8
all 816
imp 817 8
= 441 288
imp 819 8
all 820
imp 821 8
imp 440 822
all 823
imp 818 824
all 825
imp 826 8
imp 814 827
imp 828 8
s 787
s 830
s 831
= 23 832
imp 833 8
all 834
imp 835 8
imp 836 104
all 837
all 838
+ 726 2
s 832
* 841 4
s 842
= 840 843
imp 844 8
all 845
imp 846 8
* 2 843
+ 848 683
= 12 849
imp 850 8
all 851
imp 852 8
imp 853 8
imp 847 854
imp 855 8
imp 856 8
imp 839 857
imp 858 8
imp 859 8
imp 21 860
imp 861 8
imp 862 8
all 863
imp 864 8
imp 865 8
all 866
imp 867 8
= 30 831
imp 869 8
all 870
imp 871 8
= 441 632
imp 873 8
all 874
imp 875 8
imp 440 876
all 877
imp 872 878
all 879
imp 880 8
imp 868 881
imp 882 8
imp 883 8
imp 829 884
imp 885 8
imp 886 8
imp 777 887
imp 888 8
imp 889 8
imp 725 890
imp 891 8
imp 892 8
imp 674 893
imp 894 8
imp 895 8
imp 624 896
imp 897 8"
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
= 267 5
imp 948 89
all 949
imp 950 89
= 1 5
imp 277 952
imp 388 953
all 954
imp 955 89
imp 951 956
imp 957 89
imp 958 89
imp 952 89
imp 960 89
imp 277 961
imp 962 89
imp 963 89
imp 388 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 959 969
imp 951 970
all 971
= 48 5
imp 973 89
all 974
imp 975 89
imp 976 206
all 977
= 70 5
imp 979 89
all 980
imp 981 89
= 5 0
imp 983 89
imp 207 984
imp 982 985
all 986
all 987
imp 207 123
imp 982 989
all 990
all 991
imp 484 89
imp 951 993
imp 994 89
imp 995 89
imp 388 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 959 1001
imp 951 1002
all 1003
= 358 5
imp 1005 89
all 1006
imp 1007 89
imp 982 1008
imp 362 1009
all 1010
all 1011
all 1012
* 0 0
+ 1014 1
= 1015 0
imp 1016 89
all 1017
imp 1018 89
* 51 51
= 231 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 201 89
imp 1028 219
all 1029
all 1030
s 444
+ 1032 1
* 6 6
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
all 1038
+ 444 1
= 1040 444
imp 1041 89
all 1042
imp 1043 89
imp 1038 89
imp 1044 1045
imp 1046 89
all 1047
= 1040 17
imp 1049 89
all 1050
imp 1051 89
= 184 1034
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1052 1057
imp 1058 89
= 1040 403
imp 1060 89
all 1061
imp 1062 89
= 915 1034
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1063 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1059 1073
all 1074
all 1075
imp 1059 89
all 1077
imp 1078 89
all 1079
= 5 51
imp 1081 89
imp 202 959
imp 1082 1083
imp 982 1084
all 1085
all 1086
imp 201 959
imp 271 1088
imp 982 1089
all 1090
all 1091
= 663 127
imp 1093 89
all 1094
imp 1095 89
s 161
+ 1097 1
= 1098 163
imp 1099 89
all 1100
imp 1101 89
imp 123 1102
imp 345 1103
imp 1096 1104
all 1105
all 1106
all 1107
all 1108
= 7 444
imp 1110 89
all 1111
imp 1112 89
imp 951 1113
all 1114
imp 1059 484
imp 271 1116
all 1117
all 1118
all 1116
imp 951 1120
all 1121
* 17 17
+ 1123 1
= 1124 127
imp 1125 89
all 1126
imp 1127 89
= 1040 127
imp 1129 89
all 1130
imp 1131 89
= 766 1034
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1132 1137
imp 1138 89
imp 1139 123
imp 1128 1140
all 1141
all 1142
all 1143
all 1140
imp 388 89
imp 1145 1146
imp 951 1147
all 1148
imp 1149 89
imp 951 1150
imp 1151 89
imp 958 1152
imp 1152 958
imp 1154 89
imp 1153 1155
imp 1156 89
all 1157
imp 275 89
imp 219 1159
imp 951 1160
all 1161
imp 1162 284
imp 1056 1163
imp 271 1164
all 1165
all 1166
= 267 266
imp 1168 89
all 1169
imp 1170 89
= 59 266
imp 1172 89
all 1173
imp 1174 89
= 1 266
imp 277 1176
imp 1175 1177
all 1178
imp 1179 89
imp 1171 1180
imp 1181 89
imp 958 1146
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 277 1187
all 1188
= 267 233
imp 1190 89
all 1191
imp 1192 89
+ 238 51
= 17 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
* 183 5
s 1202
+ 1203 1
= 1204 289
imp 1205 89
all 1206
imp 1207 89
+ 294 1202
= 142 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 265 1216
imp 250 1217
all 1218
all 1219
= 766 233
imp 1221 89
all 1222
imp 1223 89
+ 238 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1220 1233
imp 1234 89
imp 1235 89
imp 1201 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 276
all 1245
imp 878 1217
all 1247
all 1248
imp 1249 898
imp 1250 89
imp 1251 89
imp 1201 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
= 184 620
imp 1261 89
all 1262
imp 1263 89
imp 1264 1217
all 1265
all 1266
* 664 5
s 1268
= 766 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1267 1283
imp 1284 89
imp 1285 89
imp 1201 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 183 1
= 5 1295
imp 1296 89
imp 1294 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1260 1302
all 1303
all 1304
imp 784 1217
all 1306
all 1307
imp 1308 862
imp 1309 89
imp 1310 89
imp 1201 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 349
all 1320
all 1321
imp 388 119
imp 982 1323
all 1324
all 1325
= 59 51
imp 1327 89
all 1328
imp 1329 89
imp 1330 276
all 1331
imp 1330 89
imp 958 1333
all 1334
= 8 0
imp 1336 89
all 1337
imp 1338 89
imp 1339 206
all 1340
= 358 18
imp 1342 89
all 1343
imp 1344 89
imp 1345 1008
imp 362 1346
all 1347
all 1348
all 1349
imp 1201 89
imp 1220 1351
imp 1352 89
imp 1353 89
imp 1201 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
* 662 127
s 1363
+ 1364 1
= 1365 884
imp 1366 89
all 1367
imp 1368 89
+ 889 1363
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 1249 1378
imp 1379 89
imp 1380 89
imp 1201 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1319 1389
all 1390
all 1391
imp 1319 89
all 1393
imp 1394 89
all 1395
imp 1319 982
imp 345 1397
all 1398
all 1399
imp 119 982
all 1401
all 1402
= 663 1269
imp 1404 89
all 1405
imp 1406 89
+ 1274 142
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 1267 1416
imp 1417 89
imp 1418 89
imp 1201 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1294 119
imp 1427 1428
all 1429
all 1430
all 1431
+ 791 613
= 184 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 1217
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
imp 1201 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 1008
all 1470
all 1471
imp 1319 1472
all 1473
all 1474
= 184 791
imp 1476 89
all 1477
imp 1478 89
imp 1479 1217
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
imp 1201 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1294 982
imp 1509 1510
all 1511
all 1512
imp 123 1513
all 1514
all 1515
imp 1319 1008
all 1517
imp 123 1518
imp 345 1519
all 1520
all 1521
+ 17 51
= 8 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 958 1528
imp 1529 89
imp 1530 89
imp 136 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1319 1536
all 1537
all 1538
imp 324 1233
imp 1540 89
imp 1541 89
imp 246 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 206
all 1551
imp 1264 321
all 1553
all 1554
imp 1555 1283
imp 1556 89
imp 1557 89
imp 246 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 267 127
imp 1567 89
all 1568
imp 1569 89
= 1 127
imp 277 1571
imp 598 1572
all 1573
imp 1574 89
imp 1570 1575
imp 1576 89
imp 1577 209
imp 1577 89
imp 1579 119
imp 1580 89
imp 1578 1581
imp 1582 89
imp 1583 89
imp 1566 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 909 1589
all 1590
all 1591
imp 1555 1416
imp 1593 89
imp 1594 89
imp 246 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1566 119
imp 1603 1604
all 1605
all 1606
all 1607
s 620
= 184 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 321
all 1614
all 1615
s 664
* 1617 5
s 1618
= 766 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 127
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1616 1633
imp 1634 89
imp 1635 89
imp 246 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 1 6
imp 1577 1645
imp 1579 952
imp 1647 89
imp 1646 1648
imp 1649 89
imp 1644 1650
imp 1603 1651
all 1652
all 1653
all 1654
imp 612 321
all 1656
all 1657
* 403 5
s 1659
= 663 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 142
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1658 1674
imp 1675 89
imp 1676 89
imp 246 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 468 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 219 1691
imp 1603 1692
all 1693
all 1694
all 1695
imp 1644 123
imp 1603 1697
all 1698
all 1699
all 1700
imp 1479 321
all 1702
all 1703
imp 1704 1498
imp 1705 89
imp 1706 89
imp 246 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 791 620
= 184 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 321
all 1721
all 1722
+ 613 469
s 1724
* 1725 5
s 1726
= 766 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 127
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
imp 1723 1741
imp 1742 89
imp 1743 89
imp 246 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 123
imp 1715 1753
all 1754
all 1755
all 1756
all 1757
imp 1566 123
imp 1715 1759
all 1760
all 1761
imp 123 1762
all 1763
all 1764
s 266
+ 17 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
+ 1617 1
= 1772 1660
imp 1773 89
all 1774
imp 1775 89
+ 1665 664
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1658 1785
imp 1786 89
imp 1787 89
imp 246 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1771 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1294 1802
imp 1603 1803
all 1804
all 1805
all 1806
= 184 51
imp 1808 89
all 1809
imp 1810 89
imp 1811 321
all 1812
all 1813
* 266 5
s 1815
= 231 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 0
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1814 1830
imp 1831 89
imp 1832 89
imp 246 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1807 89
imp 1841 1842
imp 1843 89
imp 1844 89
imp 336 1845
imp 1846 89
= 184 664
imp 1848 89
all 1849
imp 1850 89
imp 1851 321
all 1852
all 1853
+ 882 1
* 914 5
s 1856
= 1855 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 662
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 1854 1871
imp 1872 89
imp 1873 89
imp 246 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 909 468
all 1883
imp 484 1884
all 1885
imp 1886 89
imp 1882 1887
imp 1888 89
imp 958 1686
imp 1890 89
imp 1889 1891
imp 1891 1889
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
= 7 142
imp 1899 89
all 1900
imp 1901 89
imp 1891 89
imp 1902 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 484 1908
imp 1603 1909
all 1910
all 1911
all 1912
imp 123 959
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
all 1686
imp 1920 89
all 1921
imp 1889 89
all 1923
imp 1924 89
all 1925
= 1772 884
imp 1927 89
all 1928
imp 1929 89
+ 889 664
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 881 1939
imp 1940 89
imp 1941 89
imp 246 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 8 469
imp 1951 89
all 1952
imp 1953 89
imp 909 1954
all 1955
imp 524 1956
all 1957
imp 1958 89
imp 1950 1959
imp 1960 89
= 1772 1857
imp 1962 89
all 1963
imp 1964 89
+ 1862 664
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1854 1974
imp 1975 89
imp 1976 89
imp 246 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 484 1956
all 1986
imp 1987 89
imp 1985 1988
imp 1989 89
imp 1990 119
imp 1961 1991
all 1992
all 1993
all 1994
= 184 266
imp 1996 89
all 1997
imp 1998 89
imp 1999 321
all 2000
all 2001
* 1766 5
s 2003
= 231 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 0
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2002 2018
imp 2019 89
imp 2020 89
imp 246 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
+ 266 613
= 184 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 321
all 2035
all 2036
+ 266 142
s 2038
* 2039 5
s 2040
= 766 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2037 2055
imp 2056 89
imp 2057 89
imp 246 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 219
all 2067
all 2068
+ 17 266
+ 2070 1
= 2071 5
imp 2072 89
all 2073
imp 2074 89
imp 1889 2075
all 2076
all 2077
imp 2078 89
imp 1995 2079
imp 2080 89
imp 2081 89
imp 1926 2082
imp 2083 89
imp 2084 89
imp 1913 2085
imp 2086 89
imp 2087 89
imp 1898 2088
imp 2089 89
imp 2090 89
imp 1396 2091
imp 2092 89
imp 2093 89
imp 1847 2094
imp 2095 89
imp 2096 89
imp 947 2097
imp 2098 89
= 184 1766
imp 2100 89
all 2101
imp 2102 89
imp 2103 321
all 2104
all 2105
s 1766
* 2107 5
s 2108
= 267 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 51
= 17 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 89
imp 2106 2123
imp 2124 89
imp 2125 89
imp 246 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 7 266
imp 2135 89
all 2136
imp 2137 89
imp 909 1339
all 2139
imp 2138 2140
all 2141
imp 2142 89
imp 2134 2143
imp 2144 89
= 267 1766
imp 2146 89
all 2147
imp 2148 89
= 59 1766
imp 2150 89
all 2151
imp 2152 89
= 1 1766
imp 277 2154
imp 2153 2155
all 2156
imp 2157 89
imp 2149 2158
imp 2159 89
= 184 2107
imp 2161 89
all 2162
imp 2163 89
imp 2164 321
all 2165
all 2166
+ 1766 1
s 2107
* 2169 5
s 2170
= 2168 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 266
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2184 89
imp 2167 2185
imp 2186 89
imp 2187 89
imp 246 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
= 7 1766
imp 2197 89
all 2198
imp 2199 89
= 8 51
imp 2201 89
all 2202
imp 2203 89
imp 909 2204
all 2205
imp 2200 2206
all 2207
imp 2208 89
imp 2196 2209
imp 2210 89
* 266 1
+ 1815 51
= 2212 2213
imp 2214 89
all 2215
all 2216
imp 2216 89
imp 2218 89
all 2219
= 267 2169
imp 2221 89
all 2222
imp 2223 89
= 59 2169
imp 2225 89
all 2226
imp 2227 89
= 1 2169
imp 277 2229
imp 2228 2230
all 2231
imp 2232 89
imp 2224 2233
imp 2234 89
s 2169
= 184 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 321
all 2241
all 2242
+ 2107 1
s 2236
* 2245 5
s 2246
= 2244 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 1766
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
imp 2260 89
imp 2243 2261
imp 2262 89
imp 2263 89
imp 246 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
= 7 2169
imp 2273 89
all 2274
imp 2275 89
= 8 266
imp 2277 89
all 2278
imp 2279 89
imp 909 2280
all 2281
imp 2276 2282
all 2283
imp 2284 89
imp 2272 2285
imp 2286 89
= 267 2245
imp 2288 89
all 2289
imp 2290 89
= 59 2245
imp 2292 89
all 2293
imp 2294 89
= 1 2245
imp 277 2296
imp 2295 2297
all 2298
imp 2299 89
imp 2291 2300
imp 2301 89
s 2245
= 184 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 321
all 2308
all 2309
+ 2169 1
s 2303
* 2312 5
s 2313
= 2311 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 2107
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 89
imp 2310 2328
imp 2329 89
imp 2330 89
imp 246 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
= 7 2245
imp 2340 89
all 2341
imp 2342 89
= 8 1766
imp 2344 89
all 2345
imp 2346 89
imp 909 2347
all 2348
imp 2343 2349
all 2350
imp 2351 89
imp 2339 2352
imp 2353 89
s 2312
s 2355
= 267 2356
imp 2357 89
all 2358
imp 2359 89
= 59 2356
imp 2361 89
all 2362
imp 2363 89
= 1 2356
imp 277 2365
imp 2364 2366
all 2367
imp 2368 89
imp 2360 2369
imp 2370 89
s 2356
= 184 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 321
all 2377
all 2378
+ 2236 1
s 2372
* 2381 5
s 2382
= 2380 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 2169
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2379 2397
imp 2398 89
imp 2399 89
imp 246 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
= 7 2356
imp 2409 89
all 2410
imp 2411 89
= 8 2107
imp 2413 89
all 2414
imp 2415 89
imp 909 2416
all 2417
imp 2412 2418
all 2419
imp 2420 89
imp 2408 2421
imp 2422 89
imp 2423 89
imp 2354 2424
imp 2425 89
imp 2426 89
imp 2287 2427
imp 2428 89
imp 2429 89
imp 2211 2430
imp 2431 89
imp 2432 89
imp 2145 2433
imp 2434 89
hyp
mp 2099 2436 2436
mp 2435 2437 2436
intro 2438
intro 2439
mp 2145 2436 2436
mp 2211 2436 2436
mp 2287 2436 2436
mp 2354 2436 2436
mp 2423 2444 2436
intro 2445
mp 2426 2443 2446
intro 2447
mp 2429 2442 2448
intro 2449
mp 2432 2441 2450
intro 2451
mp 2435 2440 2452
intro 2453
= 184 2356
imp 2455 89
all 2456
imp 2457 89
imp 2458 321
all 2459
all 2460
* 2372 5
s 2462
= 2311 2463
imp 2464 89
all 2465
imp 2466 89
* 1 2463
+ 2468 2107
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2467 2474
imp 2475 89
imp 2476 89
imp 2461 2477
imp 2478 89
imp 2479 89
imp 246 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2371 2489
imp 2490 89
imp 2423 2491
imp 2491 2423
imp 2493 89
imp 2492 2494
= 2380 1857
imp 2496 89
all 2497
imp 2498 89
+ 1862 2169
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 2507 89
imp 1854 2508
imp 2509 89
imp 2510 89
imp 246 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 484 2418
all 2520
imp 2521 89
imp 2519 2522
imp 2523 89
= 2311 1660
imp 2525 89
all 2526
imp 2527 89
+ 1665 2107
= 17 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 2536 89
imp 1658 2537
imp 2538 89
imp 2539 89
imp 246 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 958 2549
imp 2550 89
imp 2524 2551
imp 2551 2524
imp 2553 89
imp 2552 2554
imp 2555 89
spec 1897 2107 2436
spec 2556 2356 2557
mp 2493 2436 2436
intro 2559
intro 2560
mp 2495 2558 2561
intro 2562
dne 2563
mp 2371 2436 2436
= 267 2355
imp 2566 89
all 2567
imp 2568 89
= 59 2355
imp 2570 89
all 2571
imp 2572 89
= 1 2355
imp 277 2574
imp 2573 2575
all 2576
imp 2577 89
imp 2569 2578
imp 2579 89
imp 2580 89
= 184 2355
imp 2582 89
all 2583
imp 2584 89
imp 2585 321
all 2586
all 2587
* 2356 5
s 2589
= 2311 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 2107
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
imp 2603 89
imp 2588 2604
imp 2605 89
imp 2606 89
imp 246 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 766 2590
imp 2616 89
all 2617
imp 2618 89
+ 2595 127
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 89
imp 2588 2628
imp 2629 89
imp 2630 89
imp 246 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
= 766 2463
imp 2640 89
all 2641
imp 2642 89
+ 2468 127
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2643 2649
imp 2650 89
imp 2651 89
imp 2461 2652
imp 2653 89
imp 2654 89
imp 246 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2581 2663
imp 2639 2664
spec 912 2355 2436
spec 2665 2107 2666
= 267 2312
imp 2668 89
all 2669
imp 2670 89
= 59 2312
imp 2672 89
all 2673
imp 2674 89
= 1 2312
imp 277 2676
imp 2675 2677
all 2678
imp 2679 89
imp 2671 2680
imp 2681 89
imp 2682 89
= 184 2312
imp 2684 89
all 2685
imp 2686 89
imp 2687 321
all 2688
all 2689
* 2355 5
s 2691
= 2311 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 2107
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2690 2706
imp 2707 89
imp 2708 89
imp 246 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
= 766 2692
imp 2718 89
all 2719
imp 2720 89
+ 2697 127
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 89
imp 2690 2730
imp 2731 89
imp 2732 89
imp 246 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2683 2639
imp 2741 2742
spec 912 2312 2436
spec 2743 2107 2744
= 267 2303
imp 2746 89
all 2747
imp 2748 89
= 59 2303
imp 2750 89
all 2751
imp 2752 89
= 1 2303
imp 277 2754
imp 2753 2755
all 2756
imp 2757 89
imp 2749 2758
imp 2759 89
imp 2760 89
= 766 2314
imp 2762 89
all 2763
imp 2764 89
+ 2319 127
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 2310 2774
imp 2775 89
imp 2776 89
imp 246 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2761 2741
imp 2785 2786
spec 912 2303 2436
spec 2787 2107 2788
= 184 2245
imp 2790 89
all 2791
imp 2792 89
imp 2793 321
all 2794
all 2795
* 2303 5
s 2797
= 2244 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 1766
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2796 2812
imp 2813 89
imp 2814 89
imp 246 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 766 2798
imp 2824 89
all 2825
imp 2826 89
+ 2803 127
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2796 2836
imp 2837 89
imp 2838 89
imp 246 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 915 2314
imp 2848 89
all 2849
imp 2850 89
+ 2319 403
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 2310 2860
imp 2861 89
imp 2862 89
imp 246 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2302 2871
imp 2847 2872
spec 942 2245 2436
spec 2873 1766 2874
= 267 2236
imp 2876 89
all 2877
imp 2878 89
= 59 2236
imp 2880 89
all 2881
imp 2882 89
= 1 2236
imp 277 2884
imp 2883 2885
all 2886
imp 2887 89
imp 2879 2888
imp 2889 89
imp 2890 89
= 766 2247
imp 2892 89
all 2893
imp 2894 89
+ 2252 127
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2243 2904
imp 2905 89
imp 2906 89
imp 246 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2891 2847
imp 2915 2916
spec 912 2236 2436
spec 2917 1766 2918
= 184 2169
imp 2920 89
all 2921
imp 2922 89
imp 2923 321
all 2924
all 2925
* 2236 5
s 2927
= 2168 2928
imp 2929 89
all 2930
imp 2931 89
* 1 2928
+ 2933 266
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2932 2939
imp 2940 89
imp 2941 89
imp 2926 2942
imp 2943 89
imp 2944 89
imp 246 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 766 2928
imp 2954 89
all 2955
imp 2956 89
+ 2933 127
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 89
imp 2926 2966
imp 2967 89
imp 2968 89
imp 246 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
= 915 2247
imp 2978 89
all 2979
imp 2980 89
+ 2252 403
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
imp 2989 89
imp 2243 2990
imp 2991 89
imp 2992 89
imp 246 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 2235 3001
imp 2977 3002
spec 942 2169 2436
spec 3003 266 3004
= 267 2107
imp 3006 89
all 3007
imp 3008 89
= 59 2107
imp 3010 89
all 3011
imp 3012 89
= 1 2107
imp 277 3014
imp 3013 3015
all 3016
imp 3017 89
imp 3009 3018
imp 3019 89
imp 3020 89
= 766 2171
imp 3022 89
all 3023
imp 3024 89
+ 2176 127
= 17 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3025 3031
imp 3032 89
imp 3033 89
imp 2167 3034
imp 3035 89
imp 3036 89
imp 246 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3021 2977
imp 3045 3046
spec 912 2107 2436
spec 3047 266 3048
= 766 2109
imp 3050 89
all 3051
imp 3052 89
+ 2114 127
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 3061 89
imp 2106 3062
imp 3063 89
imp 3064 89
imp 246 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
= 915 2171
imp 3074 89
all 3075
imp 3076 89
+ 2176 403
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 3085 89
imp 2167 3086
imp 3087 89
imp 3088 89
imp 246 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 2160 3097
imp 3073 3098
spec 942 1766 2436
spec 3099 51 3100
= 766 2004
imp 3102 89
all 3103
imp 3104 89
+ 2009 127
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 3113 89
imp 2002 3114
imp 3115 89
imp 3116 89
imp 246 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
= 915 2109
imp 3126 89
all 3127
imp 3128 89
+ 2114 403
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 3137 89
imp 2106 3138
imp 3139 89
imp 3140 89
imp 246 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 1182 3149
imp 3125 3150
spec 942 266 2436
spec 3151 0 3152
mp 2029 3153 2436
mp 1182 3154 2436
mp 2134 3101 3155
mp 2160 3156 2436
mp 2196 3049 3157
= 2168 2107
imp 3159 89
all 3160
imp 3161 89
= 2212 2107
imp 3163 89
all 3164
imp 3165 89
= 2212 5
imp 3167 89
all 3168
imp 3169 89
= 2168 5
imp 3171 89
all 3172
imp 3173 89
imp 3174 959
imp 1171 3175
imp 3170 3176
spec 1091 266 2436
spec 3177 2107 3178
* 266 266
= 3180 2107
spec 3164 266 2436
= 3180 1
+ 51 51
+ 51 3184
+ 51 3185
= 2107 1
+ 3185 51
= 3188 1
+ 3184 51
+ 51 3190
= 3191 231
+ 3184 1
+ 51 231
= 3193 3194
+ 51 5
+ 3196 1
+ 51 8
= 3197 3198
all 3199
spec 23 51 2436
spec 3200 51 3201
spec 3195 51 3202
refl 3191
law 3204
subst 3192 3190 3185 3203 3205
+ 3185 1
+ 51 3193
= 3207 3208
spec 3200 3184 3201
spec 3209 51 3210
subst 3189 3191 3186 3206 3211
s 3185
= 1 3188
+ 3185 0
s 3215
= 3216 208
add0 3185
law 3218
refl 3216
law 3220
subst 3217 3215 3185 3219 3221
addS 3185 0
law 3223
subst 3189 3216 3213 3222 3224
refl 3188
law 3226
subst 3214 3188 3213 3225 3227
= 2107 208
= 1766 1
s 3184
= 1 3190
= 3190 1
+ 3184 0
s 3234
= 3235 208
add0 3184
law 3237
refl 3235
law 3239
subst 3236 3234 3184 3238 3240
addS 3184 0
law 3242
subst 3233 3235 3231 3241 3243
refl 3190
law 3245
subst 3232 3190 3231 3244 3246
= 1766 208
= 1 3184
= 3184 1
+ 51 0
s 3251
= 3252 208
add0 51
law 3254
refl 3252
law 3256
subst 3253 3251 51 3255 3257
addS 51 0
law 3259
subst 3250 3252 266 3258 3260
refl 3184
law 3262
subst 3249 3184 266 3261 3263
refl 1766
law 3265
subst 3248 266 3184 3264 3266
subst 3230 3231 3190 3247 3267
subst 3230 3190 3185 3203 3268
refl 2107
law 3270
subst 3229 1766 3185 3269 3271
subst 3187 3213 3188 3228 3272
subst 3187 3188 3186 3212 3273
subst 3014 2107 3186 3274 3271
* 3184 3184
= 3276 1
+ 3184 3184
spec 3195 3184 3202
* 51 3184
+ 3280 3280
= 3281 1
+ 3184 3280
= 3283 3193
= 3280 1
+ 1020 1020
= 3286 1
+ 51 1020
= 3288 231
spec 56 51 2436
refl 3288
law 3291
subst 3289 1020 51 3290 3292
+ 1 1020
= 3286 3294
refl 3286
law 3296
subst 3295 1020 51 3290 3297
subst 3287 3288 3184 3293 3298
* 51 231
+ 1020 55
= 3300 3301
* 51 8
+ 232 55
= 3303 3304
all 3305
spec 74 51 2436
spec 3306 51 3307
spec 3302 51 3308
subst 3285 3286 3184 3299 3309
refl 3283
law 3311
subst 3284 3280 3184 3310 3312
+ 1 3280
= 3281 3314
refl 3281
law 3316
subst 3315 3280 3184 3310 3317
subst 3282 3283 3278 3313 3318
* 3184 1
+ 55 55
= 3320 3321
* 3196 1
+ 55 59
= 3323 3324
all 3325
spec 80 51 2436
spec 3326 51 3327
spec 3322 3184 3328
subst 3277 3281 3278 3319 3329
subst 3277 3278 3186 3279 3330
* 3184 266
= 3332 3320
refl 3332
law 3334
subst 3333 266 3184 3264 3335
* 1 266
= 3180 3337
refl 3180
law 3339
subst 3338 266 3184 3264 3340
subst 3183 3332 3276 3336 3341
subst 3183 3276 3186 3331 3342
subst 3183 3186 2107 3275 3343
mp 3181 3182 3344
intro 3345
mp 3166 3179 3346
+ 266 0
= 3348 266
spec 1169 0 2436
= 3348 1
refl 266
law 3352
subst 1176 266 3184 3264 3353
+ 1 0
= 3348 3355
refl 3348
law 3357
subst 3356 266 3184 3264 3358
subst 3351 3234 3184 3238 3359
subst 3351 3184 266 3354 3360
mp 3349 3350 3361
intro 3362
mp 1171 3347 3363
+ 1766 51
= 3365 2107
spec 3160 51 2436
= 3365 1
+ 1 51
= 3365 3369
refl 3365
law 3371
subst 3370 1766 3185 3269 3372
subst 3368 3188 3186 3212 3373
subst 3368 3186 2107 3275 3374
mp 3366 3367 3375
intro 3376
mp 3162 3364 3377
mp 3021 3158 3378
mp 2953 3005 3379
mp 2235 3380 2436
mp 2272 2919 3381
= 2168 2236
imp 3383 89
all 3384
imp 3385 89
= 2212 2236
imp 3387 89
all 3388
imp 3389 89
spec 3177 2236 3178
* 266 1766
= 3392 2236
spec 3388 1766 2436
= 3392 1
+ 51 3186
+ 51 3396
= 2236 1
+ 3396 51
= 3399 1
+ 3186 51
+ 51 3401
= 3402 231
= 3401 1
+ 51 3188
= 3405 231
refl 3405
law 3407
subst 3406 3188 3186 3212 3408
+ 3186 1
+ 51 3207
= 3410 3411
spec 3200 3185 3201
spec 3412 51 3413
subst 3404 3405 3396 3409 3414
refl 3402
law 3416
subst 3403 3401 3396 3415 3417
+ 3396 1
+ 51 3410
= 3419 3420
spec 3200 3186 3201
spec 3421 51 3422
subst 3400 3402 3397 3418 3423
s 3396
= 1 3399
+ 3396 0
s 3427
= 3428 208
add0 3396
law 3430
refl 3428
law 3432
subst 3429 3427 3396 3431 3433
addS 3396 0
law 3435
subst 3400 3428 3425 3434 3436
refl 3399
law 3438
subst 3426 3399 3425 3437 3439
= 2236 208
= 2169 1
s 3186
= 1 3401
+ 3186 0
s 3445
= 3446 208
add0 3186
law 3448
refl 3446
law 3450
subst 3447 3445 3186 3449 3451
addS 3186 0
law 3453
subst 3404 3446 3443 3452 3454
refl 3401
law 3456
subst 3444 3401 3443 3455 3457
= 2169 208
refl 2169
law 3460
subst 3459 2107 3186 3274 3461
subst 3442 3443 3401 3458 3462
subst 3442 3401 3396 3415 3463
refl 2236
law 3465
subst 3441 2169 3396 3464 3466
subst 3398 3425 3399 3440 3467
subst 3398 3399 3397 3424 3468
subst 2884 2236 3397 3469 3466
* 3184 3185
= 3471 1
+ 3185 3185
= 3473 1
+ 3184 3185
+ 51 3475
= 3476 231
spec 3195 3185 3202
refl 3476
law 3479
subst 3477 3475 3396 3478 3480
spec 3209 3185 3210
subst 3474 3476 3397 3481 3482
* 51 3185
+ 3484 3484
= 3485 1
+ 3185 3484
= 3487 3207
= 3484 1
+ 1020 3280
= 3490 1
+ 51 3280
= 3492 231
refl 3492
law 3494
subst 3493 3280 3184 3310 3495
= 3490 3314
refl 3490
law 3498
subst 3497 1020 51 3290 3499
subst 3491 3492 3185 3496 3500
spec 3302 3184 3308
subst 3489 3490 3185 3501 3502
refl 3487
law 3504
subst 3488 3484 3185 3503 3505
+ 1 3484
= 3485 3507
refl 3485
law 3509
subst 3508 3484 3185 3503 3510
subst 3486 3487 3473 3506 3511
spec 3322 3185 3328
subst 3472 3485 3473 3512 3513
subst 3472 3473 3397 3483 3514
* 3184 1766
= 3516 3320
refl 3516
law 3518
subst 3517 1766 3185 3269 3519
* 1 1766
= 3392 3521
refl 3392
law 3523
subst 3522 266 3184 3264 3524
subst 3395 3516 3471 3520 3525
subst 3395 3471 3397 3515 3526
subst 3395 3397 2236 3470 3527
mp 3393 3394 3528
intro 3529
mp 3390 3391 3530
mp 1171 3531 3363
+ 1766 1766
= 3533 2236
spec 3384 1766 2436
= 3533 1
+ 3185 1766
= 3537 3207
refl 3537
law 3539
subst 3538 1766 3185 3269 3540
+ 1 1766
= 3533 3542
refl 3533
law 3544
subst 3543 1766 3185 3269 3545
subst 3536 3537 3473 3541 3546
subst 3536 3473 3397 3483 3547
subst 3536 3397 2236 3470 3548
mp 3534 3535 3549
intro 3550
mp 3386 3532 3551
mp 2891 3382 3552
mp 2823 2875 3553
mp 2302 3554 2436
mp 2339 2789 3555
= 2168 2303
imp 3557 89
all 3558
imp 3559 89
= 2212 2303
imp 3561 89
all 3562
imp 3563 89
spec 3177 2303 3178
* 266 2107
= 3566 2303
spec 3562 2107 2436
= 3566 1
+ 51 3397
+ 51 3570
= 2303 1
+ 3570 51
= 3573 1
+ 3397 51
+ 51 3575
= 3576 231
= 3575 1
+ 51 3399
= 3579 231
refl 3579
law 3581
subst 3580 3399 3397 3424 3582
+ 3397 1
+ 51 3419
= 3584 3585
spec 3200 3396 3201
spec 3586 51 3587
subst 3578 3579 3570 3583 3588
refl 3576
law 3590
subst 3577 3575 3570 3589 3591
+ 3570 1
+ 51 3584
= 3593 3594
spec 3200 3397 3201
spec 3595 51 3596
subst 3574 3576 3571 3592 3597
s 3570
= 1 3573
+ 3570 0
s 3601
= 3602 208
add0 3570
law 3604
refl 3602
law 3606
subst 3603 3601 3570 3605 3607
addS 3570 0
law 3609
subst 3574 3602 3599 3608 3610
refl 3573
law 3612
subst 3600 3573 3599 3611 3613
= 2303 208
= 2245 1
s 3397
= 1 3575
+ 3397 0
s 3619
= 3620 208
add0 3397
law 3622
refl 3620
law 3624
subst 3621 3619 3397 3623 3625
addS 3397 0
law 3627
subst 3578 3620 3617 3626 3628
refl 3575
law 3630
subst 3618 3575 3617 3629 3631
= 2245 208
refl 2245
law 3634
subst 3633 2236 3397 3469 3635
subst 3616 3617 3575 3632 3636
subst 3616 3575 3570 3589 3637
refl 2303
law 3639
subst 3615 2245 3570 3638 3640
subst 3572 3599 3573 3614 3641
subst 3572 3573 3571 3598 3642
subst 2754 2303 3571 3643 3640
* 3184 3186
= 3645 1
+ 3186 3186
= 3647 1
+ 3185 3186
+ 51 3649
= 3650 231
= 3649 1
+ 3184 3186
+ 51 3653
= 3654 231
spec 3195 3186 3202
refl 3654
law 3657
subst 3655 3653 3397 3656 3658
spec 3209 3186 3210
subst 3652 3654 3570 3659 3660
refl 3650
law 3662
subst 3651 3649 3570 3661 3663
spec 3412 3186 3413
subst 3648 3650 3571 3664 3665
* 51 3186
+ 3667 3667
= 3668 1
+ 3186 3667
= 3670 3410
= 3667 1
+ 1020 3484
= 3673 1
+ 51 3484
= 3675 231
refl 3675
law 3677
subst 3676 3484 3185 3503 3678
= 3673 3507
refl 3673
law 3681
subst 3680 1020 51 3290 3682
subst 3674 3675 3186 3679 3683
spec 3302 3185 3308
subst 3672 3673 3186 3684 3685
refl 3670
law 3687
subst 3671 3667 3186 3686 3688
+ 1 3667
= 3668 3690
refl 3668
law 3692
subst 3691 3667 3186 3686 3693
subst 3669 3670 3647 3689 3694
spec 3322 3186 3328
subst 3646 3668 3647 3695 3696
subst 3646 3647 3571 3666 3697
* 3184 2107
= 3699 3320
refl 3699
law 3701
subst 3700 2107 3186 3274 3702
* 1 2107
= 3566 3704
refl 3566
law 3706
subst 3705 266 3184 3264 3707
subst 3569 3699 3645 3703 3708
subst 3569 3645 3571 3698 3709
subst 3569 3571 2303 3644 3710
mp 3567 3568 3711
intro 3712
mp 3564 3565 3713
mp 1171 3714 3363
+ 1766 2169
= 3716 2303
spec 3558 2169 2436
= 3716 1
+ 3185 3396
= 3720 1
+ 3184 3396
+ 51 3722
= 3723 231
spec 3195 3396 3202
refl 3723
law 3726
subst 3724 3722 3570 3725 3727
spec 3209 3396 3210
subst 3721 3723 3571 3728 3729
+ 3185 2169
= 3731 3207
refl 3731
law 3733
subst 3732 2169 3396 3464 3734
+ 1 2169
= 3716 3736
refl 3716
law 3738
subst 3737 1766 3185 3269 3739
subst 3719 3731 3720 3735 3740
subst 3719 3720 3571 3730 3741
subst 3719 3571 2303 3644 3742
mp 3717 3718 3743
intro 3744
mp 3560 3715 3745
mp 2761 3556 3746
mp 2717 2745 3747
= 2244 2312
imp 3749 89
all 3750
imp 3751 89
* 1766 1
= 3753 2312
imp 3754 89
all 3755
imp 3756 89
= 3753 5
imp 3758 89
all 3759
imp 3760 89
= 2244 5
imp 3762 89
all 3763
imp 3764 89
imp 3765 959
imp 2149 3766
imp 3761 3767
spec 1091 1766 2436
spec 3768 2312 3769
* 1766 1766
= 3771 2312
spec 3755 1766 2436
= 3771 1
+ 51 3571
= 2312 1
+ 3571 51
= 3777 1
+ 51 3573
= 3779 231
refl 3779
law 3781
subst 3780 3573 3571 3598 3782
+ 3571 1
+ 51 3593
= 3784 3785
spec 3200 3570 3201
spec 3786 51 3787
subst 3778 3779 3775 3783 3788
s 3571
= 1 3777
+ 3571 0
s 3792
= 3793 208
add0 3571
law 3795
refl 3793
law 3797
subst 3794 3792 3571 3796 3798
addS 3571 0
law 3800
subst 3778 3793 3790 3799 3801
refl 3777
law 3803
subst 3791 3777 3790 3802 3804
= 2312 208
refl 2312
law 3807
subst 3806 2303 3571 3643 3808
subst 3776 3790 3777 3805 3809
subst 3776 3777 3775 3789 3810
subst 2676 2312 3775 3811 3808
* 3185 3185
= 3813 1
+ 3185 3397
= 3815 1
+ 3184 3397
+ 51 3817
= 3818 231
spec 3195 3397 3202
refl 3818
law 3821
subst 3819 3817 3571 3820 3822
spec 3209 3397 3210
subst 3816 3818 3775 3823 3824
+ 3484 3471
= 3826 1
+ 3185 3471
= 3828 3207
refl 3828
law 3830
subst 3829 3471 3397 3515 3831
+ 1 3471
= 3826 3833
refl 3826
law 3835
subst 3834 3484 3185 3503 3836
subst 3827 3828 3815 3832 3837
* 3185 1
+ 55 3320
= 3839 3840
spec 3326 3184 3327
spec 3841 3185 3842
subst 3814 3826 3815 3838 3843
subst 3814 3815 3775 3825 3844
* 3185 1766
= 3846 3839
refl 3846
law 3848
subst 3847 1766 3185 3269 3849
= 3771 3521
refl 3771
law 3852
subst 3851 1766 3185 3269 3853
subst 3774 3846 3813 3850 3854
subst 3774 3813 3775 3845 3855
subst 3774 3775 2312 3812 3856
mp 3772 3773 3857
intro 3858
mp 3757 3770 3859
+ 266 51
= 3861 1766
spec 2147 51 2436
= 3861 1
subst 2154 1766 3185 3269 3266
= 3861 3369
refl 3861
law 3867
subst 3866 266 3184 3264 3868
subst 3864 3190 3185 3203 3869
subst 3864 3185 1766 3865 3870
mp 3862 3863 3871
intro 3872
mp 2149 3860 3873
+ 2107 2169
= 3875 2312
spec 3750 2169 2436
= 3875 1
+ 3186 3396
= 3879 1
+ 51 3720
= 3881 231
refl 3881
law 3883
subst 3882 3720 3571 3730 3884
spec 3412 3396 3413
subst 3880 3881 3775 3885 3886
+ 3186 2169
= 3888 3410
refl 3888
law 3890
subst 3889 2169 3396 3464 3891
= 3875 3736
refl 3875
law 3894
subst 3893 2107 3186 3274 3895
subst 3878 3888 3879 3892 3896
subst 3878 3879 3775 3887 3897
subst 3878 3775 2312 3812 3898
mp 3876 3877 3899
intro 3900
mp 3752 3874 3901
mp 2683 3748 3902
mp 2615 2667 3903
= 2168 2355
imp 3905 89
all 3906
imp 3907 89
= 2212 2355
imp 3909 89
all 3910
imp 3911 89
spec 3177 2355 3178
* 266 2169
= 3914 2355
spec 3910 2169 2436
= 3914 1
+ 51 3775
= 2355 1
+ 3775 51
= 3920 1
+ 51 3777
= 3922 231
refl 3922
law 3924
subst 3923 3777 3775 3789 3925
+ 3775 1
+ 51 3784
= 3927 3928
spec 3200 3571 3201
spec 3929 51 3930
subst 3921 3922 3918 3926 3931
s 3775
= 1 3920
+ 3775 0
s 3935
= 3936 208
add0 3775
law 3938
refl 3936
law 3940
subst 3937 3935 3775 3939 3941
addS 3775 0
law 3943
subst 3921 3936 3933 3942 3944
refl 3920
law 3946
subst 3934 3920 3933 3945 3947
= 2355 208
refl 2355
law 3950
subst 3949 2312 3775 3811 3951
subst 3919 3933 3920 3948 3952
subst 3919 3920 3918 3932 3953
subst 2574 2355 3918 3954 3951
* 3184 3396
= 3956 1
+ 3396 3396
= 3958 1
+ 51 3879
= 3960 231
refl 3960
law 3962
subst 3961 3879 3775 3887 3963
spec 3421 3396 3422
subst 3959 3960 3918 3964 3965
* 51 3396
+ 3967 3967
= 3968 1
+ 3396 3967
= 3970 3419
= 3967 1
+ 1020 3667
= 3973 1
+ 51 3667
= 3975 231
refl 3975
law 3977
subst 3976 3667 3186 3686 3978
= 3973 3690
refl 3973
law 3981
subst 3980 1020 51 3290 3982
subst 3974 3975 3396 3979 3983
spec 3302 3186 3308
subst 3972 3973 3396 3984 3985
refl 3970
law 3987
subst 3971 3967 3396 3986 3988
+ 1 3967
= 3968 3990
refl 3968
law 3992
subst 3991 3967 3396 3986 3993
subst 3969 3970 3958 3989 3994
spec 3322 3396 3328
subst 3957 3968 3958 3995 3996
subst 3957 3958 3918 3966 3997
* 3184 2169
= 3999 3320
refl 3999
law 4001
subst 4000 2169 3396 3464 4002
* 1 2169
= 3914 4004
refl 3914
law 4006
subst 4005 266 3184 3264 4007
subst 3917 3999 3956 4003 4008
subst 3917 3956 3918 3998 4009
subst 3917 3918 2355 3955 4010
mp 3915 3916 4011
intro 4012
mp 3912 3913 4013
mp 1171 4014 3363
+ 1766 2245
= 4016 2355
spec 3906 2245 2436
= 4016 1
+ 3185 3570
= 4020 1
+ 3184 3570
+ 51 4022
= 4023 231
spec 3195 3570 3202
refl 4023
law 4026
subst 4024 4022 3775 4025 4027
spec 3209 3570 3210
subst 4021 4023 3918 4028 4029
+ 3185 2245
= 4031 3207
refl 4031
law 4033
subst 4032 2245 3570 3638 4034
+ 1 2245
= 4016 4036
refl 4016
law 4038
subst 4037 1766 3185 3269 4039
subst 4019 4031 4020 4035 4040
subst 4019 4020 3918 4030 4041
subst 4019 3918 2355 3955 4042
mp 4017 4018 4043
intro 4044
mp 3908 4015 4045
mp 2581 3904 4046
mp 2488 2565 4047
intro 4048
mp 2491 2564 4049
mp 2423 2454 4050
intro 4051
imp 2364 89
imp 2347 4053
imp 951 4054
all 4055
+ 2372 1
* 2107 2107
= 4057 4058
imp 4059 89
all 4060
imp 4061 89
= 4057 1034
imp 4063 89
all 4064
imp 4065 89
imp 219 4053
imp 951 4067
all 4068
imp 4069 2371
imp 4066 4070
imp 2360 4071
spec 1166 2356 2436
spec 4072 1766 4073
+ 266 2312
= 4075 2356
spec 2358 2312 2436
= 4075 1
+ 51 3918
= 2356 1
+ 3918 51
= 4081 1
+ 51 3920
= 4083 231
refl 4083
law 4085
subst 4084 3920 3918 3932 4086
+ 3918 1
+ 51 3927
= 4088 4089
spec 3200 3775 3201
spec 4090 51 4091
subst 4082 4083 4079 4087 4092
s 3918
= 1 4081
+ 3918 0
s 4096
= 4097 208
add0 3918
law 4099
refl 4097
law 4101
subst 4098 4096 3918 4100 4102
addS 3918 0
law 4104
subst 4082 4097 4094 4103 4105
refl 4081
law 4107
subst 4095 4081 4094 4106 4108
= 2356 208
refl 2356
law 4111
subst 4110 2355 3918 3954 4112
subst 4080 4094 4081 4109 4113
subst 4080 4081 4079 4093 4114
subst 2365 2356 4079 4115 4112
+ 3184 3775
spec 3195 3775 3202
+ 3184 2312
= 4119 3193
refl 4119
law 4121
subst 4120 2312 3775 3811 4122
+ 1 2312
= 4075 4124
refl 4075
law 4126
subst 4125 266 3184 3264 4127
subst 4078 4119 4117 4123 4128
subst 4078 4117 4079 4118 4129
subst 4078 4079 2356 4116 4130
mp 4076 4077 4131
intro 4132
mp 2360 4074 4133
+ 2372 2107
= 4135 4058
spec 4060 2107 2436
= 4135 1
+ 51 4079
+ 51 4139
+ 51 4140
+ 51 4141
+ 51 4142
= 1 4058
= 4058 1
* 3186 3186
= 4146 1
+ 3186 4139
= 4148 1
+ 3185 4139
+ 51 4150
= 4151 231
= 4150 1
+ 3184 4139
+ 51 4154
= 4155 231
spec 3195 4139 3202
refl 4155
law 4158
subst 4156 4154 4141 4157 4159
spec 3209 4139 3210
subst 4153 4155 4142 4160 4161
refl 4151
law 4163
subst 4152 4150 4142 4162 4164
spec 3412 4139 3413
subst 4149 4151 4143 4165 4166
* 3185 3186
+ 3667 4168
= 4169 1
+ 3186 4168
= 4171 3410
= 4168 1
+ 3186 3571
= 4174 1
+ 3185 3571
+ 51 4176
= 4177 231
= 4176 1
+ 3184 3571
+ 51 4180
= 4181 231
spec 3195 3571 3202
refl 4181
law 4184
subst 4182 4180 3918 4183 4185
spec 3209 3571 3210
subst 4179 4181 4079 4186 4187
refl 4177
law 4189
subst 4178 4176 4079 4188 4190
spec 3412 3571 3413
subst 4175 4177 4139 4191 4192
+ 3667 3645
= 4194 1
+ 3186 3645
= 4196 3410
refl 4196
law 4198
subst 4197 3645 3571 3698 4199
+ 1 3645
= 4194 4201
refl 4194
law 4203
subst 4202 3667 3186 3686 4204
subst 4195 4196 4174 4200 4205
spec 3841 3186 3842
subst 4173 4194 4174 4206 4207
subst 4173 4174 4139 4193 4208
refl 4171
law 4210
subst 4172 4168 4139 4209 4211
+ 1 4168
= 4169 4213
refl 4169
law 4215
subst 4214 3667 3186 3686 4216
subst 4170 4171 4148 4212 4217
* 3186 1
+ 55 3839
= 4219 4220
spec 3326 3185 3327
spec 4221 3186 4222
subst 4147 4169 4148 4218 4223
subst 4147 4148 4143 4167 4224
* 3186 2107
= 4226 4219
refl 4226
law 4228
subst 4227 2107 3186 3274 4229
= 4058 3704
refl 4058
law 4232
subst 4231 2107 3186 3274 4233
subst 4145 4226 4146 4230 4234
subst 4145 4146 4143 4225 4235
subst 4144 4058 4143 4236 4233
+ 4139 3186
= 4238 1
+ 4079 3186
+ 51 4240
= 4241 231
= 4240 1
+ 3918 3186
+ 51 4244
= 4245 231
= 4244 1
+ 3775 3186
+ 51 4248
= 4249 231
= 4248 1
+ 3571 3186
+ 51 4252
= 4253 231
= 4252 1
+ 3570 3186
+ 51 4256
= 4257 231
= 4256 1
+ 3397 3186
+ 51 4260
= 4261 231
= 4260 1
+ 3396 3186
+ 51 4264
= 4265 231
= 4264 1
+ 51 3647
= 4268 231
refl 4268
law 4270
subst 4269 3647 3571 3666 4271
spec 3421 3186 3422
subst 4267 4268 3775 4272 4273
refl 4265
law 4275
subst 4266 4264 3775 4274 4276
spec 3586 3186 3587
subst 4263 4265 3918 4277 4278
refl 4261
law 4280
subst 4262 4260 3918 4279 4281
spec 3595 3186 3596
subst 4259 4261 4079 4282 4283
refl 4257
law 4285
subst 4258 4256 4079 4284 4286
spec 3786 3186 3787
subst 4255 4257 4139 4287 4288
refl 4253
law 4290
subst 4254 4252 4139 4289 4291
spec 3929 3186 3930
subst 4251 4253 4140 4292 4293
refl 4249
law 4295
subst 4250 4248 4140 4294 4296
spec 4090 3186 4091
subst 4247 4249 4141 4297 4298
refl 4245
law 4300
subst 4246 4244 4141 4299 4301
+ 4079 1
+ 51 4088
= 4303 4304
spec 3200 3918 3201
spec 4305 3186 4306
subst 4243 4245 4142 4302 4307
refl 4241
law 4309
subst 4242 4240 4142 4308 4310
+ 4139 1
+ 51 4303
= 4312 4313
spec 3200 4079 3201
spec 4314 3186 4315
subst 4239 4241 4143 4311 4316
+ 4139 2107
= 4318 4312
refl 4318
law 4320
subst 4319 2107 3186 3274 4321
+ 1 2107
= 4135 4323
= 2372 1
+ 4079 51
= 4326 1
+ 51 4081
= 4328 231
refl 4328
law 4330
subst 4329 4081 4079 4093 4331
spec 4305 51 4306
subst 4327 4328 4139 4332 4333
s 4079
= 1 4326
+ 4079 0
s 4337
= 4338 208
add0 4079
law 4340
refl 4338
law 4342
subst 4339 4337 4079 4341 4343
addS 4079 0
law 4345
subst 4327 4338 4335 4344 4346
refl 4326
law 4348
subst 4336 4326 4335 4347 4349
= 2372 208
refl 2372
law 4352
subst 4351 2356 4079 4115 4353
subst 4325 4335 4326 4350 4354
subst 4325 4326 4139 4334 4355
refl 4135
law 4357
subst 4324 2372 4139 4356 4358
subst 4138 4318 4238 4322 4359
subst 4138 4238 4143 4317 4360
subst 4138 4143 4058 4237 4361
mp 4136 4137 4362
intro 4363
mp 4062 4134 4364
imp 1176 89
= 2168 266
imp 4367 89
all 4368
imp 4369 89
spec 196 266 2436
= 2168 1766
imp 4372 89
all 4373
imp 4374 89
imp 3174 3174
imp 4375 4376
= 2168 17
imp 4378 89
all 4379
imp 4380 89
imp 123 3174
imp 4381 4382
all 4383
spec 140 1766 2436
spec 4384 1766 4385
spec 4377 266 4386
spec 107 1766 2436
mp 4375 4387 4388
= 266 0
imp 4390 89
= 3753 266
imp 4392 89
all 4393
imp 4394 89
imp 207 3174
imp 3761 4396
spec 991 1766 2436
spec 4397 266 4398
+ 3771 266
= 3753 4400
imp 4401 89
all 4402
imp 4403 89
= 3753 3771
imp 4405 89
all 4406
imp 4407 89
+ 3771 5
= 3753 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 3761
imp 4408 4414
= 3753 17
imp 4416 89
all 4417
imp 4418 89
= 3753 18
imp 4420 89
all 4421
imp 4422 89
imp 4423 3761
imp 4419 4424
all 4425
spec 1349 1766 2436
spec 4426 3771 4427
spec 4415 266 4428
= 3771 3771
spec 4406 1766 2436
mp 4430 4431 3853
intro 4432
mp 4408 4429 4433
= 1 4400
= 4400 1
+ 3775 3184
= 4437 1
+ 3571 3184
+ 51 4439
= 4440 231
= 4439 1
+ 3570 3184
+ 51 4443
= 4444 231
= 4443 1
+ 3397 3184
+ 51 4447
= 4448 231
= 4447 1
+ 3396 3184
+ 51 4451
= 4452 231
= 4451 1
+ 3186 3184
+ 51 4455
= 4456 231
= 4455 1
+ 3185 3184
+ 51 4459
= 4460 231
= 4459 1
+ 51 3278
= 4463 231
refl 4463
law 4465
subst 4464 3278 3186 3279 4466
spec 3209 3184 3210
subst 4462 4463 3396 4467 4468
refl 4460
law 4470
subst 4461 4459 3396 4469 4471
spec 3412 3184 3413
subst 4458 4460 3397 4472 4473
refl 4456
law 4475
subst 4457 4455 3397 4474 4476
spec 3421 3184 3422
subst 4454 4456 3570 4477 4478
refl 4452
law 4480
subst 4453 4451 3570 4479 4481
spec 3586 3184 3587
subst 4450 4452 3571 4482 4483
refl 4448
law 4485
subst 4449 4447 3571 4484 4486
spec 3595 3184 3596
subst 4446 4448 3775 4487 4488
refl 4444
law 4490
subst 4445 4443 3775 4489 4491
spec 3786 3184 3787
subst 4442 4444 3918 4492 4493
refl 4440
law 4495
subst 4441 4439 3918 4494 4496
spec 3929 3184 3930
subst 4438 4440 4079 4497 4498
+ 3775 266
= 4500 3927
refl 4500
law 4502
subst 4501 266 3184 3264 4503
+ 1 266
= 4400 4505
refl 4400
law 4507
subst 4506 3771 3775 3856 4508
subst 4436 4500 4437 4504 4509
subst 4436 4437 4079 4499 4510
subst 4435 4400 4079 4511 4508
subst 4080 4079 4400 4512 4115
subst 2364 1 1766 2436 2436
subst 3761 2356 4400 4513 4514
mp 4404 4434 4515
mp 4395 4399 4516
nz 51
law 4518
mp 4391 4517 4519
mp 4370 4389 4520
mp 4370 4371 4521
intro 4522
spec 229 1 2436
spec 228 1766 4524
mp 2347 4525 2436
= 266 1
imp 4527 89
imp 4528 3174
imp 951 4529
spec 225 266 2436
spec 4530 1 4531
mp 951 4532 2436
subst 1176 266 1 2436 3353
mp 1176 2436 4534
intro 4535
mp 4528 4533 4536
mp 3174 4526 4537
mp 2154 4523 4538
mp 89 2436 4539
intro 4540
= 2212 2356
imp 4542 89
all 4543
imp 4544 89
imp 3170 89
+ 3914 51
= 4547 1
= 4547 3369
refl 4547
law 4550
subst 4549 3914 3918 4010 4551
subst 4548 4081 4079 4093 4552
subst 4548 4079 2356 4116 4553
spec 2219 2169 2436
subst 4546 4547 2356 4554 4555
subst 2364 1 266 2436 2436
mp 4545 4556 4557
mp 89 2436 4558
intro 4559
mp 4366 4541 4560
intro 4561
dne 4562
intro 4563
intro 4564
intro 4565
gen 4566
mp 4056 4365 4567
mp 2371 4052 4568
intro 4569
imp 2823 89
imp 2302 4571
imp 4572 89
imp 2354 4573
imp 4573 2354
imp 4575 89
imp 4574 4576
= 2311 1857
imp 4578 89
all 4579
imp 4580 89
+ 1862 2107
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
imp 4589 89
imp 1854 4590
imp 4591 89
imp 4592 89
imp 246 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 484 2349
all 4602
imp 4603 89
imp 4601 4604
imp 4605 89
= 2244 1660
imp 4607 89
all 4608
imp 4609 89
+ 1665 1766
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
imp 1658 4619
imp 4620 89
imp 4621 89
imp 246 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 958 4631
imp 4632 89
imp 4606 4633
imp 4633 4606
imp 4635 89
imp 4634 4636
imp 4637 89
spec 1897 1766 2436
spec 4638 2245 4639
mp 4575 2436 2436
intro 4641
intro 4642
mp 4577 4640 4643
intro 4644
dne 4645
mp 2302 2436 2436
mp 2823 4647 3553
intro 4648
mp 4573 4646 4649
mp 2354 4570 4650
intro 4651
imp 2295 89
imp 2280 4653
imp 951 4654
all 4655
+ 2303 1
= 4657 3771
imp 4658 89
all 4659
imp 4660 89
= 4657 1034
imp 4662 89
all 4663
imp 4664 89
imp 219 4653
imp 951 4666
all 4667
imp 4668 2302
imp 4665 4669
imp 2291 4670
spec 1166 2245 2436
spec 4671 266 4672
+ 266 2169
= 4674 2245
spec 2289 2169 2436
= 4674 1
subst 2296 2245 3570 3638 3635
+ 3184 2169
= 4679 3193
refl 4679
law 4681
subst 4680 2169 3396 3464 4682
= 4674 3736
refl 4674
law 4685
subst 4684 266 3184 3264 4686
subst 4677 4679 3722 4683 4687
subst 4677 3722 3570 3725 4688
subst 4677 3570 2245 4678 4689
mp 4675 4676 4690
intro 4691
mp 2291 4673 4692
+ 2303 51
= 4694 3771
spec 4659 51 2436
= 4694 1
= 1 3771
subst 4698 3771 3775 3856 3853
= 4694 3369
refl 4694
law 4701
subst 4700 2303 3571 3643 4702
subst 4697 3777 3775 3789 4703
subst 4697 3775 3771 4699 4704
mp 4695 4696 4705
intro 4706
mp 4661 4693 4707
= 2212 2245
imp 4709 89
all 4710
imp 4711 89
+ 3392 51
= 4713 1
= 4713 3369
refl 4713
law 4716
subst 4715 3392 3397 3527 4717
subst 4714 3575 3570 3589 4718
subst 4714 3570 2245 4678 4719
spec 2219 1766 2436
subst 4546 4713 2245 4720 4721
subst 2295 1 266 2436 2436
mp 4712 4722 4723
intro 4724
spec 228 266 4524
mp 2280 4726 2436
mp 951 4727 2436
mp 1176 4725 4728
intro 4729
intro 4730
intro 4731
gen 4732
mp 4656 4708 4733
mp 2302 4652 4734
intro 4735
imp 2953 89
imp 2235 4737
imp 4738 89
imp 2287 4739
imp 4739 2287
imp 4741 89
imp 4740 4742
= 2244 1857
imp 4744 89
all 4745
imp 4746 89
+ 1862 1766
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4755 89
imp 1854 4756
imp 4757 89
imp 4758 89
imp 246 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 484 2282
all 4768
imp 4769 89
imp 4767 4770
imp 4771 89
= 2168 1660
imp 4773 89
all 4774
imp 4775 89
+ 1665 266
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 1658 4785
imp 4786 89
imp 4787 89
imp 246 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 958 4797
imp 4798 89
imp 4772 4799
imp 4799 4772
imp 4801 89
imp 4800 4802
imp 4803 89
spec 1897 266 2436
spec 4804 2169 4805
mp 4741 2436 2436
intro 4807
intro 4808
mp 4743 4806 4809
intro 4810
dne 4811
mp 2235 2436 2436
mp 2953 4813 3379
intro 4814
mp 4739 4812 4815
mp 2287 4736 4816
intro 4817
imp 2228 89
imp 2280 4819
imp 951 4820
all 4821
= 2380 3771
imp 4823 89
all 4824
imp 4825 89
= 2380 1034
imp 4827 89
all 4828
imp 4829 89
imp 219 4819
imp 951 4831
all 4832
imp 4833 2235
imp 4830 4834
imp 2224 4835
spec 1166 2169 2436
spec 4836 266 4837
+ 266 1766
= 4839 2169
spec 2222 1766 2436
= 4839 1
subst 2229 2169 3396 3464 3461
+ 3184 1766
= 4844 3193
refl 4844
law 4846
subst 4845 1766 3185 3269 4847
= 4839 3542
refl 4839
law 4850
subst 4849 266 3184 3264 4851
subst 4842 4844 3475 4848 4852
subst 4842 3475 3396 3478 4853
subst 4842 3396 2169 4843 4854
mp 4840 4841 4855
intro 4856
mp 2224 4838 4857
+ 2236 1766
= 4859 3771
spec 4824 1766 2436
= 4859 1
+ 3397 3185
= 4863 1
+ 3396 3185
+ 51 4865
= 4866 231
= 4865 1
+ 3186 3185
+ 51 4869
= 4870 231
= 4869 1
+ 51 3473
= 4873 231
refl 4873
law 4875
subst 4874 3473 3397 3483 4876
spec 3412 3185 3413
subst 4872 4873 3570 4877 4878
refl 4870
law 4880
subst 4871 4869 3570 4879 4881
spec 3421 3185 3422
subst 4868 4870 3571 4882 4883
refl 4866
law 4885
subst 4867 4865 3571 4884 4886
spec 3586 3185 3587
subst 4864 4866 3775 4887 4888
+ 3397 1766
= 4890 3584
refl 4890
law 4892
subst 4891 1766 3185 3269 4893
= 4859 3542
refl 4859
law 4896
subst 4895 2236 3397 3469 4897
subst 4862 4890 4863 4894 4898
subst 4862 4863 3775 4889 4899
subst 4862 3775 3771 4699 4900
mp 4860 4861 4901
intro 4902
mp 4826 4858 4903
= 2212 2169
imp 4905 89
all 4906
imp 4907 89
+ 3180 51
= 4909 1
= 4909 3369
refl 4909
law 4912
subst 4911 3180 3186 3343 4913
subst 4910 3401 3396 3415 4914
subst 4910 3396 2169 4843 4915
spec 2219 266 2436
subst 4546 4909 2169 4916 4917
subst 2228 1 266 2436 2436
mp 4908 4918 4919
intro 4920
mp 1176 4921 4728
intro 4922
intro 4923
intro 4924
gen 4925
mp 4822 4904 4926
mp 2235 4818 4927
intro 4928
* 266 17
+ 4930 51
= 2212 4931
imp 4932 89
spec 2216 5 2436
spec 4933 1 4934
mp 2214 4935 2436
mp 89 2436 4936
intro 4937
gen 4938
mp 2216 2436 4939
intro 4940
dne 4941
intro 4942
gen 4943
mp 2220 4929 4944
intro 4945
imp 219 89
s 4931
+ 4948 1
= 4949 4931
imp 4950 89
all 4951
imp 4952 89
spec 196 2213 2436
+ 4931 1
= 4955 4931
imp 4956 89
all 4957
imp 4958 89
* 266 127
+ 4960 51
s 4961
+ 4962 1
= 4963 4961
imp 4964 89
all 4965
imp 4966 89
+ 4961 1
= 4968 5
imp 4969 89
all 4970
imp 4971 89
= 4963 5
imp 4973 89
all 4974
imp 4975 89
imp 4972 4976
imp 4967 4977
* 266 142
+ 4979 51
s 4980
+ 4981 1
= 4982 17
imp 4983 89
all 4984
imp 4985 89
= 4982 5
imp 4987 89
all 4988
imp 4989 89
imp 123 4990
imp 4986 4991
all 4992
s 2213
spec 140 4994 2436
spec 4993 2213 4995
spec 4978 2213 4996
* 266 183
+ 4998 1
= 4999 4931
imp 5000 89
all 5001
imp 5002 89
= 4949 4998
imp 5004 89
all 5005
imp 5006 89
* 266 403
= 4963 5008
imp 5009 89
all 5010
imp 5011 89
+ 5008 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
imp 5017 4976
imp 5012 5018
* 266 6
spec 4993 5020 4995
spec 5019 2213 5021
= 4994 5020
= 4948 1
imp 5024 4976
spec 125 4994 2436
spec 5025 5020 5026
+ 5 5
+ 51 5028
+ 51 5029
= 1 4998
= 4998 1
* 3184 3196
+ 51 17
* 3184 5034
= 5035 1
+ 3196 3196
+ 5034 5034
= 5038 1
+ 5 3196
+ 51 5040
+ 17 5034
+ 51 5042
= 5043 231
+ 17 231
+ 51 25
= 5045 5046
+ 127 8
+ 5 128
= 5048 5049
all 5050
spec 34 5 2436
spec 5051 51 5052
spec 5047 5 5053
refl 5041
law 5055
subst 5044 5040 5029 5054 5056
+ 5034 1
= 5058 5046
spec 3200 5 3201
spec 5059 3196 5060
subst 5039 5041 5030 5057 5061
* 51 3196
+ 5063 5063
* 51 5034
+ 5065 5065
= 5066 1
+ 3196 5063
+ 5034 5065
= 5069 5058
= 5065 1
+ 1020 232
* 51 17
+ 1020 5073
= 5074 1
+ 51 232
+ 51 5073
= 5077 231
spec 56 5 2436
refl 5076
law 5080
subst 5078 232 5 5079 5081
+ 1 5073
= 5074 5083
refl 5072
law 5085
subst 5084 1020 51 3290 5086
subst 5075 5076 3196 5082 5087
spec 3302 5 3308
subst 5071 5072 3196 5088 5089
refl 5068
law 5091
subst 5070 5063 3196 5090 5092
+ 1 5065
= 5066 5094
refl 5064
law 5096
subst 5095 5063 3196 5090 5097
subst 5067 5068 5037 5093 5098
spec 3322 3196 3328
subst 5036 5064 5037 5099 5100
subst 5036 5037 5030 5062 5101
* 3184 6
* 3184 183
= 5104 3320
= 183 1
+ 5 51
= 25 42
spec 15 5 2436
spec 5108 51 5109
= 1 1523
= 1523 1
+ 5 0
s 5113
+ 17 0
s 5115
= 5116 208
add0 5
law 5118
refl 5114
law 5120
subst 5117 5113 5 5119 5121
addS 5 0
law 5123
subst 5112 5114 6 5122 5124
refl 5107
law 5126
subst 5111 5107 6 5125 5127
subst 5106 5107 3196 5110 5128
refl 5103
law 5130
subst 5105 6 3196 5129 5131
* 1 183
= 4998 5133
refl 5020
law 5135
subst 5134 266 3184 3264 5136
subst 5032 5103 5033 5132 5137
subst 5032 5033 5030 5102 5138
subst 5031 5020 5030 5139 5136
+ 5029 51
+ 17 17
+ 51 5142
+ 5143 51
= 5144 1
+ 5028 51
+ 51 5146
+ 5142 51
+ 51 5148
= 5149 231
= 5148 1
+ 5 5107
+ 17 1523
= 5153 25
refl 5152
law 5155
subst 5154 5107 3196 5110 5156
+ 5142 1
+ 17 25
= 5158 5159
= 174 5048
all 5161
spec 23 5 2436
spec 5162 5 5163
spec 5160 51 5164
subst 5151 5152 5040 5157 5165
subst 5151 5040 5029 5054 5166
refl 5147
law 5168
subst 5150 5146 5029 5167 5169
+ 5143 1
+ 51 5158
= 5171 5172
spec 3200 5028 3201
spec 5173 51 5174
subst 5145 5147 5030 5170 5175
s 5029
= 1 5144
+ 5029 0
s 5179
+ 5143 0
s 5181
= 5182 208
add0 5029
law 5184
refl 5180
law 5186
subst 5183 5179 5029 5185 5187
addS 5029 0
law 5189
subst 5145 5180 5177 5188 5190
refl 5141
law 5192
subst 5178 5141 5177 5191 5193
= 4948 208
= 4931 1
= 4931 3369
= 4930 1
* 3184 5
* 3184 17
= 5200 1
+ 232 232
+ 5073 5073
= 5203 1
+ 5 232
+ 17 5073
= 5206 25
refl 5205
law 5208
subst 5207 232 5 5079 5209
= 5203 5083
refl 5202
law 5212
subst 5211 232 5 5079 5213
subst 5204 5205 5028 5210 5214
spec 3322 5 3328
subst 5201 5202 5028 5215 5216
* 1 17
= 4930 5218
refl 1815
law 5220
subst 5219 266 3184 3264 5221
subst 5198 5199 5028 5217 5222
refl 2213
law 5224
subst 5197 1815 5028 5223 5225
subst 5196 5146 5029 5167 5226
refl 4994
law 5228
subst 5195 2213 5029 5227 5229
subst 5024 5177 5141 5194 5230
subst 5024 5141 5030 5176 5231
subst 5024 5030 5020 5140 5232
mp 5023 5027 5233
mp 5007 5022 5234
+ 1815 1
= 5236 4931
imp 5237 89
all 5238
imp 5239 89
= 4999 1815
imp 5241 89
all 5242
imp 5243 89
= 5013 4930
imp 5245 89
all 5246
imp 5247 89
+ 4930 1
= 5249 5
imp 5250 89
all 5251
imp 5252 89
imp 5253 5017
imp 5248 5254
* 266 662
+ 5256 1
= 5257 17
imp 5258 89
all 5259
imp 5260 89
= 5257 5
imp 5262 89
all 5263
imp 5264 89
imp 123 5265
imp 5261 5266
all 5267
spec 140 5020 2436
spec 5268 2212 5269
spec 5255 2213 5270
= 766 5
imp 5272 89
all 5273
imp 5274 89
= 5013 1815
imp 5276 89
all 5277
imp 5278 89
imp 5275 5279
imp 1171 5280
= 5249 1815
imp 5282 89
all 5283
imp 5284 89
imp 123 5285
imp 1171 5286
all 5287
= 5249 163
imp 5289 89
all 5290
imp 5291 89
imp 123 5292
imp 1570 5293
all 5294
all 5295
spec 172 266 2436
spec 5296 266 5297
spec 5288 6 5298
spec 5281 1 5299
spec 107 266 2436
mp 1171 5300 5301
spec 660 1 2436
spec 659 5 5303
mp 4947 5304 2436
mp 201 5302 5305
mp 5244 5271 5306
= 1815 1
imp 5308 5253
spec 125 2212 2436
spec 5309 2213 5310
mp 2214 5311 2436
mp 5240 5307 5312
mp 5003 5235 5313
mp 4953 4997 5314
spec 107 2213 2436
mp 4959 5315 5316
mp 4953 4954 5317
mp 89 2436 5318
intro 5319
s 4930
+ 5321 1
= 5322 4930
imp 5323 89
all 5324
imp 5325 89
spec 196 1815 2436
= 5249 4930
imp 5328 89
all 5329
imp 5330 89
s 4960
+ 5332 1
= 5333 4960
imp 5334 89
all 5335
imp 5336 89
+ 4960 1
= 5338 5
imp 5339 89
all 5340
imp 5341 89
= 5333 5
imp 5343 89
all 5344
imp 5345 89
imp 5342 5346
imp 5337 5347
s 4979
+ 5349 1
= 5350 17
imp 5351 89
all 5352
imp 5353 89
= 5350 5
imp 5355 89
all 5356
imp 5357 89
imp 123 5358
imp 5354 5359
all 5360
spec 140 1816 2436
spec 5361 1815 5362
spec 5348 1815 5363
= 5236 4930
imp 5365 89
all 5366
imp 5367 89
= 5322 1815
imp 5369 89
all 5370
imp 5371 89
= 5333 4930
imp 5373 89
all 5374
imp 5375 89
imp 5253 5346
imp 5376 5377
spec 5361 2212 5362
spec 5378 1815 5379
= 1816 2212
= 5321 1
imp 5382 5346
spec 125 1816 2436
spec 5383 2212 5384
= 1 1815
refl 2212
law 5387
subst 5386 2212 2213 2436 5388
= 1 4931
subst 5390 2213 5029 5227 5225
s 5028
= 1 5148
+ 5028 0
s 5394
+ 5142 0
s 5396
= 5397 208
add0 5028
law 5399
refl 5395
law 5401
subst 5398 5394 5028 5400 5402
addS 5028 0
law 5404
subst 5151 5395 5392 5403 5405
refl 5146
law 5407
subst 5393 5146 5392 5406 5408
= 5321 208
refl 1816
law 5411
subst 5410 1815 5028 5223 5412
subst 5382 5392 5146 5409 5413
subst 5382 5146 5029 5167 5414
subst 5382 5029 2213 5391 5415
subst 5382 2213 2212 5389 5416
mp 5381 5385 5417
mp 5372 5380 5418
spec 5288 1 5298
spec 5287 5 5420
mp 1171 5421 5301
mp 219 5422 2436
mp 5368 5419 5423
mp 5326 5364 5424
spec 107 1815 2436
mp 5331 5425 5426
mp 5326 5327 5427
mp 89 2436 5428
intro 5429
mp 4947 5320 5430
intro 5431
dne 5432
intro 5433
gen 5434
gen 5435
mp 2217 4946 5436
intro 5437
imp 2134 89
imp 2160 5439
imp 5440 89
imp 2211 5441
imp 5441 2211
imp 5443 89
imp 5442 5444
= 2168 1857
imp 5446 89
all 5447
imp 5448 89
+ 1862 266
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 5457 89
imp 1854 5458
imp 5459 89
imp 5460 89
imp 246 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 484 2206
all 5470
imp 5471 89
imp 5469 5472
imp 5473 89
= 267 1660
imp 5475 89
all 5476
imp 5477 89
+ 1665 51
= 17 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5478 5484
imp 5485 89
imp 5486 89
imp 1658 5487
imp 5488 89
imp 5489 89
imp 246 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 958 5499
imp 5500 89
imp 5474 5501
imp 5501 5474
imp 5503 89
imp 5502 5504
imp 5505 89
spec 1897 51 2436
spec 5506 1766 5507
mp 5443 2436 2436
intro 5509
intro 5510
mp 5445 5508 5511
intro 5512
dne 5513
mp 2160 2436 2436
mp 2134 5515 3155
intro 5516
mp 5441 5514 5517
mp 2211 5438 5518
intro 5519
imp 2153 89
imp 2204 5521
imp 951 5522
all 5523
= 2244 3180
imp 5525 89
all 5526
imp 5527 89
= 2244 1034
imp 5529 89
all 5530
imp 5531 89
imp 219 5521
imp 951 5533
all 5534
imp 5535 2160
imp 5532 5536
imp 2149 5537
spec 1166 1766 2436
spec 5538 51 5539
mp 2149 5540 3873
+ 2107 0
= 5542 3180
spec 5526 0 2436
= 5542 1
= 1 3180
subst 5546 3180 3186 3343 3340
= 5542 3355
refl 5542
law 5549
subst 5548 2107 3186 3274 5550
subst 5545 3445 3186 3449 5551
subst 5545 3186 3180 5547 5552
mp 5543 5544 5553
intro 5554
mp 5528 5541 5555
= 267 51
imp 5557 89
all 5558
imp 5559 89
spec 196 51 2436
imp 123 951
imp 271 5562
all 5563
spec 140 266 2436
spec 5564 1 5565
spec 5563 51 5566
mp 951 5567 2436
mp 2204 5568 2436
mp 5560 5561 5569
intro 5570
intro 5571
intro 5572
gen 5573
mp 5524 5556 5574
mp 2160 5520 5575
intro 5576
imp 2029 89
imp 1182 5578
imp 5579 89
imp 2145 5580
imp 5580 2145
imp 5582 89
imp 5581 5583
= 267 1857
imp 5585 89
all 5586
imp 5587 89
+ 1862 51
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 1854 5597
imp 5598 89
imp 5599 89
imp 246 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 484 2140
all 5609
imp 5610 89
imp 5608 5611
imp 5612 89
= 231 1660
imp 5614 89
all 5615
imp 5616 89
+ 1665 0
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
imp 5625 89
imp 1658 5626
imp 5627 89
imp 5628 89
imp 246 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 958 5638
imp 5639 89
imp 5613 5640
imp 5640 5613
imp 5642 89
imp 5641 5643
imp 5644 89
spec 1897 0 2436
spec 5645 266 5646
mp 5582 2436 2436
intro 5648
intro 5649
mp 5584 5647 5650
intro 5651
dne 5652
mp 1182 2436 2436
mp 2029 5654 2436
intro 5655
mp 5580 5653 5656
mp 2145 5577 5657
intro 5658
mp 947 2436 2436
mp 1847 2436 2436
mp 1396 2436 2436
mp 1898 2436 2436
mp 1913 2436 2436
mp 1926 2436 2436
mp 1995 2436 2436
mp 2078 5666 2436
intro 5667
mp 2081 5665 5668
intro 5669
mp 2084 5664 5670
intro 5671
mp 2087 5663 5672
intro 5673
mp 2090 5662 5674
intro 5675
mp 2093 5661 5676
intro 5677
mp 2096 5660 5678
intro 5679
mp 2099 5659 5680
intro 5681
mp 951 2436 2436
intro 5683
intro 5684
mp 957 2436 5685
intro 5686
dne 5687
+ 127 266
+ 5689 1
= 5690 17
imp 5691 89
all 5692
imp 5693 89
+ 266 127
+ 5695 1
= 5696 17
imp 5697 89
all 5698
imp 5699 89
= 5690 5695
imp 5701 89
all 5702
imp 5703 89
+ 142 266
+ 5705 1
= 5706 2038
imp 5707 89
all 5708
imp 5709 89
+ 2038 1
= 5711 5
imp 5712 89
all 5713
imp 5714 89
= 5706 5
imp 5716 89
all 5717
imp 5718 89
imp 5715 5719
imp 5710 5720
+ 469 266
+ 5722 1
= 5723 17
imp 5724 89
all 5725
imp 5726 89
= 5723 5
imp 5728 89
all 5729
imp 5730 89
imp 123 5731
imp 5727 5732
all 5733
+ 266 17
spec 140 2070 2436
spec 5734 5735 5736
spec 5721 5 5737
= 2070 5735
= 5689 1
imp 5740 5719
spec 125 2070 2436
spec 5741 5735 5742
+ 51 5034
= 1 5695
= 5695 1
+ 3184 17
spec 3195 17 3202
+ 1 127
= 5695 5749
refl 5735
law 5751
subst 5750 266 3184 3264 5752
subst 5746 5747 5744 5748 5753
subst 5745 5735 5744 5754 5752
+ 17 3184
+ 127 3184
= 5757 1
+ 51 1523
+ 127 51
+ 51 5760
= 5761 231
= 128 5749
spec 15 17 2436
spec 5763 51 5764
refl 5759
law 5766
subst 5762 1523 5034 5765 5767
+ 127 231
+ 51 128
= 5769 5770
+ 142 8
+ 5 143
= 5772 5773
all 5774
spec 34 17 2436
spec 5775 51 5776
spec 5771 51 5777
subst 5758 5759 5744 5768 5778
= 5689 128
refl 2070
law 5781
subst 5780 266 3184 3264 5782
subst 5740 5756 5744 5779 5783
subst 5740 5744 5735 5755 5784
mp 5739 5743 5785
mp 5704 5738 5786
+ 266 5
+ 5788 1
= 5789 17
imp 5790 89
all 5791
imp 5792 89
= 5696 5788
imp 5794 89
all 5795
imp 5796 89
= 5711 5735
imp 5798 89
all 5799
imp 5800 89
+ 5735 1
= 5802 5
imp 5803 89
all 5804
imp 5805 89
imp 5806 5715
imp 5801 5807
+ 266 469
+ 5809 1
= 5810 17
imp 5811 89
all 5812
imp 5813 89
= 5810 5
imp 5815 89
all 5816
imp 5817 89
imp 123 5818
imp 5814 5819
all 5820
spec 140 5735 2436
spec 5821 267 5822
spec 5808 5 5823
= 5711 5788
imp 5825 89
all 5826
imp 5827 89
imp 736 5828
imp 1171 5829
= 5802 5788
imp 5831 89
all 5832
imp 5833 89
imp 123 5834
imp 1171 5835
all 5836
= 5802 150
imp 5838 89
all 5839
imp 5840 89
imp 123 5841
imp 1570 5842
all 5843
all 5844
spec 159 266 2436
spec 5845 266 5846
spec 5837 17 5847
spec 5830 1 5848
mp 1171 5849 5301
= 184 5809
imp 5851 89
all 5852
imp 5853 89
imp 5854 321
all 5855
all 5856
+ 664 1
s 5695
* 5859 5
s 5860
= 5858 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 469
= 17 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 89
imp 5857 5875
imp 5876 89
imp 5877 89
imp 246 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
spec 2068 1 2436
spec 2067 17 5887
+ 874 1
= 5889 1660
imp 5890 89
all 5891
imp 5892 89
+ 1665 613
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5893 5899
imp 5900 89
imp 5901 89
imp 1658 5902
imp 5903 89
imp 5904 89
imp 246 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
= 1 5788
refl 267
law 5915
subst 5914 267 5 2436 5916
subst 5913 5 267 5917 2436
mp 5886 5888 5918
mp 136 5850 5919
mp 5797 5824 5920
= 5788 1
imp 5922 5806
spec 125 267 2436
spec 5923 5 5924
mp 948 5925 2436
mp 5793 5921 5926
mp 5700 5787 5927
mp 5694 2436 5928
intro 5929
gen 5930
mp 950 5688 5931
intro 5932
dne 5933
intro 5934
mp 1685 2436 2436
intro 5936
intro 5937
mp 1890 2436 5938
intro 5939
dne 5940
mp 1685 5935 5941
intro 5942
mp 958 2436 2436
intro 5944
intro 5945
mp 1890 2436 5946
intro 5947
dne 5948
mp 958 5943 5949
intro 5950
= 5858 1660
imp 5952 89
all 5953
imp 5954 89
+ 1665 469
= 17 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
imp 5963 89
imp 1658 5964
imp 5965 89
imp 5966 89
imp 246 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 958 5976
imp 5977 89
imp 1990 5978
imp 5978 1990
imp 5980 89
imp 5979 5981
imp 5982 89
spec 1897 5 2436
spec 5983 1 5984
mp 1892 2436 2436
intro 5986
intro 5987
mp 1895 5985 5988
intro 5989
dne 5990
mp 1889 5991 2436
mp 1891 5951 5992
intro 5993
gen 5994
gen 5995
mp 2078 5682 5996
intro 5997
+ 266 874
= 184 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 321
all 6004
all 6005
+ 266 662
s 6007
* 6008 5
s 6009
= 766 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 127
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 6023 89
imp 6006 6024
imp 6025 89
imp 6026 89
imp 246 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 8 183
imp 6036 89
all 6037
imp 6038 89
imp 6035 6039
all 6040
imp 2068 6041
all 6042
= 184 3348
imp 6044 89
all 6045
imp 6046 89
imp 6047 321
all 6048
all 6049
s 3348
* 6051 5
s 6052
= 766 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 127
= 17 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
imp 6066 89
imp 6050 6067
imp 6068 89
imp 6069 89
imp 246 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 1339
all 6079
ind 2068
spec 125 1 2436
spec 124 0 6082
= 663 2004
imp 6084 89
all 6085
imp 6086 89
+ 2009 142
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
imp 6095 89
imp 2002 6096
imp 6097 89
imp 6098 89
imp 246 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 3125 119
imp 6107 6108
all 6109
spec 1607 266 2436
spec 6110 1 6111
spec 6109 0 6112
subst 1685 3348 266 3361 2436
mp 3125 6113 6114
mp 2029 6115 2436
mp 206 6083 6116
intro 6117
gen 6118
mp 6080 6081 6119
+ 266 620
= 184 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 321
all 6126
all 6127
s 5809
* 6129 5
s 6130
= 766 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 127
= 17 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
imp 6144 89
imp 6128 6145
imp 6146 89
imp 6147 89
imp 246 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
spec 946 5788 2436
= 25 403
imp 6160 89
all 6161
imp 6162 89
= 267 5695
imp 6164 89
all 6165
imp 6166 89
= 59 2038
imp 6168 89
all 6169
imp 6170 89
imp 277 5745
imp 6171 6172
all 6173
imp 6174 89
imp 6167 6175
imp 6176 89
imp 6177 89
= 8 662
imp 6179 89
all 6180
imp 6181 89
imp 6177 209
imp 6178 119
imp 6184 89
imp 6183 6185
s 6121
= 184 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 321
all 6192
all 6193
s 6129
* 6195 5
s 6196
= 663 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 142
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
imp 6210 89
imp 6194 6211
imp 6212 89
imp 6213 89
imp 246 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
+ 266 791
= 184 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 321
all 6228
all 6229
s 2030
* 6231 5
s 6232
= 663 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 142
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
imp 6246 89
imp 6230 6247
imp 6248 89
imp 6249 89
imp 246 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
s 6223
= 184 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 321
all 6264
all 6265
s 6231
* 6267 5
s 6268
= 766 6269
imp 6270 89
all 6271
imp 6272 89
* 1 6269
+ 6274 127
= 17 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
imp 6282 89
imp 6266 6283
imp 6284 89
imp 6285 89
imp 246 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 267 2038
imp 6295 89
all 6296
imp 6297 89
= 59 5809
imp 6299 89
all 6300
imp 6301 89
= 1 2038
imp 277 6303
imp 6302 6304
all 6305
imp 6306 89
imp 6298 6307
imp 6308 89
imp 6309 1645
imp 6309 89
imp 6311 952
imp 6312 89
imp 6310 6313
imp 6314 89
imp 6294 6315
imp 6258 6316
+ 266 824
= 184 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 321
all 6323
all 6324
* 6187 5
s 6326
= 663 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 142
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
imp 6340 89
imp 6325 6341
imp 6342 89
imp 6343 89
imp 246 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
s 6318
= 184 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 321
all 6358
all 6359
s 6187
* 6361 5
s 6362
= 766 6363
imp 6364 89
all 6365
imp 6366 89
* 1 6363
+ 6368 127
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6367 6374
imp 6375 89
imp 6376 89
imp 6360 6377
imp 6378 89
imp 6379 89
imp 246 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
= 267 5809
imp 6389 89
all 6390
imp 6391 89
= 59 2030
imp 6393 89
all 6394
imp 6395 89
= 1 5809
imp 277 6397
imp 6396 6398
all 6399
imp 6400 89
imp 6392 6401
imp 6402 89
imp 6403 1645
imp 6403 89
imp 6405 952
imp 6406 89
imp 6404 6407
imp 6408 89
imp 6388 6409
imp 6352 6410
all 6411
spec 1654 5735 2436
spec 6412 1 6413
spec 6317 5 6414
mp 6156 6415 2436
+ 266 183
s 5735
+ 266 403
= 6419 1
+ 51 5744
= 1 5859
= 5859 1
+ 5744 51
+ 51 127
+ 51 6425
+ 6426 51
= 6427 1
+ 5034 51
+ 51 6429
+ 6425 51
+ 51 6431
= 6432 231
= 6431 1
+ 6425 1
= 6435 5770
spec 3200 17 3201
spec 6436 51 6437
subst 6434 5759 5744 5768 6438
refl 6430
law 6440
subst 6433 6429 5744 6439 6441
+ 6426 1
+ 51 6435
= 6443 6444
spec 3200 5034 3201
spec 6445 51 6446
subst 6428 6430 6421 6442 6447
s 5744
= 1 6427
+ 5744 0
s 6451
+ 6426 0
s 6453
= 6454 208
add0 5744
law 6456
refl 6452
law 6458
subst 6455 6451 5744 6457 6459
addS 5744 0
law 6461
subst 6428 6452 6449 6460 6462
refl 6424
law 6464
subst 6450 6424 6449 6463 6465
= 5859 208
refl 6418
law 6468
subst 6467 5735 5744 5754 6469
subst 6423 6449 6424 6466 6470
subst 6423 6424 6421 6448 6471
subst 6422 6418 6421 6472 6469
+ 3184 5034
spec 3195 5034 3202
+ 3184 183
+ 3184 403
= 6477 3193
= 403 1
= 1 5760
= 5760 1
+ 127 0
s 6482
= 6483 208
add0 17
law 6485
refl 5116
law 6487
subst 6484 5115 17 6486 6488
addS 17 0
law 6490
subst 6481 5116 183 6489 6491
refl 1523
law 6493
subst 6480 1523 183 6492 6494
subst 6479 1523 5034 5765 6495
refl 6476
law 6497
subst 6478 183 5034 6496 6498
+ 1 403
= 6419 6500
refl 6417
law 6502
subst 6501 266 3184 3264 6503
subst 6420 6476 6474 6499 6504
subst 6420 6474 6421 6475 6505
subst 6420 6421 6418 6473 6506
subst 5975 6417 6418 6507 2436
mp 6222 6416 6508
mp 6184 2436 2436
intro 6510
intro 6511
mp 6186 6509 6512
intro 6513
dne 6514
mp 6178 6515 2436
refl 5
law 6517
subst 278 5 1 6516 6518
= 128 403
imp 6520 89
all 6521
imp 6522 89
= 25 142
imp 6524 89
all 6525
imp 6526 89
imp 736 123
imp 6527 6528
spec 140 1 2436
spec 139 17 6530
spec 6529 183 6531
= 766 6233
imp 6533 89
all 6534
imp 6535 89
+ 6238 127
= 17 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6536 6542
imp 6543 89
imp 6544 89
imp 6230 6545
imp 6546 89
imp 6547 89
imp 246 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 468
spec 6557 1 2436
mp 6156 6558 2436
mp 384 6532 6559
spec 117 17 2436
mp 6523 6560 6561
subst 6182 1 5 6519 6562
mp 6163 2436 6563
intro 6564
mp 6183 2436 2436
intro 6566
intro 6567
mp 6186 6509 6568
intro 6569
dne 6570
mp 6177 6571 2436
subst 278 5 208 6572 6518
spec 190 1 2436
spec 189 17 6574
mp 384 6575 6559
subst 6182 208 5 6573 6576
mp 6163 2436 6577
intro 6578
mp 6178 6565 6579
intro 6580
dne 6581
mp 6163 2436 6582
intro 6583
gen 6584
mp 6158 6159 6585
intro 6586
dne 6587
intro 6588
gen 6589
intro 6590
gen 6591
mp 6043 6120 6592
mp 2069 5998 6593
intro 6594
imp 277 276
imp 1330 6596
all 6597
imp 6598 89
imp 5560 6599
imp 6600 89
imp 6601 89
= 766 1816
imp 6603 89
all 6604
imp 6605 89
+ 1821 127
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 89
imp 1814 6615
imp 6616 89
imp 6617 89
imp 246 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6602 3125
imp 6626 6627
spec 912 51 2436
spec 6628 0 6629
= 267 0
imp 6631 89
all 6632
imp 6633 89
imp 277 206
imp 102 6635
all 6636
imp 6637 89
imp 6634 6638
imp 6639 89
imp 6640 89
imp 6641 6626
imp 1550 6642
spec 912 0 2436
spec 6643 0 6644
mp 336 6645 2436
= 2 51
imp 6647 89
all 6648
imp 6649 89
imp 112 951
imp 6634 6651
spec 5564 0 5565
spec 6652 51 6653
mp 6634 2436 2436
intro 6655
intro 6656
mp 6639 2436 6657
intro 6658
dne 6659
mp 6634 6654 6660
spec 112 51 2436
mp 6650 6661 6662
mp 5560 5561 6663
intro 6664
mp 6641 6646 6665
mp 1841 6630 6666
mp 5560 2436 2436
intro 6668
intro 6669
mp 6600 2436 6670
intro 6671
dne 6672
mp 5560 5561 6673
intro 6674
mp 6602 6667 6675
mp 2029 6595 6676
intro 6677
= 5858 767
imp 6679 89
all 6680
imp 6681 89
+ 772 469
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 861 6691
imp 6692 89
imp 6693 89
imp 246 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 284 6703
imp 6704 89
= 17 1
imp 384 6706
imp 136 6707
spec 229 5 2436
spec 6708 1 6709
spec 1030 1 2436
spec 1029 5 6711
= 766 127
imp 6713 89
all 6714
imp 6715 89
spec 196 17 2436
= 128 127
imp 6718 89
all 6719
imp 6720 89
= 663 142
imp 6722 89
all 6723
imp 6724 89
= 663 5
imp 6726 89
all 6727
imp 6728 89
imp 736 6729
imp 6725 6730
= 5858 17
imp 6732 89
all 6733
imp 6734 89
= 5858 5
imp 6736 89
all 6737
imp 6738 89
imp 123 6739
imp 6735 6740
all 6741
spec 140 183 2436
spec 6742 17 6743
spec 6731 17 6744
s 874
+ 6746 1
= 6747 884
imp 6748 89
all 6749
imp 6750 89
+ 889 874
= 17 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6751 6757
imp 6758 89
imp 6759 89
imp 881 6760
imp 6761 89
imp 6762 89
imp 246 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 1566 6729
imp 6771 6772
= 663 1619
imp 6774 89
all 6775
imp 6776 89
+ 1624 142
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6785 89
imp 1616 6786
imp 6787 89
imp 6788 89
imp 246 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
= 766 1484
imp 6798 89
all 6799
imp 6800 89
+ 1489 127
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 89
imp 1704 6810
imp 6811 89
imp 6812 89
imp 246 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 123
imp 6797 6822
all 6823
s 791
= 184 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 321
all 6830
all 6831
* 6746 5
s 6833
= 663 6834
imp 6835 89
all 6836
imp 6837 89
* 1 6834
+ 6839 142
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6838 6845
imp 6846 89
imp 6847 89
imp 6832 6848
imp 6849 89
imp 6850 89
imp 246 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 1759
all 6860
all 6861
imp 201 6862
spec 1764 208 2436
spec 6863 5 6864
mp 484 6865 2436
spec 6824 183 6866
spec 6773 17 6867
spec 942 1 2436
spec 941 17 6869
mp 5975 6870 2436
mp 958 6871 2436
mp 1985 6868 6872
mp 6702 6873 2436
mp 6716 6745 6874
spec 107 17 2436
mp 6721 6875 6876
mp 6716 6717 6877
intro 6878
mp 993 6712 6879
mp 123 6710 6880
imp 5275 89
imp 6882 384
spec 1030 5 2436
spec 6883 1 6884
= 6747 1619
imp 6886 89
all 6887
imp 6888 89
+ 1624 874
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 1616 6898
imp 6899 89
imp 6900 89
imp 246 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 873 6729
imp 6909 6910
s 824
= 184 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 321
all 6917
all 6918
s 1609
* 6920 5
s 6921
= 663 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 142
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 6919 6936
imp 6937 89
imp 6938 89
imp 246 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 1759
all 6948
all 6949
imp 5275 6950
spec 1764 6 2436
spec 6951 1 6952
mp 201 6953 2436
spec 6861 183 6954
spec 6911 17 6955
= 915 1619
imp 6957 89
all 6958
imp 6959 89
+ 1624 403
= 17 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6960 6966
imp 6967 89
imp 6968 89
imp 1616 6969
imp 6970 89
imp 6971 89
imp 246 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 1577 6980
imp 1566 6981
spec 942 5 2436
spec 6982 17 6983
mp 6702 6984 2436
mp 284 6985 2436
mp 1950 6956 6986
mp 5975 6987 2436
mp 6716 6745 6988
mp 6721 6989 6876
mp 6716 6717 6990
intro 6991
mp 1028 6885 6992
mp 219 6881 6993
intro 6994
mp 5975 2436 2436
intro 6996
intro 6997
mp 5977 2436 6998
intro 6999
dne 7000
mp 5975 6995 7001
intro 7002
mp 5977 2436 5946
intro 7004
dne 7005
mp 958 7003 7006
intro 7007
= 6747 1857
imp 7009 89
all 7010
imp 7011 89
+ 1862 874
= 17 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 89
imp 1854 7021
imp 7022 89
imp 7023 89
imp 246 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
= 8 613
imp 7033 89
all 7034
imp 7035 89
imp 909 7036
all 7037
imp 484 7038
all 7039
imp 7040 89
imp 7032 7041
imp 7042 89
imp 5913 89
imp 958 7044
imp 7045 89
imp 7043 7046
imp 7046 7043
imp 7048 89
imp 7047 7049
imp 7050 89
spec 1897 17 2436
spec 7051 1 7052
mp 5979 2436 2436
intro 7054
intro 7055
mp 5982 7053 7056
intro 7057
dne 7058
mp 1990 7059 2436
mp 5978 7008 7060
intro 7061
mp 6702 2436 2436
intro 7063
intro 7064
mp 6704 2436 7065
intro 7066
dne 7067
mp 6702 7062 7068
intro 7069
mp 284 2436 2436
intro 7071
intro 7072
mp 6704 2436 7073
intro 7074
dne 7075
mp 284 7070 7076
intro 7077
imp 1961 6705
imp 6705 1961
imp 7080 89
imp 7079 7081
spec 7051 5 7052
mp 7079 2436 2436
intro 7084
intro 7085
mp 7082 7083 7086
intro 7087
dne 7088
mp 1961 7089 2436
mp 6705 7078 7090
intro 7091
intro 7092
gen 7093
gen 7094
gen 7095
mp 1995 6678 7096
intro 7097
= 1855 1660
imp 7099 89
all 7100
imp 7101 89
+ 1665 662
= 17 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7102 7108
imp 7109 89
imp 7110 89
imp 1658 7111
imp 7112 89
imp 7113 89
imp 246 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
spec 1921 208 2436
imp 1990 89
all 7126
imp 7127 89
imp 5978 89
imp 484 7129
imp 7130 89
imp 7131 89
all 7132
= 184 183
imp 7134 89
all 7135
imp 7136 89
= 1772 767
imp 7138 89
all 7139
imp 7140 89
+ 772 664
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 89
imp 861 7150
imp 7151 89
imp 7152 89
imp 246 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 524 1903
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 407 7166
imp 7161 7167
spec 1912 1 2436
spec 1911 6 7169
spec 7168 5 7170
mp 7122 7171 2436
spec 107 6 2436
mp 7137 7172 7173
imp 7043 89
all 7175
imp 7176 89
spec 7175 1 2436
mp 5980 2436 2436
intro 7179
intro 7180
mp 5982 7053 7181
intro 7182
dne 7183
mp 5975 5944 2436
intro 7185
mp 5978 7184 7186
mp 1990 7178 7187
intro 7188
intro 7189
mp 5975 7190 7001
intro 7191
mp 958 7192 7006
intro 7193
mp 5978 2436 2436
intro 7195
intro 7196
mp 7130 2436 7197
intro 7198
dne 7199
mp 5978 7194 7200
intro 7201
mp 484 2436 2436
intro 7203
intro 7204
mp 7130 2436 7205
intro 7206
dne 7207
mp 484 7202 7208
intro 7209
mp 7131 7210 2436
mp 7177 2436 7211
intro 7212
gen 7213
mp 7133 7174 7214
intro 7215
dne 7216
mp 7128 2436 7217
intro 7218
gen 7219
mp 7124 7125 7220
intro 7221
dne 7222
gen 7223
mp 1926 7098 7224
intro 7225
imp 7124 89
imp 1921 7227
all 7228
all 5638
imp 7230 89
ind 1921
spec 5638 0 2436
mp 336 7233 2436
intro 7234
mp 7231 7232 7235
all 1797
imp 7237 89
spec 1918 1 2436
= 6747 1660
imp 7240 89
all 7241
imp 7242 89
+ 1665 874
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 1658 7252
imp 7253 89
imp 7254 89
imp 246 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
spec 946 1 2436
+ 6920 1
= 7268 1660
imp 7269 89
all 7270
imp 7271 89
+ 1665 1609
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7272 7278
imp 7279 89
imp 7280 89
imp 1658 7281
imp 7282 89
imp 7283 89
imp 246 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
= 8 403
imp 7296 89
all 7297
imp 7298 89
imp 7299 7293
imp 7300 89
imp 7301 89
all 7302
= 663 6
imp 7304 89
all 7305
imp 7306 89
= 1855 1619
imp 7308 89
all 7309
imp 7310 89
+ 1624 662
= 17 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 89
imp 1616 7320
imp 7321 89
imp 7322 89
imp 246 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 6182 1686
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 6039 7336
imp 7331 7337
= 8 664
imp 7339 89
all 7340
imp 7341 89
imp 7342 1686
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 219 7347
imp 6859 7348
all 7349
spec 1695 6 2436
spec 7350 208 7351
spec 7338 403 7352
spec 6982 1 6983
mp 873 7354 2436
mp 284 7355 2436
mp 939 7353 7356
+ 469 1
= 7358 5
imp 7359 89
all 7360
imp 7361 89
= 5858 6
imp 7363 89
all 7364
imp 7365 89
imp 7362 7366
spec 190 127 2436
spec 7367 1 7368
= 5889 1269
imp 7370 89
all 7371
imp 7372 89
+ 1274 613
= 17 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7373 7379
imp 7380 89
imp 7381 89
imp 1555 7382
imp 7383 89
imp 7384 89
imp 246 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
+ 1609 1
= 7394 1484
imp 7395 89
all 7396
imp 7397 89
+ 1489 620
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
imp 7406 89
imp 1704 7407
imp 7408 89
imp 7409 89
imp 246 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 1566 7362
imp 7418 7419
= 184 824
imp 7421 89
all 7422
imp 7423 89
imp 7424 321
all 7425
all 7426
* 1609 5
s 7428
= 663 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 142
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7442 89
imp 7427 7443
imp 7444 89
imp 7445 89
imp 246 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 6822
all 7455
v n10
= 184 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 321
all 7462
all 7463
* 6825 5
s 7465
= 663 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 142
= 17 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
imp 7479 89
imp 7464 7480
imp 7481 89
imp 7482 89
imp 246 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 1759
all 7492
all 7493
imp 736 7494
spec 1764 17 2436
spec 7495 5 7496
mp 132 7497 2436
spec 7456 127 7498
spec 7420 1 7499
mp 7393 7500 2436
mp 873 7501 2436
mp 736 7369 7502
mp 7307 7357 7503
s 6825
+ 7505 1
= 7506 1660
imp 7507 89
all 7508
imp 7509 89
+ 1665 6825
= 17 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7510 7516
imp 7517 89
imp 7518 89
imp 1658 7519
imp 7520 89
imp 7521 89
imp 246 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
spec 7531 1 2436
mp 7292 2436 2436
intro 7535
intro 7536
mp 7300 2436 7537
intro 7538
dne 7539
mp 7292 7534 7540
intro 7541
mp 7533 2436 7542
intro 7543
gen 7544
mp 7303 7504 7545
intro 7546
dne 7547
mp 7295 2436 7548
intro 7549
gen 7550
mp 945 7267 7551
intro 7552
dne 7553
intro 7554
mp 1914 2436 5946
intro 7556
dne 7557
mp 958 7555 7558
intro 7559
mp 123 2436 2436
intro 7561
intro 7562
mp 1914 2436 7563
intro 7564
dne 7565
mp 123 7560 7566
intro 7567
mp 1915 7568 2436
mp 7266 2436 7569
intro 7570
gen 7571
mp 1917 7239 7572
intro 7573
dne 7574
mp 7238 2436 7575
intro 7576
gen 7577
mp 1920 2436 7578
intro 7579
dne 7580
intro 7581
gen 7582
mp 7229 7236 7583
mp 1922 7226 7584
intro 7585
spec 1395 1 2436
imp 136 959
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
= 59 1523
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 958 7597
imp 7598 89
imp 7599 89
all 7600
= 3369 51
imp 7602 89
spec 1188 3369 2436
= 0 1
imp 7605 89
imp 349 7606
spec 204 0 2436
spec 7607 1 7608
imp 1294 349
spec 1321 5 2436
spec 7610 1 7611
mp 1319 7612 2436
mp 349 7609 7613
refl 1
law 7615
subst 952 1 0 2436 7616
mp 7605 7614 7617
intro 7618
+ 0 51
= 3369 7620
= 8 2
imp 7622 983
spec 40 1 2436
spec 39 0 7624
spec 7623 51 7625
= 5107 1
= 1 7620
spec 3 51 2436
refl 7620
law 7630
subst 7628 7620 51 7629 7631
subst 7627 51 7620 7632 2436
mp 7621 7626 7633
mp 206 7619 7634
intro 7635
mp 7603 7604 7636
imp 736 959
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
spec 7640 1 2436
imp 384 89
spec 221 1 2436
spec 220 17 7645
spec 1334 1 2436
mp 958 7647 2436
= 70 127
imp 7649 89
all 7650
imp 7651 89
= 70 150
imp 7653 89
all 7654
imp 7655 89
imp 7656 982
imp 7652 7657
spec 1349 1 2436
spec 1348 5 7659
spec 7658 51 7660
imp 1482 6810
imp 7662 89
imp 7663 89
imp 1201 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 982
spec 1521 1 2436
spec 1520 17 7674
= 231 266
imp 7676 89
all 7677
imp 7678 89
imp 951 349
imp 7679 7680
imp 123 349
imp 345 7682
all 7683
spec 140 51 2436
spec 7684 266 7685
spec 7681 1 7686
spec 117 51 2436
mp 7679 7687 7688
mp 951 7689 5688
mp 349 7675 7690
mp 384 7691 2436
spec 7673 5 7692
mp 1427 7693 2436
mp 388 7661 7694
mp 7596 7695 2436
mp 1330 7648 7696
intro 7697
mp 7644 7646 7698
mp 136 2436 7699
mp 958 7700 2436
intro 7701
mp 7589 7643 7702
intro 7703
intro 7704
mp 7596 2436 2436
intro 7706
intro 7707
mp 7598 2436 7708
intro 7709
dne 7710
mp 7596 7705 7711
intro 7712
mp 7598 2436 5946
intro 7714
dne 7715
mp 958 7713 7716
intro 7717
mp 7599 7718 2436
mp 7642 2436 7719
intro 7720
gen 7721
mp 7601 7637 7722
intro 7723
dne 7724
mp 7592 2436 7725
intro 7726
gen 7727
mp 1394 7587 7728
intro 7729
dne 7730
gen 7731
mp 1919 7586 7732
intro 7733
= 7 662
imp 7735 89
all 7736
imp 7737 89
imp 7738 1903
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 484 7743
imp 6797 7744
all 7745
all 7746
imp 1912 7747
all 7748
= 663 233
imp 7750 89
all 7751
imp 7752 89
+ 238 142
= 17 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7753 7759
imp 7760 89
imp 7761 89
imp 324 7762
imp 7763 89
imp 7764 89
imp 246 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
= 7 0
imp 7774 89
all 7775
imp 7776 89
imp 7777 1903
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 484 7782
imp 7773 7783
all 7784
all 7785
ind 1912
spec 196 1 2436
imp 112 201
imp 250 7789
= 766 17
imp 7791 89
all 7792
imp 7793 89
imp 123 5275
imp 7794 7795
all 7796
spec 140 208 2436
spec 7797 0 7798
spec 7790 1 7799
spec 1551 5 2436
mp 7773 7801 2436
subst 201 5 0 7802 2436
mp 7777 7800 7803
spec 112 1 2436
mp 112 7804 7805
mp 195 7788 7806
intro 7807
dne 7808
intro 7809
intro 7810
gen 7811
gen 7812
mp 7786 7787 7813
imp 6821 89
all 7815
spec 946 17 2436
= 7 664
imp 7818 89
all 7819
imp 7820 89
imp 7821 7129
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
= 267 142
imp 7827 89
all 7828
imp 7829 89
= 1 142
imp 277 7831
imp 473 7832
all 7833
imp 7834 89
imp 7830 7835
imp 7836 89
imp 7837 89
= 17 208
imp 7837 7839
imp 7838 6706
imp 7841 89
imp 7840 7842
= 5858 6834
imp 7844 89
all 7845
imp 7846 89
+ 6839 469
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 89
imp 6832 7856
imp 7857 89
imp 7858 89
imp 246 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
= 766 6922
imp 7868 89
all 7869
imp 7870 89
+ 6927 127
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 6919 7880
imp 7881 89
imp 7882 89
imp 246 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
= 267 469
imp 7892 89
all 7893
imp 7894 89
= 59 613
imp 7896 89
all 7897
imp 7898 89
= 1 469
imp 277 7900
imp 7899 7901
all 7902
imp 7903 89
imp 7895 7904
imp 7905 89
imp 7906 1645
imp 7906 89
imp 7908 952
imp 7909 89
imp 7907 7910
imp 7911 89
imp 7891 7912
imp 7454 7913
s 7457
= 184 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 321
all 7920
all 7921
* 7505 5
s 7923
= 766 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 127
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
imp 7937 89
imp 7922 7938
imp 7939 89
imp 7940 89
imp 246 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
= 267 613
imp 7950 89
all 7951
imp 7952 89
= 59 620
imp 7954 89
all 7955
imp 7956 89
= 1 613
imp 277 7958
imp 7957 7959
all 7960
imp 7961 89
imp 7953 7962
imp 7963 89
imp 7964 1645
imp 7964 89
imp 7966 952
imp 7967 89
imp 7965 7968
imp 7969 89
imp 7949 7970
imp 7491 7971
all 7972
spec 1654 127 2436
spec 7973 1 7974
spec 7914 17 7975
mp 6821 7976 2436
mp 7867 7977 2436
mp 7841 2436 2436
intro 7979
intro 7980
mp 7843 7978 7981
intro 7982
dne 7983
mp 7838 7984 2436
subst 5275 17 1 7985 2436
mp 201 2436 7986
intro 7987
dne 7988
mp 7826 2436 7989
intro 7990
= 663 662
imp 7992 89
all 7993
imp 7994 89
imp 1715 89
imp 7837 7996
imp 7997 89
imp 7998 89
imp 7995 7999
imp 8000 89
spec 7824 127 2436
spec 107 403 2436
mp 7995 2436 8003
mp 7837 2436 2436
= 766 7429
imp 8006 89
all 8007
imp 8008 89
+ 7434 127
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8009 8015
imp 8016 89
imp 8017 89
imp 7427 8018
imp 8019 89
imp 8020 89
imp 246 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
= 766 6
imp 8030 89
all 8031
imp 8032 89
imp 8033 136
spec 372 5 2436
spec 8034 1 8035
mp 7840 2436 2436
intro 8037
intro 8038
mp 7843 7978 8039
intro 8040
dne 8041
mp 7837 8042 2436
subst 5275 17 208 8043 2436
mp 188 8036 8044
mp 123 6710 8045
mp 1028 6885 2436
mp 219 8046 8047
subst 278 5 1 8048 6518
subst 8029 1 5 8049 2436
mp 1715 8005 8050
intro 8051
mp 7998 8004 8052
intro 8053
mp 8001 8002 8054
intro 8055
mp 7826 2436 8056
intro 8057
mp 7838 7991 8058
intro 8059
dne 8060
mp 7826 2436 8061
intro 8062
= 7 469
imp 8064 89
all 8065
imp 8066 89
imp 8067 7129
imp 8068 89
imp 8069 89
all 8070
= 7 613
imp 8072 89
all 8073
imp 8074 89
imp 8075 1903
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 484 8080
imp 7454 8081
= 7 620
imp 8083 89
all 8084
imp 8085 89
imp 8086 1903
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 484 8091
imp 7491 8092
all 8093
spec 8094 1 2436
spec 8082 5 8095
mp 6821 8096 2436
mp 201 8097 2436
= 7 874
imp 8099 89
all 8100
imp 8101 89
imp 7046 89
imp 8102 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
spec 8106 1 2436
= 7358 664
imp 8110 89
all 8111
imp 8112 89
+ 613 1
= 8114 5
imp 8115 89
all 8116
imp 8117 89
imp 8118 201
imp 784 8119
spec 7797 142 7798
spec 8120 662 8121
mp 8067 8122 2436
spec 117 142 2436
mp 8113 8123 8124
mp 7821 2436 8125
mp 5978 8126 7186
intro 8127
mp 7823 8109 8128
intro 8129
intro 8130
mp 5975 8131 7001
intro 8132
mp 958 8133 7006
intro 8134
mp 8068 2436 7197
intro 8136
dne 8137
mp 5978 8135 8138
intro 8139
mp 8067 2436 2436
intro 8141
intro 8142
mp 8068 2436 8143
intro 8144
dne 8145
mp 8067 8140 8146
intro 8147
mp 8069 8148 2436
mp 8108 2436 8149
intro 8150
gen 8151
mp 8071 8098 8152
intro 8153
dne 8154
mp 7826 2436 8155
intro 8156
mp 1028 8063 8157
intro 8158
dne 8159
mp 7826 2436 8160
intro 8161
gen 8162
mp 7816 7817 8163
intro 8164
dne 8165
intro 8166
intro 8167
gen 8168
gen 8169
intro 8170
gen 8171
mp 7749 7814 8172
mp 1913 7734 8173
intro 8174
= 3369 1523
= 8 128
= 5 127
imp 8177 8178
spec 39 17 7624
spec 8179 51 8180
= 6 1
subst 6480 1523 5034 5765 6494
subst 6479 5034 1523 8183 6496
= 1 403
= 183 208
imp 284 8186
imp 304 5106
imp 8188 89
imp 8187 8189
= 766 6834
imp 8191 89
all 8192
imp 8193 89
+ 6839 127
= 17 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 89
imp 6832 8203
imp 8204 89
imp 8205 89
imp 246 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 7837 1645
imp 7838 952
imp 8216 89
imp 8215 8217
imp 8218 89
imp 8214 8219
imp 1715 8220
all 8221
spec 1654 5 2436
spec 8222 1 8223
spec 1652 183 8224
mp 873 8225 2436
mp 1950 2436 2436
intro 8227
intro 8228
mp 1960 2436 8229
intro 8230
dne 8231
mp 1950 8226 8232
mp 8187 2436 2436
intro 8234
intro 8235
mp 8190 8233 8236
intro 8237
dne 8238
mp 8188 2436 2436
intro 8240
intro 8241
mp 8190 8233 8242
intro 8243
dne 8244
mp 304 8245 2436
refl 183
law 8247
subst 8185 183 1 8246 8248
imp 7839 89
all 8250
spec 442 5 2436
= 0 5
imp 8253 89
= 2 17
imp 8255 89
all 8256
imp 8257 89
imp 7606 349
imp 112 8259
spec 225 0 2436
spec 8260 5 8261
spec 112 5 2436
mp 8258 8262 8263
= 183 0
= 0 183
= 231 403
imp 8267 89
all 8268
imp 8269 89
spec 7607 183 7608
spec 340 17 2436
mp 8270 8271 8272
subst 8185 183 0 2436 8248
mp 8266 8273 8274
intro 8275
= 1772 1816
imp 8277 89
all 8278
imp 8279 89
+ 1821 664
= 17 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
imp 8288 89
imp 1814 8289
imp 8290 89
imp 8291 89
imp 246 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
= 6747 1816
imp 8301 89
all 8302
imp 8303 89
+ 1821 874
= 17 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8304 8310
imp 8311 89
imp 8312 89
imp 1814 8313
imp 8314 89
imp 8315 89
imp 246 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 6626 6479
imp 8324 8325
= 663 1816
imp 8327 89
all 8328
imp 8329 89
+ 1821 142
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8338 89
imp 1814 8339
imp 8340 89
imp 8341 89
imp 246 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 6626 119
imp 8350 8351
all 8352
spec 1607 51 2436
spec 8353 183 8354
spec 8326 0 8355
refl 6
law 8357
subst 8186 5 0 2436 8358
subst 7263 6 51 8359 8232
mp 8300 8356 8360
mp 1841 8361 2436
mp 8265 8276 8362
intro 8363
refl 0
law 8365
subst 206 0 5 2436 8366
mp 983 8364 8367
intro 8368
mp 8254 8264 8369
mp 345 8252 8370
= 663 1857
imp 8372 89
all 8373
imp 8374 89
+ 1862 142
= 17 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8375 8381
imp 8382 89
imp 8383 89
imp 1854 8384
imp 8385 89
imp 8386 89
imp 246 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 1902 7038
all 8396
imp 8397 89
imp 6909 8398
mp 8397 2436 2436
intro 8400
intro 8401
mp 8399 2436 8402
intro 8403
dne 8404
spec 8396 1 8405
refl 17
law 8407
subst 1571 17 208 2436 8408
spec 107 208 2436
subst 201 208 17 8409 8410
mp 524 8406 8411
spec 1955 5 8412
subst 5975 17 208 2436 2436
mp 8395 8413 8414
mp 6527 2436 8415
intro 8416
gen 8417
mp 8251 8371 8418
intro 8419
dne 8420
subst 468 1 183 8249 8421
mp 6716 6717 8422
intro 8423
dne 8424
mp 284 2436 8425
intro 8426
mp 304 8427 7072
intro 8428
dne 8429
mp 284 8239 8430
subst 8185 183 208 8431 8248
subst 8182 183 1523 8184 8432
spec 15 1 2436
spec 14 51 8434
= 1 5107
s 3355
= 5114 208
add0 1
law 8439
refl 8437
law 8441
subst 8438 3355 1 8440 8442
addS 1 0
law 8444
subst 7627 8437 208 8443 8445
refl 3369
law 8447
subst 8436 3369 208 8446 8448
subst 8182 3369 231 8435 8449
refl 208
law 8451
subst 1645 208 231 8450 8452
subst 7627 231 208 8453 8435
subst 7627 208 1523 8433 8454
mp 8176 8181 8455
subst 1566 1 17 8456 2436
mp 6702 7071 8457
intro 8458
intro 8459
mp 284 8460 8430
mp 6705 2436 8461
intro 8462
gen 8463
mp 945 7267 8464
intro 8465
dne 8466
intro 8467
mp 1892 2436 8468
spec 941 5 6869
mp 1685 8470 2436
mp 958 8471 2436
mp 1882 2436 8472
imp 8029 123
imp 6859 8474
all 8475
spec 6951 17 6952
mp 841 8477 2436
spec 8476 1 8478
spec 6823 127 8479
mp 909 8480 2436
mp 7393 8481 2436
intro 8482
gen 8483
intro 8484
gen 8485
mp 1886 8473 8486
intro 8487
intro 8488
mp 1685 8489 5941
intro 8490
mp 958 8491 5949
intro 8492
mp 1891 8493 2436
intro 8494
mp 1893 8469 8495
intro 8496
gen 8497
gen 8498
mp 1898 8175 8499
intro 8500
mp 1841 8501 6666
intro 8502
mp 336 2436 2436
mp 1841 2436 6666
mp 1807 8505 2436
intro 8506
mp 1844 8504 8507
intro 8508
mp 1847 8503 8509
intro 8510
imp 736 1531
imp 8512 89
imp 8513 89
all 8514
imp 7362 1531
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 7672 8520
spec 1538 17 2436
spec 8521 1 8522
mp 1294 8523 2436
+ 127 1766
= 7 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 7264
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
+ 142 1766
= 7 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 7293
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
= 5889 7429
imp 8545 89
all 8546
imp 8547 89
+ 7434 613
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 7427 8557
imp 8558 89
imp 8559 89
imp 246 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
= 7394 7466
imp 8569 89
all 8570
imp 8571 89
+ 7471 620
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 8580 89
imp 7464 8581
imp 8582 89
imp 8583 89
imp 246 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 7419
v n11
= 184 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 321
all 8599
all 8600
* 6912 5
s 8602
= 663 8603
imp 8604 89
all 8605
imp 8606 89
* 1 8603
+ 8608 142
= 17 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8607 8614
imp 8615 89
imp 8616 89
imp 8601 8617
imp 8618 89
imp 8619 89
imp 246 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 6822
all 8629
= 7358 17
imp 8631 89
all 8632
imp 8633 89
v n12
= 184 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 321
all 8640
all 8641
* 7915 5
s 8643
= 663 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 142
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
imp 8657 89
imp 8642 8658
imp 8659 89
imp 8660 89
imp 246 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 1759
all 8670
all 8671
imp 8118 8672
spec 1764 142 2436
spec 8673 5 8674
mp 8634 8675 2436
spec 8630 127 8676
spec 8593 1 8677
mp 8568 8678 2436
mp 873 8679 2436
mp 736 7369 8680
mp 7307 7357 8681
+ 469 1766
= 7 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 7531
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
spec 8690 1 2436
s 5689
s 5705
= 8695 1
+ 51 6426
= 1 8535
= 8535 1
+ 127 3185
+ 142 3185
= 8701 1
+ 51 5757
+ 142 3184
+ 51 8704
= 8705 231
= 8704 1
+ 142 51
+ 51 8708
= 8709 231
+ 1 142
= 143 8711
spec 15 127 2436
spec 8712 51 8713
refl 5761
law 8715
subst 8710 5760 6425 8714 8716
+ 142 231
+ 51 143
= 8718 8719
+ 469 8
+ 5 7358
= 8721 8722
all 8723
spec 34 127 2436
spec 8724 51 8725
spec 8720 51 8726
subst 8707 5761 6426 8717 8727
refl 8703
law 8729
subst 8706 5757 6426 8728 8730
spec 8720 3184 8726
subst 8702 8703 8697 8731 8732
= 8535 143
refl 8525
law 8735
subst 8734 1766 3185 3269 8736
subst 8699 8700 8697 8733 8737
subst 8698 8525 8697 8738 8736
+ 51 142
+ 51 8740
+ 8741 51
= 8742 1
+ 8740 51
+ 51 8744
= 8745 231
= 8744 1
+ 8740 1
= 8748 8719
spec 3200 127 3201
spec 8749 51 8750
subst 8747 5761 6426 8717 8751
refl 6432
law 8753
subst 8746 6431 6426 8752 8754
+ 8741 1
+ 51 8748
= 8756 8757
spec 3200 6425 3201
spec 8758 51 8759
subst 8743 6432 8697 8755 8760
s 6426
= 1 8742
+ 8741 0
s 8764
= 8765 208
add0 6426
law 8767
refl 6454
law 8769
subst 8766 6453 6426 8768 8770
addS 6426 0
law 8772
subst 8743 6454 8762 8771 8773
refl 6427
law 8775
subst 8763 6427 8762 8774 8776
= 8695 208
= 5705 1
= 5705 143
refl 5689
law 8781
subst 8780 266 3184 3264 8782
subst 8779 5757 6426 8728 8783
refl 8694
law 8785
subst 8778 5689 6426 8784 8786
subst 8696 8762 6427 8777 8787
subst 8696 6427 8697 8761 8788
subst 8696 8697 8525 8739 8789
+ 8695 1
= 8791 8695
imp 8792 89
all 8793
imp 8794 89
= 7 8695
imp 8796 89
all 8797
imp 8798 89
s 5722
= 184 8800
imp 8801 89
all 8802
imp 8803 89
+ 8800 1
= 8805 5
imp 8806 89
all 8807
imp 8808 89
imp 8809 201
imp 8804 8810
spec 7797 8694 7798
spec 8811 8694 8812
= 8 5705
imp 8814 89
all 8815
imp 8816 89
spec 189 5689 6574
= 766 5705
imp 8819 89
all 8820
imp 8821 89
= 25 662
imp 8823 89
all 8824
imp 8825 89
imp 6729 123
imp 8826 8827
spec 139 183 6530
spec 8828 5689 8829
mp 7299 8830 2436
s 5760
s 8708
= 8833 1
= 1 5705
subst 8835 5689 6426 8784 8782
s 6425
= 1 8744
+ 6425 0
s 8839
+ 8740 0
s 8841
= 8842 208
add0 6425
law 8844
refl 8840
law 8846
subst 8843 8839 6425 8845 8847
addS 6425 0
law 8849
subst 8747 8840 8837 8848 8850
refl 6431
law 8852
subst 8838 6431 8837 8851 8853
= 8833 208
refl 8832
law 8856
subst 8855 5760 6425 8714 8857
subst 8834 8837 6431 8854 8858
subst 8834 6431 6426 8752 8859
subst 8834 6426 5689 8836 8860
= 128 8708
imp 8862 89
all 8863
imp 8864 89
imp 736 7307
spec 190 17 2436
spec 8866 5760 8867
mp 8865 8868 2436
subst 6729 8832 5689 8861 8869
mp 8822 8831 8870
mp 8817 8818 8871
mp 8799 8813 8872
spec 107 8694 2436
mp 8795 8873 8874
subst 201 8694 8525 8790 8875
mp 8539 2436 8876
mp 7292 8877 2436
intro 8878
mp 8541 8693 8879
intro 8880
intro 8881
mp 7292 8882 7540
intro 8883
mp 7299 2436 2436
intro 8885
intro 8886
mp 7300 2436 8887
intro 8888
dne 8889
mp 7299 8884 8890
intro 8891
mp 7301 8892 2436
mp 8692 2436 8893
intro 8894
gen 8895
mp 7303 8682 8896
intro 8897
dne 8898
mp 8544 2436 8899
intro 8900
gen 8901
mp 945 7267 8902
intro 8903
dne 8904
intro 8905
mp 1527 2436 2436
intro 8907
intro 8908
mp 1529 2436 8909
intro 8910
dne 8911
mp 1527 8906 8912
intro 8913
mp 1529 2436 5946
intro 8915
dne 8916
mp 958 8914 8917
intro 8918
mp 1530 2436 2436
intro 8920
intro 8921
mp 8512 2436 8922
intro 8923
dne 8924
mp 1530 8919 8925
intro 8926
mp 736 2436 2436
intro 8928
intro 8929
mp 8512 2436 8930
intro 8931
dne 8932
mp 736 8927 8933
intro 8934
mp 8513 8935 2436
mp 8534 2436 8936
intro 8937
gen 8938
mp 8515 8524 8939
intro 8940
dne 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
mp 1807 8511 8947
intro 8948
+ 824 469
= 184 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 321
all 8955
all 8956
+ 620 127
s 8958
* 8959 5
s 8960
= 663 8961
imp 8962 89
all 8963
imp 8964 89
* 1 8961
+ 8966 142
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8965 8972
imp 8973 89
imp 8974 89
imp 8957 8975
imp 8976 89
imp 8977 89
imp 246 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
= 5858 7429
imp 8987 89
all 8988
imp 8989 89
+ 7434 469
= 17 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8990 8996
imp 8997 89
imp 8998 89
imp 7427 8999
imp 9000 89
imp 9001 89
imp 246 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
= 5889 7466
imp 9011 89
all 9012
imp 9013 89
+ 7471 613
= 17 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9014 9020
imp 9021 89
imp 9022 89
imp 7464 9023
imp 9024 89
imp 9025 89
imp 246 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
+ 7457 613
= 184 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 321
all 9040
all 9041
+ 791 142
s 9043
* 9044 5
s 9045
= 766 9046
imp 9047 89
all 9048
imp 9049 89
* 1 9046
+ 9051 127
= 17 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
imp 9059 89
imp 9042 9060
imp 9061 89
imp 9062 89
imp 246 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 736
imp 9034 9072
+ 8594 620
= 184 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 321
all 9079
all 9080
s 8950
* 9082 5
s 9083
= 766 9084
imp 9085 89
all 9086
imp 9087 89
* 1 9084
+ 9089 127
= 17 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9088 9095
imp 9096 89
imp 9097 89
imp 9081 9098
imp 9099 89
imp 9100 89
imp 246 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 123
imp 8628 9110
all 9111
+ 8635 620
= 184 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 321
all 9118
all 9119
+ 7457 469
s 9121
* 9122 5
s 9123
= 766 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 127
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9120 9138
imp 9139 89
imp 9140 89
imp 246 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 123
imp 8669 9150
all 9151
all 9152
spec 1757 142 2436
spec 9153 1 9154
spec 9112 17 9155
spec 9073 5 9156
mp 9010 9157 2436
= 1 576
refl 143
law 9160
subst 9159 143 127 2436 9161
subst 5975 127 143 9162 2436
mp 8986 9158 9163
mp 132 2436 9164
intro 9165
gen 9166
mp 146 2436 9167
intro 9168
dne 9169
intro 9170
intro 9171
gen 9172
gen 9173
intro 9174
gen 9175
gen 9176
mp 1765 8949 9177
intro 9178
+ 791 1609
= 184 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 321
all 9185
all 9186
+ 613 664
s 9188
* 9189 5
s 9190
= 766 9191
imp 9192 89
all 9193
imp 9194 89
* 1 9191
+ 9196 127
= 17 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9195 9202
imp 9203 89
imp 9204 89
imp 9187 9205
imp 9206 89
imp 9207 89
imp 246 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 123
imp 1715 9217
all 9218
all 9219
imp 1756 9220
all 9221
+ 620 0
= 184 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 321
all 9228
all 9229
+ 469 0
s 9231
* 9232 5
s 9233
= 766 9234
imp 9235 89
all 9236
imp 9237 89
* 1 9234
+ 9239 127
= 17 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
imp 9247 89
imp 9230 9248
imp 9249 89
imp 9250 89
imp 246 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 123
imp 1603 9260
all 9261
all 9262
ind 1756
imp 6706 136
spec 125 5 2436
spec 9265 1 9266
= 5858 1484
imp 9268 89
all 9269
imp 9270 89
+ 1489 469
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 89
imp 1704 9280
imp 9281 89
imp 9282 89
imp 246 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 6821 6706
imp 9291 9292
imp 8029 119
imp 7454 9294
all 9295
spec 1607 17 2436
spec 9296 5 9297
spec 9293 1 9298
mp 1603 9299 2436
subst 1685 5115 17 6486 2436
mp 1566 9300 9301
mp 119 9267 9302
intro 9303
intro 9304
gen 9305
gen 9306
mp 9263 9264 9307
+ 824 791
= 184 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 321
all 9314
all 9315
+ 620 613
s 9317
* 9318 5
s 9319
= 766 9320
imp 9321 89
all 9322
imp 9323 89
* 1 9320
+ 9325 127
= 17 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9324 9331
imp 9332 89
imp 9333 89
imp 9316 9334
imp 9335 89
imp 9336 89
imp 246 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
+ 127 17
spec 946 9348 2436
= 143 17
imp 9350 89
all 9351
imp 9352 89
imp 123 736
imp 9353 9354
imp 123 7362
imp 8634 9356
all 9357
spec 140 17 2436
spec 9358 1 9359
spec 9355 5 9360
+ 7457 824
= 184 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 321
all 9367
all 9368
s 1716
* 9370 5
s 9371
= 766 9372
imp 9373 89
all 9374
imp 9375 89
* 1 9372
+ 9377 127
= 17 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9376 9383
imp 9384 89
imp 9385 89
imp 9369 9386
imp 9387 89
imp 9388 89
imp 246 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 736
imp 9034 9398
+ 8594 7457
= 184 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 321
all 9405
all 9406
s 9309
* 9408 5
s 9409
= 766 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 127
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
imp 9423 89
imp 9407 9424
imp 9425 89
imp 9426 89
imp 246 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 123
imp 8628 9436
all 9437
spec 9438 17 2436
spec 9399 1 9439
mp 9010 9440 2436
mp 9345 9441 2436
mp 136 9361 9442
= 184 9408
imp 9444 89
all 9445
imp 9446 89
imp 9447 321
all 9448
all 9449
s 9318
* 9451 5
s 9452
= 663 9453
imp 9454 89
all 9455
imp 9456 89
* 1 9453
+ 9458 142
= 17 9459
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9457 9464
imp 9465 89
imp 9466 89
imp 9450 9467
imp 9468 89
imp 9469 89
imp 246 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
= 663 9372
imp 9479 89
all 9480
imp 9481 89
+ 9377 142
= 17 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9482 9488
imp 9489 89
imp 9490 89
imp 9369 9491
imp 9492 89
imp 9493 89
imp 246 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
s 9362
= 184 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 321
all 9508
all 9509
s 9370
* 9511 5
s 9512
= 766 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 127
= 17 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
imp 9526 89
imp 9510 9527
imp 9528 89
imp 9529 89
imp 246 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 123
imp 9502 9539
= 663 9410
imp 9541 89
all 9542
imp 9543 89
+ 9415 142
= 17 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
imp 9552 89
imp 9407 9553
imp 9554 89
imp 9555 89
imp 246 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
s 9400
= 184 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 321
all 9570
all 9571
s 9408
* 9573 5
s 9574
= 766 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 127
= 17 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
imp 9588 89
imp 9572 9589
imp 9590 89
imp 9591 89
imp 246 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 123
imp 9564 9601
all 9602
+ 142 127
spec 1700 9604 2436
spec 9603 1 9605
spec 9540 5 9606
mp 9345 9607 2436
+ 142 403
s 9604
+ 469 662
= 9611 1
+ 127 142
+ 51 9613
+ 469 142
s 9615
= 1 9616
= 9616 1
+ 9613 51
+ 142 469
+ 9620 51
= 9621 1
+ 127 8740
spec 8720 142 8726
+ 127 8708
+ 469 51
+ 142 9626
= 9627 143
+ 1 469
= 7358 9629
spec 15 142 2436
spec 9630 51 9631
refl 9625
law 9633
subst 9628 8708 8740 9632 9634
+ 9620 1
+ 142 7358
= 9636 9637
+ 576 1
= 9639 8721
all 9640
spec 23 127 2436
spec 9641 142 9642
spec 9638 51 9643
subst 9622 9625 9623 9635 9644
subst 9622 9623 9614 9624 9645
s 9613
= 1 9621
+ 9613 0
s 9649
+ 9620 0
s 9651
= 9652 208
add0 9613
law 9654
refl 9650
law 9656
subst 9653 9649 9613 9655 9657
addS 9613 0
law 9659
subst 9622 9650 9647 9658 9660
refl 9619
law 9662
subst 9648 9619 9647 9661 9663
= 9616 208
spec 9630 127 9631
refl 9610
law 9667
subst 9665 9604 9613 9666 9668
subst 9618 9647 9619 9664 9669
subst 9618 9619 9614 9646 9670
subst 9617 9610 9614 9671 9668
+ 142 6425
+ 469 8740
= 9674 1
+ 51 9604
+ 51 9615
= 9677 231
refl 9676
law 9679
subst 9678 9604 9613 9666 9680
+ 469 231
+ 51 7358
= 9682 9683
+ 613 8
+ 5 8114
= 9685 9686
all 9687
spec 34 142 2436
spec 9688 51 9689
spec 9684 127 9690
subst 9675 9676 9614 9681 9691
= 9611 7358
= 662 1
= 1 8708
= 8708 1
+ 142 0
s 9697
= 9698 208
add0 127
law 9700
refl 6483
law 9702
subst 9699 6482 127 9701 9703
addS 127 0
law 9705
subst 9696 6483 403 9704 9706
refl 5760
law 9708
subst 9695 5760 403 9707 9709
subst 9694 5760 6425 8714 9710
refl 9609
law 9712
subst 9693 403 6425 9711 9713
subst 9612 9673 9614 9692 9714
subst 9612 9614 9610 9672 9715
subst 5975 9609 9610 9716 2436
mp 9478 9608 9717
mp 219 9443 9718
mp 132 2436 9719
intro 9720
gen 9721
mp 9347 9349 9722
intro 9723
dne 9724
intro 9725
intro 9726
gen 9727
gen 9728
intro 9729
gen 9730
mp 9222 9308 9731
gen 9732
mp 1758 9179 9733
intro 9734
= 1 183
imp 7837 9736
imp 7838 278
imp 9738 89
imp 9737 9739
imp 9740 89
imp 8214 9741
imp 9291 9742
all 7914
spec 1654 17 2436
spec 9744 5 9745
spec 9743 1 9746
mp 1603 9747 2436
mp 1644 9748 2436
mp 1647 2436 2436
intro 9750
intro 9751
mp 1649 9749 9752
intro 9753
dne 9754
mp 1579 9755 2436
subst 952 1 5 9756 7616
mp 119 9267 9757
mp 123 2436 9758
intro 9759
= 25 183
imp 9761 89
all 9762
imp 9763 89
imp 5275 136
imp 6523 9765
all 9355
spec 140 5 2436
spec 9767 6 9768
spec 9766 1 9769
spec 117 5 2436
mp 9764 9770 9771
imp 5106 5275
spec 125 6 2436
spec 9773 1 9774
mp 1646 2436 2436
intro 9776
intro 9777
mp 1649 9749 9778
intro 9779
dne 9780
mp 1577 9781 2436
subst 952 1 6 9782 7616
mp 8182 9775 9783
mp 201 9772 9784
mp 123 2436 9785
intro 9786
mp 1579 9760 9787
intro 9788
dne 9789
intro 9790
intro 9791
gen 9792
gen 9793
gen 9794
mp 1701 9735 9795
intro 9796
imp 219 7336
imp 6797 9798
all 9799
all 9800
imp 1695 9801
all 9802
imp 1339 1686
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 219 9808
imp 7773 9809
all 9810
all 9811
ind 1695
= 2 0
imp 9814 89
all 9815
imp 9816 89
imp 1550 89
imp 9817 9818
imp 9819 89
spec 9806 0 2436
spec 107 0 2436
mp 9817 2436 9822
spec 228 0 4524
subst 123 5 0 7802 2436
mp 1339 9824 9825
mp 112 9826 7805
subst 952 1 0 9827 7616
subst 1550 0 1 9828 2436
mp 1550 9823 9829
intro 9830
mp 9820 9821 9831
intro 9832
intro 9833
intro 9834
gen 9835
gen 9836
mp 9812 9813 9837
imp 7342 5976
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
subst 136 17 1 7985 2436
mp 123 2436 9844
intro 9845
dne 9846
mp 9843 2436 9847
intro 9848
imp 6859 89
imp 7995 9850
imp 9851 89
spec 9841 403 2436
= 127 1
= 25 6
imp 9855 89
all 9856
imp 9857 89
spec 6708 208 6709
subst 136 17 208 8043 2436
mp 9858 9859 9860
imp 392 524
spec 660 5 2436
spec 9862 1 9863
mp 215 9864 2436
mp 484 9861 9865
subst 278 5 208 9866 6518
subst 9854 208 5 9867 8043
subst 7891 17 5 9868 2436
mp 6859 8004 9869
intro 9870
mp 9852 9853 9871
intro 9872
mp 9843 2436 9873
intro 9874
mp 7838 9849 9875
intro 9876
dne 9877
mp 9843 2436 9878
intro 9879
imp 1954 5976
imp 9881 89
imp 9882 89
all 9883
imp 7036 1686
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 219 9889
imp 7454 9890
= 8 620
imp 9892 89
all 9893
imp 9894 89
imp 9895 1686
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 219 9900
imp 7491 9901
all 9902
spec 9903 1 2436
spec 9891 5 9904
mp 6821 9905 2436
mp 123 9906 2436
= 8 874
imp 9908 89
all 9909
imp 9910 89
imp 9911 7044
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
spec 9914 1 2436
= 25 613
imp 9918 89
all 9919
imp 9920 89
imp 8118 123
imp 9921 9922
spec 139 142 6530
spec 9923 662 9924
mp 1954 9925 2436
mp 8113 9926 8124
mp 7342 2436 9927
mp 5975 9928 2436
intro 9929
mp 9840 9917 9930
intro 9931
intro 9932
mp 9881 2436 6998
intro 9934
dne 9935
mp 5975 9933 9936
intro 9937
mp 1954 2436 2436
intro 9939
intro 9940
mp 9881 2436 9941
intro 9942
dne 9943
mp 1954 9938 9944
intro 9945
mp 9882 9946 2436
mp 9916 2436 9947
intro 9948
gen 9949
mp 9884 9907 9950
intro 9951
dne 9952
mp 9843 2436 9953
intro 9954
mp 215 9880 9955
intro 9956
dne 9957
mp 9843 2436 9958
intro 9959
gen 9960
mp 7816 7817 9961
intro 9962
dne 9963
intro 9964
intro 9965
gen 9966
gen 9967
intro 9968
gen 9969
mp 9803 9838 9970
mp 1696 9797 9971
intro 9972
imp 8214 119
imp 6859 9974
imp 7891 119
imp 6947 9976
all 9977
spec 1607 183 2436
spec 9978 1 9979
spec 9975 6 9980
mp 1644 9981 2436
= 915 6834
imp 9983 89
all 9984
imp 9985 89
+ 6839 403
= 17 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 9986 9992
imp 9993 89
imp 9994 89
imp 6832 9995
imp 9996 89
imp 9997 89
imp 246 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 7837 10006
imp 6821 10007
spec 942 17 2436
spec 10008 5 10009
mp 1603 10010 2436
mp 1577 10011 2436
mp 7331 9982 10012
intro 10013
mp 1646 2436 10014
spec 9975 5 9980
mp 1644 10016 2436
imp 7838 8214
imp 6821 10018
spec 912 17 2436
spec 10019 5 10020
mp 1603 10021 2436
mp 1579 10022 2436
mp 6797 10017 10023
intro 10024
mp 1647 10015 10025
intro 10026
intro 10027
intro 10028
gen 10029
gen 10030
gen 10031
mp 1655 9973 10032
intro 10033
imp 1644 119
imp 6797 10035
all 10036
all 10037
imp 1607 10038
all 10039
imp 1550 119
imp 7773 10041
all 10042
all 10043
ind 1607
spec 1551 1 2436
mp 1550 10046 2436
subst 952 1 0 10047 7616
subst 6706 0 1 10048 7802
intro 10049
intro 10050
gen 10051
gen 10052
mp 10044 10045 10053
imp 7843 89
imp 10055 89
imp 6821 10056
imp 10057 89
imp 10058 89
all 10059
imp 7906 209
imp 7908 119
imp 10062 89
imp 10061 10063
imp 10064 89
imp 10065 89
imp 8029 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 8214 10071
spec 1591 17 2436
spec 10072 5 10073
mp 6797 10074 2436
imp 7906 7839
imp 7908 6706
imp 10077 89
imp 10076 10078
imp 10079 89
imp 10080 89
imp 8029 10081
imp 10082 89
imp 10083 89
all 10084
= 766 7466
imp 10086 89
all 10087
imp 10088 89
+ 7471 127
= 17 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10089 10095
imp 10096 89
imp 10097 89
imp 7464 10098
imp 10099 89
imp 10100 89
imp 246 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 7964 209
imp 7966 119
imp 10111 89
imp 10110 10112
imp 10113 89
imp 10114 89
imp 10109 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 7891 10120
spec 1591 127 2436
spec 10121 5 10122
mp 6859 10123 2436
= 127 17
= 142 1
mp 10077 2436 2436
intro 10127
intro 10128
mp 10079 2436 10129
intro 10130
dne 10131
mp 7908 10132 2436
subst 1571 17 1 10133 8408
= 5858 7466
imp 10135 89
all 10136
imp 10137 89
+ 7471 469
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 7464 10147
imp 10148 89
imp 10149 89
imp 246 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10109 6706
imp 10158 10159
= 766 8603
imp 10161 89
all 10162
imp 10163 89
+ 8608 127
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 89
imp 8601 10173
imp 10174 89
imp 10175 89
imp 246 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 119
imp 8628 10185
all 10186
spec 10187 5 2436
spec 10160 1 10188
mp 7454 10189 2436
mp 8029 10190 2436
subst 6706 1 17 10134 10191
= 127 6
imp 7906 10193
= 127 5
imp 7908 10195
imp 10196 89
imp 10194 10197
mp 10196 2436 2436
intro 10199
intro 10200
mp 10198 2436 10201
intro 10202
dne 10203
mp 7908 10204 2436
subst 10126 5 17 10192 10205
mp 10125 2436 10206
intro 10207
mp 10076 2436 2436
intro 10209
intro 10210
mp 10079 2436 10211
intro 10212
dne 10213
mp 7906 10214 2436
subst 1571 17 208 10215 8408
subst 8186 5 1 10191 8358
subst 5106 208 17 10216 10217
mp 10194 2436 2436
intro 10219
intro 10220
mp 10198 2436 10221
intro 10222
dne 10223
mp 7906 10224 2436
subst 10126 6 17 10218 10225
mp 10125 2436 10226
intro 10227
mp 7908 10208 10228
intro 10229
dne 10230
intro 10231
mp 10080 2436 2436
intro 10233
intro 10234
mp 10082 2436 10235
intro 10236
dne 10237
mp 10080 10232 10238
intro 10239
mp 8029 2436 2436
intro 10241
intro 10242
mp 10082 2436 10243
intro 10244
dne 10245
mp 8029 10240 10246
intro 10247
mp 10083 10248 2436
mp 10125 2436 10249
intro 10250
gen 10251
mp 10085 10124 10252
intro 10253
dne 10254
intro 10255
mp 10055 2436 2436
intro 10257
intro 10258
mp 10057 2436 10259
intro 10260
dne 10261
mp 10055 10256 10262
intro 10263
mp 6821 2436 2436
intro 10265
intro 10266
mp 10057 2436 10267
intro 10268
dne 10269
mp 6821 10264 10270
intro 10271
mp 10058 10272 2436
mp 37 2436 10273
intro 10274
gen 10275
mp 10060 10075 10276
intro 10277
dne 10278
intro 10279
intro 10280
gen 10281
gen 10282
intro 10283
gen 10284
mp 10040 10054 10285
mp 1608 10034 10286
intro 10287
imp 10060 89
= 127 208
imp 7906 10290
imp 7908 9854
imp 10292 89
imp 10291 10293
imp 10294 89
imp 10295 89
imp 8029 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
* 664 17
s 10302
= 7 10303
imp 10304 89
all 10305
imp 10306 89
* 1 10303
+ 10308 5
= 127 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
imp 10316 89
all 10317
= 469 258
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 256 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
all 10328
spec 440 5 2436
spec 10329 1 10330
spec 438 127 10331
= 142 208
imp 7964 10333
imp 7966 10126
imp 10335 89
imp 10334 10336
imp 10337 89
imp 10338 89
imp 10109 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
spec 10342 1 2436
= 142 239
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 237 10350
imp 10351 89
= 613 258
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 256 10357
imp 10358 89
= 613 295
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 293 10364
imp 10365 89
imp 284 10366
= 613 309
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 308 10372
imp 10373 89
imp 304 10374
imp 10375 89
imp 10367 10376
imp 10377 89
imp 10359 10378
imp 1479 10379
all 10380
all 10381
= 184 1484
imp 10383 89
all 10384
imp 10385 89
+ 1489 17
= 142 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10386 10392
imp 10393 89
imp 10394 89
imp 10382 10395
imp 10396 89
imp 10397 89
imp 10352 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
spec 8027 17 2436
s 5073
= 231 10405
imp 10406 89
all 10407
imp 10408 89
* 1 10405
+ 10410 0
= 127 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10409 10416
imp 10417 89
* 287 142
s 10419
= 286 10420
imp 10421 89
all 10422
imp 10423 89
* 1 10420
+ 10425 6
= 469 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10424 10431
imp 10432 89
imp 284 10433
= 7 10420
imp 10435 89
all 10436
imp 10437 89
+ 10425 5
= 469 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10438 10444
imp 10445 89
imp 304 10446
imp 10447 89
imp 10434 10448
imp 10449 89
imp 848 10450
imp 1264 10451
all 10452
all 10453
imp 10454 10317
imp 10455 89
imp 10456 89
imp 10418 10457
imp 10458 89
spec 10401 5 2436
mp 10418 2436 2436
= 766 6825
imp 10462 89
all 10463
imp 10464 89
= 7 489
imp 10466 89
all 10467
imp 10468 89
* 1 489
+ 10470 5
= 613 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10469 10476
imp 10477 89
* 914 469
s 10479
= 286 10480
imp 10481 89
all 10482
imp 10483 89
* 1 10480
+ 10485 6
= 613 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10484 10491
imp 10492 89
imp 1577 10493
= 7 10480
imp 10495 89
all 10496
imp 10497 89
+ 10485 5
= 613 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10498 10504
imp 10505 89
imp 1579 10506
imp 10507 89
imp 10494 10508
imp 10509 89
imp 10478 10510
imp 10465 10511
* 287 613
s 10513
= 286 10514
imp 10515 89
all 10516
imp 10517 89
* 1 10514
+ 10519 6
= 620 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10518 10525
imp 10526 89
imp 284 10527
= 7 10514
imp 10529 89
all 10530
imp 10531 89
+ 10519 5
= 620 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10532 10538
imp 10539 89
imp 304 10540
imp 10541 89
imp 10528 10542
imp 10543 89
imp 629 10544
imp 6916 10545
all 10546
spec 10547 5 2436
spec 10512 1 10548
+ 620 1
= 10550 1609
imp 10551 89
all 10552
imp 10553 89
= 766 791
imp 10555 89
all 10556
imp 10557 89
+ 791 1
= 10559 5
imp 10560 89
all 10561
imp 10562 89
imp 10563 5275
imp 10558 10564
= 663 17
imp 10566 89
all 10567
imp 10568 89
imp 123 6729
imp 10569 10570
all 10571
spec 140 6 2436
spec 10572 613 10573
spec 10565 874 10574
mp 1264 10575 2436
spec 117 613 2436
mp 10554 10576 10577
mp 1613 10549 10578
mp 848 10579 2436
intro 10580
intro 10581
gen 10582
gen 10583
mp 10454 2436 10584
mp 10316 10585 2436
intro 10586
mp 10456 10461 10587
intro 10588
mp 10459 10460 10589
intro 10590
mp 10403 10404 10591
intro 10592
mp 8029 2436 10593
* 1617 17
s 10595
= 286 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 6
= 127 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
= 663 10596
imp 10610 89
all 10611
imp 10612 89
+ 10601 142
= 127 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
* 6746 127
s 10622
= 5858 10623
imp 10624 89
all 10625
imp 10626 89
* 1 10623
+ 10628 469
= 142 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
= 7 10623
imp 10637 89
all 10638
imp 10639 89
+ 10628 5
= 142 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
imp 10648 10126
imp 10636 10649
* 6920 142
s 10651
= 184 10652
imp 10653 89
all 10654
imp 10655 89
* 1 10652
+ 10657 17
= 469 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10656 10663
imp 10664 89
= 7 10652
imp 10666 89
all 10667
imp 10668 89
+ 10657 5
= 469 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 119
imp 10665 10678
all 10679
= 184 489
imp 10681 89
all 10682
imp 10683 89
+ 10470 17
= 613 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10684 10690
imp 10691 89
imp 10478 119
imp 10692 10693
all 10694
all 10695
= 620 563
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 561 10701
imp 10702 89
= 620 718
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 717 10708
imp 10709 89
imp 10710 119
imp 10703 10711
all 10712
all 10713
all 10714
spec 731 17 2436
spec 10715 5 10716
spec 10696 662 10717
spec 10680 127 10718
spec 10650 208 10719
mp 10621 10720 2436
imp 7906 10609
= 7 10596
imp 10723 89
all 10724
imp 10725 89
+ 10601 5
= 127 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
imp 7908 10734
imp 10735 89
imp 10722 10736
= 5858 664
imp 10738 89
all 10739
imp 10740 89
= 5889 874
imp 10742 89
all 10743
imp 10744 89
* 874 127
s 10746
= 7 10747
imp 10748 89
all 10749
imp 10750 89
* 1 10747
+ 10752 5
= 142 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10751 10758
imp 10759 89
= 286 10623
imp 10761 89
all 10762
imp 10763 89
+ 10628 6
= 142 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10764 10770
imp 10771 89
imp 7964 10772
imp 7966 10648
imp 10774 89
imp 10773 10775
imp 10776 89
imp 10760 10777
imp 10745 10778
imp 1613 10451
all 10780
spec 10781 142 2436
spec 10779 1 10782
spec 107 662 2436
mp 10741 10783 10784
mp 10316 10785 2436
mp 10722 2436 2436
intro 10787
intro 10788
mp 10737 10786 10789
intro 10790
dne 10791
mp 7906 10792 2436
mp 10609 10721 10793
intro 10794
mp 10291 2436 10795
spec 10650 1 10719
mp 10621 10797 2436
mp 10735 2436 2436
intro 10799
intro 10800
mp 10737 10786 10801
intro 10802
dne 10803
mp 7908 10804 2436
mp 10734 10798 10805
intro 10806
mp 10292 10796 10807
intro 10808
mp 10295 10594 10809
intro 10810
mp 10298 10345 10811
intro 10812
mp 10344 2436 10813
intro 10814
gen 10815
mp 10318 10332 10816
intro 10817
dne 10818
intro 10819
mp 897 2436 2436
intro 10821
intro 10822
mp 899 2436 10823
intro 10824
dne 10825
mp 897 10820 10826
intro 10827
mp 881 2436 2436
intro 10829
intro 10830
mp 899 2436 10831
intro 10832
dne 10833
mp 881 10828 10834
intro 10835
mp 900 2436 2436
intro 10837
intro 10838
mp 902 2436 10839
intro 10840
dne 10841
mp 900 10836 10842
intro 10843
mp 246 2436 2436
intro 10845
intro 10846
mp 902 2436 10847
intro 10848
dne 10849
mp 246 10844 10850
intro 10851
mp 903 10852 2436
mp 10301 2436 10853
intro 10854
gen 10855
mp 905 2436 10856
intro 10857
dne 10858
mp 10289 2436 10859
intro 10860
gen 10861
mp 908 2436 10862
intro 10863
dne 10864
intro 10865
gen 10866
gen 10867
mp 1592 10288 10868
intro 10869
= 17 0
= 663 10405
imp 10872 89
all 10873
imp 10874 89
+ 10410 142
= 127 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10875 10881
imp 10882 89
= 7 10405
imp 10884 89
all 10885
imp 10886 89
+ 10410 5
= 127 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 9854
imp 10883 10896
* 51 127
s 10898
= 184 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 17
= 142 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
= 7 10899
imp 10913 89
all 10914
imp 10915 89
+ 10904 5
= 142 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10916 10922
imp 10923 89
imp 10924 119
imp 10912 10925
all 10926
= 613 563
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 561 10932
imp 10933 89
= 613 718
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 717 10939
imp 10940 89
imp 10941 119
imp 10934 10942
all 10943
all 10944
all 10945
spec 731 5 2436
spec 10946 1 10947
spec 729 0 10948
spec 10927 17 10949
spec 10897 0 10950
mp 1232 10951 2436
mp 246 10952 2436
intro 10953
mp 1232 2436 2436
intro 10955
intro 10956
mp 1540 2436 10957
intro 10958
dne 10959
mp 1232 10954 10960
intro 10961
mp 324 2436 2436
intro 10963
intro 10964
mp 1540 2436 10965
intro 10966
dne 10967
mp 324 10962 10968
intro 10969
mp 1541 2436 2436
intro 10971
intro 10972
mp 1543 2436 10973
intro 10974
dne 10975
mp 1541 10970 10976
intro 10977
mp 1543 2436 10847
intro 10979
dne 10980
mp 246 10978 10981
intro 10982
mp 1544 10983 2436
mp 10871 2436 10984
intro 10985
gen 10986
mp 1546 2436 10987
intro 10988
dne 10989
mp 983 2436 10990
intro 10991
gen 10992
mp 1549 2436 10993
intro 10994
dne 10995
intro 10996
gen 10997
mp 1552 10870 10998
intro 10999
= 8 5760
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 958 11005
imp 11006 89
imp 11007 89
imp 736 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
spec 11011 1 2436
= 5107 0
imp 11015 89
spec 991 1 2436
spec 990 5107 11017
mp 7596 11018 2436
= 6 0
nz 5
law 11021
subst 5111 5107 3196 5110 5127
subst 5106 3196 5107 11023 5129
subst 5106 5107 0 2436 11024
mp 11020 11022 11025
intro 11026
mp 11016 11019 11027
mp 1527 5944 11028
intro 11029
mp 1530 7700 11030
intro 11031
mp 1533 11014 11032
intro 11033
intro 11034
mp 7596 11035 7711
intro 11036
mp 958 11037 7716
intro 11038
mp 7599 11039 2436
mp 11013 2436 11040
intro 11041
gen 11042
mp 7601 7637 11043
intro 11044
dne 11045
intro 11046
gen 11047
gen 11048
mp 1539 11000 11049
intro 11050
imp 7672 89
all 11052
spec 1395 17 2436
* 142 1
= 11055 17
imp 11056 89
all 11057
imp 11058 89
= 11055 5
imp 11060 89
all 11061
imp 11062 89
* 469 1
= 11064 17
imp 11065 89
all 11066
imp 11067 89
= 11064 5
imp 11069 89
all 11070
imp 11071 89
imp 982 11072
imp 11068 11073
* 613 1
= 11075 17
imp 11076 89
all 11077
imp 11078 89
= 11075 5
imp 11080 89
all 11081
imp 11082 89
imp 982 11083
imp 11079 11084
all 11085
spec 1012 127 2436
spec 11086 1 11087
spec 11074 5 11088
= 231 469
imp 11090 89
all 11091
imp 11092 89
imp 7424 1217
all 11094
all 11095
imp 11096 8018
imp 11097 89
imp 11098 89
imp 1201 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 11072
imp 11093 11108
spec 1399 127 2436
spec 11109 1 11110
mp 464 11111 2436
mp 7672 11112 2436
mp 11063 11089 11113
imp 11096 7443
imp 11115 89
imp 11116 89
imp 1201 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 7673
imp 7461 1217
all 11127
all 11128
imp 11129 7480
imp 11130 89
imp 11131 89
imp 1201 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11107 982
imp 11140 11141
all 11142
imp 8598 1217
all 11144
all 11145
imp 11146 8617
imp 11147 89
imp 11148 89
imp 1201 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 1510
all 11158
all 11159
imp 7362 11160
spec 1515 127 2436
spec 11161 17 11162
mp 147 11163 2436
spec 11143 1 11164
spec 11126 5 11165
mp 7672 11166 2436
mp 1427 11167 2436
mp 388 11114 11168
mp 11059 2436 11169
intro 11170
gen 11171
mp 11053 11054 11172
intro 11173
dne 11174
intro 11175
gen 11176
intro 11177
intro 11178
gen 11179
gen 11180
mp 1522 11051 11181
intro 11182
imp 8954 1217
all 11184
all 11185
imp 11186 8975
imp 11187 89
imp 11188 89
imp 1201 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 9039 1217
all 11198
all 11199
imp 11200 9060
imp 11201 89
imp 11202 89
imp 1201 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 11063
+ 8594 613
= 184 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 1217
all 11218
all 11219
+ 824 142
s 11221
* 11222 5
s 11223
= 766 11224
imp 11225 89
all 11226
imp 11227 89
* 1 11224
+ 11229 127
= 17 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11228 11235
imp 11236 89
imp 11237 89
imp 11220 11238
imp 11239 89
imp 11240 89
imp 1201 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 11072
all 11250
imp 11096 8999
imp 11252 89
imp 11253 89
imp 1201 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11129 10098
imp 11263 89
imp 11264 89
imp 1201 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
+ 8635 613
= 184 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 1217
all 11279
all 11280
+ 7457 142
s 11282
* 11283 5
s 11284
= 766 11285
imp 11286 89
all 11287
imp 11288 89
* 1 11285
+ 11290 127
= 17 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11289 11296
imp 11297 89
imp 11298 89
imp 11281 11299
imp 11300 89
imp 11301 89
imp 1201 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 1008
all 11311
all 11312
imp 11273 11313
spec 1474 142 2436
spec 11314 17 11315
mp 11262 11316 2436
spec 11251 1 11317
spec 11212 5 11318
imp 612 1217
all 11320
all 11321
imp 11322 5964
imp 11323 89
imp 11324 89
imp 1201 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
subst 11333 127 143 9162 2436
mp 11197 11319 11334
mp 362 2436 11335
intro 11336
gen 11337
mp 146 2436 11338
intro 11339
dne 11340
intro 11341
intro 11342
gen 11343
gen 11344
intro 11345
gen 11346
gen 11347
mp 1516 11183 11348
intro 11349
+ 791 874
= 184 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 1217
all 11356
all 11357
+ 613 662
s 11359
* 11360 5
s 11361
= 766 11362
imp 11363 89
all 11364
imp 11365 89
* 1 11362
+ 11367 127
= 17 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
imp 11375 89
imp 11358 11376
imp 11377 89
imp 11378 89
imp 1201 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 1008
all 11388
imp 1471 11389
all 11390
imp 9227 1217
all 11392
all 11393
imp 11394 9248
imp 11395 89
imp 11396 89
imp 1201 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 982
all 11406
ind 1471
imp 6706 1008
spec 1402 5 2436
spec 11409 1 11410
imp 1482 9280
imp 11412 89
imp 11413 89
imp 1201 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 7672 6706
imp 11422 11423
imp 11107 119
imp 11125 11425
all 11426
spec 1431 17 2436
spec 11427 5 11428
spec 11424 1 11429
mp 1427 11430 2436
imp 11322 1674
imp 11432 89
imp 11433 89
imp 1201 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
subst 11442 5115 17 6486 2436
mp 1294 11431 11443
mp 119 11411 11444
intro 11445
gen 11446
mp 11407 11408 11447
+ 824 620
= 184 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 1217
all 11454
all 11455
+ 620 469
s 11457
* 11458 5
s 11459
= 766 11460
imp 11461 89
all 11462
imp 11463 89
* 1 11460
+ 11465 127
= 17 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11464 11471
imp 11472 89
imp 11473 89
imp 11456 11474
imp 11475 89
imp 11476 89
imp 1201 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
s 148
* 11486 1
= 5 11487
imp 11488 89
imp 11485 11489
imp 11490 89
imp 11491 89
all 11492
s 1433
= 184 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 1217
all 11499
all 11500
s 1442
* 11502 5
s 11503
= 766 11504
imp 11505 89
all 11506
imp 11507 89
* 1 11504
+ 11509 127
= 17 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 11508 11515
imp 11516 89
imp 11517 89
imp 11501 11518
imp 11519 89
imp 11520 89
imp 1201 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
s 11449
= 184 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 1217
all 11535
all 11536
s 11458
* 11538 5
s 11539
= 766 11540
imp 11541 89
all 11542
imp 11543 89
* 1 11540
+ 11545 127
= 17 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11544 11551
imp 11552 89
imp 11553 89
imp 11537 11554
imp 11555 89
imp 11556 89
imp 1201 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
+ 7457 791
= 184 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 1217
all 11571
all 11572
* 11494 5
s 11574
= 766 11575
imp 11576 89
all 11577
imp 11578 89
* 1 11575
+ 11580 127
= 17 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11579 11586
imp 11587 89
imp 11588 89
imp 11573 11589
imp 11590 89
imp 11591 89
imp 1201 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
+ 469 127
s 11601
* 11602 1
= 5 11603
imp 11604 89
imp 11600 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11565 11610
spec 1304 150 2436
spec 11611 1 11612
+ 127 6
s 150
+ 142 183
= 11616 1
+ 5 127
+ 51 11618
= 1 11486
= 11486 1
+ 11618 51
+ 17 142
+ 11623 51
= 11624 1
+ 5 6425
spec 5047 127 5053
+ 5 5760
+ 17 8708
= 11629 25
refl 11628
law 11631
subst 11630 5760 6425 8714 11632
+ 11623 1
+ 17 143
= 11634 11635
spec 5162 127 5163
spec 11636 51 11637
subst 11625 11628 11626 11633 11638
subst 11625 11626 11619 11627 11639
s 11618
= 1 11624
+ 11618 0
s 11643
+ 11623 0
s 11645
= 11646 208
add0 11618
law 11648
refl 11644
law 11650
subst 11647 11643 11618 11649 11651
addS 11618 0
law 11653
subst 11625 11644 11641 11652 11654
refl 11622
law 11656
subst 11642 11622 11641 11655 11657
= 11486 208
spec 8712 5 8713
refl 11615
law 11661
subst 11659 150 11618 11660 11662
subst 11621 11641 11622 11658 11663
subst 11621 11622 11619 11640 11664
subst 11620 11615 11619 11665 11662
+ 127 3196
+ 142 5034
= 11668 1
+ 51 150
+ 51 148
= 11671 231
refl 11670
law 11673
subst 11672 150 11618 11660 11674
spec 8720 5 8726
subst 11669 11670 11619 11675 11676
= 11616 143
refl 11614
law 11679
subst 11678 6 3196 5129 11680
subst 11617 11667 11619 11677 11681
subst 11617 11619 11615 11666 11682
subst 11442 11614 11615 11683 2436
mp 11529 11613 11684
subst 278 5 11487 2436 6518
* 1 11486
* 5 11602
= 11688 1
* 1 142
+ 5218 11690
+ 1 11691
* 11602 5
= 1 11693
= 11693 1
+ 51 11623
* 11696 1
+ 127 469
+ 51 11698
* 11699 5
= 11700 1
* 11623 1
+ 55 11702
* 11698 5
+ 232 11704
= 11705 1
+ 1 11702
+ 5 11704
= 11708 8
= 11704 1
+ 70 11055
* 469 5
+ 163 11712
= 11713 1
+ 5218 11055
* 5 127
+ 11716 11712
+ 11716 1
= 11717 11718
* 1 469
= 11064 11720
spec 66 142 2436
spec 11721 1 11722
refl 11715
law 11724
subst 11719 11055 11690 11723 11725
+ 1 11712
= 11713 11727
* 1 127
= 358 11729
spec 66 17 2436
spec 11730 1 11731
refl 11711
law 11733
subst 11728 70 5218 11732 11734
subst 11714 11715 11691 11726 11735
* 11698 1
+ 358 11064
= 11737 11738
+ 142 5
* 11740 1
+ 11055 59
= 11741 11742
all 11743
spec 80 17 2436
spec 11744 142 11745
spec 11739 1 11746
subst 11710 11711 11691 11736 11747
refl 11707
law 11749
subst 11709 11702 11691 11748 11750
+ 1 11704
= 11705 11752
spec 56 1 2436
refl 11703
law 11755
subst 11753 55 1 11754 11756
subst 11706 11707 11692 11751 11757
* 11699 1
+ 55 11737
= 11759 11760
spec 3326 11623 3327
spec 11761 1 11762
subst 11701 11703 11692 11758 11763
= 11693 64
= 11602 1
+ 11698 51
= 11767 1
+ 17 8740
spec 5771 142 5777
+ 127 9626
= 11771 128
refl 11629
law 11773
subst 11772 8708 8740 9632 11774
+ 11698 1
+ 127 7358
= 11776 11777
+ 11740 1
= 11779 5772
all 11780
spec 23 17 2436
spec 11781 142 11782
spec 11778 51 11783
subst 11768 11629 11769 11775 11784
subst 11768 11769 11696 11770 11785
s 11623
= 1 11767
+ 11698 0
s 11789
= 11790 208
add0 11623
law 11792
refl 11646
law 11794
subst 11791 11645 11623 11793 11795
addS 11623 0
law 11797
subst 11768 11646 11787 11796 11798
refl 11624
law 11800
subst 11788 11624 11787 11799 11801
= 11602 208
spec 9630 17 9631
refl 11486
law 11805
subst 11803 148 11623 11804 11806
subst 11766 11787 11624 11802 11807
subst 11766 11624 11696 11786 11808
refl 11487
law 11810
subst 11765 11486 11696 11809 11811
subst 11695 11697 11692 11764 11812
subst 11694 11487 11692 11813 11811
* 1 11696
* 5 11699
= 11816 1
* 1 11623
+ 52 11818
* 5 51
* 5 11698
+ 11820 11821
= 11822 1
+ 1 11818
+ 5 11821
= 11825 8
* 5 128
+ 11716 59
= 11827 11828
spec 74 1 2436
spec 73 17 11830
spec 11829 142 11831
refl 11824
law 11833
subst 11826 11818 11691 11832 11834
+ 1 11821
= 11822 11836
spec 53 1 2436
refl 11819
law 11839
subst 11837 52 1 11838 11840
subst 11823 11824 11692 11835 11841
* 5 231
+ 11820 59
= 11843 11844
spec 73 51 11830
spec 11845 11623 11846
subst 11817 11819 11692 11842 11847
= 11688 59
refl 11687
law 11850
subst 11849 11486 11696 11809 11851
subst 11689 11815 11692 11848 11852
subst 11689 11692 11487 11814 11853
= 11064 69
imp 11855 89
all 11856
imp 11857 89
imp 11068 11858
= 11075 69
imp 11860 89
all 11861
imp 11862 89
imp 11079 11863
all 11864
spec 369 127 2436
spec 11865 1 11866
spec 11859 11486 11867
imp 11600 11072
spec 11869 1 2436
mp 11485 11870 2436
mp 11063 11868 11871
subst 11072 11687 11487 11854 11872
subst 11072 11487 5 11686 11873
intro 11874
mp 11488 2436 2436
intro 11876
intro 11877
mp 11490 2436 11878
intro 11879
dne 11880
mp 11488 11875 11881
intro 11882
mp 11485 2436 2436
intro 11884
intro 11885
mp 11490 2436 11886
intro 11887
dne 11888
mp 11485 11883 11889
intro 11890
mp 11491 11891 2436
mp 11059 2436 11892
intro 11893
gen 11894
mp 11493 11685 11895
intro 11896
dne 11897
intro 11898
gen 11899
intro 11900
gen 11901
mp 11391 11448 11902
intro 11903
gen 11904
gen 11905
mp 1475 11350 11906
intro 11907
imp 1613 1217
all 11909
all 11910
imp 11911 6786
imp 11912 89
imp 11913 89
imp 1201 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11911 1633
imp 11923 89
imp 11924 89
imp 1201 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 119
imp 11922 11934
all 11935
all 11936
imp 1431 11937
all 11938
imp 1220 7762
imp 11940 89
imp 11941 89
imp 1201 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 1244 119
imp 11950 11951
all 11952
all 11953
ind 1431
spec 1245 1 2436
mp 1244 11956 2436
subst 952 1 51 11957 7616
spec 1245 5 2436
mp 11950 11959 2436
subst 6706 51 1 11958 11960
intro 11961
intro 11962
gen 11963
gen 11964
mp 11954 11955 11965
= 17 408
imp 11967 89
imp 7672 11968
imp 11969 89
imp 11970 89
all 11971
imp 6829 1217
all 11973
all 11974
imp 11975 8203
imp 11976 89
imp 11977 89
imp 1201 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
= 5 672
imp 11987 89
imp 11107 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11986 11993
spec 1304 17 2436
spec 11994 5 11995
mp 11922 11996 2436
= 17 672
imp 11998 89
imp 11107 11999
imp 12000 89
imp 12001 89
all 12002
imp 11975 6848
imp 12004 89
imp 12005 89
imp 1201 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 6916 1217
all 12015
all 12016
imp 12017 7880
imp 12018 89
imp 12019 89
imp 1201 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
* 664 1
= 5 12029
imp 12030 89
imp 11273 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12028 12036
spec 1304 127 2436
spec 12037 5 12038
mp 12014 12039 2436
= 10302 1
mp 11998 2436 2436
intro 12042
intro 12043
mp 12000 2436 12044
intro 12045
dne 12046
subst 1571 17 672 12047 8408
= 10302 12029
imp 11129 10147
imp 12050 89
imp 12051 89
imp 1201 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 11273 6706
imp 12060 12061
imp 11146 10173
imp 12063 89
imp 12064 89
imp 1201 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 119
imp 11157 12074
all 12075
spec 12076 5 2436
spec 12062 1 12077
= 127 669
imp 12079 89
imp 11125 12080
mp 11125 2436 2436
intro 12082
intro 12083
mp 12081 2436 12084
intro 12085
dne 12086
mp 11125 12078 12087
mp 11107 2436 2436
intro 12089
intro 12090
mp 12000 2436 12091
intro 12092
dne 12093
mp 11107 12088 12094
refl 669
law 12096
subst 12049 5 1 12095 12097
subst 12041 672 17 12048 12098
mp 12079 2436 2436
intro 12100
intro 12101
mp 12081 2436 12102
intro 12103
dne 12104
subst 10126 669 17 12099 12105
mp 10125 2436 12106
intro 12107
gen 12108
mp 12003 12040 12109
intro 12110
dne 12111
mp 37 2436 12112
intro 12113
gen 12114
mp 11972 11997 12115
intro 12116
dne 12117
intro 12118
intro 12119
gen 12120
gen 12121
intro 12122
gen 12123
mp 11939 11966 12124
mp 1432 11908 12125
intro 12126
spec 92 5 2436
subst 1008 5 1 2436 12128
intro 12129
gen 12130
gen 12131
mp 1403 12127 12132
intro 12133
mp 345 8252 2436
= 17 58
imp 12136 89
imp 1319 12137
imp 12138 89
imp 12139 89
all 12140
imp 1851 1217
all 12142
all 12143
imp 12144 8384
imp 12145 89
imp 12146 89
imp 1201 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
spec 1304 1 2436
spec 1303 5 12156
subst 11333 17 208 2436 2436
mp 12155 12157 12158
= 11055 127
imp 12160 89
all 12161
imp 12162 89
spec 12161 1 2436
* 142 5
= 12165 1
subst 1571 17 58 2436 8408
= 12165 64
refl 358
law 12169
subst 12168 127 6 2436 12170
subst 12166 58 17 12167 12171
mp 359 12164 12172
intro 12173
intro 12174
mp 12136 2436 2436
intro 12176
intro 12177
mp 12138 2436 12178
intro 12179
dne 12180
mp 12136 12175 12181
intro 12182
mp 1319 2436 2436
intro 12184
intro 12185
mp 12138 2436 12186
intro 12187
dne 12188
mp 1319 12183 12189
intro 12190
mp 12139 12191 2436
mp 12163 2436 12192
intro 12193
gen 12194
mp 12141 12159 12195
intro 12196
dne 12197
mp 362 2436 12198
intro 12199
gen 12200
mp 8251 12135 12201
intro 12202
dne 12203
intro 12204
intro 12205
gen 12206
gen 12207
mp 1400 12134 12208
intro 12209
imp 1260 89
all 12211
imp 12212 89
imp 1395 12213
all 12214
imp 1244 89
all 12216
imp 12217 89
ind 1395
spec 12216 51 2436
mp 1362 12220 2436
intro 12221
mp 12218 12219 12222
imp 11933 89
all 12224
imp 12225 89
spec 12224 58 2436
* 664 127
s 12228
+ 12229 1
= 12230 1619
imp 12231 89
all 12232
imp 12233 89
+ 1624 12228
= 17 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12234 12240
imp 12241 89
imp 12242 89
imp 11911 12243
imp 12244 89
imp 12245 89
imp 1201 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 1294 12254
spec 1391 5 2436
spec 12255 1 12256
mp 1319 12257 2436
mp 1389 12227 12258
intro 12259
mp 12226 2436 12260
intro 12261
gen 12262
mp 1394 2436 12263
intro 12264
dne 12265
intro 12266
gen 12267
mp 12215 12223 12268
mp 1396 12210 12269
intro 12270
* 664 142
s 12272
+ 12273 1
= 12274 1619
imp 12275 89
all 12276
imp 12277 89
+ 1624 12272
= 17 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12278 12284
imp 12285 89
imp 12286 89
imp 11911 12287
imp 12288 89
imp 12289 89
imp 1201 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
* 874 469
s 12299
+ 12300 1
= 12301 6834
imp 12302 89
all 12303
imp 12304 89
+ 6839 12299
= 17 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
imp 12313 89
imp 11975 12314
imp 12315 89
imp 12316 89
imp 1201 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
= 7 486
imp 12326 89
all 12327
imp 12328 89
* 1 486
+ 12330 5
= 613 12331
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 12329 12336
imp 12337 89
imp 12338 265
imp 6829 12339
all 12340
all 12341
imp 12342 89
imp 12313 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 629 265
imp 6916 12351
all 12352
all 12353
imp 12354 89
imp 7879 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
* 403 17
= 824 793
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 790 12369
imp 12370 89
imp 12371 265
imp 784 12372
all 12373
all 12374
imp 12375 89
imp 780 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
all 12384
all 12385
spec 816 5 2436
spec 12386 1 12387
spec 814 403 12388
spec 12363 12364 12389
* 1609 613
s 12391
+ 12392 1
= 12393 6922
imp 12394 89
all 12395
imp 12396 89
+ 6927 12391
= 17 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12397 12403
imp 12404 89
imp 12405 89
imp 12017 12406
imp 12407 89
imp 12408 89
imp 1201 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 7919 1217
all 12418
all 12419
* 6825 620
s 12421
+ 12422 1
= 12423 7924
imp 12424 89
all 12425
imp 12426 89
+ 7929 12421
= 17 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12427 12433
imp 12434 89
imp 12435 89
imp 12420 12436
imp 12437 89
imp 12438 89
imp 1201 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
= 127 1194
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 1193 12452
imp 12453 89
= 469 1209
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 1208 12459
imp 12460 89
imp 10325 12461
imp 6916 12462
all 12463
all 12464
= 127 12398
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12397 12470
imp 12471 89
imp 12472 89
imp 12465 12473
imp 12474 89
imp 12475 89
imp 12454 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
spec 12445 5 2436
spec 12479 1 2436
= 267 10899
imp 12484 89
all 12485
imp 12486 89
+ 10904 51
= 142 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12487 12493
imp 12494 89
= 231 874
imp 12496 89
all 12497
imp 12498 89
= 231 1609
imp 12500 89
all 12501
imp 12502 89
* 51 142
s 12504
= 7 12505
imp 12506 89
all 12507
imp 12508 89
* 1 12505
+ 12510 5
= 469 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
imp 12518 10895
imp 12503 12519
spec 12341 0 2436
spec 12520 51 12521
spec 340 469 2436
mp 12499 12522 12523
mp 12495 12524 2436
mp 1201 2436 12525
= 5 620
imp 12527 89
* 287 469
s 12529
= 1204 12530
imp 12531 89
all 12532
imp 12533 89
* 1 12530
+ 12535 1202
= 613 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12534 12541
imp 12542 89
+ 287 1
= 12544 6825
imp 12545 89
all 12546
imp 12547 89
= 915 6912
imp 12549 89
all 12550
imp 12551 89
* 914 613
s 12553
= 7 12554
imp 12555 89
all 12556
imp 12557 89
* 1 12554
+ 12559 5
= 620 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12558 12565
imp 12566 89
* 914 142
s 12568
= 7 12569
imp 12570 89
all 12571
imp 12572 89
* 1 12569
+ 12574 5
= 469 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12573 12580
imp 12581 89
imp 12567 12582
imp 12552 12583
imp 800 12338
imp 7919 12585
all 12586
spec 12587 6 2436
spec 12584 58 12588
= 915 6
imp 12590 89
all 12591
imp 12592 89
imp 5275 12593
spec 190 6 2436
spec 12594 620 12595
mp 1479 12596 2436
mp 12548 12589 12597
= 766 824
imp 12599 89
all 12600
imp 12601 89
* 403 613
s 12603
= 7 12604
imp 12605 89
all 12606
imp 12607 89
* 1 12604
+ 12609 5
= 620 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12608 12615
imp 12616 89
+ 1660 1
= 12618 12554
imp 12619 89
all 12620
imp 12621 89
+ 12559 1659
= 620 12623
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 12622 12628
imp 12629 89
imp 12617 12630
imp 12602 12631
* 287 620
s 12633
= 1204 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 1202
= 791 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
imp 800 12647
imp 7461 12648
all 12649
spec 12650 5 2436
spec 12632 1 12651
mp 1479 12652 2436
all 12587
s 8594
= 184 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 834
all 12660
all 12661
= 766 6912
imp 12663 89
all 12664
imp 12665 89
imp 725 12617
imp 12666 12667
imp 12662 12668
s 8635
= 184 12670
imp 12671 89
all 12672
imp 12673 89
* 183 824
s 12675
= 7 12676
imp 12677 89
all 12678
imp 12679 89
* 1 12676
+ 12681 5
= 7457 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12680 12687
imp 12688 89
imp 12689 800
imp 12674 12690
all 12691
all 12692
imp 12338 800
imp 7919 12694
imp 12693 12695
all 12696
* 183 7457
s 12698
= 7 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 5
= 8594 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
imp 12712 833
imp 612 12713
all 12714
all 12715
imp 629 833
imp 841 12717
imp 12716 12718
all 12719
all 12720
* 183 8594
s 12722
= 7 12723
imp 12724 89
all 12725
imp 12726 89
* 1 12723
+ 12728 5
= 8635 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 12727 12734
imp 12735 89
= 7457 622
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 619 12741
imp 12742 89
imp 12736 12743
imp 612 12744
all 12745
all 12746
= 791 744
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 742 12752
imp 12753 89
imp 12754 12689
imp 841 12755
imp 12747 12756
all 12757
all 12758
all 12759
* 183 8635
s 12761
= 7 12762
imp 12763 89
all 12764
imp 12765 89
v n13
* 1 12762
+ 12768 5
= 12767 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12766 12774
imp 12775 89
imp 12776 629
imp 612 12777
all 12778
all 12779
imp 848 12712
imp 841 12781
imp 12780 12782
all 12783
all 12784
all 12785
all 12786
v n14
= 12788 826
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 823 12793
imp 12794 89
imp 12795 629
imp 612 12796
all 12797
all 12798
= 8635 622
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 619 12804
imp 12805 89
imp 848 12806
imp 841 12807
imp 12799 12808
all 12809
all 12810
all 12811
all 12812
all 12813
spec 857 469 2436
spec 12814 142 12815
spec 12787 127 12816
spec 12760 17 12817
spec 12721 1609 12818
spec 12697 5 12819
spec 12669 1 12820
mp 12654 12821 2436
mp 6829 12822 2436
mp 265 12823 2436
mp 12338 12653 12824
mp 12543 12598 12825
intro 12826
= 25 791
imp 12828 89
all 12829
imp 12830 89
imp 6706 89
imp 12832 5275
imp 136 12833
spec 225 5 2436
spec 12834 620 12835
spec 8034 620 8035
mp 6829 12837 2436
mp 12831 12836 12838
mp 12528 12839 2436
mp 1479 12827 12840
mp 1216 2436 12841
intro 12842
* 6 17
s 12844
+ 12845 1
* 285 142
s 12847
= 12846 12848
imp 12849 89
all 12850
imp 12851 89
* 1 12848
+ 12853 12844
= 469 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12852 12859
imp 12860 89
subst 278 5 620 2436 6518
+ 8603 1
s 6912
* 12864 142
s 12865
= 12863 12866
imp 12867 89
all 12868
imp 12869 89
* 1 12866
+ 12871 8602
= 469 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 12870 12877
imp 12878 89
* 6825 127
s 12880
= 7 12881
imp 12882 89
all 12883
imp 12884 89
* 1 12881
+ 12886 5
= 142 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12885 12892
imp 12893 89
= 7394 12881
imp 12895 89
all 12896
imp 12897 89
+ 12886 620
= 142 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12898 12904
imp 12905 89
+ 6825 1
* 6912 142
s 12908
= 12907 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 791
= 469 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
= 7 12909
imp 12923 89
all 12924
imp 12925 89
+ 12914 5
= 469 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
= 620 1
imp 12934 12935
imp 12922 12936
* 7915 469
s 12938
= 184 12939
imp 12940 89
all 12941
imp 12942 89
* 1 12939
+ 12944 17
= 613 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
= 7 12939
imp 12953 89
all 12954
imp 12955 89
+ 12944 5
= 613 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 119
imp 12952 12965
all 12966
= 184 12604
imp 12968 89
all 12969
imp 12970 89
+ 12609 17
= 620 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12971 12977
imp 12978 89
imp 12617 119
imp 12979 12980
all 12981
all 12982
= 791 563
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 561 12988
imp 12989 89
= 791 718
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 717 12995
imp 12996 89
imp 12997 119
imp 12990 12998
all 12999
all 13000
all 13001
spec 731 127 2436
spec 13002 17 13003
spec 12983 620 13004
spec 12967 613 13005
spec 12937 1 13006
* 6825 469
s 13008
= 7394 13009
imp 13010 89
all 13011
imp 13012 89
* 1 13009
+ 13014 620
= 613 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13013 13020
imp 13021 89
= 12907 6825
imp 13023 89
all 13024
imp 13025 89
+ 6912 1
= 13027 6912
imp 13028 89
all 13029
imp 13030 89
* 6912 613
s 13032
= 7 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 5
= 620 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
imp 13046 12934
imp 13031 13047
spec 12587 620 2436
spec 13048 613 13049
spec 107 1609 2436
mp 13026 13050 13051
mp 13022 13052 2436
mp 12906 13007 13053
= 184 526
imp 13055 89
all 13056
imp 13057 89
* 1 526
+ 13059 17
= 469 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 13058 13065
imp 13066 89
subst 13067 5 620 2436 2436
mp 12894 13054 13068
subst 12879 613 1 13069 2436
subst 12861 620 5 12862 13070
mp 1216 2436 13071
intro 13072
mp 12528 12843 13073
intro 13074
dne 13075
intro 13076
intro 13077
gen 13078
gen 13079
mp 11975 2436 13080
mp 12313 13081 2436
intro 13082
mp 12316 12526 13083
intro 13084
mp 12319 12483 13085
intro 13086
mp 12481 12482 13087
intro 13088
intro 13089
mp 12342 2436 2436
intro 13091
intro 13092
mp 12344 2436 13093
intro 13094
dne 13095
mp 12342 13090 13096
intro 13097
mp 12313 2436 2436
intro 13099
intro 13100
mp 12344 2436 13101
intro 13102
dne 13103
mp 12313 13098 13104
intro 13105
mp 12345 13106 2436
mp 12447 2436 13107
intro 13108
gen 13109
mp 12347 2436 13110
intro 13111
dne 13112
mp 12417 2436 13113
intro 13114
gen 13115
mp 12350 12390 13116
intro 13117
dne 13118
intro 13119
mp 780 2436 2436
intro 13121
intro 13122
mp 1309 2436 13123
intro 13124
dne 13125
mp 780 13120 13126
intro 13127
mp 1308 2436 2436
intro 13129
intro 13130
mp 1309 2436 13131
intro 13132
dne 13133
mp 1308 13128 13134
intro 13135
mp 1310 2436 2436
intro 13137
intro 13138
mp 1312 2436 13139
intro 13140
dne 13141
mp 1310 13136 13142
intro 13143
mp 1201 2436 2436
intro 13145
intro 13146
mp 1312 2436 13147
intro 13148
dne 13149
mp 1201 13144 13150
intro 13151
mp 1313 13152 2436
mp 12325 2436 13153
intro 13154
gen 13155
mp 1315 2436 13156
intro 13157
dne 13158
mp 12298 2436 13159
intro 13160
gen 13161
mp 1318 2436 13162
intro 13163
dne 13164
intro 13165
gen 13166
gen 13167
mp 1392 12271 13168
intro 13169
= 51 1194
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 1193 13175
imp 13176 89
= 51 258
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 256 13182
imp 13183 89
= 51 1209
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 1208 13189
imp 13190 89
imp 13184 13191
imp 250 13192
all 13193
all 13194
imp 13177 89
imp 13195 13196
imp 13197 89
imp 13198 89
imp 13177 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
spec 1360 51 2436
s 1020
= 267 13206
imp 13207 89
all 13208
imp 13209 89
* 1 13206
+ 13211 51
= 51 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13210 13217
imp 13218 89
* 183 51
s 13220
= 7 13221
imp 13222 89
all 13223
imp 13224 89
* 1 13221
+ 13226 5
= 51 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 13225 13232
imp 13233 89
* 287 51
s 13235
= 1204 13236
imp 13237 89
all 13238
imp 13239 89
* 1 13236
+ 13241 1202
= 51 13242
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 13240 13247
imp 13248 89
imp 13234 13249
imp 250 13250
all 13251
all 13252
imp 13219 89
imp 13253 13254
imp 13255 89
imp 13256 89
imp 13219 13257
imp 13258 89
spec 13202 51 2436
= 3348 13206
spec 13208 0 2436
= 1 13206
= 13206 1
= 13206 208
refl 13206
law 13266
subst 13265 1020 51 3290 13267
subst 13264 266 3184 3264 13268
subst 13263 13206 3184 13269 13267
subst 3351 3184 13206 13270 3360
mp 13261 13262 13271
intro 13272
mp 13210 2436 13273
* 0 13206
+ 13275 51
= 51 13276
spec 13214 0 2436
= 1 13276
= 13276 1
= 13276 3369
= 13275 1
* 0 3184
spec 49 3184 2436
= 13275 48
refl 13275
law 13286
subst 13285 13206 3184 13269 13287
subst 13282 13283 0 13284 13288
refl 13276
law 13290
subst 13281 13275 0 13289 13291
subst 13280 7620 51 7629 13292
subst 13279 13276 51 13293 13291
mp 13277 13278 13294
intro 13295
mp 13216 13274 13296
intro 13297
mp 13219 2436 13298
= 184 17
imp 13300 89
all 13301
imp 13302 89
spec 196 5 2436
= 766 0
imp 13305 89
all 13306
imp 13307 89
imp 112 5275
imp 13308 13309
spec 10572 0 10573
spec 13310 5 13311
mp 250 13312 2436
mp 8258 13313 8263
mp 13303 13304 13314
intro 13315
dne 13316
intro 13317
intro 13318
gen 13319
gen 13320
mp 13253 2436 13321
mp 13219 13322 13298
intro 13323
mp 13256 13299 13324
intro 13325
mp 13259 13260 13326
intro 13327
mp 13204 13205 13328
intro 13329
mp 1362 13170 13330
intro 13331
= 11055 9348
imp 13333 89
all 13334
= 11064 127
imp 13336 89
all 13337
imp 13338 89
+ 9604 1
= 13340 142
imp 13341 89
all 13342
imp 13343 89
subst 1571 17 0 2436 8408
spec 102 142 2436
subst 11083 0 17 13345 13346
intro 13347
= 128 0
imp 13349 89
all 13350
imp 13351 89
spec 1340 17 2436
+ 9613 1
+ 0 142
= 13354 13355
imp 13356 89
all 13357
imp 13358 89
+ 0 5
= 11779 13360
imp 13361 89
all 13362
imp 13363 89
= 143 0
imp 13365 89
all 13366
imp 13367 89
imp 13364 13368
= 9639 18
imp 13370 89
all 13371
imp 13372 89
imp 13373 8634
all 13374
spec 181 17 2436
spec 13375 0 13376
spec 13369 127 13377
= 13340 13355
imp 13379 89
all 13380
imp 13381 89
= 13354 9604
imp 13383 89
all 13384
imp 13385 89
= 9636 9615
imp 13387 89
all 13388
imp 13389 89
+ 9615 1
= 13391 5
imp 13392 89
all 13393
imp 13394 89
= 9636 5
imp 13396 89
all 13397
imp 13398 89
imp 13395 13399
imp 13390 13400
+ 0 127
+ 469 613
+ 13403 1
= 13404 17
imp 13405 89
all 13406
imp 13407 89
= 13404 5
imp 13409 89
all 13410
imp 13411 89
imp 123 13412
imp 13408 13413
all 13414
+ 17 127
spec 140 13416 2436
spec 13415 9348 13417
spec 13401 13402 13418
= 13416 9348
= 9613 1
imp 13421 13399
spec 125 13416 2436
spec 13422 9348 13423
= 1 9604
spec 8712 17 8713
refl 9348
law 13427
subst 13425 9348 13416 13426 13428
mp 13420 13424 13429
mp 13386 13419 13430
= 143 13355
imp 13432 89
all 13433
imp 13434 89
= 13391 469
imp 13436 89
all 13437
imp 13438 89
imp 7362 13395
imp 13439 13440
+ 1724 1
= 13442 17
imp 13443 89
all 13444
imp 13445 89
= 13442 5
imp 13447 89
all 13448
imp 13449 89
imp 123 13450
imp 13446 13451
all 13452
spec 140 9348 2436
spec 13453 127 13454
spec 13441 13402 13455
mp 13344 13456 2436
= 127 13402
imp 10126 7362
spec 125 127 2436
spec 13459 13402 13460
= 1 13355
spec 3 127 2436
refl 13402
law 13464
subst 13462 13402 127 13463 13465
mp 13458 13461 13466
mp 13435 13457 13467
mp 13382 13431 13468
mp 13359 13378 13469
mp 13352 13353 13470
mp 10871 13348 13471
intro 13472
+ 11712 1
= 13474 142
imp 13475 89
all 13476
imp 13477 89
= 13340 11712
imp 13479 89
all 13480
imp 13481 89
* 613 17
= 13391 13483
imp 13484 89
all 13485
imp 13486 89
+ 13483 1
= 13488 5
imp 13489 89
all 13490
imp 13491 89
imp 13492 13395
imp 13487 13493
spec 13453 11055 13454
spec 13494 127 13495
= 9348 11055
= 9604 1
imp 13498 13395
spec 125 9348 2436
spec 13499 11055 13500
= 1 11712
refl 11055
law 13503
subst 13502 11055 9348 2436 13504
mp 13497 13501 13505
mp 13482 13496 13506
* 469 17
+ 13508 1
= 13509 142
imp 13510 89
all 13511
imp 13512 89
= 13474 13508
imp 13514 89
all 13515
imp 13516 89
* 613 127
= 13488 13518
imp 13519 89
all 13520
imp 13521 89
+ 13518 1
= 13523 5
imp 13524 89
all 13525
imp 13526 89
imp 13527 13492
imp 13522 13528
* 620 127
+ 13530 1
= 13531 17
imp 13532 89
all 13533
imp 13534 89
= 13531 5
imp 13536 89
all 13537
imp 13538 89
imp 123 13539
imp 13535 13540
all 13541
spec 140 11055 2436
spec 13542 12165 13543
spec 13529 127 13544
= 7358 469
imp 13546 89
all 13547
imp 13548 89
= 8114 613
imp 13550 89
all 13551
imp 13552 89
* 613 5
= 13488 13554
imp 13555 89
all 13556
imp 13557 89
imp 123 13558
imp 13553 13559
= 10550 620
imp 13561 89
all 13562
imp 13563 89
* 620 17
+ 13565 1
* 620 5
= 13566 13567
imp 13568 89
all 13569
imp 13570 89
imp 123 13571
imp 13564 13572
all 13573
= 10559 127
imp 13575 89
all 13576
imp 13577 89
* 791 17
+ 13579 1
= 13580 163
imp 13581 89
all 13582
imp 13583 89
imp 123 13584
imp 13578 13585
all 13586
all 13587
spec 172 142 2436
spec 13588 142 13589
spec 13574 1 13590
spec 13560 5 13591
spec 107 142 2436
mp 13549 13592 13593
imp 392 384
spec 221 5 2436
spec 13595 1 13596
mp 215 13597 2436
mp 219 13594 13598
mp 13517 13545 13599
= 12165 127
= 13508 1
imp 13602 13527
spec 125 12165 2436
spec 13603 127 13604
mp 13601 13605 2436
mp 13513 13600 13606
mp 13478 13507 13607
mp 13344 13473 13608
mp 13339 2436 13609
intro 13610
= 11075 142
imp 13612 89
all 13613
imp 13614 89
spec 13613 1 2436
+ 142 11064
= 13617 9604
+ 1 13554
= 13619 8711
= 13554 142
imp 13620 13621
+ 1 13565
= 13623 13
= 13565 5
imp 13624 13625
all 13626
spec 46 11064 2436
spec 13627 127 13628
spec 13622 142 13629
+ 469 13554
= 13631 1
+ 13508 11064
+ 13518 13554
= 13634 1
* 469 25
* 613 150
= 13637 1
= 13637 11075
refl 13636
law 13640
subst 13639 25 5 2436 13641
subst 13638 11712 9604 2436 13642
= 1 13637
* 613 128
+ 13518 11075
= 13645 13646
* 620 8
* 620 1
+ 13567 13649
= 13648 13650
all 13651
spec 74 469 2436
spec 13652 17 13653
spec 13647 1 13654
subst 13644 13636 13633 13655 13641
subst 13635 13636 9604 13643 13656
= 13631 13619
= 1 13518
refl 13508
law 13660
subst 13659 13508 142 2436 13661
refl 13617
law 13663
subst 13658 142 13508 13662 13664
subst 13632 13633 9604 13657 13665
mp 13618 13630 13666
mp 13336 13616 13667
intro 13668
mp 13615 2436 13669
intro 13670
gen 13671
mp 122 2436 13672
intro 13673
dne 13674
mp 13339 2436 13675
intro 13676
mp 215 13611 13677
intro 13678
dne 13679
mp 13339 2436 13680
intro 13681
gen 13682
mp 13335 2436 13683
intro 13684
dne 13685
mp 11059 2436 13686
intro 13687
gen 13688
mp 361 2436 13689
intro 13690
dne 13691
intro 13692
intro 13693
gen 13694
gen 13695
gen 13696
mp 1350 13332 13697
intro 13698
mp 1339 9824 2436
mp 112 13700 7805
intro 13701
gen 13702
mp 1341 13699 13703
intro 13704
= 51 1
imp 13706 89
imp 951 13707
spec 204 51 2436
spec 13708 1 13709
mp 951 13710 5688
subst 952 1 51 2436 7616
mp 13706 13711 13712
intro 13713
spec 1331 1 2436
mp 1330 13715 2436
mp 276 13714 13716
intro 13717
intro 13718
gen 13719
mp 1335 13705 13720
intro 13721
spec 1325 1 2436
spec 1324 51 13723
mp 1330 13724 2436
spec 97 1 2436
mp 97 13725 13726
intro 13727
gen 13728
mp 1332 13722 13729
intro 13730
imp 207 136
imp 1008 13732
spec 991 5 2436
spec 13733 1 13734
mp 982 13735 2436
mp 207 13736 2436
mp 123 6710 13737
spec 990 5 11017
mp 388 13739 2436
mp 984 13740 2436
mp 219 13738 13741
mp 119 2436 13742
intro 13743
subst 278 5 0 2436 6518
subst 119 0 5 13745 2436
intro 13746
= 48 17
imp 13748 89
all 13749
imp 13750 89
spec 977 5 2436
subst 275 1 0 2436 2436
mp 13751 13752 13753
mp 983 13747 13754
subst 952 1 5 13755 7616
mp 119 2436 13756
intro 13757
mp 207 13744 13758
intro 13759
dne 13760
mp 119 2436 13761
intro 13762
subst 6706 0 1 7617 2436
intro 13764
spec 977 1 2436
subst 388 5 0 2436 2436
mp 976 13766 13767
mp 206 13765 13768
mp 119 2436 13769
intro 13770
mp 984 13763 13771
intro 13772
dne 13773
intro 13774
intro 13775
gen 13776
gen 13777
mp 1326 13731 13778
intro 13779
imp 1260 349
all 13781
imp 1321 13782
all 13783
imp 1244 349
all 13785
ind 1321
spec 340 0 2436
subst 349 51 1 11958 13788
intro 13789
gen 13790
mp 13786 13787 13791
= 5 408
imp 13793 89
imp 7672 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 11933 13799
spec 1304 5 2436
spec 13800 1 13801
mp 1260 13802 2436
subst 278 5 1295 2436 6518
= 231 662
imp 13805 89
all 13806
imp 13807 89
= 231 669
imp 13809 89
all 13810
imp 13811 89
imp 349 13812
imp 13808 13813
spec 356 183 2436
spec 13814 1 13815
mp 8270 13816 8272
imp 7672 349
spec 13818 1 2436
mp 1294 13819 2436
mp 349 13817 13820
subst 349 1295 5 13804 13821
intro 13822
mp 1296 2436 2436
intro 13824
intro 13825
mp 1298 2436 13826
intro 13827
dne 13828
mp 1296 13823 13829
intro 13830
mp 1294 2436 2436
intro 13832
intro 13833
mp 1298 2436 13834
intro 13835
dne 13836
mp 1294 13831 13837
intro 13838
mp 1299 13839 2436
mp 345 2436 13840
intro 13841
gen 13842
mp 1301 13803 13843
intro 13844
dne 13845
intro 13846
gen 13847
intro 13848
gen 13849
mp 13784 13792 13850
mp 1322 13780 13851
intro 13852
imp 11972 89
= 127 672
imp 13855 89
imp 11107 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
= 142 12029
imp 13862 89
imp 11273 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
spec 13866 1 2436
= 142 1194
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 1193 13874
imp 13875 89
= 613 1209
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 1208 13881
imp 13882 89
imp 10359 13883
imp 1479 13884
all 13885
all 13886
imp 13887 10395
imp 13888 89
imp 13889 89
imp 13876 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
spec 11105 17 2436
= 267 10405
imp 13897 89
all 13898
imp 13899 89
+ 10410 51
= 127 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13900 13906
imp 13907 89
= 1204 10420
imp 13909 89
all 13910
imp 13911 89
+ 10425 1202
= 469 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13912 13918
imp 13919 89
imp 848 13920
imp 1264 13921
all 13922
all 13923
imp 13924 10317
imp 13925 89
imp 13926 89
imp 13908 13927
imp 13928 89
spec 13893 5 2436
mp 13908 2436 2436
= 12618 10480
imp 13932 89
all 13933
imp 13934 89
+ 10485 1659
= 613 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 10478 13943
imp 10465 13944
= 1204 10514
imp 13946 89
all 13947
imp 13948 89
+ 10519 1202
= 620 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13949 13955
imp 13956 89
imp 629 13957
imp 6916 13958
all 13959
spec 13960 5 2436
spec 13945 1 13961
mp 1613 13962 10578
mp 848 13963 2436
intro 13964
intro 13965
gen 13966
gen 13967
mp 13924 2436 13968
mp 10316 13969 2436
intro 13970
mp 13926 13931 13971
intro 13972
mp 13929 13930 13973
intro 13974
mp 13895 13896 13975
intro 13976
mp 11107 2436 13977
+ 1269 1
= 13979 10596
imp 13980 89
all 13981
imp 13982 89
+ 10601 1268
= 127 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13983 13989
imp 13990 89
spec 10650 672 10719
mp 10621 13992 2436
+ 1484 1
= 13994 10623
imp 13995 89
all 13996
imp 13997 89
+ 10628 1483
= 142 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13998 14004
imp 14005 89
imp 10760 14006
imp 10745 14007
imp 1613 13921
all 14009
spec 14010 142 2436
spec 14008 1 14011
mp 10741 14012 10784
mp 10316 14013 2436
mp 13991 13993 14014
mp 13855 13978 14015
intro 14016
mp 13858 13869 14017
intro 14018
mp 13868 2436 14019
intro 14020
gen 14021
mp 10318 10332 14022
intro 14023
dne 14024
intro 14025
mp 1250 2436 10823
intro 14027
dne 14028
mp 897 14026 14029
intro 14030
mp 1249 2436 2436
intro 14032
intro 14033
mp 1250 2436 14034
intro 14035
dne 14036
mp 1249 14031 14037
intro 14038
mp 1251 2436 2436
intro 14040
intro 14041
mp 1253 2436 14042
intro 14043
dne 14044
mp 1251 14039 14045
intro 14046
mp 1253 2436 13147
intro 14048
dne 14049
mp 1201 14047 14050
intro 14051
mp 1254 14052 2436
mp 13861 2436 14053
intro 14054
gen 14055
mp 1256 2436 14056
intro 14057
dne 14058
mp 13854 2436 14059
intro 14060
gen 14061
mp 1259 2436 14062
intro 14063
dne 14064
intro 14065
gen 14066
gen 14067
mp 1305 13853 14068
intro 14069
= 17 51
spec 10897 51 10950
mp 1232 14072 2436
mp 1201 14073 2436
intro 14074
mp 1234 2436 10957
intro 14076
dne 14077
mp 1232 14075 14078
intro 14079
mp 1220 2436 2436
intro 14081
intro 14082
mp 1234 2436 14083
intro 14084
dne 14085
mp 1220 14080 14086
intro 14087
mp 1235 2436 2436
intro 14089
intro 14090
mp 1237 2436 14091
intro 14092
dne 14093
mp 1235 14088 14094
intro 14095
mp 1237 2436 13147
intro 14097
dne 14098
mp 1201 14096 14099
intro 14100
mp 1238 14101 2436
mp 14071 2436 14102
intro 14103
gen 14104
mp 1240 2436 14105
intro 14106
dne 14107
mp 1081 2436 14108
intro 14109
gen 14110
mp 1243 2436 14111
intro 14112
dne 14113
intro 14114
gen 14115
mp 1246 14070 14116
intro 14117
imp 484 1188
all 14119
all 14120
= 7 6
imp 14122 89
all 14123
imp 14124 89
= 7 183
imp 14126 89
all 14127
imp 14128 89
imp 14129 1188
spec 14120 208 2436
spec 14130 1 14131
mp 14125 14132 8410
gen 14133
intro 14134
all 14130
imp 14120 14136
all 14137
imp 7777 1188
all 14139
ind 14120
mp 7777 7800 2436
mp 112 14142 7805
mp 195 7788 14143
intro 14144
dne 14145
intro 14146
gen 14147
mp 14140 14141 14148
spec 1003 1 2436
imp 13707 951
imp 349 14151
spec 225 51 2436
spec 14152 1 14153
spec 8260 1 8261
mp 112 14155 7805
subst 206 0 1 2436 8366
mp 206 2436 14157
intro 14158
mp 7606 14156 14159
mp 349 14154 14160
refl 51
law 14162
subst 276 51 1 2436 14163
mp 276 2436 14164
intro 14165
mp 13707 14161 14166
mp 951 14150 14167
mp 959 14168 2436
imp 958 1159
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 524 1188
spec 14175 1 2436
mp 484 14176 2436
mp 951 13710 2436
mp 13706 14178 13712
intro 14179
mp 277 14177 14180
imp 598 89
imp 958 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
spec 14185 1 2436
imp 1008 982
imp 7652 14189
spec 1012 1 2436
spec 1011 5 14191
spec 14190 17 14192
mp 388 14193 2436
mp 7652 14194 2436
mp 275 5944 14195
intro 14196
mp 14171 14188 14197
intro 14198
intro 14199
mp 388 2436 2436
intro 14201
intro 14202
mp 1183 2436 14203
intro 14204
dne 14205
mp 388 14200 14206
intro 14207
mp 1183 2436 5946
intro 14209
dne 14210
mp 958 14208 14211
intro 14212
mp 1184 14213 2436
mp 14187 2436 14214
intro 14215
gen 14216
mp 1186 14181 14217
intro 14218
dne 14219
intro 14220
mp 994 2436 7205
intro 14222
dne 14223
mp 484 14221 14224
intro 14225
mp 994 2436 5685
intro 14227
dne 14228
mp 951 14226 14229
intro 14230
mp 995 2436 2436
intro 14232
intro 14233
mp 997 2436 14234
intro 14235
dne 14236
mp 995 14231 14237
intro 14238
mp 997 2436 14203
intro 14240
dne 14241
mp 388 14239 14242
intro 14243
mp 998 14244 2436
mp 14174 2436 14245
intro 14246
gen 14247
mp 1000 14169 14248
intro 14249
dne 14250
mp 1187 2436 14251
intro 14252
imp 92 89
imp 958 14254
imp 14255 89
spec 1185 1 2436
spec 92 1 2436
mp 92 5944 14258
intro 14259
mp 14256 14257 14260
intro 14261
mp 1187 2436 14262
intro 14263
mp 959 14253 14264
intro 14265
dne 14266
mp 1187 2436 14267
intro 14268
imp 1182 4546
imp 14270 89
spec 1185 266 2436
spec 102 266 2436
subst 3170 0 1 7617 14273
mp 3170 5654 14274
intro 14275
mp 14271 14272 14276
intro 14277
mp 1187 2436 14278
intro 14279
mp 207 14269 14280
intro 14281
dne 14282
intro 14283
intro 14284
imp 1902 1188
spec 14286 1 2436
imp 136 201
imp 841 14288
spec 7797 5 7798
spec 14289 17 14290
mp 484 14291 2436
spec 8034 17 8035
mp 687 14293 2436
mp 480 14292 14294
mp 524 14287 14295
intro 14296
gen 14297
mp 14120 14285 14298
intro 14299
gen 14300
intro 14301
gen 14302
mp 14138 14149 14303
mp 14121 14135 14304
mp 1189 14118 14305
intro 14306
imp 1175 89
imp 2204 14308
imp 951 14309
all 14310
= 2168 3180
imp 14312 89
all 14313
imp 14314 89
= 2168 1034
imp 14316 89
all 14317
imp 14318 89
imp 219 14308
imp 951 14320
all 14321
imp 14322 1182
imp 14319 14323
imp 1171 14324
spec 1166 266 2436
spec 14325 51 14326
mp 1171 14327 3363
= 3365 3180
spec 14313 51 2436
subst 3368 3186 3180 5547 3374
mp 14329 14330 14331
intro 14332
mp 14315 14328 14333
mp 14311 14334 5574
mp 1182 14307 14335
intro 14336
= 1040 142
imp 14338 89
all 14339
imp 14340 89
= 663 1034
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14341 14346
imp 14347 89
imp 14348 123
all 14349
imp 14350 1159
imp 951 14351
all 14352
imp 14353 89
imp 271 14354
imp 14355 89
imp 284 14356
imp 14356 284
imp 14358 89
imp 14357 14359
spec 1157 5 2436
mp 14358 2436 2436
intro 14362
intro 14363
mp 14360 14361 14364
intro 14365
dne 14366
mp 271 2436 2436
imp 384 14182
imp 951 14369
spec 14370 1 2436
mp 951 14371 2436
imp 14348 89
all 14373
spec 1079 17 2436
spec 196 127 2436
* 403 403
+ 14377 1
= 14378 142
imp 14379 89
all 14380
imp 14381 89
= 663 14377
imp 14383 89
all 14384
imp 14385 89
* 662 662
= 5858 14387
imp 14388 89
all 14389
imp 14390 89
+ 14387 1
= 14392 5
imp 14393 89
all 14394
imp 14395 89
imp 14396 6739
imp 14391 14397
= 5889 17
imp 14399 89
all 14400
imp 14401 89
= 5889 5
imp 14403 89
all 14404
imp 14405 89
imp 123 14406
imp 14402 14407
all 14408
* 183 183
spec 140 403 2436
spec 14409 14410 14411
spec 14398 127 14412
mp 14386 14413 2436
= 14378 444
imp 14415 89
all 14416
imp 14417 89
= 14392 1123
imp 14419 89
all 14420
imp 14421 89
= 1124 5
imp 14423 89
all 14424
imp 14425 89
imp 14426 14396
imp 14422 14427
* 664 664
+ 14429 1
= 14430 17
imp 14431 89
all 14432
imp 14433 89
= 14430 5
imp 14435 89
all 14436
imp 14437 89
imp 123 14438
imp 14434 14439
all 14440
* 1 1
spec 140 14410 2436
spec 14441 14442 14443
spec 14428 127 14444
= 14392 69
imp 14446 89
all 14447
imp 14448 89
imp 6729 14449
imp 10569 14450
= 5858 127
imp 14452 89
all 14453
imp 14454 89
+ 10302 1
= 14456 163
imp 14457 89
all 14458
imp 14459 89
imp 123 14460
imp 14455 14461
all 14462
= 5889 127
imp 14464 89
all 14465
imp 14466 89
* 874 17
+ 14468 1
= 14469 163
imp 14470 89
all 14471
imp 14472 89
imp 123 14473
imp 14467 14474
all 14475
all 14476
spec 172 183 2436
spec 14477 1 14478
spec 14463 183 14479
spec 14451 1 14480
imp 136 6729
imp 1096 14482
spec 6742 5 6743
spec 14483 1 14484
mp 7794 14485 2436
= 1040 469
imp 14487 89
all 14488
imp 14489 89
= 5858 1034
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14490 14495
imp 14496 89
imp 14497 136
spec 14498 1 2436
mp 14348 14499 2436
mp 123 14486 14500
mp 5275 14481 14501
mp 5275 14502 14501
mp 14418 14445 14503
mp 14341 2436 2436
intro 14505
intro 14506
mp 14347 2436 14507
intro 14508
dne 14509
mp 14341 14504 14510
mp 14382 14414 14511
mp 6725 14376 14512
mp 89 2436 14513
intro 14514
gen 14515
mp 14374 14375 14516
intro 14517
dne 14518
intro 14519
mp 1028 6885 14520
mp 219 14372 14521
mp 275 14522 2436
intro 14523
intro 14524
intro 14525
gen 14526
mp 14353 14368 14527
intro 14528
mp 14356 14367 14529
intro 14530
intro 14531
intro 14532
gen 14533
gen 14534
mp 1167 14337 14535
intro 14536
mp 951 2436 5688
imp 1139 89
all 14539
spec 1079 5 2436
imp 5275 959
imp 1570 14542
imp 1008 14543
spec 1091 5 2436
spec 14544 17 14545
mp 7652 14546 2436
mp 271 14547 2436
= 766 183
imp 14549 89
all 14550
imp 14551 89
imp 201 5275
imp 14552 14553
spec 10572 208 10573
spec 14554 17 14555
imp 136 8033
spec 190 5 2436
spec 14557 1 14558
imp 14348 136
spec 14560 1 2436
mp 1139 14561 2436
mp 123 14559 14562
mp 188 14556 14563
imp 14348 1902
spec 1121 17 2436
mp 1570 2436 2436
intro 14567
intro 14568
mp 1576 2436 14569
intro 14570
dne 14571
mp 1570 14566 14572
spec 14565 1 14573
mp 1139 14574 2436
mp 524 14564 14575
mp 841 14548 14576
mp 1577 14577 2436
mp 89 2436 14578
intro 14579
gen 14580
mp 14540 14541 14581
intro 14582
dne 14583
intro 14584
intro 14585
intro 14586
gen 14587
mp 1149 14538 14588
intro 14589
intro 14590
mp 1153 2436 14591
mp 951 14150 2436
mp 959 14593 2436
imp 14497 123
all 14595
imp 14596 14182
imp 951 14597
spec 14598 1 2436
imp 10871 89
spec 987 1 2436
spec 986 17 14601
= 64 17
spec 273 5 2436
* 5 17
= 14605 1
= 1 69
= 70 5218
spec 66 5 2436
spec 14608 1 14609
refl 59
law 14611
subst 14607 59 64 14610 14612
subst 14606 59 17 2436 14613
mp 14603 14604 14614
intro 14615
mp 275 14602 14616
= 0 17
spec 7607 17 7608
spec 7681 17 7686
mp 7679 14620 7688
mp 1570 14621 2436
mp 594 14619 14622
mp 14618 14623 13345
intro 14624
mp 14600 14617 14625
mp 206 14626 14157
intro 14627
mp 7606 14156 14628
mp 349 14154 14629
= 5 17
imp 5275 12832
spec 204 5 2436
spec 14632 17 14633
mp 841 14634 2436
= 70 17
spec 53 5 2436
subst 14636 51 1 13712 14637
subst 14607 59 5 14638 14612
subst 6706 59 17 2436 14639
mp 14631 14635 14640
intro 14641
mp 276 14642 14164
intro 14643
mp 13707 14630 14644
mp 951 14599 14645
= 1124 142
imp 14647 89
all 14648
imp 14649 89
* 127 127
+ 14651 1
= 14652 469
imp 14653 89
all 14654
imp 14655 89
imp 14656 14498
= 1124 613
imp 14658 89
all 14659
imp 14660 89
= 1040 613
imp 14662 89
all 14663
imp 14664 89
= 5889 1034
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 14665 14670
imp 14671 89
imp 14672 123
imp 14661 14673
all 14674
spec 1143 127 2436
spec 14675 5 14676
spec 14657 1 14677
+ 453 1
= 14679 142
imp 14680 89
all 14681
imp 14682 89
= 1124 453
imp 14684 89
all 14685
imp 14686 89
* 142 127
= 14652 14688
imp 14689 89
all 14690
imp 14691 89
+ 14688 1
= 14693 5
imp 14694 89
all 14695
imp 14696 89
= 14652 5
imp 14698 89
all 14699
imp 14700 89
imp 14697 14701
imp 14692 14702
* 142 142
+ 14704 1
= 14705 17
imp 14706 89
all 14707
imp 14708 89
= 14705 5
imp 14710 89
all 14711
imp 14712 89
imp 123 14713
imp 14709 14714
all 14715
spec 140 444 2436
spec 14716 69 14717
spec 14703 127 14718
= 25 17
imp 14720 89
all 14721
imp 14722 89
= 128 142
imp 14724 89
all 14725
imp 14726 89
= 14652 12165
imp 14728 89
all 14729
imp 14730 89
imp 136 14731
imp 14727 14732
= 143 469
imp 14734 89
all 14735
imp 14736 89
= 162 11712
imp 14738 89
all 14739
imp 14740 89
imp 123 14741
imp 14737 14742
all 14743
= 7358 127
imp 14745 89
all 14746
imp 14747 89
= 13509 163
imp 14749 89
all 14750
imp 14751 89
imp 123 14752
imp 14748 14753
all 14754
all 14755
spec 172 5 2436
spec 14756 17 14757
spec 14744 5 14758
spec 14733 5 14759
imp 132 89
imp 736 89
imp 14762 468
spec 221 17 2436
spec 14763 5 14764
mp 14761 14765 2436
mp 480 14760 14766
spec 107 5 2436
mp 14723 14767 14768
mp 14687 14719 14769
= 69 127
= 453 1
imp 14772 14697
spec 125 69 2436
spec 14773 127 14774
mp 14771 14775 2436
mp 14683 14770 14776
mp 14650 14678 14777
mp 14348 14778 2436
intro 14779
gen 14780
mp 14350 14646 14781
mp 275 14782 14616
mp 89 2436 14783
intro 14784
all 14560
spec 14598 5 2436
mp 271 14787 2436
= 14652 142
imp 14789 89
all 14790
imp 14791 89
= 14705 469
imp 14793 89
all 14794
imp 14795 89
imp 14497 736
imp 14796 14797
spec 14675 17 14676
spec 14798 1 14799
= 14652 453
imp 14801 89
all 14802
imp 14803 89
= 14705 14688
imp 14805 89
all 14806
imp 14807 89
imp 14697 14713
imp 14808 14809
* 469 469
+ 14811 1
= 14812 17
imp 14813 89
all 14814
imp 14815 89
= 14812 5
imp 14817 89
all 14818
imp 14819 89
imp 123 14820
imp 14816 14821
all 14822
spec 140 1123 2436
spec 14823 69 14824
spec 14810 127 14825
= 143 142
imp 14827 89
all 14828
imp 14829 89
= 14705 12165
imp 14831 89
all 14832
imp 14833 89
imp 736 14834
imp 14830 14835
= 13509 11712
imp 14837 89
all 14838
imp 14839 89
imp 123 14840
imp 13549 14841
all 14842
= 8114 127
imp 14844 89
all 14845
imp 14846 89
= 13488 163
imp 14848 89
all 14849
imp 14850 89
imp 123 14851
imp 14847 14852
all 14853
all 14854
spec 172 17 2436
spec 14855 17 14856
spec 14843 17 14857
spec 14836 5 14858
mp 6721 14859 6876
mp 132 14860 2436
mp 14804 14826 14861
mp 14683 14862 14776
mp 14792 14800 14863
mp 14348 14864 2436
intro 14865
gen 14866
mp 14786 14788 14867
mp 7652 14868 2436
mp 89 2436 14869
intro 14870
mp 215 14785 14871
intro 14872
dne 14873
mp 89 2436 14874
intro 14875
gen 14876
mp 387 2436 14877
intro 14878
dne 14879
intro 14880
mp 484 14881 14224
intro 14882
mp 951 14883 14229
intro 14884
mp 995 14885 14237
intro 14886
mp 388 14887 14242
intro 14888
mp 998 14889 2436
mp 89 2436 14890
intro 14891
gen 14892
mp 1000 14594 14893
intro 14894
dne 14895
intro 14896
dne 14897
intro 14898
mp 1149 2436 2436
intro 14900
intro 14901
mp 1151 2436 14902
intro 14903
dne 14904
mp 1149 14899 14905
intro 14906
mp 1151 2436 5685
intro 14908
dne 14909
mp 951 14907 14910
intro 14911
mp 1152 14912 2436
intro 14913
mp 1154 14592 14914
intro 14915
gen 14916
mp 1158 14537 14917
intro 14918
+ 1034 1
= 14920 127
imp 14921 89
all 14922
imp 14923 89
= 663 14410
imp 14925 89
all 14926
imp 14927 89
+ 14410 1
= 14929 5
imp 14930 89
all 14931
imp 14932 89
imp 14933 6729
imp 14928 14934
* 208 208
spec 6742 14936 6743
spec 14935 17 14937
mp 1136 2436 2436
intro 14939
intro 14940
mp 1138 2436 14941
intro 14942
dne 14943
mp 1136 14938 14944
= 14920 1123
imp 14946 89
all 14947
imp 14948 89
= 14929 14651
imp 14950 89
all 14951
imp 14952 89
imp 14701 14933
imp 14953 14954
= 14378 17
imp 14956 89
all 14957
imp 14958 89
= 14378 5
imp 14960 89
all 14961
imp 14962 89
imp 123 14963
imp 14959 14964
all 14965
spec 140 14936 2436
spec 14966 444 14967
spec 14955 17 14968
= 14929 163
imp 14970 89
all 14971
imp 14972 89
imp 201 14973
imp 841 14974
= 766 142
imp 14976 89
all 14977
imp 14978 89
+ 12364 1
= 14980 12165
imp 14981 89
all 14982
imp 14983 89
imp 123 14984
imp 14979 14985
all 14986
* 662 17
+ 14988 1
= 14989 163
imp 14990 89
all 14991
imp 14992 89
imp 123 14993
imp 1096 14994
all 14995
all 14996
spec 172 208 2436
spec 14997 5 14998
spec 14987 208 14999
spec 14975 5 15000
mp 484 15001 2436
mp 484 15002 2436
mp 14949 14969 15003
mp 1128 15004 2436
mp 14924 14945 15005
mp 6716 6717 15006
intro 15007
mp 993 6712 15008
intro 15009
intro 15010
gen 15011
gen 15012
gen 15013
mp 1144 14919 15014
intro 15015
imp 1139 524
imp 1570 15017
spec 1118 5 2436
spec 15018 1 15019
mp 271 15020 2436
mp 1059 15021 2436
intro 15022
gen 15023
intro 15024
gen 15025
mp 1122 15016 15026
intro 15027
= 1124 17
imp 15029 89
all 15030
imp 15031 89
= 184 1123
imp 15033 89
all 15034
imp 15035 89
= 766 14651
imp 15037 89
all 15038
imp 15039 89
imp 14701 5275
imp 15040 15041
spec 10572 444 10573
spec 15042 5 15043
spec 1114 5 2436
mp 271 15045 2436
mp 15036 15044 15046
= 1124 444
imp 15048 89
all 15049
imp 15050 89
= 14652 1123
imp 15052 89
all 15053
imp 15054 89
imp 14426 14701
imp 15055 15056
spec 14716 14442 14717
spec 15057 5 15058
= 14652 69
imp 15060 89
all 15061
imp 15062 89
imp 136 15063
imp 132 15064
spec 14756 1 14757
spec 170 5 15066
spec 15065 1 15067
mp 123 15068 2436
mp 123 15069 2436
mp 15051 15059 15070
mp 1052 2436 2436
intro 15072
intro 15073
mp 1058 2436 15074
intro 15075
dne 15076
mp 1052 15071 15077
mp 15032 15047 15078
mp 13303 13304 15079
intro 15080
mp 215 9864 15081
intro 15082
intro 15083
gen 15084
gen 15085
mp 1119 15028 15086
intro 15087
+ 233 1
= 15089 444
imp 15090 89
all 15091
imp 15092 89
= 7 233
imp 15094 89
all 15095
imp 15096 89
= 184 10405
imp 15098 89
all 15099
imp 15100 89
+ 10405 1
= 15102 5
imp 15103 89
all 15104
imp 15105 89
imp 15106 201
imp 15101 15107
s 55
spec 7797 15109 7798
spec 15108 14442 15110
= 208 15109
imp 8182 201
spec 125 208 2436
spec 15113 15109 15114
= 1 233
= 233 1
= 233 208
refl 15109
law 15119
subst 15118 55 1 11754 15120
subst 15117 208 3369 8449 15121
subst 15117 3369 231 8435 15122
subst 15116 15109 231 15123 15120
subst 8182 231 15109 15124 8450
mp 15112 15115 15125
mp 15097 15111 15126
= 15102 1123
imp 15128 89
all 15129
imp 15130 89
imp 14426 15106
imp 15131 15132
+ 10899 1
= 15134 17
imp 15135 89
all 15136
imp 15137 89
= 15134 5
imp 15139 89
all 15140
imp 15141 89
imp 123 15142
imp 15138 15143
all 15144
spec 140 15109 2436
spec 15145 14442 15146
spec 15133 14442 15147
= 15102 69
imp 15149 89
all 15150
imp 15151 89
imp 123 15152
imp 345 15153
imp 271 15154
= 15102 163
imp 15156 89
all 15157
imp 15158 89
imp 123 15159
imp 345 15160
imp 1570 15161
all 15162
all 15163
spec 1108 51 2436
spec 15164 1 15165
spec 15163 1 15166
spec 15155 1 15167
mp 951 15168 2436
mp 951 7689 2436
mp 349 15169 15170
spec 107 1 2436
mp 107 15171 15172
mp 15093 15148 15173
= 14442 14442
= 444 1
imp 15176 14426
spec 125 14442 2436
spec 15177 14442 15178
refl 14442
law 15180
mp 15175 15179 15181
mp 1044 15174 15182
mp 15093 15127 15183
intro 15184
gen 15185
mp 1115 15088 15186
intro 15187
= 1098 14988
imp 15189 89
all 15190
imp 15191 89
* 469 127
s 15193
+ 15194 1
= 15195 12228
imp 15196 89
all 15197
imp 15198 89
+ 12228 1
= 15200 5
imp 15201 89
all 15202
imp 15203 89
= 15195 5
imp 15205 89
all 15206
imp 15207 89
imp 15204 15208
imp 15199 15209
* 613 142
s 15211
+ 15212 1
= 15213 17
imp 15214 89
all 15215
imp 15216 89
= 15213 5
imp 15218 89
all 15219
imp 15220 89
imp 123 15221
imp 15217 15222
all 15223
s 163
spec 140 15225 2436
spec 15224 1659 15226
spec 15210 70 15227
+ 161 51
+ 15229 1
= 15230 14988
imp 15231 89
all 15232
imp 15233 89
= 1098 15229
imp 15235 89
all 15236
imp 15237 89
+ 15193 51
= 15195 15239
imp 15240 89
all 15241
imp 15242 89
+ 15239 1
= 15244 5
imp 15245 89
all 15246
imp 15247 89
imp 15248 15208
imp 15243 15249
+ 163 51
spec 15224 15251 15226
spec 15250 1659 15252
= 15225 15251
= 1097 1
imp 15255 15208
spec 125 15225 2436
spec 15256 15251 15257
+ 51 11716
= 1 15229
= 15229 1
+ 11716 51
* 17 142
+ 15263 1
+ 1 15263
= 15264 15265
spec 15 11716 2436
spec 15266 51 15267
= 15229 3369
= 11055 11690
spec 66 127 2436
spec 15270 5 15271
refl 15251
law 15273
subst 15269 163 11716 15272 15274
subst 15261 15262 15259 15268 15275
subst 15260 15251 15259 15276 15274
s 11716
+ 15263 51
= 1 15279
= 15279 1
+ 11716 0
s 15282
+ 15263 0
s 15284
= 15285 208
add0 11716
law 15287
refl 15283
law 15289
subst 15286 15282 11716 15288 15290
addS 11716 0
law 15292
subst 15281 15283 15278 15291 15293
refl 15262
law 15295
subst 15280 15262 15278 15294 15296
= 1097 208
refl 15225
law 15299
subst 15298 163 11716 15272 15300
subst 15255 15278 15262 15297 15301
subst 15255 15262 15259 15268 15302
subst 15255 15259 15251 15277 15303
mp 15254 15258 15304
mp 15238 15253 15305
+ 161 17
+ 15307 1
= 15308 14988
imp 15309 89
all 15310
imp 15311 89
= 15230 15307
imp 15313 89
all 15314
imp 15315 89
+ 15193 127
= 15244 15317
imp 15318 89
all 15319
imp 15320 89
+ 15317 1
= 15322 5
imp 15323 89
all 15324
imp 15325 89
imp 15326 15248
imp 15321 15327
+ 15211 51
+ 15329 1
= 15330 17
imp 15331 89
all 15332
imp 15333 89
= 15330 5
imp 15335 89
all 15336
imp 15337 89
imp 123 15338
imp 15334 15339
all 15340
+ 163 5
spec 140 15251 2436
spec 15341 15342 15343
spec 15328 1659 15344
= 162 161
imp 15346 89
all 15347
imp 15348 89
+ 15193 1
= 15350 15193
imp 15351 89
all 15352
imp 15353 89
+ 15193 5
= 15244 15355
imp 15356 89
all 15357
imp 15358 89
imp 349 15359
imp 15354 15360
+ 15211 1
= 15362 15211
imp 15363 89
all 15364
imp 15365 89
+ 15211 17
+ 15367 1
+ 15211 5
= 15368 15369
imp 15370 89
all 15371
imp 15372 89
imp 123 15373
imp 15366 15374
all 15375
* 620 469
+ 15377 1
= 15378 127
imp 15379 89
all 15380
imp 15381 89
+ 15377 17
+ 15383 1
= 15384 150
imp 15385 89
all 15386
imp 15387 89
imp 123 15388
imp 15382 15389
all 15390
all 15391
spec 159 163 2436
spec 15392 163 15393
spec 15376 51 15394
spec 15361 5 15395
spec 107 163 2436
mp 15349 15396 15397
mp 345 15398 2436
mp 15316 15345 15399
= 15342 1659
= 15307 1
imp 15402 15326
spec 125 15342 2436
spec 15403 1659 15404
+ 5 11716
= 1 14988
= 14988 1
* 6425 5
* 8740 17
= 15410 1
+ 232 163
+ 5073 161
= 15413 1
+ 5 163
+ 17 161
= 15416 25
refl 15415
law 15418
subst 15417 163 11716 15272 15419
+ 1 161
= 15413 15421
refl 15412
law 15423
subst 15422 232 5 5079 15424
subst 15414 15415 15406 15420 15425
* 8740 1
+ 55 11055
= 15427 15428
spec 3326 127 3327
spec 15429 5 15430
subst 15411 15412 15406 15426 15431
= 14988 5218
refl 1659
law 15434
subst 15433 403 6425 9711 15435
subst 15408 15409 15406 15432 15436
subst 15407 1659 15406 15437 15435
+ 11716 5
spec 15266 5 15267
= 15307 42
refl 15342
law 15442
subst 15441 163 11716 15272 15443
subst 15402 15439 15406 15440 15444
subst 15402 15406 1659 15438 15445
mp 15401 15405 15446
mp 15312 15400 15447
mp 15234 15306 15448
mp 15192 15228 15449
= 5858 142
imp 15451 89
all 15452
imp 15453 89
= 15200 12165
imp 15455 89
all 15456
imp 15457 89
imp 136 15458
imp 15454 15459
= 5889 469
imp 15461 89
all 15462
imp 15463 89
= 14469 11712
imp 15465 89
all 15466
imp 15467 89
imp 123 15468
imp 15464 15469
all 15470
= 7394 127
imp 15472 89
all 15473
imp 15474 89
* 1609 17
+ 15476 1
= 15477 163
imp 15478 89
all 15479
imp 15480 89
imp 123 15481
imp 15475 15482
all 15483
all 15484
spec 172 403 2436
spec 15485 17 15486
spec 15471 5 15487
spec 15460 1 15488
mp 1096 15489 2436
mp 123 15490 2436
mp 14993 15450 15491
intro 15492
intro 15493
intro 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 1109 15188 15499
intro 15500
imp 14071 89
imp 12832 959
imp 15502 15503
imp 1008 15504
spec 1086 5 2436
spec 15505 1 15506
mp 982 15507 2436
= 51 5
spec 13708 5 13709
mp 271 15510 2436
subst 278 5 51 2436 6518
mp 15509 15511 15512
intro 15513
mp 1082 15508 15514
spec 14632 1 14633
mp 201 15516 2436
mp 202 15515 15517
intro 15518
intro 15519
intro 15520
gen 15521
gen 15522
mp 1092 15501 15523
intro 15524
mp 955 2436 2436
intro 15526
intro 15527
mp 957 2436 15528
intro 15529
dne 15530
spec 954 5 15531
mp 982 15532 2436
mp 1082 15533 2436
mp 119 2436 15534
intro 15535
intro 15536
intro 15537
intro 15538
gen 15539
gen 15540
mp 1087 15525 15541
intro 15542
= 1040 183
imp 15544 89
all 15545
imp 15546 89
= 12544 1034
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15547 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 1079 15557
all 15558
= 1040 0
imp 15560 89
all 15561
imp 15562 89
= 231 1034
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15563 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
ind 1079
spec 15571 0 2436
mp 1027 15575 2436
intro 15576
mp 15573 15574 15577
= 1040 662
imp 15579 89
all 15580
imp 15581 89
= 1855 1034
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 15582 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 1139 15592
spec 1075 5 2436
spec 15593 1 15594
mp 1059 15595 2436
mp 1073 2436 15596
intro 15597
gen 15598
mp 1078 2436 15599
intro 15600
dne 15601
intro 15602
gen 15603
mp 15559 15578 15604
mp 1080 15543 15605
intro 15606
= 14920 183
imp 15608 89
all 15609
imp 15610 89
* 285 285
= 12544 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
spec 1071 208 2436
* 287 287
= 7 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 14933 15626
imp 15627 89
= 8 14410
imp 15629 89
all 15630
imp 15631 89
= 1034 1
imp 15632 15633
imp 14933 15634
spec 229 14936 2436
spec 15635 6 15636
= 915 5
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 15642 7299
spec 1030 6 2436
spec 15643 14936 15644
mp 15552 15645 2436
mp 15611 15637 15646
mp 1056 2436 2436
intro 15648
intro 15649
mp 1058 2436 15650
intro 15651
dne 15652
mp 1056 15647 15653
spec 1047 208 2436
subst 15628 14936 6 15654 15655
mp 15619 15620 15656
intro 15657
mp 1073 2436 15658
intro 15659
spec 1071 1 2436
imp 136 14426
imp 1128 15662
= 14652 17
imp 15664 89
all 15665
imp 15666 89
imp 123 14701
imp 15667 15668
all 15669
spec 140 14442 2436
spec 15670 5 15671
spec 15663 6 15672
mp 1052 15673 15077
mp 9764 15674 9771
mp 15547 2436 15675
mp 15551 15676 2436
intro 15677
mp 15554 15661 15678
intro 15679
mp 1073 2436 15680
intro 15681
mp 15552 15660 15682
intro 15683
dne 15684
intro 15685
gen 15686
gen 15687
mp 1076 15607 15688
intro 15689
spec 107 14442 2436
mp 1044 2436 15691
spec 1038 1 2436
mp 1038 15692 15693
intro 15694
gen 15695
mp 1048 15690 15696
intro 15697
s 14442
+ 1 1
+ 15699 15700
= 15701 14936
spec 1036 15700 2436
+ 1032 5028
= 15704 1
+ 1 14442
+ 1 15706
+ 51 15707
= 1 1034
* 231 231
* 3196 3196
= 15711 1
+ 231 15706
spec 3200 1 3201
spec 3199 15706 15714
* 1 231
+ 3300 15716
* 5 3196
+ 5063 15718
= 15719 1
+ 231 15716
+ 3196 15718
= 15722 3197
= 15718 1
+ 52 14442
+ 11820 444
+ 1 444
= 15726 15727
refl 15725
law 15729
subst 15728 52 1 11838 15730
spec 11845 1 11846
subst 15724 15725 15706 15731 15732
refl 15721
law 15734
subst 15723 15716 15706 15733 15735
+ 1 15718
= 15719 15737
= 5063 1
= 5072 1
+ 51 55
= 5076 231
refl 15741
law 15743
subst 15742 55 1 11754 15744
+ 1 232
= 5072 15746
refl 3301
law 15748
subst 15747 1020 51 3290 15749
subst 15740 15741 231 15745 15750
spec 3302 1 3308
subst 15739 3301 231 15751 15752
refl 15717
law 15754
subst 15738 3300 231 15753 15755
subst 15720 15721 15713 15736 15756
spec 3326 1 3327
spec 3325 231 15758
subst 15712 15717 15713 15757 15759
subst 15712 15713 15708 15715 15760
* 231 208
* 3196 6
= 15763 3323
refl 15762
law 15765
subst 15764 208 231 8450 15766
* 1 6
= 1034 15768
refl 14936
law 15770
subst 15769 208 231 8450 15771
subst 15633 15762 15710 15767 15772
subst 15633 15710 15708 15761 15773
subst 15709 14936 15708 15774 15771
+ 51 14442
+ 15776 15700
+ 51 444
+ 15778 5028
= 15779 1
+ 14442 15700
+ 51 15781
+ 444 5028
+ 51 15783
= 15784 231
= 15783 1
+ 14442 1
+ 1 15787
+ 444 5
+ 5 15789
= 15790 8
= 1040 15727
spec 15 14442 2436
spec 15792 1 15793
refl 15788
law 15795
subst 15791 15787 15706 15794 15796
+ 444 8
+ 5 1040
= 15798 15799
+ 1123 8
+ 5 1124
= 15801 15802
all 15803
spec 34 14442 2436
spec 15804 1 15805
spec 15800 1 15806
subst 15786 15788 15707 15797 15807
refl 15782
law 15809
subst 15785 15781 15707 15808 15810
+ 15778 1
+ 51 1040
= 15812 15813
spec 3200 14442 3201
spec 15814 15700 15815
subst 15780 15782 15708 15811 15816
+ 1 5028
= 15704 15818
= 1032 1
+ 14442 51
spec 15792 51 15793
+ 444 51
= 1 15823
= 15823 1
+ 14442 0
s 15826
+ 444 0
s 15828
= 15829 208
add0 14442
law 15831
refl 15827
law 15833
subst 15830 15826 14442 15832 15834
addS 14442 0
law 15836
subst 15825 15827 15699 15835 15837
refl 15821
law 15839
subst 15824 15821 15699 15838 15840
subst 15820 15821 15776 15822 15841
refl 15701
law 15843
subst 15819 15699 15776 15842 15844
subst 15705 15777 15708 15817 15845
subst 15705 15708 14936 15775 15846
mp 15702 15703 15847
intro 15848
gen 15849
mp 1039 15698 15850
intro 15851
mp 201 2436 5305
intro 15853
dne 15854
intro 15855
gen 15856
gen 15857
mp 1031 15852 15858
intro 15859
+ 1014 0
= 15861 0
spec 1017 0 2436
= 15861 1
+ 0 0
add0 0
law 15866
= 15861 3355
mul0 0
law 15869
refl 15861
law 15871
subst 15868 1014 0 15870 15872
subst 15864 15865 0 15867 15873
mp 15862 15863 15874
intro 15875
mp 1019 2436 15876
= 3251 1020
spec 1022 0 2436
= 3251 1
= 1 1020
refl 1020
law 15882
subst 15881 1020 51 3290 15883
subst 15880 51 1020 15884 3255
mp 15878 15879 15885
intro 15886
mp 1024 15877 15887
intro 15888
mp 1027 15860 15889
intro 15890
* 142 59
= 15892 17
spec 13337 59 2436
* 469 69
= 15895 1
* 12165 1
* 13508 5
= 15898 1
= 15898 64
refl 15897
law 15901
subst 15900 12165 127 2436 15902
subst 15899 358 17 2436 15903
= 1 15898
* 13508 1
* 469 70
= 15906 15907
* 13554 1
* 613 59
= 15909 15910
all 15911
spec 86 142 2436
spec 15912 5 15913
spec 15908 1 15914
subst 15905 15897 15892 15915 15902
subst 15896 15897 17 15904 15916
mp 15893 15894 15917
intro 15918
mp 13339 2436 15919
intro 15920
gen 15921
mp 361 2436 15922
intro 15923
dne 15924
mp 11059 2436 15925
intro 15926
gen 15927
mp 361 2436 15928
intro 15929
dne 15930
intro 15931
intro 15932
gen 15933
gen 15934
gen 15935
mp 1013 15891 15936
intro 15937
spec 971 1 2436
mp 951 15939 2436
mp 959 15940 2436
imp 524 89
imp 951 15942
imp 15943 89
imp 15944 89
imp 275 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
spec 15948 1 2436
spec 986 5 14601
mp 388 15952 2436
spec 7607 5 7608
spec 7681 5 7686
mp 7679 15955 7688
mp 271 15956 2436
mp 345 15954 15957
mp 8253 15958 13745
intro 15959
mp 984 15953 15960
mp 206 15961 14157
intro 15962
mp 7606 14156 15963
mp 349 14154 15964
mp 13707 15965 14166
mp 951 2436 15966
spec 225 1 2436
spec 224 5 15968
mp 984 13740 15960
mp 219 15969 15970
mp 960 15971 2436
mp 484 15967 15972
intro 15973
mp 995 14201 15974
intro 15975
mp 998 15951 15976
intro 15977
intro 15978
mp 960 2436 2436
intro 15980
intro 15981
mp 962 2436 15982
intro 15983
dne 15984
mp 960 15979 15985
intro 15986
mp 277 2436 2436
intro 15988
intro 15989
mp 962 2436 15990
intro 15991
dne 15992
mp 277 15987 15993
intro 15994
mp 963 2436 2436
intro 15996
intro 15997
mp 965 2436 15998
intro 15999
dne 16000
mp 963 15995 16001
intro 16002
mp 965 2436 14203
intro 16004
dne 16005
mp 388 16003 16006
intro 16007
mp 966 16008 2436
mp 15950 2436 16009
intro 16010
gen 16011
mp 968 15941 16012
intro 16013
dne 16014
intro 16015
intro 16016
gen 16017
mp 1004 15938 16018
intro 16019
+ 163 1
= 16021 17
imp 16022 89
all 16023
imp 16024 89
= 128 163
imp 16026 89
all 16027
imp 16028 89
= 143 161
imp 16030 89
all 16031
imp 16032 89
= 162 5
imp 16034 89
all 16035
imp 16036 89
imp 16037 736
imp 16033 16038
spec 9358 70 9359
spec 16039 5 16040
= 143 12165
imp 16042 89
all 16043
imp 16044 89
imp 349 16045
spec 379 17 2436
spec 16046 1 16047
mp 349 16048 14160
mp 16029 16041 16049
= 163 1
imp 16051 16037
spec 125 70 2436
spec 16052 5 16053
mp 979 16054 2436
mp 16025 16050 16055
intro 16056
* 17 0
mul0 17
law 16059
= 163 358
refl 70
law 16062
subst 16061 1 0 2436 16063
subst 16051 16058 0 16060 16064
= 1 163
subst 16066 70 5 2436 16063
subst 6706 70 0 16065 16067
mp 983 2436 16068
intro 16069
mp 207 16057 16070
mp 132 2436 16071
intro 16072
gen 16073
mp 981 2436 16074
intro 16075
dne 16076
intro 16077
intro 16078
gen 16079
gen 16080
mp 992 16020 16081
intro 16082
mp 206 2436 13768
intro 16084
intro 16085
intro 16086
gen 16087
gen 16088
mp 988 16083 16089
intro 16090
spec 49 1 2436
* 0 5
= 1 16093
refl 48
law 16095
subst 16094 48 5 2436 16096
subst 6706 48 0 16092 16097
mp 983 2436 16098
intro 16099
gen 16100
mp 975 2436 16101
intro 16102
dne 16103
intro 16104
gen 16105
mp 978 16091 16106
intro 16107
imp 278 89
imp 16109 89
imp 277 16110
imp 16111 89
imp 16112 89
imp 275 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
spec 16116 1 2436
mp 960 15988 2436
intro 16120
mp 963 14201 16121
intro 16122
mp 966 16119 16123
intro 16124
mp 16118 2436 16125
intro 16126
dne 16127
intro 16128
intro 16129
gen 16130
mp 955 5683 16131
intro 16132
mp 958 2436 16133
intro 16134
dne 16135
intro 16136
intro 16137
gen 16138
mp 972 16108 16139
intro 16140
imp 909 89
all 16142
imp 16143 89
imp 946 16144
all 16145
all 9818
imp 16147 89
ind 946
spec 9818 0 2436
mp 336 16150 2436
intro 16151
mp 16148 16149 16152
imp 1644 89
all 16154
imp 16155 89
spec 16154 1 2436
imp 1579 1644
imp 1566 16158
spec 912 5 2436
spec 16159 1 16160
mp 873 16161 2436
mp 304 16162 2436
mp 909 16157 16163
intro 16164
mp 16156 2436 16165
intro 16166
spec 16154 208 2436
mp 939 16168 7356
intro 16169
mp 16156 2436 16170
intro 16171
mp 304 16167 16172
intro 16173
dne 16174
mp 16156 2436 16175
intro 16176
gen 16177
mp 945 2436 16178
intro 16179
dne 16180
intro 16181
gen 16182
mp 16146 16153 16183
mp 947 16141 16184
intro 16185
= 1772 6834
imp 16187 89
all 16188
imp 16189 89
+ 6839 664
= 17 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16190 16196
imp 16197 89
imp 16198 89
imp 6832 16199
imp 16200 89
imp 16201 89
imp 246 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 16198 12343
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
spec 12363 183 12389
= 6747 6922
imp 16219 89
all 16220
imp 16221 89
+ 6927 874
= 17 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 16222 16228
imp 16229 89
imp 16230 89
imp 6919 16231
imp 16232 89
imp 16233 89
imp 246 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
= 7268 7924
imp 16243 89
all 16244
imp 16245 89
+ 7929 1609
= 17 16247
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 16246 16252
imp 16253 89
imp 16254 89
imp 7922 16255
imp 16256 89
imp 16257 89
imp 246 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 7964 16198
imp 7966 7855
imp 16268 89
imp 16267 16269
imp 16270 89
= 127 239
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 237 16276
imp 16277 89
= 469 295
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 293 16283
imp 16284 89
imp 284 16285
= 469 309
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 308 16291
imp 16292 89
imp 304 16293
imp 16294 89
imp 16286 16295
imp 16296 89
imp 10325 16297
imp 6916 16298
all 16299
all 16300
= 127 16223
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16222 16306
imp 16307 89
imp 16308 89
imp 16301 16309
imp 16310 89
imp 16311 89
imp 16278 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
spec 16264 5 2436
spec 16315 1 2436
= 231 10899
imp 16320 89
all 16321
imp 16322 89
+ 10904 0
= 142 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16323 16329
imp 16330 89
spec 12520 0 12521
mp 12499 16332 12523
mp 16331 16333 2436
mp 246 2436 16334
= 286 12530
imp 16336 89
all 16337
imp 16338 89
+ 12535 6
= 613 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16339 16345
imp 16346 89
spec 12584 208 12588
mp 12548 16348 12597
imp 284 16347
= 7 12530
imp 16351 89
all 16352
imp 16353 89
+ 12535 5
= 613 16355
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 16354 16360
imp 16361 89
imp 304 16362
imp 16363 89
imp 16350 16364
= 286 12554
imp 16366 89
all 16367
imp 16368 89
+ 12559 6
= 620 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16369 16375
imp 16376 89
imp 1577 16377
imp 1579 12567
imp 16379 89
imp 16378 16380
imp 16381 89
imp 12617 16382
imp 12602 16383
= 286 12634
imp 16385 89
all 16386
imp 16387 89
+ 12639 6
= 791 16389
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
imp 16388 16394
imp 16395 89
imp 284 16396
= 7 12634
imp 16398 89
all 16399
imp 16400 89
+ 12639 5
= 791 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16401 16407
imp 16408 89
imp 304 16409
imp 16410 89
imp 16397 16411
imp 16412 89
imp 800 16413
imp 7461 16414
all 16415
spec 16416 5 2436
spec 16384 1 16417
mp 1479 16418 2436
mp 12338 16419 12824
mp 16350 2436 2436
intro 16421
intro 16422
mp 16365 16420 16423
intro 16424
dne 16425
mp 284 16426 2436
mp 16347 16349 16427
intro 16428
mp 303 2436 16429
spec 12584 1 12588
mp 12548 16431 12597
mp 16363 2436 2436
intro 16433
intro 16434
mp 16365 16420 16435
intro 16436
dne 16437
mp 304 16438 2436
mp 16362 16432 16439
intro 16440
mp 317 16430 16441
intro 16442
intro 16443
mp 1479 16444 12840
mp 320 2436 16445
intro 16446
= 12544 12848
imp 16448 89
all 16449
imp 16450 89
+ 12853 183
= 469 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16451 16457
imp 16458 89
imp 958 16459
= 184 12848
imp 16461 89
all 16462
imp 16463 89
+ 12853 17
= 469 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16464 16470
imp 16471 89
imp 959 16472
imp 16473 89
imp 16460 16474
imp 16475 89
= 267 824
imp 16477 89
all 16478
imp 16479 89
= 59 7457
imp 16481 89
all 16482
imp 16483 89
= 1 824
imp 277 16485
imp 16484 16486
all 16487
imp 16488 89
imp 16480 16489
imp 16490 89
= 286 12866
imp 16492 89
all 16493
imp 16494 89
+ 12871 6
= 469 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16495 16501
imp 16502 89
imp 16491 16503
imp 16491 89
= 7 12866
imp 16506 89
all 16507
imp 16508 89
+ 12871 5
= 469 16510
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
imp 16509 16515
imp 16516 89
imp 16505 16517
imp 16518 89
imp 16504 16519
imp 16520 89
subst 16521 613 1 13069 2436
subst 16476 620 5 12862 16522
mp 320 2436 16523
intro 16524
mp 12528 16447 16525
intro 16526
dne 16527
intro 16528
intro 16529
gen 16530
gen 16531
mp 6832 2436 16532
mp 16198 16533 2436
intro 16534
mp 16201 16335 16535
intro 16536
mp 16204 16319 16537
intro 16538
mp 16317 16318 16539
intro 16540
intro 16541
intro 2436
mp 16267 2436 16543
mp 7964 2436 2436
intro 16545
dne 16546
intro 16547
mp 16268 16544 16548
intro 16549
mp 16271 16542 16550
intro 16551
mp 16211 2436 13093
intro 16553
dne 16554
mp 12342 16552 16555
intro 16556
mp 16198 2436 2436
intro 16558
intro 16559
mp 16211 2436 16560
intro 16561
dne 16562
mp 16198 16557 16563
intro 16564
mp 16212 16565 2436
mp 16266 2436 16566
intro 16567
gen 16568
mp 16214 2436 16569
intro 16570
dne 16571
mp 16242 2436 16572
intro 16573
gen 16574
mp 16217 16218 16575
intro 16576
dne 16577
intro 16578
mp 863 2436 13123
intro 16580
dne 16581
mp 780 16579 16582
intro 16583
mp 861 2436 2436
intro 16585
intro 16586
mp 863 2436 16587
intro 16588
dne 16589
mp 861 16584 16590
intro 16591
mp 864 2436 2436
intro 16593
intro 16594
mp 866 2436 16595
intro 16596
dne 16597
mp 864 16592 16598
intro 16599
mp 866 2436 10847
intro 16601
dne 16602
mp 246 16600 16603
intro 16604
mp 867 16605 2436
mp 16210 2436 16606
intro 16607
gen 16608
mp 869 2436 16609
intro 16610
dne 16611
mp 7331 2436 16612
intro 16613
gen 16614
mp 872 2436 16615
intro 16616
dne 16617
intro 16618
intro 16619
gen 16620
gen 16621
mp 943 16186 16622
intro 16623
imp 7855 12343
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
all 16630
spec 12363 17 12389
= 5889 6922
imp 16633 89
all 16634
imp 16635 89
+ 6927 613
= 17 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16636 16642
imp 16643 89
imp 16644 89
imp 6919 16645
imp 16646 89
imp 16647 89
imp 246 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
= 7394 7924
imp 16657 89
all 16658
imp 16659 89
+ 7929 620
= 17 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16660 16666
imp 16667 89
imp 16668 89
imp 7922 16669
imp 16670 89
imp 16671 89
imp 246 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
= 127 16637
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 16636 16685
imp 16686 89
imp 16687 89
imp 16301 16688
imp 16689 89
imp 16690 89
imp 16278 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
spec 16678 5 2436
spec 16694 1 2436
mp 7855 16533 2436
intro 16699
mp 7858 16335 16700
intro 16701
mp 7861 16698 16702
intro 16703
mp 16696 16697 16704
intro 16705
intro 16706
mp 16267 2436 16548
mp 16268 16708 16543
intro 16709
mp 16271 16707 16710
intro 16711
mp 16625 2436 13093
intro 16713
dne 16714
mp 12342 16712 16715
intro 16716
mp 7855 2436 2436
intro 16718
intro 16719
mp 16625 2436 16720
intro 16721
dne 16722
mp 7855 16717 16723
intro 16724
mp 16626 16725 2436
mp 16680 2436 16726
intro 16727
gen 16728
mp 16628 2436 16729
intro 16730
dne 16731
mp 16656 2436 16732
intro 16733
gen 16734
mp 16631 16632 16735
intro 16736
dne 16737
intro 16738
mp 780 16739 16582
intro 16740
mp 861 16741 16590
intro 16742
mp 864 16743 16598
intro 16744
mp 246 16745 16603
intro 16746
mp 867 16747 2436
mp 7867 2436 16748
intro 16749
gen 16750
mp 869 2436 16751
intro 16752
dne 16753
mp 6797 2436 16754
intro 16755
gen 16756
mp 872 2436 16757
intro 16758
dne 16759
intro 16760
intro 16761
gen 16762
gen 16763
mp 913 16624 16764
intro 16765
* 403 620
s 16767
= 7 16768
imp 16769 89
all 16770
imp 16771 89
* 1 16768
+ 16773 5
= 791 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16772 16779
imp 16780 89
imp 16781 89
all 16782
imp 833 89
all 16784
imp 16785 89
= 7457 258
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 256 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
all 16796
spec 440 613 2436
spec 16797 469 16798
spec 16786 5 16799
= 184 16768
imp 16801 89
all 16802
imp 16803 89
+ 16773 17
= 791 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16804 16810
imp 16811 89
* 662 791
s 16813
= 7 16814
imp 16815 89
all 16816
imp 16817 89
* 1 16814
+ 16819 5
= 824 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 16818 16825
imp 16826 89
* 662 613
s 16828
= 184 16829
imp 16830 89
all 16831
imp 16832 89
* 1 16829
+ 16834 17
= 620 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16833 16840
imp 16841 89
= 7 16829
imp 16843 89
all 16844
imp 16845 89
+ 16834 5
= 620 16847
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 16846 16852
imp 16853 89
imp 16854 119
imp 16842 16855
* 664 620
s 16857
= 184 16858
imp 16859 89
all 16860
imp 16861 89
* 1 16858
+ 16863 17
= 791 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 16862 16869
imp 16870 89
= 7 16858
imp 16872 89
all 16873
imp 16874 89
+ 16863 5
= 791 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16875 16881
imp 16882 89
imp 16883 119
imp 16871 16884
all 16885
* 403 791
s 16887
= 184 16888
imp 16889 89
all 16890
imp 16891 89
* 1 16888
+ 16893 17
= 824 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16892 16899
imp 16900 89
= 7 16888
imp 16902 89
all 16903
imp 16904 89
+ 16893 5
= 824 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 119
imp 16901 16914
all 16915
all 16916
= 7457 563
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 561 16922
imp 16923 89
= 7457 718
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 717 16929
imp 16930 89
imp 16931 119
imp 16924 16932
all 16933
all 16934
all 16935
spec 731 469 2436
spec 16936 142 16937
spec 16917 17 16938
spec 16886 1 16939
spec 16856 5 16940
= 663 469
imp 16942 89
all 16943
imp 16944 89
imp 16827 16854
imp 16945 16946
imp 784 12690
all 16948
spec 16949 17 2436
spec 16947 1 16950
mp 14979 16951 2436
mp 16781 16952 2436
mp 10478 16941 16953
mp 10692 16954 2436
subst 16827 1 5 16955 2436
mp 16812 2436 16956
intro 16957
gen 16958
mp 16783 16800 16959
intro 16960
dne 16961
intro 16962
intro 16963
intro 16964
gen 16965
gen 16966
gen 16967
gen 16968
gen 16969
gen 16970
gen 16971
mp 858 16766 16972
intro 16973
imp 468 388
imp 349 16975
all 16976
+ 469 17
+ 16978 1
= 16979 5
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16977 16984
imp 16985 89
imp 16986 89
imp 349 16987
imp 16988 89
imp 16989 89
all 16990
+ 613 127
+ 16992 1
= 16993 5
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 391 16998
imp 16999 89
imp 17000 89
imp 349 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
spec 401 128 2436
spec 17006 5 17007
imp 833 265
imp 1264 17009
all 17010
all 17011
imp 17012 89
imp 1415 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 800 751
imp 784 17022
all 17023
all 17024
imp 17025 89
all 17026
imp 1954 388
imp 349 17028
all 17029
imp 833 751
imp 1264 17031
all 17032
all 17033
imp 17034 89
all 17035
imp 17036 89
imp 8118 17037
imp 17030 17038
imp 349 17039
= 10550 5
imp 17041 89
all 17042
imp 17043 89
imp 12689 751
imp 612 17045
all 17046
all 17047
imp 17048 89
all 17049
imp 17050 89
imp 17044 17051
imp 391 17052
imp 349 17053
all 17054
= 8594 622
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 619 17060
imp 17061 89
imp 17062 751
imp 612 17063
all 17064
all 17065
imp 17066 89
all 17067
imp 17068 89
imp 10563 17069
imp 391 17070
imp 349 17071
all 17072
all 17073
spec 764 142 2436
spec 17074 127 17075
spec 17055 17 17076
spec 17040 1 17077
mp 349 17078 2436
mp 16977 17079 2436
= 7358 16978
imp 17081 89
all 17082
imp 17083 89
= 8114 16992
imp 17085 89
all 17086
imp 17087 89
imp 16997 8118
imp 17088 17089
= 10550 17
imp 17091 89
all 17092
imp 17093 89
imp 123 17044
imp 17094 17095
all 17096
spec 140 142 2436
spec 17097 11740 17098
spec 17090 1 17099
= 11740 11740
spec 17082 5 2436
refl 11740
law 17103
mp 17101 17102 17104
intro 17105
mp 17084 17100 17106
mp 16983 17107 2436
mp 7362 17080 17108
imp 12689 265
imp 1479 17110
all 17111
all 17112
imp 17113 89
imp 9279 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
= 663 12229
imp 17123 89
all 17124
imp 17125 89
* 1 12229
+ 17127 142
= 5 17128
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
imp 17126 17133
imp 17134 89
= 142 12331
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 12329 17140
imp 17141 89
= 127 12331
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 12329 17147
imp 17148 89
imp 17142 17149
imp 1264 17150
all 17151
all 17152
imp 17153 89
imp 17135 17154
imp 17155 89
imp 17156 89
all 17157
imp 1954 275
imp 349 17159
all 17160
imp 7036 598
imp 349 17162
all 17163
* 874 142
s 17165
= 184 17166
imp 17167 89
all 17168
imp 17169 89
* 1 17166
+ 17171 17
= 5 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 17170 17177
imp 17178 89
= 469 622
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 619 17184
imp 17185 89
imp 17186 636
imp 1479 17187
all 17188
all 17189
imp 17190 89
imp 17179 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 384 17196
imp 17164 17197
imp 594 17198
imp 384 473
imp 349 17200
all 17201
= 5 10685
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 10684 17207
imp 17208 89
= 613 793
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
imp 790 17214
imp 17215 89
= 127 793
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 790 17221
imp 17222 89
imp 17216 17223
imp 612 17224
all 17225
all 17226
imp 17227 89
imp 17209 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 468 17233
imp 17202 17234
imp 464 17235
all 17236
spec 652 1 2436
spec 651 5 17238
spec 17237 127 17239
spec 17199 17 17240
mp 345 17241 2436
mp 17161 17242 2436
= 16993 17
imp 17244 89
all 17245
imp 17246 89
= 128 16992
imp 17248 89
all 17249
imp 17250 89
+ 620 142
= 143 17252
imp 17253 89
all 17254
imp 17255 89
+ 17252 1
= 17257 5
imp 17258 89
all 17259
imp 17260 89
imp 17261 736
imp 17256 17262
spec 9358 16978 9359
spec 17263 5 17264
+ 17 469
= 17266 16978
spec 17249 469 2436
spec 5763 469 5764
mp 17267 17268 17269
intro 17270
mp 17251 17265 17271
mp 17247 17272 2436
mp 132 17243 17273
imp 12712 265
imp 7424 17275
all 17276
all 17277
imp 17278 89
imp 8556 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
spec 17285 1 2436
imp 833 17149
imp 1264 17289
all 17290
all 17291
imp 17292 89
imp 17135 17293
imp 17294 89
spec 17117 17 2436
mp 17135 2436 2436
= 469 12610
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 12608 17302
imp 17303 89
= 142 12610
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 12608 17309
imp 17310 89
imp 17304 17311
imp 10558 17312
= 469 793
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 790 17318
imp 17319 89
imp 17216 17320
imp 7424 17321
all 17322
spec 17323 5 2436
spec 17313 1 17324
mp 1264 17325 2436
* 403 824
s 17327
= 7 17328
imp 17329 89
all 17330
imp 17331 89
* 1 17328
+ 17333 5
= 7457 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17332 17339
imp 17340 89
imp 17341 17304
imp 10558 17342
imp 12712 17216
imp 7424 17344
all 17345
spec 17346 5 2436
spec 17343 1 17347
mp 1264 17348 2436
mp 833 17349 2436
mp 17142 17326 17350
intro 17351
intro 17352
gen 17353
gen 17354
mp 17292 17297 17355
intro 17356
mp 17295 17296 17357
intro 17358
mp 17119 17288 17359
intro 17360
intro 17361
mp 17153 2436 2436
intro 17363
intro 17364
mp 17155 2436 17365
intro 17366
dne 17367
mp 17153 17362 17368
intro 17369
intro 17297
intro 17371
mp 17155 2436 17372
intro 17373
dne 17374
mp 17135 17370 17375
intro 17376
mp 17156 17377 2436
mp 17287 2436 17378
intro 17379
gen 17380
mp 17158 17274 17381
intro 17382
dne 17383
mp 17122 2436 17384
intro 17385
gen 17386
mp 17027 17109 17387
intro 17388
dne 17389
intro 17390
mp 16983 2436 2436
intro 17392
intro 17393
mp 16985 2436 17394
intro 17395
dne 17396
mp 16983 17391 17397
intro 17398
mp 16977 2436 2436
intro 17400
intro 17401
mp 16985 2436 17402
intro 17403
dne 17404
mp 16977 17399 17405
intro 17406
mp 16986 2436 2436
intro 17408
intro 17409
mp 16988 2436 17410
intro 17411
dne 17412
mp 16986 17407 17413
intro 17414
mp 349 2436 2436
intro 17416
intro 17417
mp 16988 2436 17418
intro 17419
dne 17420
mp 349 17415 17421
intro 17422
mp 16989 17423 2436
mp 17021 2436 17424
intro 17425
gen 17426
mp 16991 17008 17427
intro 17428
dne 17429
gen 17430
gen 17431
gen 17432
gen 17433
mp 817 16974 17434
intro 17435
= 184 142
imp 17437 89
all 17438
imp 17439 89
imp 800 17149
imp 17440 17441
all 17442
all 17443
imp 17444 89
all 17445
imp 17446 89
imp 384 17447
all 17448
spec 17448 5 2436
mp 14723 17450 14768
intro 17451
= 184 662
imp 17453 89
all 17454
imp 17455 89
imp 17456 17441
all 17457
all 17458
imp 17459 89
all 17460
imp 17461 89
imp 524 17462
imp 17448 17463
all 17464
imp 250 752
all 17466
all 17467
imp 17468 89
all 17469
imp 17470 89
imp 8258 17471
ind 17448
= 0 258
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 256 17478
imp 17479 89
imp 12338 17480
imp 250 17481
all 17482
all 17483
spec 17469 0 2436
mp 17484 17485 13321
intro 17486
intro 17487
mp 17472 17473 17488
mp 384 2436 2436
imp 833 636
imp 1851 17491
all 17492
all 17493
imp 17494 89
all 17495
imp 17496 89
imp 12617 89
all 17498
imp 800 89
all 17500
imp 17501 89
= 824 258
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 256 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
all 17512
spec 440 469 2436
spec 17513 142 17514
spec 17502 5 17515
imp 12689 17223
imp 878 17517
all 17518
all 17519
imp 17520 89
all 17521
imp 17522 89
* 662 469
s 17524
= 184 17525
imp 17526 89
all 17527
imp 17528 89
* 1 17525
+ 17530 17
= 5 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 17529 17536
imp 17537 89
imp 17320 17223
imp 784 17539
all 17540
all 17541
imp 17542 89
imp 17538 17543
imp 17544 89
imp 17545 89
all 17546
imp 1954 7899
imp 349 17548
all 17549
* 664 613
s 17551
= 184 17552
imp 17553 89
all 17554
imp 17555 89
* 1 17552
+ 17557 17
= 5 17558
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 17556 17563
imp 17564 89
= 613 826
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 823 17570
imp 17571 89
= 127 826
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 823 17577
imp 17578 89
imp 17572 17579
imp 1264 17580
all 17581
all 17582
imp 17583 89
imp 17565 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 1954 17589
imp 17550 17590
imp 11093 17591
= 231 613
imp 17593 89
all 17594
imp 17595 89
imp 384 7957
imp 349 17597
all 17598
= 5 16805
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 16804 17604
imp 17605 89
= 620 12682
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 12680 17611
imp 17612 89
= 127 12682
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 12680 17618
imp 17619 89
imp 17613 17620
imp 612 17621
all 17622
all 17623
imp 17624 89
imp 17606 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 7036 17630
imp 17599 17631
imp 17596 17632
all 17633
= 791 622
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 619 17639
imp 17640 89
imp 17641 636
imp 612 17642
all 17643
all 17644
imp 17645 89
imp 608 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 384 17651
imp 601 17652
imp 594 17653
all 17654
all 17655
spec 652 5 2436
spec 17656 127 17657
spec 17634 17 17658
spec 17592 1 17659
mp 464 17660 2436
imp 9895 7899
imp 349 17662
spec 17663 1 2436
mp 349 17664 2436
= 143 613
imp 17666 89
all 17667
imp 17668 89
= 25 469
imp 17670 89
all 17671
imp 17672 89
imp 7362 123
imp 17673 17674
spec 139 127 6530
spec 17675 469 17676
mp 468 17677 2436
mp 17669 17678 2436
mp 7036 17665 17679
intro 17680
intro 17681
gen 17682
mp 476 17661 17683
= 10550 142
imp 17685 89
all 17686
imp 17687 89
imp 10563 123
imp 12831 17689
spec 139 613 6530
spec 17690 127 17691
* 662 620
s 17693
= 7 17694
imp 17695 89
all 17696
imp 17697 89
* 1 17694
+ 17699 5
= 791 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17698 17705
imp 17706 89
= 8 791
imp 17708 89
all 17709
imp 17710 89
imp 17707 17711
= 8 824
imp 17713 89
all 17714
imp 17715 89
imp 833 17716
all 17717
= 8 7457
imp 17719 89
all 17720
imp 17721 89
imp 16793 17722
all 17723
all 17724
spec 657 613 2436
spec 17725 469 17726
spec 17718 17 17727
spec 17712 1 17728
mp 12617 17729 2436
mp 9895 17692 17730
mp 17688 17731 2436
mp 468 17684 17732
imp 12712 17579
imp 1613 17734
all 17735
all 17736
imp 17737 89
all 17738
imp 17739 89
spec 17738 1 2436
= 5 469
imp 17742 89
= 766 620
imp 17744 89
all 17745
imp 17746 89
= 613 16906
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 16905 17752
imp 17753 89
= 142 16906
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 16905 17759
imp 17760 89
imp 17754 17761
imp 17747 17762
= 469 12682
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
imp 12680 17768
imp 17769 89
imp 17613 17770
imp 1479 17771
all 17772
spec 17773 5 2436
spec 17763 1 17774
mp 784 17775 2436
* 403 7457
s 17777
= 7 17778
imp 17779 89
all 17780
imp 17781 89
* 1 17778
+ 17783 5
= 8594 17784
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
imp 17782 17789
imp 17790 89
imp 17791 17754
imp 17747 17792
imp 12736 17613
imp 1479 17794
all 17795
spec 17796 5 2436
spec 17793 1 17797
mp 784 17798 2436
mp 12689 17799 2436
mp 17320 17776 17800
intro 17801
spec 12834 469 12835
spec 8034 469 8035
mp 878 17804 2436
mp 9921 17803 17805
mp 17743 17806 2436
mp 784 17802 17807
mp 17223 2436 17808
intro 17809
* 6 791
s 17811
= 184 17812
imp 17813 89
all 17814
imp 17815 89
* 1 17812
+ 17817 17
= 142 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17816 17823
imp 17824 89
subst 278 5 469 2436 6518
* 874 824
s 17827
= 7 17828
imp 17829 89
all 17830
imp 17831 89
* 1 17828
+ 17833 5
= 7457 17834
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 17832 17839
imp 17840 89
* 1609 791
s 17842
= 7 17843
imp 17844 89
all 17845
imp 17846 89
* 1 17843
+ 17848 5
= 142 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 17847 17854
imp 17855 89
= 663 17828
imp 17857 89
all 17858
imp 17859 89
+ 17833 142
= 7457 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
* 1609 7457
s 17869
= 5858 17870
imp 17871 89
all 17872
imp 17873 89
* 1 17870
+ 17875 469
= 8594 17876
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 17874 17881
imp 17882 89
= 7 17870
imp 17884 89
all 17885
imp 17886 89
+ 17875 5
= 8594 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17887 17893
imp 17894 89
imp 17895 10126
imp 17883 17896
* 6825 8594
s 17898
= 184 17899
imp 17900 89
all 17901
imp 17902 89
* 1 17899
+ 17904 17
= 8635 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17903 17910
imp 17911 89
= 7 17899
imp 17913 89
all 17914
imp 17915 89
+ 17904 5
= 8635 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 17916 17922
imp 17923 89
imp 17924 119
imp 17912 17925
all 17926
* 403 8635
s 17928
= 184 17929
imp 17930 89
all 17931
imp 17932 89
* 1 17929
+ 17934 17
= 12767 17935
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 17933 17940
imp 17941 89
= 7 17929
imp 17943 89
all 17944
imp 17945 89
+ 17934 5
= 12767 17947
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 17946 17952
imp 17953 89
imp 17954 119
imp 17942 17955
all 17956
all 17957
= 12788 563
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 561 17963
imp 17964 89
= 12788 718
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 717 17970
imp 17971 89
imp 17972 119
imp 17965 17973
all 17974
all 17975
all 17976
spec 731 824 2436
spec 17977 791 17978
spec 17958 469 17979
spec 17927 127 17980
spec 17897 1 17981
mp 17868 17982 2436
mp 17841 17983 2436
subst 17856 127 1 17984 2436
intro 17985
* 6 7457
s 17987
= 184 17988
imp 17989 89
all 17990
imp 17991 89
* 1 17988
+ 17993 17
= 8594 17994
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 17992 17999
imp 18000 89
refl 469
law 18002
subst 7958 469 5 17826 18003
subst 18001 5 469 18004 2436
mp 17841 17986 18005
subst 17825 469 5 17826 18006
mp 17223 2436 18007
intro 18008
mp 17743 17810 18009
intro 18010
dne 18011
intro 18012
intro 18013
gen 18014
gen 18015
mp 17520 17741 18016
intro 18017
intro 18018
mp 17542 2436 2436
intro 18020
intro 18021
mp 17544 2436 18022
intro 18023
dne 18024
mp 17542 18019 18025
intro 18026
mp 17538 2436 2436
intro 18028
intro 18029
mp 17544 2436 18030
intro 18031
dne 18032
mp 17538 18027 18033
intro 18034
mp 17545 18035 2436
mp 17740 2436 18036
intro 18037
gen 18038
mp 17547 17733 18039
intro 18040
dne 18041
mp 17523 2436 18042
intro 18043
gen 18044
mp 17499 17516 18045
intro 18046
dne 18047
mp 17497 2436 18048
intro 18049
gen 18050
mp 17446 17490 18051
intro 18052
dne 18053
intro 18054
imp 201 123
imp 9764 18056
spec 139 208 6530
spec 18057 17 18058
spec 117 1 2436
mp 117 18059 18060
mp 524 18061 2436
mp 384 18055 18062
intro 18063
intro 18064
gen 18065
mp 17465 17489 18066
mp 17449 17452 18067
intro 18068
intro 18069
intro 18070
gen 18071
gen 18072
gen 18073
gen 18074
mp 765 17436 18075
intro 18076
+ 571 5
= 18078 469
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 717 18083
imp 18084 89
+ 571 17
= 18086 469
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
imp 561 18091
imp 18092 89
= 766 17525
imp 18094 89
all 18095
imp 18096 89
* 17525 1
+ 18098 127
= 18099 613
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18097 18104
imp 18105 89
= 7 17525
imp 18107 89
all 18108
imp 18109 89
+ 18098 5
= 18111 613
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 18110 18116
imp 18117 89
imp 18118 6706
imp 18106 18119
* 17552 1
+ 18121 17
= 18122 620
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 17556 18127
imp 18128 89
= 7 17552
imp 18130 89
all 18131
imp 18132 89
+ 18121 5
= 18134 620
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18133 18139
imp 18140 89
imp 18141 119
imp 18129 18142
all 18143
= 688 791
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 687 18149
imp 18150 89
= 409 791
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 407 18156
imp 18157 89
imp 18158 119
imp 18151 18159
all 18160
all 18161
spec 707 142 2436
spec 18162 251 18163
spec 18144 5 18164
spec 18120 1 18165
+ 17530 5
= 613 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18110 18172
imp 18173 89
imp 18174 18118
* 615 1
+ 18176 5
= 18177 620
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
imp 619 18182
imp 18183 89
imp 629 18184
all 18185
= 791 258
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
imp 256 18191
imp 18192 89
= 423 791
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 256 18198
imp 18199 89
imp 18193 18200
all 18201
all 18202
spec 712 142 2436
spec 18203 127 18204
spec 18186 17 18205
spec 18175 5 18206
mp 570 18207 2436
mp 18093 18166 18208
spec 18175 1 18206
mp 725 18210 2436
mp 18085 18209 18211
intro 18212
intro 18213
gen 18214
gen 18215
gen 18216
gen 18217
gen 18218
mp 732 18077 18219
intro 18220
mp 256 2436 2436
intro 18222
intro 18223
mp 264 2436 18224
intro 18225
dne 18226
mp 256 2436 18227
mp 262 2436 2436
intro 18229
intro 18230
mp 264 2436 18231
intro 18232
dne 18233
spec 18088 1 2436
* 529 5
+ 18236 17
= 18237 1
refl 142
law 18239
subst 7900 142 258 2436 18240
= 18237 42
= 571 562
spec 66 252 2436
spec 18243 1 18244
refl 423
law 18246
subst 18242 422 257 18245 18247
subst 18238 258 142 18241 18248
mp 424 18235 18249
intro 18250
mp 18090 2436 18251
intro 18252
gen 18253
mp 261 18234 18254
intro 18255
dne 18256
mp 427 18228 18257
intro 18258
intro 18259
gen 18260
gen 18261
gen 18262
gen 18263
mp 713 18221 18264
intro 18265
imp 674 89
all 18267
+ 669 17
= 670 18269
= 8711 5749
= 142 127
imp 18271 18272
= 9629 13
= 469 5
imp 18274 18275
all 18276
spec 46 127 2436
spec 18277 17 18278
spec 18273 669 18279
+ 10302 142
= 18281 1
= 613 1
+ 12029 127
+ 10302 127
= 18284 18285
= 766 664
imp 18287 89
all 18288
imp 18289 89
= 663 874
imp 18291 89
all 18292
imp 18293 89
+ 1268 127
= 18295 613
+ 12029 142
= 18297 613
imp 18298 219
imp 18296 18299
imp 18294 18300
= 5858 1609
imp 18302 89
all 18303
imp 18304 89
+ 1483 142
= 18306 620
* 874 1
+ 18308 469
= 18309 620
imp 18310 219
imp 18307 18311
imp 18305 18312
all 18313
= 5889 6825
imp 18315 89
all 18316
imp 18317 89
+ 7428 469
= 18319 791
* 1609 1
+ 18321 17
= 18322 791
imp 18323 219
imp 18320 18324
imp 18318 18325
all 18326
all 18327
= 663 6912
imp 18329 89
all 18330
imp 18331 89
+ 7465 127
= 18333 824
* 6825 1
+ 18335 17
= 18336 824
imp 18337 219
imp 18334 18338
imp 18332 18339
all 18340
all 18341
all 18342
= 670 7457
= 673 7457
imp 18345 219
imp 18344 18346
imp 668 18347
all 18348
all 18349
all 18350
all 18351
spec 682 469 2436
spec 18352 142 18353
spec 18343 17 18354
spec 18328 127 18355
spec 18314 1 18356
spec 18301 5 18357
mp 18290 18358 2436
mp 674 18359 2436
mp 671 18360 2436
mp 123 6710 18361
= 5858 874
imp 18363 89
all 18364
imp 18365 89
= 18281 613
= 18284 613
imp 18368 384
imp 18367 18369
imp 18366 18370
= 5889 1609
imp 18372 89
all 18373
imp 18374 89
+ 1483 469
= 18376 620
+ 18308 142
= 18378 620
imp 18379 219
imp 18377 18380
imp 18375 18381
all 18382
= 7394 6825
imp 18384 89
all 18385
imp 18386 89
+ 7428 613
= 18388 791
imp 18389 18324
imp 18387 18390
all 18391
all 18392
spec 18343 127 18354
spec 18393 17 18394
spec 18383 5 18395
spec 18371 1 18396
mp 668 18397 2436
mp 671 18398 2436
mp 674 18399 2436
mp 219 18362 18400
subst 278 5 1 18401 6518
subst 952 1 5 18402 7616
refl 18269
law 18404
subst 18286 5 1 18403 18405
= 1 18295
refl 673
law 18408
subst 18407 673 469 2436 18409
subst 18283 673 18269 18406 18410
subst 18282 469 18269 18411 2436
mp 18270 18280 18412
mp 10125 2436 18413
intro 18414
gen 18415
mp 18268 2436 18416
intro 18417
dne 18418
mp 37 2436 18419
intro 18420
gen 18421
mp 691 2436 18422
intro 18423
dne 18424
intro 18425
mp 699 2436 2436
intro 18427
intro 18428
mp 701 2436 18429
intro 18430
dne 18431
mp 699 18426 18432
intro 18433
mp 407 2436 2436
intro 18435
intro 18436
mp 701 2436 18437
intro 18438
dne 18439
mp 407 18434 18440
intro 18441
mp 702 18442 2436
intro 18443
mp 692 2436 2436
intro 18445
intro 18446
mp 694 2436 18447
intro 18448
dne 18449
mp 692 18444 18450
intro 18451
mp 687 2436 2436
intro 18453
intro 18454
mp 694 2436 18455
intro 18456
dne 18457
mp 687 18452 18458
intro 18459
mp 695 18460 2436
intro 18461
intro 18462
gen 18463
gen 18464
gen 18465
gen 18466
mp 708 18266 18467
intro 18468
s 18281
+ 18470 1
= 18471 18281
imp 18472 89
all 18473
imp 18474 89
spec 196 670 2436
+ 18295 1
= 18477 18281
imp 18478 89
all 18479
imp 18480 89
= 18471 18295
imp 18482 89
all 18483
imp 18484 89
+ 10746 469
s 18486
+ 18487 1
+ 14468 142
= 18488 18489
imp 18490 89
all 18491
imp 18492 89
+ 18489 1
= 18494 5
imp 18495 89
all 18496
imp 18497 89
= 18488 5
imp 18499 89
all 18500
imp 18501 89
imp 18498 18502
imp 18493 18503
* 1609 142
+ 18505 613
s 18506
+ 18507 1
= 18508 17
imp 18509 89
all 18510
imp 18511 89
= 18508 5
imp 18513 89
all 18514
imp 18515 89
imp 123 18516
imp 18512 18517
all 18518
s 670
spec 140 18520 2436
spec 18519 673 18521
spec 18504 670 18522
+ 10302 664
+ 18524 1
= 18525 18295
imp 18526 89
all 18527
imp 18528 89
= 18471 18524
imp 18530 89
all 18531
imp 18532 89
+ 10746 874
= 18488 18534
imp 18535 89
all 18536
imp 18537 89
+ 18534 1
= 18539 5
imp 18540 89
all 18541
imp 18542 89
imp 18543 18502
imp 18538 18544
+ 669 662
spec 18519 18546 18521
spec 18545 673 18547
+ 10302 662
+ 18549 1
= 18550 18524
imp 18551 89
all 18552
imp 18553 89
= 18471 18549
imp 18555 89
all 18556
imp 18557 89
+ 10746 664
= 18488 18559
imp 18560 89
all 18561
imp 18562 89
+ 18559 1
= 18564 5
imp 18565 89
all 18566
imp 18567 89
imp 18568 18502
imp 18563 18569
+ 669 403
spec 18519 18571 18521
spec 18570 18546 18572
= 18520 18571
= 18470 1
imp 18575 18502
spec 125 18520 2436
spec 18576 18571 18577
= 1 18549
addS 669 127
law 18580
refl 18571
law 18582
subst 18579 18571 18520 18581 18583
mp 18574 18578 18584
mp 18558 18573 18585
= 14456 10302
imp 18587 89
all 18588
imp 18589 89
+ 10746 1
= 18591 10746
imp 18592 89
all 18593
imp 18594 89
+ 10746 5
= 18564 18596
imp 18597 89
all 18598
imp 18599 89
imp 6739 18600
imp 18595 18601
+ 18505 1
= 18603 18505
imp 18604 89
all 18605
imp 18606 89
+ 18505 17
+ 18608 1
+ 18505 5
= 18609 18610
imp 18611 89
all 18612
imp 18613 89
imp 123 18614
imp 18607 18615
all 18616
+ 13008 1
= 18618 127
imp 18619 89
all 18620
imp 18621 89
+ 13008 17
+ 18623 1
= 18624 150
imp 18625 89
all 18626
imp 18627 89
imp 123 18628
imp 18622 18629
all 18630
all 18631
spec 159 669 2436
spec 18632 669 18633
spec 18617 403 18634
spec 18602 662 18635
spec 107 669 2436
mp 18590 18636 18637
mp 668 18638 2436
mp 18554 18586 18639
mp 18533 18548 18640
+ 1268 1
= 18642 18295
imp 18643 89
all 18644
imp 18645 89
= 18525 1268
imp 18647 89
all 18648
imp 18649 89
= 18539 14468
imp 18651 89
all 18652
imp 18653 89
= 14469 5
imp 18655 89
all 18656
imp 18657 89
imp 18658 18543
imp 18654 18659
+ 18505 1609
+ 18661 1
= 18662 17
imp 18663 89
all 18664
imp 18665 89
= 18662 5
imp 18667 89
all 18668
imp 18669 89
imp 123 18670
imp 18666 18671
all 18672
spec 140 18546 2436
spec 18673 672 18674
spec 18660 673 18675
* 664 183
+ 18677 1
= 18678 1268
imp 18679 89
all 18680
imp 18681 89
= 18525 18677
imp 18683 89
all 18684
imp 18685 89
* 874 403
= 18539 18687
imp 18688 89
all 18689
imp 18690 89
+ 18687 1
= 18692 5
imp 18693 89
all 18694
imp 18695 89
imp 18696 18543
imp 18691 18697
* 662 6
spec 18673 18699 18674
spec 18698 672 18700
= 18546 18699
= 18524 1
imp 18703 18543
spec 125 18546 2436
spec 18704 18699 18705
= 1 18677
mulS 662 5
law 18708
refl 18699
law 18710
subst 18707 18699 18546 18709 18711
mp 18702 18706 18712
mp 18686 18701 18713
= 18692 1483
imp 18715 89
all 18716
imp 18717 89
imp 5275 18718
imp 10745 18719
= 7394 1609
imp 18721 89
all 18722
imp 18723 89
= 15477 7428
imp 18725 89
all 18726
imp 18727 89
imp 123 18728
imp 18724 18729
all 18730
= 12907 127
imp 18732 89
all 18733
imp 18734 89
* 6825 17
+ 18736 1
= 18737 163
imp 18738 89
all 18739
imp 18740 89
imp 123 18741
imp 18735 18742
all 18743
all 18744
spec 172 662 2436
spec 18745 662 18746
spec 18731 6 18747
spec 18720 1 18748
mp 10741 18749 10784
mp 201 18750 2436
mp 18682 18714 18751
mp 18650 18676 18752
= 673 673
spec 18644 17 2436
mp 18754 18755 18409
intro 18756
mp 18646 18753 18757
mp 18529 18641 18758
mp 18485 18523 18759
= 673 670
= 18295 1
imp 18762 18498
spec 125 673 2436
spec 18763 670 18764
= 1 18281
refl 670
law 18767
subst 18766 670 469 2436 18768
subst 18762 469 670 18769 2436
mp 18761 18765 18770
mp 18481 18760 18771
mp 18475 18476 18772
intro 18773
mp 201 18774 5305
intro 18775
dne 18776
intro 18777
intro 18778
intro 18779
gen 18780
gen 18781
gen 18782
gen 18783
gen 18784
gen 18785
mp 683 18469 18786
intro 18787
mp 219 15969 13598
subst 952 1 5 2436 7616
mp 119 9267 18790
mp 123 2436 18791
intro 18792
mp 960 18789 18793
intro 18794
gen 18795
gen 18796
mp 661 18788 18797
intro 18798
+ 5 257
= 18800 142
spec 17671 257 2436
* 5 529
+ 17 18803
= 18804 1
spec 5108 257 5109
subst 18805 258 142 18241 18806
mp 18801 18802 18807
intro 18808
mp 17673 2436 18809
intro 18810
gen 18811
mp 261 18234 18812
intro 18813
dne 18814
intro 18815
gen 18816
gen 18817
gen 18818
gen 18819
mp 658 18799 18820
intro 18821
* 6 469
s 18823
* 18824 1
* 17525 17
s 18826
= 18825 18827
imp 18828 89
all 18829
imp 18830 89
imp 1902 18831
all 18832
imp 18833 89
all 18834
imp 219 473
imp 349 18836
all 18837
* 6 613
s 18839
* 18840 1
* 12604 17
s 18842
= 18841 18843
imp 18844 89
all 18845
imp 18846 89
imp 524 18847
all 18848
imp 18849 89
all 18850
imp 18851 89
imp 18838 18852
imp 464 18853
spec 543 17 2436
spec 18854 5 18855
mp 594 18856 2436
mp 601 18857 2436
+ 17530 127
= 5 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18097 18864
imp 18865 89
imp 800 17223
imp 784 18867
all 18868
all 18869
imp 18870 89
imp 18866 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
s 18236
* 528 469
+ 18878 17
* 18877 18879
+ 469 18880
= 18881 563
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 561 18886
imp 18887 89
* 17552 127
s 18889
* 17551 620
+ 18891 142
* 18890 18892
+ 620 18893
= 18894 622
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
imp 619 18899
imp 18900 89
imp 629 18901
imp 612 18902
all 18903
all 18904
imp 18905 89
imp 18888 18906
imp 18907 89
s 422
* 251 142
+ 18910 5
* 18909 18911
+ 142 18912
spec 18874 18913 2436
= 25 528
imp 18915 89
all 18916
imp 18917 89
spec 14557 251 14558
= 143 528
imp 18920 89
all 18921
imp 18922 89
= 128 469
imp 18924 89
all 18925
imp 18926 89
imp 7362 136
imp 18927 18928
spec 9767 127 9768
spec 18929 251 18930
mp 6527 18931 2436
+ 12504 1
= 18933 528
imp 18934 89
all 18935
imp 18936 89
= 143 12504
imp 18938 89
all 18939
imp 18940 89
* 51 469
= 7358 18942
imp 18943 89
all 18944
imp 18945 89
+ 18942 1
= 18947 5
imp 18948 89
all 18949
imp 18950 89
imp 18951 7362
imp 18946 18952
= 8114 17
imp 18954 89
all 18955
imp 18956 89
imp 123 8118
imp 18957 18958
all 18959
spec 140 127 2436
spec 18960 10898 18961
spec 18953 251 18962
= 127 10898
spec 13459 10898 13460
= 1 12504
spec 56 127 2436
refl 10898
law 18968
subst 18966 10898 127 18967 18969
mp 18964 18965 18970
mp 18941 18963 18971
= 18947 669
imp 18973 89
all 18974
imp 18975 89
imp 7362 18976
imp 13808 18977
= 231 664
imp 18979 89
all 18980
imp 18981 89
+ 5073 1
= 18983 1268
imp 18984 89
all 18985
imp 18986 89
imp 123 18987
imp 18982 18988
all 18989
= 18983 163
imp 18991 89
all 18992
imp 18993 89
imp 123 18994
imp 594 18995
all 18996
all 18997
spec 172 51 2436
spec 18998 183 18999
spec 18990 127 19000
spec 18978 127 19001
mp 8270 19002 8272
spec 107 127 2436
mp 14830 19003 19004
mp 18937 18972 19005
mp 18923 18932 19006
mp 18918 18919 19007
mp 561 2436 19008
* 1 18911
+ 19010 142
* 19011 252
+ 19012 5
= 18913 19013
spec 18883 19011 2436
s 571
* 19016 18879
+ 469 19017
* 1 18879
+ 19019 469
* 19020 529
+ 19021 17
= 19018 19022
s 18098
* 17524 613
+ 19025 5
* 19024 19026
+ 613 19027
* 1 19026
+ 19029 613
* 19030 17525
+ 19031 5
= 19028 19032
all 19033
s 18121
* 17551 17
+ 19036 5
* 19035 19037
+ 17 19038
* 1 19037
+ 19040 17
* 19041 17552
+ 19042 5
= 19039 19043
all 19044
all 19045
spec 556 251 2436
spec 19046 142 19047
spec 19034 5 19048
spec 19023 1 19049
mp 19014 19015 19050
intro 19051
mp 18885 19009 19052
intro 19053
mp 18888 2436 19054
= 18176 18893
imp 19056 89
all 19057
imp 19058 89
* 16768 1
= 19060 5
imp 19061 89
all 19062
imp 19063 89
+ 791 5
= 19065 16805
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
imp 16804 19070
imp 19071 89
imp 19064 19072
imp 16812 19073
+ 19025 127
* 18827 19075
= 184 16814
imp 19077 89
all 19078
imp 19079 89
+ 16819 17
= 824 19081
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19080 19086
imp 19087 89
* 16814 1
= 19089 5
imp 19090 89
all 19091
imp 19092 89
+ 824 5
= 19094 19081
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
imp 19080 19099
imp 19100 89
imp 19093 19101
imp 19088 19102
all 19103
= 184 17328
imp 19105 89
all 19106
imp 19107 89
+ 17333 17
= 7457 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19108 19114
imp 19115 89
* 17328 1
= 19117 5
imp 19118 89
all 19119
imp 19120 89
+ 7457 5
= 19122 19109
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 19108 19127
imp 19128 89
imp 19121 19129
imp 19116 19130
all 19131
all 19132
= 8594 563
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 561 19138
imp 19139 89
+ 8594 5
= 19141 563
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 561 19146
imp 19147 89
imp 575 19148
imp 19140 19149
all 19150
all 19151
all 19152
spec 589 613 2436
spec 19153 469 19154
spec 19133 5 19155
spec 19104 1 19156
spec 19074 19076 19157
mp 629 19158 2436
= 18176 18890
imp 19160 89
all 19161
imp 19162 89
* 874 620
s 19164
* 19165 142
s 19166
= 19060 19167
imp 19168 89
all 19169
imp 19170 89
* 19167 5
= 19060 19172
imp 19173 89
all 19174
imp 19175 89
imp 19171 19176
= 19089 17
imp 19178 89
all 19179
imp 19180 89
= 19089 69
imp 19182 89
all 19183
imp 19184 89
imp 19181 19185
all 19186
spec 369 18824 2436
spec 19187 18827 19188
spec 19177 19075 19189
* 6 620
s 19191
* 19192 1
= 19193 19167
imp 19194 89
all 19195
imp 19196 89
imp 8075 19197
spec 19198 5 2436
mp 612 19199 2436
mp 19163 19190 19200
mp 19059 19159 19201
intro 19202
intro 19203
gen 19204
gen 19205
mp 18905 19055 19206
intro 19207
mp 18908 18914 19208
intro 19209
mp 18876 2436 19210
intro 19211
gen 19212
mp 18835 18858 19213
intro 19214
dne 19215
intro 19216
intro 19217
intro 19218
gen 19219
gen 19220
gen 19221
gen 19222
mp 653 18822 19223
intro 19224
mp 561 2436 2436
intro 19226
intro 19227
mp 569 2436 19228
intro 19229
dne 19230
mp 561 2436 19231
mp 567 2436 2436
intro 19233
intro 19234
mp 569 2436 19235
intro 19236
dne 19237
+ 613 17
= 19239 18859
imp 19240 89
all 19241
imp 19242 89
= 18098 17
imp 19244 89
all 19245
+ 17557 142
= 8958 19247
imp 19248 89
all 19249
imp 19250 89
* 8 17525
+ 19252 127
= 19239 19253
spec 19249 8 2436
* 18 17552
+ 19256 142
= 5749 19257
* 5 17525
+ 19259 127
= 1 620
refl 613
law 19262
subst 19261 613 19260 2436 19263
* 17 17552
+ 19265 142
+ 19266 1
= 19267 19257
* 17552 5
= 1 19269
refl 18098
law 19271
subst 19270 18098 17 2436 19272
subst 1571 17 18098 19273 8408
+ 19266 19269
= 19275 1
* 142 469
* 1 19277
* 5 19277
* 5 469
+ 19280 127
+ 19279 19281
+ 5 19282
+ 11720 19283
+ 19278 19284
+ 1 19285
= 1 19257
= 19257 1
+ 19279 19280
+ 5 19289
+ 11720 19290
+ 19278 19291
+ 1 19292
+ 19293 127
* 469 613
* 5 19295
* 5 613
* 17 19295
* 17 613
+ 19298 19299
+ 17 19300
+ 19297 19301
+ 19296 19302
+ 5 19303
+ 19304 142
= 19305 1
+ 19292 127
+ 1 19307
+ 19303 142
+ 5 19309
= 19310 8
= 19309 1
+ 19291 127
+ 19278 19313
+ 19302 142
+ 19296 19315
+ 19296 1
= 19316 19317
= 19315 1
+ 19290 127
+ 11720 19320
+ 19301 142
+ 19297 19322
+ 19297 1
= 19323 19324
= 19322 1
+ 19289 127
+ 5 19327
+ 19300 142
+ 17 19329
= 19330 25
+ 19300 1
+ 19299 1
+ 19298 19333
= 19332 19334
* 613 620
* 127 19336
+ 19337 5
+ 19338 1
+ 19337 8
= 19339 19340
all 19341
spec 23 19279 2436
spec 19342 19280 19343
spec 19335 127 19344
refl 19328
law 19346
subst 19331 19327 19282 19345 19347
+ 19301 1
+ 17 19332
= 19349 19350
spec 5162 19289 5163
spec 19351 127 19352
subst 19326 19328 19283 19348 19353
refl 19321
law 19355
subst 19325 19320 19283 19354 19356
+ 19302 1
+ 19297 19349
= 19358 19359
* 17 620
+ 19361 5
+ 19362 1
+ 19361 8
= 19363 19364
all 19365
spec 23 11720 2436
spec 19366 19290 19367
spec 19360 127 19368
subst 19319 19321 19284 19357 19369
refl 19314
law 19371
subst 19318 19313 19284 19370 19372
+ 19303 1
+ 19296 19358
= 19374 19375
* 17 19336
+ 19377 5
+ 19378 1
+ 19377 8
= 19379 19380
all 19381
spec 23 19278 2436
spec 19382 19291 19383
spec 19376 127 19384
subst 19312 19314 19285 19373 19385
refl 19308
law 19387
subst 19311 19307 19285 19386 19388
+ 19304 1
+ 5 19374
= 19390 19391
spec 23 1 2436
spec 22 19292 19393
spec 19392 127 19394
subst 19306 19308 19286 19389 19395
= 19257 8711
= 19256 1
+ 19277 469
+ 51 19399
* 13 19400
+ 5 17
+ 19295 613
+ 51 19403
* 19402 19404
= 19405 1
+ 19278 11720
+ 1 19407
+ 19408 19290
+ 19296 19297
+ 5 19410
+ 19411 19301
= 19412 1
+ 19407 19290
+ 1 19414
+ 19410 19301
+ 5 19416
= 19417 8
+ 19410 1
+ 19296 19324
= 19419 19420
spec 19382 11720 19383
spec 19421 19290 19422
refl 19415
law 19424
subst 19418 19414 19292 19423 19425
+ 19411 1
+ 5 19419
= 19427 19428
spec 22 19407 19393
spec 19429 19290 19430
subst 19413 19415 19293 19426 19431
* 1 19400
* 5 19400
+ 19433 19434
* 5 19404
* 17 19404
+ 19436 19437
= 19438 1
+ 19408 19434
+ 19411 19437
= 19441 19427
= 19437 1
* 5 19399
+ 11820 19444
* 17 51
* 17 19403
+ 19446 19447
= 19448 1
+ 5 19444
+ 17 19447
= 19451 25
+ 19295 1
* 17 19453
+ 19298 70
= 19454 19455
* 127 8
+ 163 358
= 19457 19458
all 19459
spec 74 5 2436
spec 19460 19277 19461
spec 19456 469 19462
refl 19450
law 19464
subst 19452 19444 19289 19463 19465
+ 1 19447
= 19448 19467
refl 19445
law 19469
subst 19468 11820 5 14637 19470
subst 19449 19450 19290 19466 19471
* 17 231
+ 19446 70
= 19473 19474
spec 19460 51 19461
spec 19475 19399 19476
subst 19443 19445 19290 19472 19477
refl 19440
law 19479
subst 19442 19434 19290 19478 19480
+ 1 19437
= 19438 19482
= 19436 1
* 1 19399
+ 52 19485
* 5 19403
+ 11820 19487
= 19488 1
+ 1 19485
+ 5 19487
= 19491 8
* 5 19453
+ 19296 59
= 19493 19494
spec 73 19277 11830
spec 19495 469 19496
refl 19490
law 19498
subst 19492 19485 19407 19497 19499
+ 1 19487
= 19488 19501
refl 19486
law 19503
subst 19502 52 1 11838 19504
subst 19489 19490 19408 19500 19505
spec 11845 19399 11846
subst 19484 19486 19408 19506 19507
refl 19435
law 19509
subst 19483 19433 19408 19508 19510
subst 19439 19440 19409 19481 19511
* 19402 1
+ 59 70
= 19513 19514
spec 80 1 2436
spec 79 5 19516
spec 19515 19400 19517
subst 19406 19435 19409 19512 19518
subst 19406 19409 19293 19432 19519
* 13 17525
* 19402 17552
= 19522 19513
= 17552 1
+ 19399 51
+ 19403 51
= 19526 1
+ 51 469
+ 19277 19528
+ 19295 231
+ 51 19453
= 19530 19531
+ 19336 8
+ 19336 1
+ 5 19534
= 19533 19535
all 19536
spec 34 19277 2436
spec 19537 51 19538
spec 19532 469 19539
+ 19277 9626
+ 613 51
+ 19295 19542
= 19543 19453
+ 1 613
= 8114 19545
spec 15 469 2436
spec 19546 51 19547
refl 19541
law 19549
subst 19544 9626 19528 19548 19550
+ 19403 1
+ 19295 8114
= 19552 19553
+ 19336 5
+ 19555 1
= 19556 19533
all 19557
spec 23 19277 2436
spec 19558 469 19559
spec 19554 51 19560
subst 19527 19541 19529 19551 19561
subst 19527 19529 19400 19540 19562
s 19399
= 1 19526
+ 19399 0
s 19566
+ 19403 0
s 19568
= 19569 208
add0 19399
law 19571
refl 19567
law 19573
subst 19570 19566 19399 19572 19574
addS 19399 0
law 19576
subst 19527 19567 19564 19575 19577
refl 19525
law 19579
subst 19565 19525 19564 19578 19580
= 17552 208
= 17551 1
* 8740 469
* 19528 613
= 19585 1
+ 469 19277
spec 19546 19277 19547
+ 18942 19277
* 51 613
+ 19590 19295
+ 1 19295
= 19591 19592
spec 56 469 2436
refl 19589
law 19595
subst 19593 18942 469 19594 19596
* 19528 1
+ 55 11064
= 19598 19599
spec 3326 142 3327
spec 19600 469 19601
subst 19586 19589 19587 19597 19602
subst 19586 19587 19399 19588 19603
* 1 613
= 17551 19605
= 664 1
= 1 9626
= 9626 1
= 9232 208
add0 142
law 19611
refl 9698
law 19613
subst 19610 9697 142 19612 19614
addS 142 0
law 19616
subst 19609 9698 662 19615 19617
refl 8708
law 19619
subst 19608 8708 662 19618 19620
subst 19607 8708 8740 9632 19621
refl 17524
law 19623
subst 19606 662 8740 19622 19624
subst 19583 19584 19399 19604 19625
refl 17525
law 19627
subst 19582 17524 19399 19626 19628
subst 19524 19564 19525 19581 19629
subst 19524 19525 19400 19563 19630
refl 19521
law 19632
subst 19523 17525 19400 19631 19633
= 19256 17557
spec 5108 1 5109
refl 19252
law 19637
subst 19635 8 13 19636 19638
subst 19398 19521 19401 19634 19639
subst 19398 19401 19293 19520 19640
refl 19253
law 19642
subst 19397 19252 19293 19641 19643
subst 19288 19294 19286 19396 19644
subst 19287 19253 19286 19645 19643
+ 19283 19408
+ 19299 142
+ 19298 19648
+ 17 19649
+ 19650 19411
= 19651 1
+ 11720 19282
+ 19278 19653
+ 1 19654
+ 5 19655
+ 19297 19649
+ 19296 19657
+ 5 19658
+ 17 19659
= 19660 1
+ 5 19654
+ 1 19662
+ 17 19658
+ 5 19664
= 19665 8
= 19664 1
+ 5 19653
+ 19278 19668
+ 17 19657
+ 19296 19670
= 19671 19317
+ 17 19324
+ 19297 25
= 19673 19674
spec 5051 11720 5052
spec 19675 19282 19676
refl 19669
law 19678
subst 19672 19668 19284 19677 19679
+ 17 19317
+ 19296 25
= 19681 19682
spec 5051 19278 5052
spec 19683 19653 19684
subst 19667 19669 19285 19680 19685
refl 19663
law 19687
subst 19666 19662 19285 19686 19688
spec 5051 1 5052
spec 32 19654 19690
subst 19661 19663 19286 19689 19691
+ 19282 19408
+ 5 19693
+ 19649 19411
+ 17 19695
= 19696 25
= 19695 1
+ 11720 19281
+ 19278 19699
+ 1 19700
+ 19279 19701
+ 19297 19648
+ 19296 19703
+ 5 19704
+ 19298 19705
= 19706 1
+ 19279 19700
+ 1 19708
+ 19298 19704
+ 5 19710
= 19711 8
= 19710 1
+ 19279 19699
+ 19278 19714
+ 19298 19703
+ 19296 19716
= 19717 19317
+ 19298 19324
+ 19298 1
+ 19297 19720
= 19719 19721
+ 19337 1
+ 5 19723
= 19340 19724
all 19725
spec 34 19279 2436
spec 19726 11720 19727
spec 19722 19281 19728
refl 19715
law 19730
subst 19718 19714 19653 19729 19731
+ 19298 19317
+ 19296 19720
= 19733 19734
spec 19726 19278 19727
spec 19735 19699 19736
subst 19713 19715 19654 19732 19737
refl 19709
law 19739
subst 19712 19708 19654 19738 19740
+ 19298 8
+ 5 19720
= 19742 19743
spec 19726 1 19727
spec 19744 19700 19745
subst 19707 19709 19655 19741 19746
+ 19281 19408
+ 19279 19748
+ 19648 19411
+ 19298 19750
= 19751 19720
= 19750 1
+ 11720 127
+ 19278 19754
+ 1 19755
+ 19280 19756
+ 19297 142
+ 19296 19758
+ 5 19759
+ 19299 19760
= 19761 1
+ 19280 19755
+ 1 19763
+ 19299 19759
+ 5 19765
= 19766 8
= 19765 1
+ 19280 19754
+ 19278 19769
+ 19299 19758
+ 19296 19771
= 19772 19317
+ 19299 19324
+ 19297 19333
= 19774 19775
* 127 620
+ 19777 8
+ 19777 1
+ 5 19779
= 19778 19780
all 19781
spec 34 19280 2436
spec 19782 11720 19783
spec 19776 127 19784
refl 19770
law 19786
subst 19773 19769 19699 19785 19787
+ 19299 19317
+ 19296 19333
= 19789 19790
spec 19782 19278 19783
spec 19791 19754 19792
subst 19768 19770 19700 19788 19793
refl 19764
law 19795
subst 19767 19763 19700 19794 19796
+ 19299 8
+ 5 19333
= 19798 19799
spec 19782 1 19783
spec 19800 19755 19801
subst 19762 19764 19701 19797 19802
+ 127 19408
+ 19280 19804
+ 142 19411
+ 19299 19806
= 19807 19333
= 19806 1
+ 127 19407
+ 1 19810
+ 142 19410
+ 5 19812
= 19813 8
= 19812 1
+ 127 11720
+ 19278 19816
+ 142 19297
+ 19296 19818
= 19819 19317
spec 8712 11720 8713
refl 19817
law 19822
subst 19820 19816 19754 19821 19823
+ 142 19317
+ 19296 143
= 19825 19826
spec 8724 19278 8725
spec 19827 11720 19828
subst 19815 19817 19755 19824 19829
refl 19811
law 19831
subst 19814 19810 19755 19830 19832
spec 8724 1 8725
spec 5774 19407 19834
subst 19809 19811 19756 19833 19835
refl 19805
law 19837
subst 19808 19804 19756 19836 19838
+ 19648 1
+ 19299 143
= 19840 19841
+ 19777 5
+ 19843 1
= 19844 19778
all 19845
spec 23 19280 2436
spec 19846 127 19847
spec 19842 19408 19848
subst 19753 19805 19757 19839 19849
subst 19753 19757 19701 19803 19850
refl 19749
law 19852
subst 19752 19748 19701 19851 19853
+ 19649 1
+ 19298 19840
= 19855 19856
spec 19342 19281 19343
spec 19857 19408 19858
subst 19698 19749 19702 19854 19859
subst 19698 19702 19655 19747 19860
refl 19694
law 19862
subst 19697 19693 19655 19861 19863
+ 19650 1
+ 17 19855
= 19865 19866
spec 5162 19282 5163
spec 19867 19408 19868
subst 19652 19694 19656 19864 19869
subst 19652 19656 19286 19692 19870
+ 19283 18098
+ 19650 19269
= 19873 19865
= 19269 1
* 19400 1
* 19404 5
= 19877 1
* 19399 1
+ 55 19879
* 19403 5
+ 232 19881
= 19882 1
+ 1 19879
+ 5 19881
= 19885 8
= 19881 1
* 19277 1
+ 19888 11064
* 19295 5
+ 19890 13554
= 19891 1
+ 19278 11064
+ 19296 13554
= 19894 19317
= 11075 19605
spec 66 469 2436
spec 19896 1 19897
refl 19893
law 19899
subst 19895 11064 11720 19898 19900
= 19891 13619
= 19890 1
* 142 11720
* 469 19297
= 19905 1
* 11690 469
* 19280 1
* 5 11064
= 19908 19909
spec 86 1 2436
spec 85 142 19911
spec 19910 469 19912
* 11055 469
* 11712 613
= 19915 19605
refl 19914
law 19917
subst 19916 11055 11690 11723 19918
= 1 19915
* 11712 1
* 469 59
= 19921 19922
spec 15912 1 15913
spec 19923 469 19924
subst 19920 19914 19904 19925 19918
subst 19906 19914 19907 19919 19926
subst 19906 19907 19278 19913 19927
* 142 11064
* 469 13554
= 19930 11064
refl 19929
law 19932
subst 19931 11064 11720 19898 19933
* 19295 1
* 469 11075
= 19935 19936
spec 15912 469 15913
spec 19937 1 19938
subst 19903 19929 19904 19934 19939
subst 19903 19904 19278 19928 19940
refl 19889
law 19942
subst 19902 19888 19278 19941 19943
subst 19892 19893 19407 19901 19944
* 19403 1
+ 19935 11075
= 19946 19947
* 19555 1
* 19336 1
+ 19950 59
= 19949 19951
all 19952
spec 80 19277 2436
spec 19953 469 19954
spec 19948 1 19955
subst 19887 19889 19407 19945 19956
refl 19884
law 19958
subst 19886 19879 19407 19957 19959
+ 1 19881
= 19882 19961
refl 19880
law 19963
subst 19962 55 1 11754 19964
subst 19883 19884 19408 19960 19965
* 19404 1
+ 55 19946
= 19967 19968
spec 3326 19399 3327
spec 19969 1 19970
subst 19878 19880 19408 19966 19971
= 19269 64
subst 19973 17525 19400 19631 19272
subst 19875 19876 19408 19972 19974
refl 19872
law 19976
subst 19874 18098 19408 19975 19977
+ 1 19269
= 19275 19979
= 19266 1
= 19266 8711
= 19265 1
= 19265 70
refl 19259
law 19985
subst 19984 17525 19400 19631 19986
subst 19983 19434 19290 19478 19987
refl 19260
law 19989
subst 19982 19259 19290 19988 19990
subst 19981 19320 19283 19354 19991
+ 19260 18098
refl 19993
law 19994
subst 19980 19260 19283 19992 19995
subst 19276 19872 19647 19978 19996
subst 19276 19647 19286 19871 19997
subst 19276 19286 19253 19646 19998
subst 19268 18098 17 19274 19999
subst 19258 19260 613 19264 20000
mp 19254 19255 20001
intro 20002
mp 19251 2436 20003
intro 20004
gen 20005
mp 19246 2436 20006
intro 20007
dne 20008
mp 19243 2436 20009
intro 20010
gen 20011
mp 566 19238 20012
intro 20013
dne 20014
mp 580 19232 20015
intro 20016
intro 20017
intro 20018
gen 20019
gen 20020
gen 20021
gen 20022
gen 20023
mp 590 19225 20024
intro 20025
+ 14688 17
* 767 20027
+ 127 20028
= 20029 1
* 1 11716
* 17 127
* 1 20032
* 17 14651
* 1 20034
+ 17 20032
+ 5 20036
+ 20035 20037
+ 20033 20038
+ 20031 20039
+ 64 20040
* 5 20027
+ 20042 127
* 20043 662
+ 20044 17
= 1 20045
= 20045 1
+ 20035 20036
+ 20033 20048
+ 20031 20049
+ 64 20050
+ 20051 5
* 5 15263
* 127 142
* 5 20054
* 127 14704
* 5 20056
+ 127 20054
+ 20057 20058
+ 20055 20059
+ 20053 20060
+ 14605 20061
+ 20062 17
= 20063 1
+ 20050 5
+ 64 20065
+ 20061 17
+ 14605 20067
+ 14605 1
= 20068 20069
= 20067 1
+ 20049 5
+ 20031 20072
+ 20060 17
+ 20053 20074
+ 20053 1
= 20075 20076
= 20074 1
+ 20048 5
+ 20033 20079
+ 20059 17
+ 20055 20081
+ 20055 1
= 20082 20083
= 20081 1
+ 20036 5
+ 20035 20086
+ 20058 17
+ 20057 20088
+ 20057 1
= 20089 20090
= 20088 1
+ 5 20032
+ 17 20093
+ 127 25
+ 17 128
= 20095 20096
spec 5775 5 5776
spec 20097 20032 20098
+ 20032 5
+ 17 20100
+ 20054 17
+ 127 20102
= 20103 128
+ 20054 1
+ 1 20054
= 20105 20106
spec 15 20032 2436
spec 20107 5 20108
refl 20101
law 20110
subst 20104 20100 20093 20109 20111
+ 20058 1
+ 127 20105
= 20113 20114
spec 11781 20032 11782
spec 20115 5 20116
subst 20092 20101 20094 20112 20117
subst 20092 20094 20037 20099 20118
refl 20087
law 20120
subst 20091 20086 20037 20119 20121
+ 20059 1
+ 20057 20113
= 20123 20124
* 142 14811
* 17 20126
+ 20127 5
+ 20128 1
+ 20127 8
= 20129 20130
all 20131
spec 23 20035 2436
spec 20132 20036 20133
spec 20125 5 20134
subst 20085 20087 20038 20122 20135
refl 20080
law 20137
subst 20084 20079 20038 20136 20138
+ 20060 1
+ 20055 20123
= 20140 20141
* 17 19277
+ 20143 5
+ 20144 1
+ 20143 8
= 20145 20146
all 20147
spec 23 20033 2436
spec 20148 20048 20149
spec 20142 5 20150
subst 20078 20080 20039 20139 20151
refl 20073
law 20153
subst 20077 20072 20039 20152 20154
+ 20061 1
+ 20053 20140
= 20156 20157
* 127 469
* 17 20159
+ 20160 5
+ 20161 1
+ 20160 8
= 20162 20163
all 20164
spec 23 20031 2436
spec 20165 20049 20166
spec 20158 5 20167
subst 20071 20073 20040 20155 20168
refl 20066
law 20170
subst 20070 20065 20040 20169 20171
+ 20062 1
+ 14605 20156
= 20173 20174
+ 20100 1
+ 20032 8
= 20176 20177
all 20178
spec 23 64 2436
spec 20179 20050 20180
spec 20175 5 20181
subst 20064 20066 20041 20172 20182
= 20045 42
= 20044 1
+ 20033 17
+ 64 20186
* 20187 6425
+ 20055 127
+ 14605 20189
* 20190 8740
= 20191 1
+ 64 20031
+ 20193 20049
+ 14605 20053
+ 20195 1
+ 14605 20076
= 20196 20197
spec 20179 20031 20180
spec 20198 20049 20199
* 64 6425
* 20186 6425
+ 20201 20202
* 14605 8740
* 20189 8740
+ 20204 20205
= 20206 1
+ 20193 20202
+ 20195 20205
= 20209 20196
= 20205 1
+ 20033 20035
+ 20212 20036
+ 20055 20057
+ 20214 1
+ 20055 20090
= 20215 20216
spec 20148 20035 20149
spec 20217 20036 20218
* 20033 6425
* 17 6425
+ 20220 20221
* 20055 8740
* 127 8740
+ 20223 20224
= 20225 1
+ 20212 20221
+ 20214 20224
= 20228 20215
= 20224 1
+ 19446 20032
* 127 51
+ 20232 20054
= 20233 20106
spec 53 17 2436
refl 20231
law 20236
subst 20234 19446 17 20235 20237
* 127 231
+ 20232 358
= 20239 20240
* 142 8
+ 12165 11055
= 20242 20243
all 20244
spec 74 17 2436
spec 20245 51 20246
spec 20241 127 20247
subst 20230 20231 20036 20238 20248
refl 20227
law 20250
subst 20229 20221 20036 20249 20251
+ 1 20224
= 20225 20253
= 20223 1
* 20033 51
* 20033 127
+ 20256 20257
* 20055 51
* 20055 142
+ 20259 20260
= 20261 1
+ 20033 20257
+ 20055 20260
= 20264 20083
= 20260 1
* 20032 127
* 1 20267
* 20054 142
* 5 20269
= 20270 59
* 20054 1
* 127 11055
= 20272 20273
= 15897 15892
all 20275
spec 86 17 2436
spec 20276 127 20277
spec 20274 127 20278
refl 20268
law 20280
subst 20271 20267 20034 20279 20281
* 20055 1
* 5 20272
= 20283 20284
spec 85 20032 19911
spec 20285 127 20286
subst 20266 20268 20035 20282 20287
refl 20263
law 20289
subst 20265 20257 20035 20288 20290
+ 1 20260
= 20261 20292
spec 53 20033 2436
refl 20258
law 20295
subst 20293 20256 20033 20294 20296
subst 20262 20263 20212 20291 20297
* 20055 231
+ 20259 20283
= 20299 20300
* 20143 8
* 20143 5
* 20143 1
+ 20303 20304
= 20302 20305
all 20306
spec 74 20033 2436
spec 20307 51 20308
spec 20301 127 20309
subst 20255 20258 20212 20298 20310
refl 20222
law 20312
subst 20254 20220 20212 20311 20313
subst 20226 20227 20213 20252 20314
* 20189 1
+ 20283 358
= 20316 20317
* 20144 1
+ 20304 59
= 20319 20320
all 20321
spec 80 20033 2436
spec 20322 17 20323
spec 20318 6425 20324
subst 20211 20222 20213 20315 20325
subst 20211 20213 20049 20219 20326
refl 20208
law 20328
subst 20210 20202 20049 20327 20329
+ 1 20205
= 20206 20331
= 20204 1
* 64 51
* 64 127
+ 20334 20335
* 14605 51
* 14605 142
+ 20337 20338
= 20339 1
+ 64 20335
+ 14605 20338
= 20342 20069
* 14605 1
* 5 70
= 20344 20345
spec 85 5 19911
spec 20346 127 20347
refl 20341
law 20349
subst 20343 20335 20031 20348 20350
+ 1 20338
= 20339 20352
spec 53 64 2436
refl 20336
law 20355
subst 20353 20334 64 20354 20356
subst 20340 20341 20193 20351 20357
* 14605 231
+ 20337 20344
= 20359 20360
* 20032 8
* 20032 5
* 20032 1
+ 20363 20364
= 20362 20365
all 20366
spec 74 64 2436
spec 20367 51 20368
spec 20361 127 20369
subst 20333 20336 20193 20358 20370
refl 20203
law 20372
subst 20332 20201 20193 20371 20373
subst 20207 20208 20194 20330 20374
* 20190 1
+ 20344 20316
= 20376 20377
* 20100 1
+ 20364 59
= 20379 20380
all 20381
spec 80 64 2436
spec 20382 20186 20383
spec 20378 6425 20384
subst 20192 20203 20194 20375 20385
subst 20192 20194 20051 20200 20386
* 20187 403
* 20190 662
= 20389 20376
refl 20388
law 20391
subst 20390 403 6425 9711 20392
* 1 662
= 20044 20394
= 20043 1
+ 64 20033
+ 20397 17
+ 14605 20055
+ 20399 1
+ 14605 20083
= 20400 20401
spec 20179 20033 20180
spec 20402 17 20403
= 20043 5749
= 20042 1
* 1 20093
* 5 25
+ 14605 59
= 20408 20409
spec 73 5 11830
spec 20410 20032 20411
= 20042 59
= 20027 1
= 20027 42
spec 15270 17 15271
refl 546
law 20417
subst 20415 453 20032 20416 20418
subst 20414 20100 20093 20109 20419
refl 549
law 20421
subst 20413 546 20093 20420 20422
subst 20406 20407 20397 20412 20423
refl 550
law 20425
subst 20405 549 20397 20424 20426
subst 20396 20398 20187 20404 20427
refl 551
law 20429
subst 20395 550 20187 20428 20430
subst 20185 20388 20188 20393 20431
subst 20185 20188 20051 20387 20432
refl 552
law 20434
subst 20184 551 20051 20433 20435
subst 20047 20052 20041 20183 20436
subst 20046 552 20041 20437 20435
+ 20035 20093
+ 20033 20439
+ 20031 20440
+ 64 20441
+ 17 20442
+ 17 20054
+ 20057 20444
+ 20055 20445
+ 20053 20446
+ 14605 20447
+ 127 20448
= 20449 1
+ 17 20441
+ 64 20451
+ 127 20447
+ 14605 20453
= 20454 20069
= 20453 1
+ 17 20440
+ 20031 20457
+ 127 20446
+ 20053 20459
= 20460 20076
= 20459 1
+ 17 20439
+ 20033 20463
+ 127 20445
+ 20055 20465
= 20466 20083
= 20465 1
+ 20035 20094
+ 127 20444
+ 20057 20470
= 20471 20090
refl 20469
law 20473
subst 20472 20094 20037 20099 20474
+ 127 20090
+ 20057 128
= 20476 20477
spec 5775 20035 5776
spec 20478 20093 20479
subst 20468 20469 20038 20475 20480
refl 20464
law 20482
subst 20467 20463 20038 20481 20483
+ 127 20083
+ 20055 128
= 20485 20486
spec 5775 20033 5776
spec 20487 20439 20488
subst 20462 20464 20039 20484 20489
refl 20458
law 20491
subst 20461 20457 20039 20490 20492
+ 127 20076
+ 20053 128
= 20494 20495
spec 5775 20031 5776
spec 20496 20440 20497
subst 20456 20458 20040 20493 20498
refl 20452
law 20500
subst 20455 20451 20040 20499 20501
+ 127 20069
+ 14605 128
= 20503 20504
spec 5775 64 5776
spec 20505 20441 20506
subst 20450 20452 20041 20502 20507
= 20029 128
= 20028 1
+ 1 11729
+ 51 20511
* 20512 20093
* 5 142
+ 5 20514
+ 51 20515
* 20516 20444
= 20517 1
+ 20031 20212
+ 64 20519
+ 20093 20520
+ 20053 20214
+ 14605 20522
+ 20444 20523
= 20524 1
+ 20035 20032
+ 20033 20526
+ 20031 20527
+ 64 20528
+ 5 20529
+ 20057 20054
+ 20055 20531
+ 20053 20532
+ 14605 20533
+ 17 20534
= 20535 1
+ 5 20528
+ 64 20537
+ 17 20533
+ 14605 20539
= 20540 20069
= 20539 1
+ 5 20527
+ 20031 20543
+ 17 20532
+ 20053 20545
= 20546 20076
= 20545 1
+ 5 20526
+ 20033 20549
+ 17 20531
+ 20055 20551
= 20552 20083
+ 17 20090
+ 20057 25
= 20554 20555
spec 5051 20035 5052
spec 20556 20032 20557
refl 20550
law 20559
subst 20553 20549 20439 20558 20560
+ 17 20083
+ 20055 25
= 20562 20563
spec 5051 20033 5052
spec 20564 20526 20565
subst 20548 20550 20440 20561 20566
refl 20544
law 20568
subst 20547 20543 20440 20567 20569
+ 17 20076
+ 20053 25
= 20571 20572
spec 5051 20031 5052
spec 20573 20527 20574
subst 20542 20544 20441 20570 20575
refl 20538
law 20577
subst 20541 20537 20441 20576 20578
+ 17 20069
+ 14605 25
= 20580 20581
spec 5051 64 5052
spec 20582 20528 20583
subst 20536 20538 20442 20579 20584
+ 20032 20520
+ 5 20586
+ 20054 20523
+ 17 20588
= 20589 25
= 20588 1
+ 20032 20519
+ 64 20592
+ 20054 20522
+ 14605 20594
= 20595 20069
= 20594 1
+ 20032 20212
+ 20031 20598
+ 20054 20214
+ 20053 20600
= 20601 20076
= 20600 1
+ 20032 20035
+ 20033 20604
+ 20054 20057
+ 20055 20606
= 20607 20083
spec 20107 20035 20108
refl 20605
law 20610
subst 20608 20604 20526 20609 20611
+ 20054 20083
+ 20055 20105
= 20613 20614
+ 19277 8
+ 19277 1
+ 5 20617
= 20616 20618
all 20619
spec 34 20032 2436
spec 20620 20033 20621
spec 20615 20035 20622
subst 20603 20605 20527 20612 20623
refl 20599
law 20625
subst 20602 20598 20527 20624 20626
+ 20054 20076
+ 20053 20105
= 20628 20629
spec 20620 20031 20621
spec 20630 20212 20631
subst 20597 20599 20528 20627 20632
refl 20593
law 20634
subst 20596 20592 20528 20633 20635
+ 20054 20069
+ 14605 20105
= 20637 20638
spec 20620 64 20621
spec 20639 20519 20640
subst 20591 20593 20529 20636 20641
refl 20587
law 20643
subst 20590 20586 20529 20642 20644
+ 20444 1
+ 17 20105
= 20646 20647
spec 5162 20032 5163
spec 20648 20520 20649
subst 20525 20587 20530 20645 20650
subst 20525 20530 20442 20585 20651
* 51 20093
* 20511 20093
+ 20653 20654
* 51 20444
* 20515 20444
+ 20656 20657
= 20658 1
+ 20093 20654
+ 20444 20657
= 20661 20646
= 20657 1
+ 20031 20035
+ 20397 20664
+ 20053 20057
+ 20399 20666
= 20667 1
+ 20033 20664
+ 64 20669
+ 20055 20666
+ 14605 20671
= 20672 20069
+ 20055 20076
+ 20053 20083
= 20674 20675
+ 20143 1
+ 5 20677
= 20146 20678
all 20679
spec 34 20033 2436
spec 20680 20031 20681
spec 20676 20035 20682
refl 20670
law 20684
subst 20673 20669 20519 20683 20685
spec 20402 20664 20403
subst 20668 20670 20520 20686 20687
* 11729 20093
+ 20407 20689
* 5 20444
* 20514 20444
+ 20691 20692
= 20693 1
+ 20397 20689
+ 20399 20692
= 20696 20400
= 20692 1
* 11729 5
* 11729 20032
+ 20699 20700
* 20514 17
* 20514 20054
+ 20702 20703
= 20704 1
+ 20031 20700
+ 20053 20703
= 20707 20076
= 20703 1
* 127 20032
* 1 20710
* 142 20054
* 5 20712
= 20713 59
= 20712 1
* 453 127
* 14688 142
= 20717 11690
refl 20716
law 20719
subst 20718 453 20032 20416 20720
= 1 20717
* 14688 1
* 142 358
= 20723 20724
all 19923
spec 86 127 2436
spec 20726 17 20727
spec 20725 127 20728
subst 20722 20716 20710 20729 20720
subst 20715 20716 20267 20721 20730
subst 20715 20267 20034 20279 20731
refl 20711
law 20733
subst 20714 20710 20034 20732 20734
* 20514 1
* 5 11055
= 20736 20737
spec 85 127 19911
spec 20738 20032 20739
subst 20709 20711 20035 20735 20740
refl 20706
law 20742
subst 20708 20700 20035 20741 20743
+ 1 20703
= 20704 20745
= 20702 1
* 1 163
* 5 161
= 20749 59
refl 20748
law 20751
subst 20750 163 11716 15272 20752
spec 20738 5 20739
subst 20747 20748 20031 20753 20754
refl 20701
law 20756
subst 20746 20699 20031 20755 20757
subst 20705 20706 20664 20744 20758
* 20514 25
+ 20702 20736
= 20760 20761
* 17 469
* 20763 8
* 20763 5
* 20763 1
+ 20765 20766
= 20764 20767
all 20768
spec 74 11729 2436
spec 20769 5 20770
spec 20762 20032 20771
subst 20698 20701 20664 20759 20772
refl 20695
law 20774
subst 20697 20689 20664 20773 20775
+ 1 20692
= 20693 20777
refl 20690
law 20779
subst 20778 20407 20397 20412 20780
subst 20694 20695 20665 20776 20781
* 20515 1
+ 59 20736
= 20783 20784
spec 79 11729 19516
spec 20785 20093 20786
subst 20663 20690 20665 20782 20787
subst 20663 20665 20520 20688 20788
refl 20660
law 20790
subst 20662 20654 20520 20789 20791
+ 1 20657
= 20658 20793
= 20656 1
* 51 20032
+ 232 20796
* 51 20054
+ 5073 20798
= 20799 1
+ 5 20796
+ 17 20798
= 20802 25
spec 56 20032 2436
refl 20801
law 20805
subst 20803 20796 20032 20804 20806
+ 1 20798
= 20799 20808
refl 20797
law 20810
subst 20809 232 5 5079 20811
subst 20800 20801 20093 20807 20812
* 51 25
+ 5073 55
= 20814 20815
spec 3306 5 3307
spec 20816 20032 20817
subst 20795 20797 20093 20813 20818
refl 20655
law 20820
subst 20794 20653 20093 20819 20821
subst 20659 20660 20521 20792 20822
* 20516 1
+ 55 20783
= 20824 20825
spec 3326 20511 3327
spec 20826 20093 20827
subst 20518 20655 20521 20823 20828
subst 20518 20521 20442 20652 20829
* 20512 546
* 20516 20027
= 20832 20824
refl 20831
law 20834
subst 20833 546 20093 20420 20835
* 1 20027
= 20028 20837
= 767 1
+ 20511 51
+ 20515 51
= 20841 1
+ 51 11729
+ 1 20843
+ 5 231
= 20845 3198
spec 34 1 2436
spec 33 51 20847
spec 20846 11729 20848
+ 11729 51
+ 1 20850
+ 20514 51
+ 5 20852
= 20853 8
+ 20514 1
+ 1 20514
= 20855 20856
spec 15 11729 2436
spec 20857 51 20858
refl 20851
law 20860
subst 20854 20850 20843 20859 20861
+ 20515 1
+ 5 20855
= 20863 20864
spec 22 11729 19393
spec 20865 51 20866
subst 20842 20851 20844 20862 20867
subst 20842 20844 20512 20849 20868
s 20511
= 1 20841
+ 20511 0
s 20872
+ 20515 0
s 20874
= 20875 208
add0 20511
law 20877
refl 20873
law 20879
subst 20876 20872 20511 20878 20880
addS 20511 0
law 20882
subst 20842 20873 20870 20881 20883
refl 20840
law 20885
subst 20871 20840 20870 20884 20886
= 767 208
= 669 1
* 6425 1
* 8740 5
= 20891 1
+ 55 358
+ 232 12165
= 20894 1
+ 1 358
+ 5 12165
= 20897 8
spec 15270 1 15271
refl 20896
law 20900
subst 20898 358 11729 20899 20901
+ 1 12165
= 20894 20903
refl 20893
law 20905
subst 20904 55 1 11754 20906
subst 20895 20896 20511 20902 20907
spec 15429 1 15430
subst 20892 20893 20511 20908 20909
= 669 64
refl 408
law 20912
subst 20911 403 6425 9711 20913
subst 20889 20890 20511 20910 20914
refl 545
law 20916
subst 20888 408 20511 20915 20917
subst 20839 20870 20840 20887 20918
subst 20839 20840 20512 20869 20919
refl 547
law 20921
subst 20838 545 20512 20920 20922
subst 20510 20831 20513 20836 20923
subst 20510 20513 20442 20830 20924
refl 548
law 20926
subst 20509 547 20442 20925 20927
subst 20030 20443 20041 20508 20928
subst 20030 20041 552 20438 20929
gen 20930
gen 20931
gen 20932
gen 20933
mp 557 20026 20934
intro 20935
imp 524 18831
all 20937
imp 20938 89
all 20939
imp 20940 89
imp 219 20941
all 20942
spec 20942 1 2436
mp 107 20944 15172
intro 20945
imp 407 18831
all 20947
imp 20948 89
all 20949
imp 20950 89
imp 484 20951
imp 20942 20952
all 20953
imp 7777 535
all 20955
imp 20956 89
all 20957
imp 20958 89
imp 112 20959
ind 20942
* 6 127
s 20962
* 20963 1
* 252 0
s 20965
= 20964 20966
imp 20967 89
all 20968
imp 20969 89
imp 7777 20970
all 20971
spec 20957 0 2436
mp 20972 20973 14148
intro 20974
intro 20975
mp 20960 20961 20976
spec 18057 5 18058
mp 117 20978 18060
mp 484 20979 2436
mp 219 2436 20980
* 17552 17
s 20982
= 18841 20983
imp 20984 89
all 20985
imp 20986 89
imp 7738 20987
all 20988
imp 20989 89
all 20990
imp 20991 89
* 489 5
= 20993 19024
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
all 20998
* 615 5
= 21000 19035
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 1902 21007
imp 14830 21008
imp 17550 21009
imp 11093 21010
imp 7036 7957
imp 349 21012
all 21013
* 786 5
s 19060
= 21015 21016
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 484 21023
imp 17673 21024
imp 21014 21025
imp 17596 21026
all 21027
= 231 620
imp 21029 89
all 21030
imp 21031 89
= 59 791
imp 21033 89
all 21034
imp 21035 89
imp 468 21036
imp 349 21037
all 21038
* 819 5
* 16888 1
s 21041
= 21040 21042
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 484 21049
imp 480 21050
imp 21039 21051
imp 21032 21052
all 21053
all 21054
spec 505 127 2436
spec 21055 17 21056
spec 21028 17 21057
spec 21011 5 21058
mp 464 21059 2436
mp 476 21060 2436
mp 6721 21061 6876
mp 841 21062 2436
* 19165 17
s 21064
= 19193 21065
imp 21066 89
all 21067
imp 21068 89
imp 7821 21069
all 21070
imp 21071 89
all 21072
imp 21073 89
* 17812 1
* 17843 17
s 21076
= 21075 21077
imp 21078 89
all 21079
imp 21080 89
imp 8102 21081
all 21082
imp 21083 89
all 21084
imp 21085 89
* 142 21065
+ 21087 17
* 19165 21088
s 21089
= 19193 21090
imp 21091 89
all 21092
imp 21093 89
imp 7821 21094
all 21095
* 17 19024
+ 21097 1
spec 21084 21098 2436
* 819 1
= 21100 5
imp 21101 89
all 21102
imp 21103 89
s 19269
* 18890 21105
* 127 21105
+ 21107 5
* 17552 21108
s 21109
= 1 21090
* 19165 1
s 21112
* 142 21113
+ 21114 1
* 19165 21115
s 21116
* 19167 21113
= 21117 21118
* 17843 1
s 21120
* 5 21121
+ 21122 1
* 17843 21123
s 21124
* 17843 5
s 21126
* 21127 21121
= 21125 21128
all 21129
spec 516 17552 2436
spec 21130 127 21131
spec 21119 5 21132
refl 21110
law 21134
subst 21111 21110 21106 21133 21135
imp 7831 89
* 19167 21065
= 19193 21138
imp 21139 89
all 21140
imp 21141 89
* 17843 469
s 21143
= 21100 21144
imp 21145 89
all 21146
imp 21147 89
* 21144 5
= 21100 21149
imp 21150 89
all 21151
imp 21152 89
imp 21148 21153
= 19117 17
imp 21155 89
all 21156
imp 21157 89
= 19117 69
imp 21159 89
all 21160
imp 21161 89
imp 21158 21162
all 21163
* 208 613
s 21165
spec 369 21166 2436
spec 21164 18890 21167
spec 21154 21105 21168
= 21075 21144
imp 21170 89
all 21171
imp 21172 89
imp 8075 21173
spec 21174 1 2436
spec 224 142 15968
spec 372 1 2436
spec 371 142 21177
mp 7821 21178 2436
mp 1954 21176 21179
mp 21137 21180 2436
mp 8067 21175 21181
mp 19197 21169 21182
mp 21142 2436 21183
intro 21184
* 17843 127
s 21186
* 21144 21187
= 21075 21188
imp 21189 89
all 21190
imp 21191 89
subst 952 1 142 2436 7616
* 874 791
s 21194
* 21195 1
= 21196 5
imp 21197 89
all 21198
imp 21199 89
* 21105 18890
= 1 21138
* 19167 1
* 1 19167
= 21203 21204
spec 66 18890 2436
spec 21205 21105 21206
refl 21106
law 21208
subst 21202 21106 21201 21207 21209
* 16858 1
= 21211 21065
imp 21212 89
all 21213
imp 21214 89
= 21196 21187
imp 21216 89
all 21217
imp 21218 89
* 21187 5
= 21196 21220
imp 21221 89
all 21222
imp 21223 89
imp 21219 21224
* 1609 824
s 21226
* 21227 1
= 21228 17
imp 21229 89
all 21230
imp 21231 89
= 21228 69
imp 21233 89
all 21234
imp 21235 89
imp 21232 21236
all 21237
spec 369 16829 2436
spec 21238 21105 21239
spec 21225 18890 21240
* 16829 17
= 21242 21105
spec 21213 17 2436
mp 21243 21244 2436
intro 21245
mp 21215 21241 21246
subst 21200 21201 21106 21210 21247
subst 21192 142 1 21193 21248
mp 21142 2436 21249
intro 21250
mp 21137 21185 21251
intro 21252
dne 21253
subst 21104 21106 21110 21136 21254
intro 21255
gen 21256
mp 21096 21099 21257
intro 21258
mp 21086 2436 21259
intro 21260
gen 21261
mp 20996 2436 21262
intro 21263
dne 21264
mp 21074 2436 21265
intro 21266
gen 21267
mp 20999 21063 21268
intro 21269
dne 21270
mp 20992 2436 21271
intro 21272
gen 21273
mp 20940 20981 21274
intro 21275
dne 21276
intro 21277
intro 21278
gen 21279
mp 20954 20977 21280
mp 20943 20946 21281
intro 21282
intro 21283
gen 21284
gen 21285
mp 544 20936 21286
intro 21287
* 17 15225
+ 21289 5
* 127 21290
s 21291
= 21292 1
* 5 1123
* 1 21294
+ 5218 14605
+ 21295 21296
+ 51 21297
s 453
* 21299 15225
= 1 21300
= 21300 1
+ 51 14605
+ 51 5218
* 21303 21304
+ 51 20032
* 21306 15259
= 21307 1
+ 21295 14605
+ 21304 21309
* 5 20034
+ 21311 20032
+ 15259 21312
= 21313 1
+ 5218 21309
+ 51 21315
+ 11716 21312
+ 51 21317
= 21318 231
+ 21311 1
+ 11716 21320
+ 21311 11718
= 21321 21322
+ 15263 8
+ 5 15264
= 21324 21325
all 21326
spec 34 5218 2436
spec 21327 21295 21328
spec 21323 14605 21329
refl 21316
law 21331
subst 21319 21315 21297 21330 21332
+ 15259 1
+ 51 11718
= 21334 21335
spec 3200 5218 3201
spec 21336 21309 21337
subst 21314 21316 21298 21333 21338
* 51 21304
* 14605 21304
+ 21340 21341
* 51 15259
* 20032 15259
+ 21343 21344
= 21345 1
+ 21304 21341
+ 15259 21344
= 21348 21334
= 21344 1
+ 14605 21295
+ 20032 1
+ 1 20032
= 21352 21353
spec 15 14605 2436
spec 21354 21295 21355
* 14605 5218
+ 20337 21357
* 20032 51
* 20032 11716
+ 21359 21360
= 21361 1
+ 14605 21357
+ 20032 21360
= 21364 21352
= 21360 1
* 1 1123
* 5 21367
* 5 14651
* 17 21369
= 21370 1
* 64 1123
spec 20346 1123 20347
* 59 1123
* 69 14651
* 1 14651
= 21375 21376
refl 21374
law 21378
subst 21377 59 64 14610 21379
= 1 21375
* 163 1
* 127 59
= 21382 21383
all 21384
spec 86 5 2436
spec 21385 1 21386
spec 84 1123 21387
subst 21381 21374 21368 21388 21379
subst 21371 21374 21372 21380 21389
subst 21371 21372 21295 21373 21390
* 17 5218
* 5 21392
* 127 11716
* 17 21394
= 21395 70
= 21394 1
* 5218 17
* 11716 1
* 5 358
= 21399 21400
spec 85 17 19911
spec 21401 17 21402
* 70 17
* 163 127
= 21405 11729
refl 21404
law 21407
subst 21406 70 5218 11732 21408
= 1 21405
spec 20276 1 20277
spec 21384 17 21411
subst 21410 21404 21392 21412 21408
subst 21397 21404 21398 21409 21413
subst 21397 21398 21367 21403 21414
refl 21393
law 21416
subst 21396 21392 21367 21415 21417
* 17 358
= 20364 21419
spec 21385 17 21386
spec 21420 5218 21421
subst 21366 21393 21368 21418 21422
subst 21366 21368 21295 21391 21423
refl 21363
law 21425
subst 21365 21357 21295 21424 21426
+ 1 21360
= 21361 21428
spec 53 14605 2436
refl 21358
law 21431
subst 21429 20337 14605 21430 21432
subst 21362 21363 21351 21427 21433
* 20032 231
+ 21359 20364
= 21435 21436
* 20054 8
* 20054 5
+ 21439 20272
= 21438 21440
all 21441
spec 74 14605 2436
spec 21442 51 21443
spec 21437 5218 21444
subst 21350 21358 21351 21434 21445
subst 21350 21351 21309 21356 21446
refl 21347
law 21448
subst 21349 21341 21309 21447 21449
+ 1 21344
= 21345 21451
= 21343 1
* 51 5218
+ 1020 21454
* 51 11716
+ 1020 21456
= 21457 1
+ 51 21454
+ 51 21456
= 21460 231
spec 56 5218 2436
refl 21459
law 21463
subst 21461 21454 5218 21462 21464
+ 1 21456
= 21457 21466
refl 21455
law 21468
subst 21467 1020 51 3290 21469
subst 21458 21459 21304 21465 21470
spec 3302 5218 3308
subst 21453 21455 21304 21471 21472
refl 21342
law 21474
subst 21452 21340 21304 21473 21475
subst 21346 21347 21310 21450 21476
* 21306 1
+ 55 20364
= 21478 21479
spec 3326 14605 3327
spec 21480 21304 21481
subst 21308 21342 21310 21477 21482
subst 21308 21310 21298 21339 21483
* 21303 507
* 21306 15225
= 21486 21478
= 15225 1
+ 5218 51
+ 1 11716
= 11718 21490
spec 15 5218 2436
spec 21491 51 21492
s 5218
= 1 15262
= 15262 1
+ 5218 0
s 21497
= 15283 208
add0 5218
law 21500
refl 21498
law 21502
subst 21499 21497 5218 21501 21503
addS 5218 0
law 21505
subst 21496 21498 21494 21504 21506
refl 21489
law 21508
subst 21495 21489 21494 21507 21509
= 15225 208
refl 507
law 21512
subst 21511 70 5218 11732 21513
subst 21488 21494 21489 21510 21514
subst 21488 21489 21304 21493 21515
refl 21485
law 21517
subst 21487 507 21304 21516 21518
* 1 15225
= 21300 21520
= 21299 1
+ 14605 51
spec 21354 51 21355
s 14605
+ 20032 51
= 1 21526
= 21526 1
+ 14605 0
s 21529
+ 20032 0
s 21531
= 21532 208
add0 14605
law 21534
refl 21530
law 21536
subst 21533 21529 14605 21535 21537
addS 14605 0
law 21539
subst 21528 21530 21525 21538 21540
refl 21523
law 21542
subst 21527 21523 21525 21541 21543
= 21299 208
spec 11730 5 11731
refl 512
law 21547
subst 21545 69 14605 21546 21548
subst 21522 21525 21523 21544 21549
subst 21522 21523 21303 21524 21550
refl 513
law 21552
subst 21521 512 21303 21551 21553
subst 21302 21485 21305 21519 21554
subst 21302 21305 21298 21484 21555
subst 21301 513 21298 21556 21553
+ 21297 51
+ 11716 20032
+ 21311 21559
+ 21560 51
= 21561 1
+ 51 21296
+ 21295 21563
+ 21311 231
+ 51 21320
= 21565 21566
* 17 20056
+ 21568 8
+ 21568 1
+ 5 21570
= 21569 21571
all 21572
spec 34 21295 2436
spec 21573 51 21574
spec 21567 21296 21575
+ 21296 51
+ 21295 21577
+ 21559 51
+ 21311 21579
= 21580 21320
= 21579 1
+ 5218 21303
+ 11716 231
= 21584 21335
spec 21327 51 21328
spec 21585 14605 21586
+ 5218 21523
+ 11716 21526
= 21589 11718
refl 21588
law 21591
subst 21590 21523 21303 21524 21592
+ 21559 1
+ 11716 21352
= 21594 21595
+ 15263 5
+ 21597 1
= 21598 21324
all 21599
spec 23 5218 2436
spec 21600 14605 21601
spec 21596 51 21602
subst 21582 21588 21583 21593 21603
subst 21582 21583 21563 21587 21604
refl 21578
law 21606
subst 21581 21577 21563 21605 21607
+ 21560 1
+ 21311 21594
= 21609 21610
+ 21568 5
+ 21612 1
= 21613 21569
all 21614
spec 23 21295 2436
spec 21615 21296 21616
spec 21611 51 21617
subst 21562 21578 21564 21608 21618
subst 21562 21564 21298 21576 21619
s 21297
= 1 21561
+ 21297 0
s 21623
+ 21560 0
s 21625
= 21626 208
add0 21297
law 21628
refl 21624
law 21630
subst 21627 21623 21297 21629 21631
addS 21297 0
law 21633
subst 21562 21624 21621 21632 21634
refl 21558
law 21636
subst 21622 21558 21621 21635 21637
= 21292 208
= 21291 1
* 1 14605
+ 21641 5
+ 1 21642
* 17 21643
* 5 20032
+ 21645 17
+ 5 21646
* 127 21647
= 21648 1
* 17 21642
+ 70 21650
* 127 21646
+ 163 21652
= 21653 1
+ 5218 21650
+ 11716 21652
= 21656 11718
= 21652 1
* 17 21641
+ 21659 69
* 127 21645
+ 21661 453
= 21662 1
+ 21295 69
+ 21311 453
= 21665 21320
refl 21664
law 21667
subst 21666 69 14605 21546 21668
+ 1 453
= 21662 21670
= 21661 1
* 17 14605
* 1 21673
* 5 20710
= 21675 59
= 20710 1
* 14605 17
spec 21420 17 21421
* 69 17
= 20716 11729
refl 21680
law 21682
subst 21681 69 14605 21546 21683
= 1 20716
* 453 1
* 127 70
= 21686 21687
spec 20276 5 20277
spec 21688 17 21689
subst 21685 21680 21673 21690 21683
subst 21677 21680 21678 21684 21691
subst 21677 21678 21294 21679 21692
refl 21674
law 21694
subst 21676 21673 21294 21693 21695
* 5218 14605
spec 21401 14605 21402
* 70 14605
* 163 20032
= 21700 20033
refl 21699
law 21702
subst 21701 70 5218 11732 21703
= 1 21700
spec 21384 14605 21411
subst 21705 21699 21659 21706 21703
subst 21672 21699 21697 21704 21707
subst 21672 21697 21674 21698 21708
subst 21672 21674 21295 21696 21709
refl 21660
law 21711
subst 21671 21659 21295 21710 21712
subst 21663 21664 21309 21669 21713
+ 21645 1
* 127 21715
+ 21661 358
= 21716 21717
spec 20245 21641 20246
spec 21718 5 21719
subst 21658 21660 21309 21714 21720
refl 21655
law 21722
subst 21657 21650 21309 21721 21723
+ 1 21652
= 21653 21725
refl 21651
law 21727
subst 21726 70 5218 11732 21728
subst 21654 21655 21315 21724 21729
spec 20245 1 20246
spec 19459 21642 21731
subst 21649 21651 21315 21730 21732
subst 21649 21315 21297 21330 21733
= 21291 358
= 21290 1
+ 21642 1
+ 21646 5
= 21738 1
+ 21641 13
+ 21645 8
+ 5 21715
= 21741 21742
* 17 20054
+ 21744 8
+ 21744 1
+ 5 21746
= 21745 21747
all 21748
spec 34 21641 2436
spec 21749 1 21750
spec 21743 5 21751
+ 21641 8
+ 21645 18
= 21754 21715
refl 21753
law 21756
subst 21755 8 13 19636 21757
+ 21646 1
+ 21645 25
= 21759 21760
+ 21744 5
+ 21762 1
= 21763 21745
all 21764
spec 23 21641 2436
spec 21765 5 21766
spec 21761 1 21767
subst 21739 21753 21740 21758 21768
subst 21739 21740 21643 21752 21769
= 21290 13
= 21289 1
* 5 21304
* 17 15259
= 21774 1
+ 5 21641
spec 5108 21641 5109
* 5 5218
+ 11820 21778
* 17 11716
+ 19446 21780
= 21781 1
+ 5 21778
+ 17 21780
= 21784 25
= 21780 1
* 64 17
spec 20346 17 20347
* 59 17
* 69 127
= 21790 11729
refl 21789
law 21792
subst 21791 59 64 14610 21793
= 1 21790
spec 84 17 21387
subst 21795 21789 21778 21796 21793
subst 21786 21789 21787 21794 21797
subst 21786 21787 21641 21788 21798
refl 21783
law 21800
subst 21785 21778 21641 21799 21801
+ 1 21780
= 21781 21803
refl 21779
law 21805
subst 21804 11820 5 14637 21806
subst 21782 21783 21776 21802 21807
spec 19475 5218 19476
subst 21775 21779 21776 21808 21809
subst 21775 21776 21642 21777 21810
= 21289 70
refl 508
law 21813
subst 21812 507 21304 21516 21814
subst 21772 21773 21642 21811 21815
refl 509
law 21817
subst 21771 508 21642 21816 21818
subst 21736 21737 21643 21770 21819
refl 510
law 21821
subst 21735 509 21643 21820 21822
subst 21640 21644 21297 21734 21823
refl 511
law 21825
subst 21639 510 21297 21824 21826
subst 21293 21621 21558 21638 21827
subst 21293 21558 21298 21620 21828
subst 21293 21298 513 21557 21829
gen 21830
gen 21831
gen 21832
mp 517 21288 21833
intro 21834
* 12604 5
* 16829 1
s 21837
= 21836 21838
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
= 58 469
imp 21846 89
all 21847
spec 17549 208 2436
spec 340 1 2436
mp 340 21849 21850
imp 736 201
imp 17440 21852
spec 7797 17 7798
spec 21853 127 21854
+ 208 5
= 21856 17
spec 522 5 2436
+ 6 17
= 21859 1
+ 51 13
+ 183 5
= 1 21862
= 21862 1
+ 5034 5
= 21865 1
+ 51 18
= 21867 231
refl 3198
law 21869
subst 21868 8 13 19636 21870
spec 5059 1 5060
subst 21866 3198 21861 21871 21872
= 21862 13
refl 7
law 21875
subst 21874 6 3196 5129 21876
subst 21864 3197 21861 21873 21877
subst 21863 7 21861 21878 21876
+ 231 5
spec 3199 5 15714
= 21859 42
refl 21856
law 21883
subst 21882 208 231 8450 21884
subst 21860 21880 21861 21881 21885
subst 21860 21861 7 21879 21886
subst 21860 7 17 2436 21887
mp 21857 21858 21888
intro 21889
mp 524 21855 21890
mp 14727 21891 2436
mp 1902 21851 21892
* 17694 5
s 21211
= 21894 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
* 12604 1
* 12603 12603
* 12603 21904
s 21905
= 21903 21906
imp 21907 89
all 21908
= 231 12603
imp 21910 89
all 21911
imp 21912 89
spec 451 485 2436
spec 13814 469 13815
mp 8270 21915 8272
mp 17596 21916 2436
mp 21913 21914 21917
* 664 791
s 21919
* 21920 5
s 21196
= 21921 21922
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
* 662 17693
* 14988 21930
+ 21931 5
* 17694 21932
= 21933 21895
imp 21934 89
all 21935
imp 21936 89
* 403 12603
* 1659 21938
+ 21939 1
spec 21927 21940 2436
* 12604 21940
* 16829 21939
s 21943
= 21942 21944
spec 21935 21939 2436
= 21933 1
* 12604 21939
+ 21948 21903
* 17694 21931
+ 21950 21894
= 21951 1
+ 21948 21906
* 17693 17693
* 17693 21954
s 21955
+ 21950 21956
= 21957 1
* 614 21939
s 21959
+ 21948 21960
* 16767 21931
s 21962
+ 21950 21963
= 21964 1
+ 12604 614
* 21966 21939
s 21967
+ 17694 16767
* 21969 21931
s 21970
* 1 21931
s 21972
= 21971 21973
= 1 16858
= 16858 1
+ 403 183
* 21977 613
s 21978
+ 662 403
* 21980 620
s 21981
= 21982 1
+ 12603 614
s 21984
= 1 21969
+ 17694 1
+ 17693 1
s 21988
= 21987 21989
spec 11 12603 2436
spec 21990 614 21991
refl 21966
law 21993
subst 21986 21966 21985 21992 21994
= 21982 208
* 21980 1
+ 672 408
= 21997 21998
+ 664 5
* 22000 1
+ 12029 59
= 22001 22002
all 22003
spec 80 403 2436
spec 22004 183 22005
spec 21999 613 22006
refl 21979
law 22008
subst 21996 21978 21984 22007 22009
subst 21983 21985 21966 21995 22010
* 1 620
s 22012
= 16858 22013
+ 403 17
s 22015
= 1 21980
addS 403 17
law 22018
refl 21977
law 22020
subst 22017 21977 22016 22019 22021
= 664 208
+ 662 127
= 1 22024
refl 22015
law 22026
subst 22025 22015 142 2436 22027
refl 662
law 22029
subst 22023 142 22015 22028 22030
subst 19607 22016 21977 22022 22031
refl 16829
law 22033
subst 22014 662 21977 22032 22034
subst 21976 21979 21966 22011 22035
subst 21975 16829 21966 22036 22034
refl 21968
law 22038
subst 21974 21966 16829 22037 22039
+ 21948 21959
s 22041
+ 21950 21962
s 22043
= 22044 208
= 1 21970
* 21969 1
* 17694 1
* 16767 1
+ 22048 22049
= 22047 22050
+ 21920 5
* 22052 1
* 21920 1
+ 22054 59
= 22053 22055
all 22056
spec 80 12604 2436
spec 22057 614 22058
spec 22051 21939 22059
refl 21967
law 22061
subst 22046 21967 22041 22060 22062
refl 22042
law 22064
subst 22045 22041 21967 22063 22065
addS 21948 21959
law 22067
subst 21965 22042 21968 22066 22068
subst 21965 21968 21944 22040 22069
+ 21950 208
= 21957 22071
= 1 21962
= 21962 1
* 183 1659
* 613 21938
* 22075 22076
* 620 21930
* 1 22078
= 22079 21955
* 403 14988
= 1 22081
= 22081 1
* 403 1202
* 662 12364
= 22085 672
refl 22084
law 22087
subst 22086 1202 613 2436 22088
+ 21645 11716
+ 14605 22090
+ 5 22091
= 1 22085
= 22085 1
+ 5 14605
* 6425 22095
* 8740 20036
= 22097 1
+ 22095 22090
+ 20036 1
+ 17 21352
= 22100 22101
spec 5162 14605 5163
spec 22102 22090 22103
* 51 22095
* 127 22095
+ 22105 22106
* 51 20036
* 142 20036
+ 22108 22109
= 22110 1
+ 22095 22106
+ 20036 22109
= 22113 22100
= 22109 1
+ 11716 21645
spec 15266 21645 15267
* 127 14605
+ 163 22118
* 142 20032
+ 161 22120
= 22121 1
+ 11716 22118
+ 15263 22120
= 22124 15264
= 22120 1
* 5 453
* 17 14688
= 22128 70
refl 22127
law 22130
subst 22129 453 20032 20416 22131
* 11716 17
* 15263 1
* 17 11055
= 22134 22135
spec 21385 127 21386
spec 22136 17 22137
* 163 17
* 161 127
= 22140 11729
refl 22139
law 22142
subst 22141 163 11716 15272 22143
= 1 22140
* 161 1
* 142 70
= 22146 22147
spec 20726 5 20727
spec 22148 17 22149
subst 22145 22139 22118 22150 22143
subst 22126 22139 22133 22144 22151
subst 22126 22133 22127 22138 22152
subst 22126 22127 21645 22132 22153
refl 22123
law 22155
subst 22125 22118 21645 22154 22156
+ 1 22120
= 22121 22158
refl 22119
law 22160
subst 22159 163 11716 15272 22161
subst 22122 22123 22116 22157 22162
* 142 25
+ 161 11055
= 22164 22165
* 469 8
+ 11712 11064
= 22167 22168
all 22169
spec 74 127 2436
spec 22170 5 22171
spec 22166 14605 22172
subst 22115 22119 22116 22163 22173
subst 22115 22116 22090 22117 22174
refl 22112
law 22176
subst 22114 22106 22090 22175 22177
+ 1 22109
= 22110 22179
= 22108 1
* 51 14605
+ 232 22182
+ 5073 20796
= 22184 1
+ 5 22182
+ 17 20796
= 22187 25
spec 56 14605 2436
refl 22186
law 22190
subst 22188 22182 14605 22189 22191
+ 1 20796
= 22184 22193
refl 22183
law 22195
subst 22194 232 5 5079 22196
subst 22185 22186 22095 22192 22197
spec 20816 14605 20817
subst 22181 22183 22095 22198 22199
refl 22107
law 22201
subst 22180 22105 22095 22200 22202
subst 22111 22112 22099 22178 22203
spec 15429 22095 15430
subst 22098 22107 22099 22204 22205
subst 22098 22099 22092 22104 22206
* 6425 1202
* 8740 12364
= 22209 15427
= 12364 1
* 5034 5
* 6425 17
= 22213 1
+ 232 69
+ 5073 453
= 22216 1
+ 5 69
+ 17 453
= 22219 25
refl 22218
law 22221
subst 22220 69 14605 21546 22222
= 22216 21670
refl 22215
law 22225
subst 22224 232 5 5079 22226
subst 22217 22218 22095 22223 22227
= 20890 20893
spec 3326 17 3327
spec 22229 5 22230
subst 22214 22215 22095 22228 22231
= 12364 5218
refl 1202
law 22234
subst 22233 183 5034 6496 22235
subst 22211 22212 22095 22232 22236
refl 22208
law 22238
subst 22210 1202 22095 22237 22239
* 1 12364
= 22085 22241
subst 22242 403 6425 9711 22088
subst 22094 22208 22096 22240 22243
subst 22094 22096 22092 22207 22244
subst 22093 22084 22092 22245 22088
* 5034 15406
+ 17 15263
* 6425 22248
= 22249 1
+ 14605 21645
+ 15406 22251
+ 20032 21744
+ 22248 22253
= 22254 1
+ 11716 22251
+ 5 22256
+ 15263 22253
+ 17 22258
= 22259 25
= 22258 1
+ 14605 22116
+ 15263 21744
+ 20032 22263
= 22264 21352
refl 22262
law 22266
subst 22265 22116 22090 22117 22267
+ 15263 21352
+ 20032 15264
= 22269 22270
+ 20159 8
+ 20159 1
+ 5 22273
= 22272 22274
all 22275
spec 34 11716 2436
spec 22276 14605 22277
spec 22271 21645 22278
subst 22261 22262 22091 22268 22279
refl 22257
law 22281
subst 22260 22256 22091 22280 22282
+ 22248 1
+ 17 15264
= 22284 22285
spec 5162 11716 5163
spec 22286 22251 22287
subst 22255 22257 22092 22283 22288
* 51 15406
* 17 15406
+ 22290 22291
* 51 22248
* 127 22248
+ 22293 22294
= 22295 1
+ 15406 22291
+ 22248 22294
= 22298 22284
= 22294 1
+ 69 21780
* 127 15263
+ 453 22302
= 22303 1
+ 14605 21780
+ 20032 22302
= 22306 21352
= 22302 1
* 14605 127
spec 21420 127 21421
* 453 142
= 22311 11690
refl 21790
law 22313
subst 22312 69 14605 21546 22314
= 1 22311
spec 21688 127 21689
subst 22316 21790 21780 22317 22314
subst 22308 21790 22309 22315 22318
subst 22308 22309 21645 22310 22319
refl 22305
law 22321
subst 22307 21780 21645 22320 22322
+ 1 22302
= 22303 22324
refl 22301
law 22326
subst 22325 69 14605 21546 22327
subst 22304 22305 22251 22323 22328
* 127 25
+ 453 358
= 22330 22331
spec 20245 5 20246
spec 22332 11716 22333
subst 22300 22301 22251 22329 22334
refl 22297
law 22336
subst 22299 22291 22251 22335 22337
+ 1 22294
= 22295 22339
= 22293 1
+ 232 21456
* 51 15263
+ 5073 22343
= 22344 1
+ 5 21456
+ 17 22343
= 22347 25
spec 56 11716 2436
refl 22346
law 22350
subst 22348 21456 11716 22349 22351
+ 1 22343
= 22344 22353
refl 22342
law 22355
subst 22354 232 5 5079 22356
subst 22345 22346 15406 22352 22357
spec 20816 11716 20817
subst 22341 22342 15406 22358 22359
refl 22292
law 22361
subst 22340 22290 15406 22360 22362
subst 22296 22297 22252 22338 22363
spec 22229 15406 22230
subst 22250 22292 22252 22364 22365
subst 22250 22252 22092 22289 22366
* 5034 1659
* 6425 14988
= 22369 20890
refl 22368
law 22371
subst 22370 1659 15406 15437 22372
* 1 14988
= 22081 22374
refl 22075
law 22376
subst 22375 183 5034 6496 22377
subst 22083 22368 22247 22373 22378
subst 22083 22247 22092 22367 22379
subst 22083 22092 22084 22246 22380
subst 22083 22084 12603 22089 22381
subst 22082 22075 12603 22382 22377
* 17693 1
= 22384 21955
= 1 22078
= 22078 1
* 613 403
* 22388 12603
* 620 662
* 22390 17693
* 1 17693
= 22391 22392
= 13649 22012
spec 66 613 2436
spec 22394 403 22395
refl 22389
law 22397
subst 22393 22388 12603 22396 22398
= 1 22391
* 22390 1
* 620 672
= 22401 22402
* 791 5
* 22404 1
* 791 59
= 22405 22406
all 22407
spec 86 613 2436
spec 22408 403 22409
spec 22403 12603 22410
subst 22400 22389 22076 22411 22398
subst 22387 22389 21904 22399 22412
refl 22076
law 22414
subst 22386 22076 21904 22413 22415
refl 21905
law 22417
subst 22385 21904 22076 22416 22418
subst 22080 12603 22075 22383 22419
* 14988 1
* 16767 22421
* 22081 13649
= 22422 22423
* 16813 59
* 791 1
* 669 22426
= 22425 22427
all 22428
* 10302 59
* 1268 70
= 22430 22431
all 22432
all 22433
spec 459 183 2436
spec 22434 613 22435
spec 22429 1659 22436
spec 22424 21938 22437
subst 22074 22077 21905 22420 22438
refl 21959
law 22440
subst 22073 21959 21905 22439 22441
refl 21953
law 22443
subst 22072 21905 21959 22442 22444
subst 21958 21961 21944 22070 22445
+ 21950 1
= 21951 22447
refl 21949
law 22449
subst 22448 21903 21906 2436 22450
subst 21952 21953 21944 22446 22451
+ 21931 1
* 17694 22453
+ 21950 22048
= 22454 22455
* 21920 8
+ 21921 22054
= 22457 22458
all 22459
spec 74 12604 2436
spec 22460 21939 22461
spec 22456 1 22462
subst 21947 21949 21944 22452 22463
mp 21945 21946 22464
intro 22465
mp 21937 21941 22466
intro 22467
mp 21929 2436 22468
intro 22469
gen 22470
mp 21909 21918 22471
intro 22472
dne 22473
mp 21902 2436 22474
intro 22475
gen 22476
mp 21848 21893 22477
intro 22478
dne 22479
mp 21845 2436 22480
intro 22481
gen 22482
mp 483 2436 22483
intro 22484
dne 22485
intro 22486
intro 22487
intro 22488
intro 22489
gen 22490
gen 22491
gen 22492
gen 22493
mp 506 21835 22494
intro 22495
* 14688 69
= 22497 1
* 127 83
* 127 69
* 142 22500
= 22501 1
* 127 20345
* 161 163
= 1 22504
spec 22148 70 22149
refl 455
law 22507
subst 22505 455 22503 22506 22508
= 22501 11055
= 22500 1
* 17 163
= 1 22512
= 22512 1
= 22512 70
refl 20345
law 22516
subst 22515 70 5218 11732 22517
subst 22514 21778 21641 21799 22518
subst 22513 20345 21641 22519 22517
* 17 64
= 22118 1
* 1 69
= 22127 59
refl 22523
law 22525
subst 22524 69 14605 21546 22526
* 5218 5
spec 21401 5 21402
* 70 5
= 22139 5218
refl 22530
law 22532
subst 22531 70 5218 11732 22533
= 1 22139
spec 21384 5 21411
subst 22535 22530 22521 22536 22533
subst 22522 22530 22528 22534 22537
subst 22522 22528 22523 22529 22538
subst 22522 22523 21641 22527 22539
= 22500 358
refl 83
law 22542
subst 22541 59 64 14610 22543
subst 22511 22521 21641 22540 22544
subst 22511 21641 20345 22520 22545
refl 22499
law 22547
subst 22510 83 20345 22546 22548
subst 22502 22503 455 22509 22549
spec 20725 59 20728
subst 22498 22499 455 22550 22551
gen 22552
gen 22553
gen 22554
gen 22555
mp 460 22496 22556
intro 22557
spec 442 1 2436
mp 349 22559 2436
* 17 1123
s 22561
= 1295 22562
imp 22563 89
all 22564
imp 22565 89
s 59
* 6 22567
= 22568 446
spec 22564 22567 2436
s 64
* 208 22571
* 1 14442
s 22573
= 22572 22574
subst 278 5 208 2436 6518
* 6 5
s 22577
* 285 22578
= 22579 1
+ 14442 22573
+ 14442 22581
+ 14442 22582
+ 1 22583
+ 1 22584
+ 1 22585
+ 51 22586
+ 51 22587
* 208 14936
s 22589
* 6 1034
s 22591
= 1 22592
= 22592 1
+ 22587 51
+ 444 445
+ 444 22596
+ 444 22597
+ 5 22598
+ 5 22599
+ 5 22600
+ 51 22601
+ 22602 51
= 22603 1
+ 22586 51
+ 51 22605
+ 22601 51
+ 51 22607
= 22608 231
= 22607 1
+ 51 22585
+ 1 22611
spec 20846 22585 20848
+ 22585 51
+ 1 22614
+ 22600 51
+ 5 22616
= 22617 8
= 22616 1
+ 51 22584
+ 1 22620
spec 20846 22584 20848
+ 22584 51
+ 1 22623
+ 22599 51
+ 5 22625
= 22626 8
= 22625 1
+ 51 22583
+ 1 22629
spec 20846 22583 20848
+ 22583 51
+ 1 22632
+ 22598 51
+ 5 22634
= 22635 8
= 22634 1
+ 51 22582
+ 14442 22638
+ 444 231
= 22640 15813
spec 15804 51 15805
spec 22641 22582 22642
+ 22582 51
+ 14442 22644
+ 22597 51
+ 444 22646
= 22647 1040
= 22646 1
+ 51 22581
+ 14442 22650
spec 22641 22581 22642
+ 22581 51
+ 14442 22653
+ 22596 51
+ 444 22655
= 22656 1040
= 22655 1
+ 51 22573
+ 14442 22659
spec 22641 22573 22642
+ 22573 51
+ 14442 22662
+ 445 51
+ 444 22664
= 22665 1040
+ 445 1
+ 1 445
= 22667 22668
spec 15 22573 2436
spec 22669 51 22670
refl 22663
law 22672
subst 22666 22662 22659 22671 22673
+ 22596 1
+ 444 22667
= 22675 22676
+ 1123 5
+ 22678 1
= 22679 15801
all 22680
spec 23 14442 2436
spec 22681 22573 22682
spec 22677 51 22683
subst 22658 22663 22660 22674 22684
subst 22658 22660 22650 22661 22685
refl 22654
law 22687
subst 22657 22653 22650 22686 22688
+ 22597 1
+ 444 22675
= 22690 22691
spec 22681 22581 22682
spec 22692 51 22693
subst 22649 22654 22651 22689 22694
subst 22649 22651 22638 22652 22695
refl 22645
law 22697
subst 22648 22644 22638 22696 22698
+ 22598 1
+ 444 22690
= 22700 22701
spec 22681 22582 22682
spec 22702 51 22703
subst 22637 22645 22639 22699 22704
subst 22637 22639 22629 22643 22705
refl 22633
law 22707
subst 22636 22632 22629 22706 22708
+ 22599 1
+ 5 22700
= 22710 22711
spec 22 22583 19393
spec 22712 51 22713
subst 22628 22633 22630 22709 22714
subst 22628 22630 22620 22631 22715
refl 22624
law 22717
subst 22627 22623 22620 22716 22718
+ 22600 1
+ 5 22710
= 22720 22721
spec 22 22584 19393
spec 22722 51 22723
subst 22619 22624 22621 22719 22724
subst 22619 22621 22611 22622 22725
refl 22615
law 22727
subst 22618 22614 22611 22726 22728
+ 22601 1
+ 5 22720
= 22730 22731
spec 22 22585 19393
spec 22732 51 22733
subst 22610 22615 22612 22729 22734
subst 22610 22612 22587 22613 22735
refl 22606
law 22737
subst 22609 22605 22587 22736 22738
+ 22602 1
+ 51 22730
= 22740 22741
spec 3200 22586 3201
spec 22742 51 22743
subst 22604 22606 22588 22739 22744
s 22587
= 1 22603
+ 22587 0
s 22748
+ 22602 0
s 22750
= 22751 208
add0 22587
law 22753
refl 22749
law 22755
subst 22752 22748 22587 22754 22756
addS 22587 0
law 22758
subst 22604 22749 22746 22757 22759
refl 22595
law 22761
subst 22747 22595 22746 22760 22762
= 22592 208
= 22591 1
* 231 15708
+ 5 444
+ 5 22767
+ 51 22768
* 3196 22769
= 22770 1
+ 1 22582
+ 15708 22772
+ 5 22597
+ 22769 22774
= 22775 1
+ 15707 22772
+ 51 22777
+ 22768 22774
+ 51 22779
= 22780 231
= 22779 1
+ 15706 22772
+ 1 22783
+ 22767 22774
+ 5 22785
= 22786 8
= 22785 1
+ 14442 22772
+ 1 22789
+ 444 22774
+ 5 22791
= 22792 8
spec 15800 22582 15806
refl 22790
law 22795
subst 22793 22789 22584 22794 22796
+ 22767 1
= 22798 15799
spec 22 14442 19393
spec 22799 22772 22800
subst 22788 22790 22585 22797 22801
refl 22784
law 22803
subst 22787 22783 22585 22802 22804
+ 22768 1
+ 5 22798
= 22806 22807
spec 22 15706 19393
spec 22808 22772 22809
subst 22782 22784 22586 22805 22810
refl 22778
law 22812
subst 22781 22777 22586 22811 22813
+ 22769 1
+ 51 22806
= 22815 22816
spec 3200 15707 3201
spec 22817 22772 22818
subst 22776 22778 22587 22814 22819
* 51 15708
* 1 15708
+ 22821 22822
* 51 22769
* 5 22769
+ 22824 22825
= 22826 1
+ 15708 22822
+ 22769 22825
= 22829 22815
= 22825 1
* 1 15707
+ 52 22832
* 5 22768
+ 11820 22834
= 22835 1
+ 1 22832
+ 5 22834
= 22838 8
= 22834 1
* 1 15706
+ 14442 22841
* 5 22767
+ 444 22843
= 22844 1040
* 5 8
+ 444 59
= 22846 22847
spec 73 1 11830
spec 22848 14442 22849
refl 22842
law 22851
subst 22845 22841 22581 22850 22852
spec 22848 15706 22849
subst 22840 22842 22582 22853 22854
refl 22837
law 22856
subst 22839 22832 22582 22855 22857
+ 1 22834
= 22835 22859
refl 22833
law 22861
subst 22860 52 1 11838 22862
subst 22836 22837 22772 22858 22863
spec 11845 15707 11846
subst 22831 22833 22772 22864 22865
refl 22828
law 22867
subst 22830 22822 22772 22866 22868
+ 1 22825
= 22826 22870
= 22824 1
* 51 15707
+ 1020 22873
* 51 22768
+ 1020 22875
= 22876 1
+ 51 22873
+ 51 22875
= 22879 231
= 22875 1
* 51 15706
+ 55 22882
* 51 22767
+ 232 22884
= 22885 1
+ 1 22882
+ 5 22884
= 22888 8
= 22884 1
* 51 14442
+ 55 22891
* 51 444
+ 232 22893
= 22894 1
+ 1 22891
+ 5 22893
= 22897 8
spec 56 14442 2436
refl 22896
law 22900
subst 22898 22891 14442 22899 22901
+ 1 22893
= 22894 22903
refl 22892
law 22905
subst 22904 55 1 11754 22906
subst 22895 22896 15706 22902 22907
spec 3306 1 3307
spec 3305 14442 22909
subst 22890 22892 15706 22908 22910
refl 22887
law 22912
subst 22889 22882 15706 22911 22913
+ 1 22884
= 22885 22915
refl 22883
law 22917
subst 22916 55 1 11754 22918
subst 22886 22887 15707 22914 22919
spec 3305 15706 22909
subst 22881 22883 15707 22920 22921
refl 22878
law 22923
subst 22880 22873 15707 22922 22924
+ 1 22875
= 22876 22926
refl 22874
law 22928
subst 22927 1020 51 3290 22929
subst 22877 22878 15708 22925 22930
spec 3302 15707 3308
subst 22872 22874 15708 22931 22932
refl 22823
law 22934
subst 22871 22821 15708 22933 22935
subst 22827 22828 22773 22869 22936
spec 3325 15708 15758
subst 22771 22823 22773 22937 22938
subst 22771 22773 22587 22820 22939
* 231 14936
* 3196 1034
= 22942 3323
refl 22941
law 22944
subst 22943 14936 15708 15774 22945
* 1 1034
= 22591 22947
refl 22589
law 22949
subst 22948 208 231 8450 22950
subst 22765 22941 22766 22946 22951
subst 22765 22766 22587 22940 22952
refl 22590
law 22954
subst 22764 22589 22587 22953 22955
subst 22594 22746 22595 22763 22956
subst 22594 22595 22588 22745 22957
subst 22593 22590 22588 22958 22955
+ 51 15706
* 3194 22960
+ 51 3196
+ 51 22767
* 22962 22963
= 22964 1
+ 1 22772
+ 51 22966
+ 22960 22967
+ 5 22774
+ 51 22969
+ 22963 22970
= 22971 1
+ 15706 22967
+ 51 22973
+ 22767 22970
+ 51 22975
= 22976 231
= 22975 1
+ 14442 22967
+ 1 22979
+ 444 22970
+ 5 22981
= 22982 8
= 22981 1
+ 14442 22966
+ 51 22985
+ 444 22969
+ 51 22987
= 22988 231
= 22987 1
spec 15800 22772 15806
subst 22990 22790 22585 22797 22991
refl 22986
law 22993
subst 22989 22985 22585 22992 22994
spec 22641 22966 22642
subst 22984 22986 22611 22995 22996
refl 22980
law 22998
subst 22983 22979 22611 22997 22999
spec 22799 22967 22800
subst 22978 22980 22612 23000 23001
subst 22978 22612 22587 22613 23002
refl 22974
law 23004
subst 22977 22973 22587 23003 23005
+ 22963 1
+ 51 22798
= 23007 23008
spec 3200 15706 3201
spec 23009 22967 23010
subst 22972 22974 22588 23006 23011
* 51 22960
* 231 22960
+ 23013 23014
* 51 22963
* 3196 22963
+ 23016 23017
= 23018 1
+ 22960 23014
+ 22963 23017
= 23021 23007
= 23017 1
+ 1 22581
+ 22960 23024
+ 5 22596
+ 22963 23026
= 23027 1
+ 15706 23024
+ 51 23029
+ 22767 23026
+ 51 23031
= 23032 231
= 23031 1
+ 14442 23024
+ 1 23035
+ 444 23026
+ 5 23037
= 23038 8
spec 15800 22581 15806
refl 23036
law 23041
subst 23039 23035 22772 23040 23042
spec 22799 23024 22800
subst 23034 23036 22966 23043 23044
refl 23030
law 23046
subst 23033 23029 22966 23045 23047
spec 23009 23024 23010
subst 23028 23030 22967 23048 23049
* 1 22960
+ 23013 23051
* 5 22963
+ 23016 23053
= 23054 1
+ 22960 23051
+ 22963 23053
= 23057 23007
= 23053 1
+ 52 22841
+ 11820 22843
= 23061 1
+ 1 22841
+ 5 22843
= 23064 8
refl 23063
law 23066
subst 23065 22841 22581 22850 23067
+ 1 22843
= 23061 23069
refl 23060
law 23071
subst 23070 52 1 11838 23072
subst 23062 23063 23024 23068 23073
spec 11845 15706 11846
subst 23059 23060 23024 23074 23075
refl 23056
law 23077
subst 23058 23051 23024 23076 23078
+ 1 23053
= 23054 23080
= 23016 1
+ 1020 22882
+ 1020 22884
= 23084 1
+ 51 22882
+ 51 22884
= 23087 231
refl 23086
law 23089
subst 23088 22882 15706 22911 23090
= 23084 22915
refl 23083
law 23093
subst 23092 1020 51 3290 23094
subst 23085 23086 22960 23091 23095
spec 3302 15706 3308
subst 23082 23083 22960 23096 23097
refl 23052
law 23099
subst 23081 23013 22960 23098 23100
subst 23055 23056 23025 23079 23101
spec 3325 22960 15758
subst 23023 23052 23025 23102 23103
subst 23023 23025 22967 23050 23104
refl 23020
law 23106
subst 23022 23014 22967 23105 23107
+ 1 23017
= 23018 23109
refl 23015
law 23111
subst 23110 23013 22960 23098 23112
subst 23019 23020 22968 23108 23113
* 22962 1
+ 55 3323
= 23115 23116
spec 3326 231 3327
spec 23117 22960 23118
subst 22965 23015 22968 23114 23119
subst 22965 22968 22588 23012 23120
* 208 1
s 23122
* 3194 23123
* 22962 22578
= 23125 23115
= 22578 1
+ 15706 51
+ 22767 51
= 23129 1
+ 1 15776
spec 20846 14442 20848
+ 1 15821
+ 5 15823
= 23134 8
refl 23133
law 23136
subst 23135 15821 15776 15822 23137
spec 22799 51 22800
subst 23130 23133 23131 23138 23139
subst 23130 23131 22960 23132 23140
s 15706
= 1 23129
+ 15706 0
s 23144
+ 22767 0
s 23146
= 23147 208
add0 15706
law 23149
refl 23145
law 23151
subst 23148 23144 15706 23150 23152
addS 15706 0
law 23154
subst 23130 23145 23142 23153 23155
refl 23128
law 23157
subst 23143 23128 23142 23156 23158
= 22578 208
= 22577 1
* 231 1
* 3196 5
= 23163 1
+ 55 14442
+ 232 444
= 23166 15727
refl 23165
law 23168
subst 23167 55 1 11754 23169
spec 3325 1 15758
subst 23164 23165 15706 23170 23171
= 22577 64
refl 23122
law 23174
subst 23173 208 231 8450 23175
subst 23161 23162 15706 23172 23176
refl 23123
law 23178
subst 23160 23122 15706 23177 23179
subst 23127 23142 23128 23159 23180
subst 23127 23128 22960 23141 23181
refl 23124
law 23183
subst 23126 23123 22960 23182 23184
* 1 22578
= 22579 23186
s 208
= 285 1
+ 231 51
+ 3196 51
= 23191 1
+ 51 3369
+ 51 5107
= 23194 231
refl 23193
law 23196
subst 23195 3369 231 8435 23197
spec 3199 51 15714
subst 23192 23193 3194 23198 23199
s 231
= 1 23191
+ 231 0
s 23203
+ 3196 0
s 23205
= 23206 208
add0 231
law 23208
refl 23204
law 23210
subst 23207 23203 231 23209 23211
addS 231 0
law 23213
subst 23192 23204 23201 23212 23214
refl 23190
law 23216
subst 23202 23190 23201 23215 23217
= 285 208
refl 23188
law 23220
subst 23219 208 231 8450 23221
subst 23189 23201 23190 23218 23222
subst 23189 23190 3194 23200 23223
* 23188 23123
refl 23225
law 23226
subst 23187 23188 3194 23224 23227
subst 22580 23124 22961 23185 23228
subst 22580 22961 22588 23121 23229
subst 22580 22588 22590 22959 23230
subst 22575 208 5 22576 23231
mp 22569 22570 23232
intro 23233
mp 22566 2436 23234
intro 23235
gen 23236
mp 211 22560 23237
intro 23238
dne 23239
intro 23240
gen 23241
mp 452 22558 23242
intro 23243
spec 213 1 2436
mp 349 7609 2436
mp 7605 23246 7617
intro 23247
mp 207 23245 23248
intro 23249
gen 23250
mp 443 23244 23251
intro 23252
imp 430 89
all 23254
= 18078 17
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 717 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
* 208 5
spec 420 23266 2436
spec 23265 17 23267
imp 725 89
all 23269
imp 23270 89
spec 23269 1 2436
imp 18085 725
* 486 1
+ 23274 5
= 23275 613
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 12329 23280
imp 23281 89
imp 23282 12338
all 23283
= 423 620
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
imp 256 23289
imp 23290 89
= 620 258
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
imp 256 23296
imp 23297 89
imp 23291 23298
all 23299
all 23300
spec 434 127 2436
spec 23301 17 23302
spec 23284 5 23303
spec 23273 1 23304
mp 430 23305 2436
mp 265 23272 23306
intro 23307
mp 23271 2436 23308
intro 23309
gen 23310
mp 23255 23268 23311
intro 23312
dne 23313
gen 23314
gen 23315
gen 23316
mp 441 23253 23317
intro 23318
mp 429 2436 18224
intro 23320
dne 23321
mp 256 2436 23322
mp 427 2436 2436
intro 23324
intro 23325
mp 429 2436 23326
intro 23327
dne 23328
spec 565 1 2436
= 469 1
= 1 18237
subst 23332 423 142 2436 18247
subst 23331 423 258 18248 23333
mp 259 23330 23334
intro 23335
mp 567 2436 23336
intro 23337
gen 23338
mp 426 23329 23339
intro 23340
dne 23341
mp 262 23323 23342
intro 23343
intro 23344
gen 23345
gen 23346
gen 23347
gen 23348
mp 435 23319 23349
intro 23350
= 409 183
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
imp 407 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 419 23361
all 23362
+ 1295 5
= 23364 0
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
imp 14129 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
ind 419
+ 58 0
= 23376 0
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 340 23381
imp 23382 89
spec 23372 0 2436
mp 340 2436 21850
* 208 0
+ 23386 0
= 23387 0
spec 23378 0 2436
* 6 0
+ 23390 0
= 23391 1
mul0 208
law 23393
add0 23386
law 23395
subst 23392 23386 0 23394 23396
mp 23388 23389 23397
intro 23398
mp 23380 23385 23399
intro 23400
mp 23383 23384 23401
intro 23402
mp 23374 23375 23403
+ 672 5
= 23405 403
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
imp 7738 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
mp 413 2436 2436
intro 23416
intro 23417
mp 415 2436 23418
intro 23419
dne 23420
+ 12029 5
= 23422 662
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
imp 7821 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
= 6 403
imp 23433 89
= 12544 662
imp 23435 89
all 23436
imp 23437 89
+ 672 183
= 23439 403
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 23438 23444
imp 23445 89
spec 23430 6 2436
imp 5106 89
imp 23448 15641
imp 5275 23449
spec 225 6 2436
spec 23450 403 23451
mp 17456 23452 2436
mp 23434 23453 2436
mp 23438 2436 23454
+ 408 6
= 23456 183
spec 23441 1 2436
+ 669 183
= 23459 1
s 409
s 18269
= 23462 208
refl 23461
law 23464
subst 23463 409 17 2436 23465
addS 408 5
law 23467
subst 23460 23461 183 23466 23468
mp 23457 23458 23469
intro 23470
mp 23443 23455 23471
intro 23472
mp 23446 23447 23473
intro 23474
mp 23432 2436 23475
intro 23476
+ 672 0
= 23478 403
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 13808 23483
imp 23484 89
spec 23430 0 2436
spec 340 127 2436
mp 13808 2436 23487
* 403 208
+ 23489 0
= 23490 183
spec 23480 208 2436
+ 18699 0
= 23493 1
+ 408 403
= 18546 1
+ 64 1
+ 64 183
= 23497 23498
= 1 662
subst 9736 6 403 2436 8358
refl 403
law 23502
subst 23500 403 6 23501 23503
+ 58 6
refl 23505
law 23506
subst 23499 6 403 23504 23507
subst 23496 23456 183 23469 23508
mulS 403 1
law 23510
add0 23489
law 23512
subst 23494 23489 23495 23511 23513
subst 23494 23495 183 23509 23514
mp 23491 23492 23515
intro 23516
mp 23482 23488 23517
intro 23518
mp 23485 23486 23519
intro 23520
mp 23432 2436 23521
intro 23522
mp 23434 23477 23523
intro 23524
dne 23525
mp 23432 2436 23526
intro 23527
gen 23528
mp 412 23421 23529
intro 23530
dne 23531
intro 23532
mp 415 2436 18437
intro 23534
dne 23535
mp 407 23533 23536
mp 23415 2436 23537
intro 23538
gen 23539
mp 418 2436 23540
intro 23541
dne 23542
intro 23543
gen 23544
mp 23363 23404 23545
gen 23546
mp 421 23351 23547
intro 23548
imp 7299 388
imp 349 23550
all 23551
imp 23552 392
imp 23553 89
imp 23554 89
imp 349 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 400 23560
all 23561
imp 1339 388
imp 349 23563
all 23564
imp 23565 215
imp 23566 89
imp 23567 89
imp 349 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
ind 400
= 59 183
imp 23575 89
all 23576
imp 23577 89
imp 1339 23578
imp 349 23579
all 23580
imp 117 89
imp 23581 23582
imp 23583 89
imp 23584 89
imp 340 23585
imp 23586 89
spec 23571 208 2436
= 231 0
imp 23589 89
all 23590
imp 23591 89
spec 196 0 2436
spec 7684 1 7685
spec 7683 0 23594
mp 349 23595 2436
mp 1339 23596 2436
mp 23592 23593 23597
intro 23598
dne 23599
intro 23600
intro 23601
gen 23602
mp 23581 2436 23603
mp 117 23604 18060
intro 23605
mp 23584 23385 23606
intro 23607
mp 23587 23588 23608
intro 23609
mp 23573 23574 23610
imp 6182 388
imp 349 23612
all 23613
imp 23614 14762
imp 23615 89
imp 23616 89
imp 349 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
* 5 183
= 231 23623
imp 23624 89
all 23625
imp 23626 89
* 17 403
= 59 23628
imp 23629 89
all 23630
imp 23631 89
imp 7299 23632
imp 349 23633
all 23634
= 128 23623
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
imp 23635 23640
imp 23641 89
imp 23642 89
imp 23627 23643
imp 23644 89
spec 23620 15768 2436
= 231 183
imp 23647 89
all 23648
imp 23649 89
spec 356 1 2436
spec 355 6 23651
mp 349 23652 2436
spec 340 5 2436
mp 23650 23653 23654
mp 23627 2436 23655
imp 9736 89
= 70 163
imp 23658 89
all 23659
imp 23660 89
imp 7652 23661
spec 369 1 2436
spec 368 5 23663
spec 23662 183 23664
imp 468 275
imp 349 23666
spec 23667 1 2436
mp 349 23668 2436
spec 371 17 21177
spec 224 183 15968
mp 7299 23671 2436
mp 23657 23672 2436
mp 407 23670 23673
mp 384 23669 23674
mp 388 23665 23675
mp 23632 2436 23676
intro 23677
= 64 23623
spec 23630 5 2436
= 5218 23628
subst 952 1 183 2436 7616
* 1 403
= 408 23683
spec 66 183 2436
spec 23684 5 23685
subst 23681 183 1 23682 23686
mp 23679 23680 23687
intro 23688
mp 23632 2436 23689
intro 23690
mp 23657 23678 23691
intro 23692
dne 23693
intro 23694
intro 23695
gen 23696
mp 23635 2436 23697
= 8 23623
imp 23699 89
all 23700
imp 23701 89
spec 9355 15768 9360
mp 136 23703 2436
spec 379 1 2436
spec 378 6 23705
mp 23650 23706 23654
mp 23702 23704 23707
mp 23639 23698 23708
intro 23709
mp 23642 23656 23710
intro 23711
mp 23645 23646 23712
intro 23713
intro 23714
mp 136 2436 2436
intro 23716
intro 23717
mp 393 2436 23718
intro 23719
dne 23720
mp 136 23715 23721
intro 23722
mp 391 2436 2436
intro 23724
intro 23725
mp 393 2436 23726
intro 23727
dne 23728
mp 391 23723 23729
intro 23730
mp 394 2436 2436
intro 23732
intro 23733
mp 396 2436 23734
intro 23735
dne 23736
mp 394 23731 23737
intro 23738
mp 396 2436 17418
intro 23740
dne 23741
mp 349 23739 23742
intro 23743
mp 397 23744 2436
mp 23622 2436 23745
intro 23746
gen 23747
mp 399 2436 23748
intro 23749
dne 23750
intro 23751
gen 23752
mp 23562 23611 23753
gen 23754
mp 402 23549 23755
intro 23756
+ 19446 1
= 23758 69
imp 23759 89
all 23760
imp 23761 89
= 25 19446
imp 23763 89
all 23764
imp 23765 89
= 128 20232
imp 23767 89
all 23768
imp 23769 89
+ 20232 1
= 23771 5
imp 23772 89
all 23773
imp 23774 89
imp 23775 136
imp 23770 23776
spec 9767 11820 9768
spec 23777 59 23778
= 5 11820
spec 9265 11820 9266
= 1 19446
refl 11820
law 23783
subst 23782 11820 5 14637 23784
mp 23780 23781 23785
mp 23766 23779 23786
= 23771 163
imp 23788 89
all 23789
imp 23790 89
imp 349 23791
imp 6721 23792
= 162 12165
imp 23794 89
all 23795
imp 23796 89
imp 123 23797
imp 14830 23798
all 23799
spec 14756 5 14757
spec 23800 51 23801
spec 23793 1 23802
mp 14723 23803 14768
mp 349 23804 2436
mp 23762 23787 23805
intro 23806
gen 23807
gen 23808
mp 380 23757 23809
intro 23810
+ 1523 1
= 23812 5107
imp 23813 89
all 23814
imp 23815 89
= 11779 18
imp 23817 89
all 23818
imp 23819 89
imp 23820 9353
all 23821
spec 181 5 2436
spec 23822 1 23823
spec 179 51 23824
= 184 5107
imp 23826 89
all 23827
imp 23828 89
= 23812 183
imp 23830 89
all 23831
imp 23832 89
+ 5760 1
= 23834 403
imp 23835 89
all 23836
imp 23837 89
= 23834 5
imp 23839 89
all 23840
imp 23841 89
imp 5275 23842
imp 23838 23843
+ 8708 1
= 23845 17
imp 23846 89
all 23847
imp 23848 89
= 23845 5
imp 23850 89
all 23851
imp 23852 89
imp 123 23853
imp 23849 23854
all 23855
spec 140 5107 2436
spec 23856 6 23857
spec 23844 3369 23858
= 5107 6
imp 5112 23842
spec 125 5107 2436
spec 23861 6 23862
subst 9736 6 3196 5129 8358
subst 5112 3196 6 23864 5110
mp 23860 23863 23865
mp 23833 23859 23866
= 7 5107
imp 23868 89
all 23869
imp 23870 89
spec 14554 3369 14555
mp 188 23872 2436
= 208 3369
spec 15113 3369 15114
subst 8436 3369 231 8435 8448
subst 8182 231 3369 23876 8450
mp 23874 23875 23877
mp 23871 23873 23878
mp 23829 23867 23879
mp 23816 23825 23880
intro 23881
gen 23882
gen 23883
mp 373 23811 23884
intro 23885
= 11055 453
imp 23887 89
all 23888
imp 23889 89
* 127 64
= 23891 69
spec 23888 64 2436
* 142 14605
= 23894 1
* 358 5
* 12165 17
= 23897 5218
refl 23896
law 23899
subst 23898 358 17 2436 23900
= 1 23897
spec 20726 1 20727
spec 20275 5 23903
subst 23902 23896 23891 23904 23900
subst 23895 23896 69 23901 23905
mp 23892 23893 23906
intro 23907
mp 23890 2436 23908
intro 23909
gen 23910
mp 361 2436 23911
intro 23912
dne 23913
intro 23914
gen 23915
gen 23916
gen 23917
mp 370 23886 23918
intro 23919
+ 1020 1
= 23921 69
imp 23922 89
all 23923
imp 23924 89
= 23921 5
imp 23926 89
all 23927
imp 23928 89
imp 23929 349
imp 1024 23930
spec 7684 1020 7685
spec 23931 59 23932
= 51 1020
imp 13706 349
spec 125 51 2436
spec 23935 1020 23936
mp 23934 23937 15884
mp 1024 23933 23938
= 23921 163
imp 23940 89
all 23941
imp 23942 89
imp 349 23943
imp 594 23944
= 18983 12165
imp 23946 89
all 23947
imp 23948 89
imp 123 23949
imp 464 23950
all 23951
spec 18998 5 18999
spec 23952 51 23953
spec 23945 1 23954
mp 345 23955 2436
mp 349 23956 2436
mp 23925 23939 23957
intro 23958
intro 23959
gen 23960
gen 23961
mp 357 23920 23962
intro 23963
imp 112 340
spec 190 0 2436
spec 23965 1 23966
mp 112 23967 7805
gen 23968
mp 341 23964 23969
intro 23970
= 0 239
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 237 23976
imp 23977 89
= 0 295
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 293 23983
imp 23984 89
imp 284 23985
= 0 309
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
imp 308 23991
imp 23992 89
imp 304 23993
imp 23994 89
imp 23986 23995
imp 23996 89
imp 17480 23997
imp 250 23998
all 23999
all 24000
imp 23978 89
imp 24001 24002
imp 24003 89
imp 24004 89
imp 23978 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
spec 334 0 2436
* 51 0
s 24012
= 231 24013
imp 24014 89
all 24015
imp 24016 89
* 1 24013
+ 24018 0
= 0 24019
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
imp 24017 24024
imp 24025 89
* 183 0
s 24027
= 7 24028
imp 24029 89
all 24030
imp 24031 89
* 1 24028
+ 24033 5
= 0 24034
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
imp 24032 24039
imp 24040 89
* 287 0
s 24042
= 286 24043
imp 24044 89
all 24045
imp 24046 89
* 1 24043
+ 24048 6
= 0 24049
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
imp 24047 24054
imp 24055 89
imp 284 24056
= 7 24043
imp 24058 89
all 24059
imp 24060 89
+ 24048 5
= 0 24062
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 24061 24067
imp 24068 89
imp 304 24069
imp 24070 89
imp 24057 24071
imp 24072 89
imp 24041 24073
imp 250 24074
all 24075
all 24076
imp 24026 89
imp 24077 24078
imp 24079 89
imp 24080 89
imp 24026 24081
imp 24082 89
spec 24008 0 2436
= 3251 24013
spec 24015 0 2436
= 1 24013
= 24013 208
mul0 51
law 24089
refl 24013
law 24091
subst 24088 24012 0 24090 24092
subst 24087 24013 51 24093 24092
subst 15880 51 24013 24094 3255
mp 24085 24086 24095
intro 24096
mp 24017 2436 24097
* 0 24013
+ 24099 0
= 0 24100
spec 24021 0 2436
= 1 24100
= 24100 1
= 24100 3355
= 24099 1
* 0 51
spec 49 51 2436
= 24099 48
refl 24099
law 24110
subst 24109 24013 51 24093 24111
subst 24106 24107 0 24108 24112
refl 24100
law 24114
subst 24105 24099 0 24113 24115
subst 24104 15865 0 15867 24116
subst 24103 24100 0 24117 24115
mp 24101 24102 24118
intro 24119
mp 24023 24098 24120
intro 24121
mp 24026 2436 24122
mp 24077 2436 13321
mp 24026 24124 24122
intro 24125
mp 24080 24123 24126
intro 24127
mp 24083 24084 24128
intro 24129
mp 24010 24011 24130
intro 24131
mp 336 23971 24132
intro 24133
spec 10572 1 10573
spec 7796 5 24135
spec 12834 1 12835
mp 123 24137 2436
mp 202 24138 2436
mp 201 24136 24139
mp 219 24140 2436
mp 13303 13304 24141
intro 24142
dne 24143
intro 24144
intro 24145
gen 24146
gen 24147
mp 230 24134 24148
intro 24149
mp 207 23245 2436
spec 1094 1 2436
+ 662 5
= 24153 1
= 1 148
refl 150
law 24156
subst 24155 150 17 2436 24157
subst 1571 17 150 24158 8408
= 24153 143
+ 51 5749
+ 127 208
+ 142 6
= 1 24163
= 24163 1
+ 142 3196
= 24166 1
+ 51 11740
= 24168 231
spec 8712 1 8713
refl 5770
law 24171
subst 24169 128 5749 24170 24172
spec 8720 1 8726
subst 24167 5770 24161 24173 24174
= 24163 143
refl 24162
law 24177
subst 24176 208 231 8450 24178
subst 24165 5769 24161 24175 24179
subst 24164 24162 24161 24180 24178
+ 8740 5
= 24182 1
spec 8749 1 8750
subst 24183 5770 24161 24173 24184
= 24153 13
refl 766
law 24187
subst 24186 403 6425 9711 24188
subst 24154 6435 24161 24185 24189
subst 24154 24161 24162 24181 24190
subst 24160 208 5 22576 24191
subst 24154 150 17 24159 24192
mp 7791 24152 24193
intro 24194
mp 1096 2436 24195
intro 24196
gen 24197
mp 211 24151 24198
intro 24199
dne 24200
mp 7794 2436 24201
intro 24202
= 127 128
= 1 6482
refl 5115
law 24206
subst 24205 5115 17 6486 24207
subst 24204 0 1 7617 24208
subst 9854 25 5 2436 24209
mp 37 2436 24210
intro 24211
dne 24212
mp 7794 2436 24213
intro 24214
mp 207 24203 24215
intro 24216
dne 24217
mp 7794 2436 24218
intro 24219
gen 24220
mp 122 2436 24221
intro 24222
dne 24223
intro 24224
intro 24225
gen 24226
gen 24227
mp 226 24150 24228
intro 24229
imp 1028 6039
all 24231
imp 221 24232
all 24233
imp 112 89
imp 24235 1339
all 24236
ind 221
mp 112 2436 7805
intro 24239
dne 24240
intro 24241
gen 24242
mp 24237 24238 24243
spec 14763 1 2436
spec 8866 1 8867
mp 136 24246 2436
subst 6729 208 5 22576 24247
mp 7794 2436 24248
intro 24249
mp 392 24245 24250
mp 384 6575 24251
subst 6182 208 5 22576 24252
mp 6163 2436 24253
intro 24254
gen 24255
mp 211 24151 24256
intro 24257
dne 24258
mp 6039 2436 24259
intro 24260
spec 112 6 2436
subst 7299 0 1 7617 24262
mp 6039 2436 24263
intro 24264
mp 207 24261 24265
intro 24266
dne 24267
intro 24268
gen 24269
intro 24270
gen 24271
mp 24234 24244 24272
mp 222 24230 24273
intro 24274
= 208 0
imp 24276 89
= 6 208
imp 24278 89
all 24279
imp 24280 89
imp 24277 24281
imp 213 24282
all 24283
= 0 0
imp 24285 89
= 0 208
imp 24287 89
all 24288
imp 24289 89
imp 24286 24290
ind 213
mp 24285 2436 8366
intro 24293
dne 24294
intro 24295
mp 24291 24292 24296
= 208 208
spec 24279 1 2436
mp 24298 24299 8452
intro 24300
intro 24301
intro 24302
gen 24303
mp 24284 24297 24304
mp 214 24275 24305
intro 24306
mp 201 24136 2436
spec 124 5 6082
subst 278 5 1 2436 6518
mp 952 24309 24310
mp 219 24308 24311
mp 13303 13304 24312
intro 24313
intro 24314
gen 24315
gen 24316
mp 205 24307 24317
intro 24318
nz 1
law 24320
+ 5 208
= 24322 5113
+ 1 6
= 24324 3355
imp 24325 11020
+ 1 183
= 24327 13
= 183 5
imp 24328 24329
all 24330
spec 46 208 2436
spec 24331 0 24332
spec 24326 5 24333
+ 17 6
= 24335 1
= 1 5115
refl 5113
law 24338
subst 24337 5113 5 5119 24339
subst 21864 5 5113 24340 2436
+ 17 3196
= 24342 1
spec 5047 1 5053
subst 24343 3198 21861 21871 24344
= 24335 25
refl 24322
law 24347
subst 24346 208 231 8450 24348
subst 24336 20845 21861 24345 24349
subst 24336 21861 7 21879 24350
subst 24336 7 5113 24341 24351
mp 24323 24334 24352
mp 24276 24321 24353
mp 89 2436 24354
intro 24355
gen 24356
mp 194 2436 24357
intro 24358
dne 24359
intro 24360
gen 24361
mp 197 24319 24362
intro 24363
spec 14550 1 2436
+ 403 5
= 24366 208
= 1 150
refl 25
law 24369
subst 24368 25 5 2436 24370
subst 278 5 25 24371 6518
= 24366 1
+ 51 42
s 25
= 1 11615
= 11615 1
+ 42 51
= 11622 1
+ 1 5034
spec 20846 17 20848
+ 1 1523
= 11628 8
refl 24382
law 24384
subst 24383 1523 5034 5765 24385
+ 11618 1
= 24387 5049
spec 22 17 19393
spec 24388 51 24389
subst 24379 24382 24380 24386 24390
subst 24379 24380 24374 24381 24391
s 42
= 1 11622
+ 42 0
s 24395
= 11644 208
add0 42
law 24398
refl 24396
law 24400
subst 24397 24395 42 24399 24401
addS 42 0
law 24403
subst 24379 24396 24393 24402 24404
refl 24378
law 24406
subst 24394 24378 24393 24405 24407
= 11615 208
spec 5763 1 5764
refl 24375
law 24411
subst 24409 25 42 24410 24412
subst 24377 24393 24378 24408 24413
subst 24377 24378 24374 24392 24414
subst 24376 24375 24374 24415 24412
+ 6425 5
= 24417 1
= 11670 231
refl 5046
law 24420
subst 24419 25 42 24410 24421
spec 6436 1 6437
subst 24418 5046 24374 24422 24423
= 24366 13
refl 184
law 24426
subst 24425 183 5034 6496 24427
subst 24373 5058 24374 24424 24428
subst 24373 24374 24375 24416 24429
subst 24367 25 5 24372 24430
mp 185 24365 24431
intro 24432
mp 14552 2436 24433
intro 24434
gen 24435
mp 122 2436 24436
intro 24437
dne 24438
intro 24439
gen 24440
gen 24441
mp 191 24364 24442
intro 24443
spec 145 1 2436
+ 128 5
= 24446 18
= 11779 128
= 11740 127
imp 24448 24449
= 16979 8
= 16978 5
imp 24451 24452
all 24453
spec 40 128 2436
spec 24454 17 24455
spec 24450 5 24456
+ 11740 17
= 24458 1
+ 1 11618
+ 148 5
= 1 24461
= 24461 1
+ 11623 5
= 24464 1
+ 5 5749
spec 32 127 19690
+ 17 11740
= 24468 25
refl 5049
law 24470
subst 24469 128 5749 24170 24471
spec 11636 1 11637
subst 24465 5049 24466 24472 24473
subst 24465 24466 24460 24467 24474
= 24461 13
refl 174
law 24477
subst 24476 150 11618 11660 24478
subst 24463 24387 24460 24475 24479
subst 24462 174 24460 24480 24478
+ 5749 5
+ 5 142
+ 24483 17
= 24484 1
+ 1 150
+ 5 148
= 24487 8
refl 24486
law 24489
subst 24488 150 11618 11660 24490
+ 24483 1
= 24492 5773
spec 22 127 19393
spec 24493 5 24494
subst 24485 24486 24460 24491 24495
= 24458 42
refl 24446
law 24498
subst 24497 128 5749 24170 24499
subst 24459 24482 24460 24496 24500
subst 24459 24460 174 24481 24501
subst 24459 174 18 2436 24502
mp 24447 24457 24503
mp 129 24445 24504
intro 24505
mp 147 2436 24506
intro 24507
gen 24508
mp 177 2436 24509
intro 24510
dne 24511
intro 24512
gen 24513
gen 24514
gen 24515
mp 182 24444 24516
intro 24517
= 15350 161
imp 24519 89
all 24520
imp 24521 89
= 15362 15193
imp 24523 89
all 24524
imp 24525 89
+ 11716 11055
+ 15193 24527
= 24528 161
spec 24524 24527 2436
+ 15263 64
+ 15211 24531
= 24532 11729
= 1 19239
refl 576
law 24535
subst 24534 576 142 2436 24536
subst 7900 142 576 24537 18240
* 19239 5
+ 15263 24539
+ 15211 24540
* 19239 1
= 24541 24542
= 1 11740
refl 128
law 24545
subst 24544 128 17 2436 24546
subst 1571 17 128 24547 8408
= 24541 1
+ 11716 20159
+ 11720 24550
+ 64 24551
* 576 128
* 19239 11740
= 1 24554
= 24554 1
+ 5 469
* 24557 5749
+ 17 613
* 24559 24483
= 24560 1
+ 64 11716
+ 11720 20159
+ 24562 24563
+ 14605 15263
* 142 613
+ 19297 24566
+ 24565 24567
= 24568 1
+ 11716 24563
+ 64 24570
+ 15263 24567
+ 14605 24572
= 24573 20069
+ 15263 19324
+ 19297 15264
= 24575 24576
spec 22276 11720 22277
spec 24577 20159 24578
refl 24571
law 24580
subst 24574 24570 24551 24579 24581
+ 24565 1
+ 14605 15264
= 24583 24584
spec 20179 11716 20180
spec 24585 24563 24586
subst 24569 24571 24552 24582 24587
* 5 5749
* 469 5749
+ 24589 24590
* 17 24483
* 613 24483
+ 24592 24593
= 24594 1
+ 24562 24590
+ 24565 24593
= 24597 24583
= 24593 1
+ 11064 15193
+ 13554 15211
= 24601 1
+ 11720 15193
+ 19297 15211
= 24604 19324
spec 19896 127 19897
refl 24603
law 24607
subst 24605 15193 20159 24606 24608
+ 1 15211
= 24601 24610
refl 24600
law 24612
subst 24611 11064 11720 19898 24613
subst 24602 24603 24563 24609 24614
* 613 8
+ 13554 11075
= 24616 24617
spec 13652 1 13653
spec 24618 127 24619
subst 24599 24600 24563 24615 24620
refl 24596
law 24622
subst 24598 24590 24563 24621 24623
+ 1 24593
= 24594 24625
= 24592 1
+ 59 11716
+ 69 15263
= 24629 15265
refl 24628
law 24631
subst 24630 59 64 14610 24632
spec 19460 1 19461
spec 72 127 24634
subst 24627 24628 24562 24633 24635
refl 24591
law 24637
subst 24626 24589 24562 24636 24638
subst 24595 24596 24564 24624 24639
* 24559 1
+ 70 11075
= 24641 24642
* 150 1
+ 358 59
= 24644 24645
all 24646
spec 80 5 2436
spec 24647 469 24648
spec 24643 5749 24649
subst 24561 24591 24564 24640 24650
subst 24561 24564 24552 24588 24651
* 24557 128
* 24559 11740
= 24654 24641
refl 24653
law 24656
subst 24655 128 5749 24170 24657
* 1 11740
= 24554 24659
spec 19546 5 19547
refl 24553
law 24662
subst 24660 576 24557 24661 24663
subst 24556 24653 24558 24658 24664
subst 24556 24558 24552 24652 24665
subst 24555 24553 24552 24666 24663
+ 11720 11716
+ 64 24668
+ 20159 24669
+ 19297 15263
+ 14605 24671
+ 24566 24672
= 24673 1
+ 20159 24668
+ 64 24675
+ 24566 24671
+ 14605 24677
= 24678 20069
= 24677 1
+ 20159 11716
+ 11720 24681
+ 24566 15263
+ 19297 24683
= 24684 19324
+ 24566 1
+ 1 24566
= 24686 24687
spec 15 20159 2436
spec 24688 11716 24689
refl 24682
law 24691
subst 24685 24681 24550 24690 24692
+ 24566 19324
+ 19297 24686
= 24694 24695
* 469 620
+ 24697 8
+ 24697 1
+ 5 24699
= 24698 24700
all 24701
spec 34 20159 2436
spec 24702 11720 24703
spec 24696 11716 24704
subst 24680 24682 24551 24693 24705
refl 24676
law 24707
subst 24679 24675 24551 24706 24708
+ 24566 20069
+ 14605 24686
= 24710 24711
spec 24702 64 24703
spec 24712 24668 24713
subst 24674 24676 24552 24709 24714
* 576 1
+ 11716 24716
+ 20159 24717
+ 24566 24540
= 24719 24686
= 24540 1
+ 64 11720
+ 11716 24722
+ 14605 19297
+ 15263 24724
= 24725 1
+ 11716 11720
+ 64 24727
+ 15263 19297
+ 14605 24729
= 24730 20069
spec 15266 11720 15267
refl 24728
law 24733
subst 24731 24727 24668 24732 24734
+ 15263 20069
= 24736 24584
spec 22276 64 22277
spec 24737 11720 24738
subst 24726 24728 24669 24735 24739
= 24540 15264
= 24539 1
* 24557 1
* 24559 5
= 24744 1
+ 59 11064
+ 69 13554
= 24747 1
+ 64 11064
+ 14605 13554
= 24750 20069
refl 24749
law 24752
subst 24751 11064 11720 19898 24753
= 24747 13619
refl 24746
law 24756
subst 24755 59 64 14610 24757
subst 24748 24749 24722 24754 24758
spec 24643 1 24649
subst 24745 24746 24722 24759 24760
= 24539 64
refl 24716
law 24763
subst 24762 576 24557 24661 24764
subst 24742 24743 24722 24761 24765
refl 24717
law 24767
subst 24741 24716 24722 24766 24768
subst 24721 24723 24669 24740 24769
refl 24718
law 24771
subst 24720 24717 24669 24770 24772
+ 1 24540
= 24541 24774
+ 15193 24717
refl 24776
law 24777
subst 24775 15193 20159 24606 24778
subst 24549 24718 24670 24773 24779
subst 24549 24670 24552 24715 24780
subst 24549 24552 24553 24667 24781
subst 24543 128 17 24548 24782
subst 24533 576 142 24538 24783
mp 24529 24530 24784
intro 24785
mp 24526 2436 24786
intro 24787
gen 24788
mp 131 2436 24789
intro 24790
dne 24791
mp 24522 2436 24792
intro 24793
gen 24794
mp 146 2436 24795
intro 24796
dne 24797
intro 24798
intro 24799
gen 24800
gen 24801
gen 24802
gen 24803
mp 173 24518 24804
intro 24805
+ 11601 1
= 24807 148
imp 24808 89
all 24809
imp 24810 89
+ 1441 1
= 24812 11601
imp 24813 89
all 24814
imp 24815 89
+ 11601 8
= 24817 148
spec 24814 8 2436
+ 1441 18
= 24820 5749
+ 19239 1
= 24820 24822
= 24820 1
+ 5 11698
+ 1 24825
+ 576 128
+ 19239 11740
= 1 24828
= 24828 1
+ 24557 5749
+ 24559 24483
= 24832 1
+ 1 11698
+ 5 24834
spec 32 11698 19690
+ 469 5749
+ 5 24837
+ 613 24483
+ 17 24839
= 24840 25
= 24839 1
+ 1 11601
+ 5 1441
= 24844 8
spec 19546 127 19547
refl 24843
law 24847
subst 24845 11601 11698 24846 24848
+ 620 8
+ 5 10550
= 24850 24851
all 24852
spec 34 469 2436
spec 24853 1 24854
spec 9687 127 24855
subst 24842 24843 24834 24849 24856
refl 24838
law 24858
subst 24841 24837 24834 24857 24859
+ 24559 1
+ 17 8114
= 24861 24862
spec 5162 469 5163
spec 24863 5749 24864
subst 24833 24838 24835 24860 24865
subst 24833 24835 24826 24836 24866
+ 24557 128
+ 24559 11740
= 24869 24861
refl 24868
law 24871
subst 24870 128 5749 24170 24872
+ 1 11740
= 24828 24874
refl 24827
law 24876
subst 24875 576 24557 24661 24877
subst 24830 24868 24831 24873 24878
subst 24830 24831 24826 24867 24879
subst 24829 24827 24826 24880 24877
+ 11698 13
+ 142 613
+ 24883 19402
= 24884 1
+ 1 24557
+ 127 24886
+ 5 24559
+ 142 24888
= 24889 1
+ 127 24557
+ 1 24891
+ 142 24559
+ 5 24893
= 24894 8
+ 142 25
= 24896 11635
spec 8724 5 8725
spec 24897 469 24898
refl 24892
law 24900
subst 24895 24891 24825 24899 24901
spec 5774 24557 19834
subst 24890 24892 24826 24902 24903
+ 469 13
+ 127 24905
+ 613 19402
+ 142 24907
= 24908 143
= 24907 1
+ 1 576
+ 5 19239
= 24912 8
refl 24911
law 24914
subst 24913 576 24557 24661 24915
spec 9687 5 24855
subst 24910 24911 24886 24916 24917
refl 24906
law 24919
subst 24909 24905 24886 24918 24920
+ 24883 1
+ 142 8114
= 24922 24923
spec 9641 469 9642
spec 24924 13 24925
subst 24885 24906 24887 24921 24926
subst 24885 24887 24826 24904 24927
+ 11698 8
+ 24883 18
= 24930 24922
refl 24929
law 24932
subst 24931 8 13 19636 24933
+ 1 18
= 24820 24935
refl 24817
law 24937
subst 24936 11601 11698 24846 24938
subst 24824 24929 24882 24934 24939
subst 24824 24882 24826 24928 24940
subst 24824 24826 24827 24881 24941
subst 24823 128 17 24548 24942
subst 24821 576 142 24538 24943
mp 24818 24819 24944
intro 24945
mp 24816 2436 24946
intro 24947
gen 24948
mp 131 2436 24949
intro 24950
dne 24951
mp 24811 2436 24952
intro 24953
gen 24954
mp 146 2436 24955
intro 24956
dne 24957
intro 24958
intro 24959
gen 24960
gen 24961
gen 24962
gen 24963
mp 160 24806 24964
intro 24965
= 5772 17
spec 14746 8 2436
+ 469 18
= 24969 1
= 24969 13
= 1 16978
subst 24972 11740 127 2436 17104
refl 127
law 24974
subst 7831 127 11740 24973 24975
+ 1 24483
+ 16978 5
= 1 24978
= 24978 1
+ 17266 5
= 24981 1
+ 5 8711
spec 32 142 19690
+ 17 576
= 24985 25
spec 9630 1 9631
refl 5773
law 24988
subst 24986 143 8711 24987 24989
+ 17266 1
+ 17 7358
= 24991 24992
spec 5162 142 5163
spec 24993 1 24994
subst 24982 5773 24983 24990 24995
subst 24982 24983 24977 24984 24996
= 24978 13
spec 9630 5 9631
refl 11779
law 25000
subst 24998 11740 24483 24999 25001
subst 24980 24492 24977 24997 25002
subst 24979 11779 24977 25003 25001
+ 142 13
+ 469 19402
= 25006 1
+ 5 16978
= 25008 8
refl 24874
law 25010
subst 25009 11740 24483 24999 25011
spec 9688 1 9689
spec 8723 5 25013
subst 25007 24874 24977 25012 25014
= 24969 7358
refl 5772
law 25017
subst 25016 8 13 19636 25018
subst 24970 25005 24977 25015 25019
subst 24970 24977 11779 25004 25020
subst 24971 11740 127 24976 25021
subst 24970 128 17 24548 25022
mp 24967 24968 25023
intro 25024
mp 14748 2436 25025
intro 25026
gen 25027
mp 131 2436 25028
intro 25029
dne 25030
mp 9353 2436 25031
intro 25032
gen 25033
mp 131 2436 25034
intro 25035
dne 25036
intro 25037
intro 25038
gen 25039
gen 25040
gen 25041
mp 141 24966 25042
intro 25043
= 5113 1
spec 121 0 2436
= 5115 1
subst 25047 5 1 2436 5119
mp 25045 25046 25048
intro 25049
intro 25050
gen 25051
gen 25052
mp 126 25044 25053
intro 25054
= 3369 208
spec 115 51 2436
mp 25056 25057 8454
intro 25058
gen 25059
mp 118 25055 25060
intro 25061
spec 110 1 2436
spec 3 1 2436
mp 3 25063 25064
intro 25065
gen 25066
mp 113 25062 25067
intro 25068
= 3355 1
spec 105 0 2436
mp 25070 25071 8440
intro 25072
gen 25073
mp 108 25069 25074
intro 25075
* 1 0
= 25077 0
spec 100 0 2436
mul0 1
law 25080
mp 25078 25079 25081
intro 25082
gen 25083
mp 103 25076 25084
intro 25085
spec 95 1 2436
mp 56 25087 11754
intro 25088
gen 25089
mp 98 25086 25090
intro 25091
spec 90 51 2436
mp 53 25093 11838
intro 25094
gen 25095
mp 93 25092 25096
intro 25097
* 69 208
* 5 208
* 17 25100
= 25099 25101
imp 84 25102
all 25103
* 59 0
* 5 25077
= 25105 25106
ind 84
* 69 0
= 25109 1
* 5 0
= 16058 70
= 1 25111
refl 25077
law 25114
subst 25113 25077 0 25081 25115
refl 25111
law 25117
subst 25112 0 25077 25116 25118
= 1 16058
mul0 5
law 25121
subst 25120 25111 0 25122 25118
subst 7605 25111 25106 25119 25123
mul0 59
law 25125
subst 25110 0 25106 25124 25126
mp 25107 25108 25127
* 453 6
= 25129 1
+ 82 69
* 453 5
+ 25132 453
= 25133 1
+ 83 69
+ 22500 453
= 25136 1
+ 59 5
* 17 25138
+ 69 17
* 127 25140
= 25141 358
* 17 6
= 1 25143
mulS 5 1
law 25145
refl 25100
law 25147
subst 25144 25100 25138 25146 25148
refl 25139
law 25150
subst 25142 25138 25100 25149 25151
= 1 25141
+ 69 1
* 127 25154
+ 22500 358
= 25155 25156
spec 20245 59 20246
spec 25157 5 25158
subst 25153 25139 25135 25159 25151
subst 25137 25139 25101 25152 25160
= 25133 21670
refl 25131
law 25163
subst 25162 82 83 2436 25164
subst 25134 25135 25101 25161 25165
mulS 69 1
law 25167
subst 25130 25131 25101 25166 25168
intro 25169
gen 25170
mp 25104 25128 25171
gen 25172
gen 25173
mp 87 25098 25174
intro 25175
* 9348 5
= 25177 1
* 1 18
* 5 9348
= 25180 1
+ 5218 64
+ 11716 14605
= 25183 1
+ 70 64
+ 163 14605
= 25186 16021
spec 66 1 2436
spec 65 5 25188
refl 25185
law 25190
subst 25187 64 59 25189 25191
+ 1 14605
= 25183 25193
spec 65 17 25188
refl 25182
law 25196
subst 25194 5218 70 25195 25197
subst 25184 25185 77 25192 25198
spec 11829 5 11831
subst 25181 25182 77 25199 25200
* 9348 1
* 1 9348
= 25202 25203
spec 66 18 2436
spec 25204 1 25205
subst 25178 25179 77 25201 25206
gen 25207
gen 25208
gen 25209
mp 81 25176 25210
intro 25211
* 17 24322
* 17 208
+ 69 25214
= 25213 25215
imp 72 25216
all 25217
* 5 3355
+ 59 25111
= 25219 25220
ind 72
* 17 5113
= 25223 1
= 69 1
+ 59 0
+ 69 0
= 25227 25154
refl 25226
law 25229
subst 25228 0 25111 25123 25230
= 1 25227
add0 59
law 25233
subst 25232 25226 59 25234 25230
subst 25225 25226 25220 25231 25235
= 25223 70
refl 25219
law 25238
subst 25237 3355 1 8440 25239
subst 25224 59 25220 25236 25240
mp 25221 25222 25241
* 127 24335
= 25243 1
* 17 9
s 18
* 127 25246
= 25247 1
+ 68 17
* 127 18
+ 25250 127
= 25251 1
+ 71 17
+ 453 163
+ 25254 127
= 25255 1
+ 70 17
+ 69 25257
+ 163 127
+ 453 25259
= 25260 14679
* 127 6
= 1 25262
mulS 17 1
law 25264
refl 25214
law 25266
subst 25263 25214 25257 25265 25267
refl 25258
law 25269
subst 25261 25257 25214 25268 25270
+ 25254 1
+ 453 16021
= 25272 25273
+ 14688 5
+ 25275 1
+ 14688 8
= 25276 25277
all 25278
spec 23 69 2436
spec 25279 70 25280
spec 25274 17 25281
subst 25256 25258 25215 25271 25282
= 25251 5749
refl 25249
law 25285
subst 25284 68 71 2436 25286
subst 25252 25253 25215 25283 25287
mulS 17 8
law 25289
subst 25248 25249 25215 25288 25290
= 25243 358
addS 5 1
law 25293
refl 25213
law 25295
subst 25292 24322 9 25294 25296
subst 25244 25245 25215 25291 25297
intro 25298
gen 25299
mp 25218 25242 25300
gen 25301
gen 25302
mp 75 25212 25303
intro 25304
= 25100 23266
imp 65 25306
all 25307
= 25077 48
ind 65
= 25111 1
subst 16094 48 0 16092 16096
subst 25311 0 48 25312 25081
mp 25309 25310 25313
= 25143 1
= 25140 1
+ 64 5
= 1 12844
spec 62 1 2436
spec 61 5 25319
refl 23266
law 25321
subst 25318 23266 25317 25320 25322
= 25140 42
refl 25138
law 25325
subst 25324 59 64 2436 25326
subst 25316 25317 23266 25323 25327
subst 25315 25138 23266 25328 25146
intro 25329
gen 25330
mp 25308 25314 25331
gen 25332
mp 67 25305 25333
intro 25334
* 6 208
+ 25100 208
= 25336 25337
imp 61 25338
all 25339
+ 25077 0
= 23386 25341
ind 61
= 23390 1
+ 25111 0
= 1 25345
add0 25077
law 25347
refl 25341
law 25349
subst 25346 25341 25077 25348 25350
subst 7605 25077 25341 25351 25116
subst 25344 0 25341 25352 23394
mp 25342 25343 25353
* 183 6
= 25355 1
+ 1202 183
= 25357 1
+ 60 6
+ 69 5
+ 25360 183
= 25361 1
+ 60 5
s 25363
+ 25360 17
s 25365
= 25366 1
+ 25138 1
s 25368
+ 25140 5
s 25370
= 25371 1
+ 25138 208
+ 25140 6
= 25374 24324
refl 25373
law 25376
subst 25375 25138 25100 25149 25377
= 1 25374
addS 25138 1
law 25380
subst 25379 25373 25369 25381 25377
subst 25372 25373 25337 25378 25382
= 25366 208
+ 25360 1
+ 25154 5
= 25385 25386
+ 546 1
+ 14679 5
= 25388 25389
all 25390
spec 29 59 2436
spec 25391 1 25392
spec 25387 5 25393
refl 25364
law 25395
subst 25384 25363 25368 25394 25396
subst 25367 25369 25337 25383 25397
addS 60 5
law 25399
subst 25362 25364 25337 25398 25400
= 25357 24327
subst 25402 58 60 2436 23507
subst 25358 25359 25337 25401 25403
mulS 6 1
law 25405
subst 25356 23505 25337 25404 25406
intro 25407
gen 25408
mp 25340 25354 25409
gen 25410
mp 63 25335 25411
intro 25412
* 51 208
= 25414 208
imp 56 25415
all 25416
= 24012 0
ind 56
mp 25418 25419 24090
* 51 6
= 25421 1
+ 55 51
+ 232 51
= 25424 1
+ 55 0
s 25426
+ 232 0
s 25428
= 25429 1
subst 15118 55 1 2436 15120
= 25429 208
add0 55
law 25433
refl 25427
law 25435
subst 25432 25426 55 25434 25436
subst 25430 15109 208 25431 25437
addS 55 0
law 25439
subst 25425 25427 208 25438 25440
mulS 51 1
law 25442
subst 25422 25423 208 25441 25443
intro 25444
gen 25445
mp 25417 25420 25446
mp 57 25413 25447
intro 25448
= 11820 1
+ 25077 1
+ 25111 5
= 25452 1
= 25452 13
refl 25451
law 25455
subst 25454 25077 0 25081 25456
subst 25453 2 1 25064 25457
mulS 1 0
law 25459
subst 25450 25451 1 25458 25460
gen 25461
mp 54 25449 25462
intro 25463
* 0 208
= 25465 0
imp 49 25466
all 25467
= 1014 0
ind 49
mp 25469 25470 15870
* 0 6
= 25472 1
+ 48 0
+ 16093 0
= 25475 1
add0 48
law 25477
subst 25476 48 0 2436 25478
mulS 0 1
law 25480
subst 25473 25474 0 25479 25481
intro 25482
gen 25483
mp 25468 25471 25484
mp 50 25464 25485
intro 25486
= 128 25
imp 25488 10125
= 143 8
= 142 5
imp 25490 25491
all 25492
spec 40 17 2436
spec 25493 5 25494
spec 25489 1 25495
= 150 1
= 11618 1
spec 14 5 8434
subst 25498 13 8 25499 2436
subst 25497 42 8 25500 24410
mp 36 25496 25501
intro 25502
gen 25503
gen 25504
gen 25505
mp 47 25487 25506
intro 25507
+ 17 208
= 25509 24322
imp 25510 37
imp 38 25511
all 25512
= 5113 3355
imp 25514 119
ind 38
subst 25047 3355 1 8440 2436
subst 6706 5113 1 25517 24340
intro 25518
mp 25515 25516 25519
= 24375 9
inj 25 8
law 25522
= 11614 1
subst 25524 24322 9 25294 2436
= 1 11614
addS 17 1
law 25527
refl 25509
law 25529
subst 25526 25509 24375 25528 25530
subst 24377 25509 9 25525 25531
mp 25521 25523 25532
mp 36 2436 25533
intro 25534
intro 25535
gen 25536
mp 25513 25520 25537
gen 25538
gen 25539
mp 41 25508 25540
intro 25541
+ 127 18
= 25543 1
+ 9348 5
= 25545 1
+ 19402 1
+ 13416 1
= 25548 20096
spec 5162 17 5163
spec 25549 1 25550
= 25545 13
spec 5763 5 5764
refl 19
law 25554
subst 25552 18 19402 25553 25555
subst 25546 25547 31 25551 25556
= 1 25545
+ 9348 1
= 25559 20095
spec 11781 5 11782
spec 25560 1 25561
subst 25558 19 20 25562 25555
subst 25544 19 31 25557 25563
gen 25564
gen 25565
gen 25566
mp 35 25542 25567
intro 25568
+ 17 13
+ 150 17
= 1 25571
spec 11781 1 11782
spec 5161 5 25573
refl 26
law 25575
subst 25572 26 25570 25574 25576
= 25543 128
refl 20
law 25579
subst 25578 8 13 19636 25580
subst 25544 25570 26 25577 25581
subst 25546 20 26 25582 25562
gen 25583
gen 25584
gen 25585
mp 30 25569 25586
intro 25587
+ 18 208
+ 17 24322
= 25589 25590
imp 21 25591
all 25592
+ 8 0
+ 5 3355
= 25594 25595
ind 21
+ 18 0
= 25598 1
= 18 25
= 1 5113
refl 3355
law 25602
subst 25601 3355 1 8440 25603
refl 8
law 25605
subst 25600 1 3355 25604 25606
add0 8
law 25608
subst 25599 8 25595 25607 25609
mp 25596 25597 25610
+ 9348 6
= 25612 1
s 19
s 25545
= 25615 1
s 20
s 25543
= 25618 1
+ 17 9
+ 127 25246
= 25621 128
= 1 24335
subst 25623 24322 9 25294 24348
refl 25620
law 25625
subst 25622 9 24322 25624 25626
= 1 25621
addS 17 8
law 25629
subst 25628 25620 25617 25630 25626
subst 25619 25620 25590 25627 25631
= 25615 208
refl 25614
law 25634
subst 25633 19 20 2436 25635
subst 25616 25617 25590 25632 25636
addS 18 1
law 25638
subst 25613 25614 25590 25637 25639
intro 25640
gen 25641
mp 25593 25611 25642
gen 25643
gen 25644
mp 24 25588 25645
intro 25646
= 24322 21856
imp 14 25648
all 25649
= 3355 2
ind 14
= 1 13360
refl 2
law 25654
subst 25653 2 1 25064 25655
subst 25045 1 2 25656 8440
mp 25651 25652 25657
= 25246 1
s 13
= 1 21859
spec 11 1 2436
spec 10 5 25662
subst 25661 21856 25660 25663 21884
= 25246 208
refl 9
law 25666
subst 25665 8 13 2436 25667
subst 25659 25660 21856 25664 25668
subst 24336 9 21856 25669 25294
intro 25670
gen 25671
mp 25650 25658 25672
gen 25673
mp 16 25647 25674
intro 25675
+ 6 208
s 24322
= 25677 25678
imp 10 25679
all 25680
+ 208 0
= 25682 8437
ind 10
+ 6 0
= 25685 1
subst 24278 1 3355 25604 8452
add0 208
law 25688
subst 25686 208 8437 25687 25689
mp 25683 25684 25690
+ 183 6
= 25692 1
s 7
s 21862
= 25695 1
s 9
s 25246
= 25698 208
refl 25697
law 25700
subst 25699 9 24322 25624 25701
= 25695 208
refl 25694
law 25704
subst 25703 7 9 2436 25705
subst 25696 25697 25678 25702 25706
addS 6 1
law 25708
subst 25693 25694 25678 25707 25709
intro 25710
gen 25711
mp 25681 25691 25712
gen 25713
mp 12 25676 25714
intro 25715
+ 0 208
= 25717 208
imp 3 25718
all 25719
= 15865 0
ind 3
mp 25721 25722 15867
+ 0 6
= 25724 1
s 2
s 13360
= 25727 208
refl 25726
law 25729
subst 25728 2 1 2436 25730
addS 0 1
law 25732
subst 25725 25726 208 25731 25733
intro 25734
gen 25735
mp 25720 25723 25736
mp 4 25716 25737"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
