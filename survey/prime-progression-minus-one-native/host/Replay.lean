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
all 80"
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
imp 363 268
imp 229 665
all 666
+ 364 17
+ 668 1
= 669 5
imp 670 89
all 671
imp 672 89
imp 673 89
imp 667 674
imp 675 89
imp 676 89
imp 229 677
imp 678 89
imp 679 89
all 680
+ 512 112
+ 682 1
= 683 5
imp 684 89
all 685
imp 686 89
imp 687 89
imp 271 688
imp 689 89
imp 690 89
imp 229 691
imp 692 89
imp 693 89
all 694
imp 695 89
hyp
spec 281 113 697
spec 696 5 698
* 563 5
s 700
= 562 701
imp 702 89
all 703
imp 704 89
* 1 701
+ 706 127
= 17 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 705 712
imp 713 89
= 169 519
imp 715 89
all 716
imp 717 89
v n8
* 168 719
s 720
= 7 721
imp 722 89
all 723
imp 724 89
v n9
* 1 721
+ 727 5
= 726 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 725 733
imp 734 89
imp 735 325
imp 718 736
all 737
all 738
imp 739 89
imp 714 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
= 169 512
imp 749 89
all 750
imp 751 89
* 168 519
s 753
= 7 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 5
= 719 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
imp 767 650
imp 752 768
all 769
all 770
imp 771 89
all 772
+ 364 1
= 774 5
imp 775 89
all 776
imp 777 89
= 8 364
imp 779 89
all 780
imp 781 89
imp 782 268
imp 229 783
all 784
+ 512 1
= 786 5
imp 787 89
all 788
imp 789 89
imp 735 650
imp 718 791
all 792
all 793
imp 794 89
all 795
imp 796 89
imp 790 797
imp 785 798
imp 229 799
+ 519 1
= 801 5
imp 802 89
all 803
imp 804 89
* 168 726
s 806
= 7 807
imp 808 89
all 809
imp 810 89
v n10
* 1 807
+ 813 5
= 812 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 811 819
imp 820 89
imp 821 650
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 805 828
imp 271 829
imp 229 830
all 831
+ 719 1
= 833 5
imp 834 89
all 835
imp 836 89
v n11
= 838 521
imp 839 89
all 840
imp 841 89
imp 842 89
imp 518 843
imp 844 89
imp 845 650
imp 511 846
all 847
all 848
imp 849 89
all 850
imp 851 89
imp 837 852
imp 271 853
imp 229 854
all 855
all 856
spec 663 127 697
spec 857 112 858
spec 832 17 859
spec 800 1 860
mp 229 861 697
mp 667 862 697
= 774 668
imp 864 89
all 865
imp 866 89
= 786 682
imp 868 89
all 869
imp 870 89
imp 687 790
imp 871 872
= 801 17
imp 874 89
all 875
imp 876 89
imp 108 805
imp 877 878
all 879
+ 127 5
spec 125 127 697
spec 880 881 882
spec 873 1 883
= 881 881
spec 865 5 697
refl 881
law 887
mp 885 886 888
intro 889
mp 867 884 890
mp 673 891 697
mp 778 863 892
+ 563 1
s 512
* 895 5
s 896
= 894 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 364
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
= 169 719
imp 911 89
all 912
imp 913 89
imp 821 325
imp 914 915
all 916
all 917
imp 918 89
imp 910 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
* 563 112
s 928
= 562 929
imp 930 89
all 931
imp 932 89
* 1 929
+ 934 127
= 5 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 933 940
imp 941 89
= 7 381
imp 943 89
all 944
imp 945 89
* 1 381
+ 947 5
= 127 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
= 112 948
imp 956 89
all 957
imp 958 89
imp 959 89
imp 946 960
imp 961 89
imp 955 962
imp 718 963
all 964
all 965
imp 966 89
imp 942 967
imp 968 89
imp 969 89
all 970
imp 782 416
imp 229 972
all 973
= 8 512
imp 975 89
all 976
imp 977 89
imp 978 497
imp 229 979
all 980
* 895 127
s 982
= 169 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 17
= 5 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
= 364 521
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 518 1001
imp 1002 89
imp 1003 535
imp 914 1004
all 1005
all 1006
imp 1007 89
imp 996 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 264 1013
imp 981 1014
imp 493 1015
imp 264 368
imp 229 1017
all 1018
= 169 384
imp 1020 89
all 1021
imp 1022 89
* 1 384
+ 1024 17
= 5 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
= 512 760
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 758 1037
imp 1038 89
= 112 760
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 758 1044
imp 1045 89
imp 1039 1046
imp 511 1047
all 1048
all 1049
imp 1050 89
imp 1032 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 363 1056
imp 1019 1057
imp 359 1058
all 1059
spec 551 1 697
spec 550 5 1061
spec 1060 112 1062
spec 1016 17 1063
mp 225 1064 697
mp 974 1065 697
= 683 17
imp 1067 89
all 1068
imp 1069 89
= 113 682
imp 1071 89
all 1072
imp 1073 89
+ 519 127
= 128 1075
imp 1076 89
all 1077
imp 1078 89
+ 1075 1
= 1080 5
imp 1081 89
all 1082
imp 1083 89
imp 1084 635
imp 1079 1085
= 774 17
imp 1087 89
all 1088
imp 1089 89
imp 108 778
imp 1090 1091
all 1092
spec 125 17 697
spec 1093 668 1094
spec 1086 5 1095
+ 17 364
= 1097 668
spec 1072 364 697
+ 1 112
= 113 1100
spec 15 17 697
spec 1101 364 1102
mp 1098 1099 1103
intro 1104
mp 1074 1096 1105
mp 1070 1106 697
mp 117 1066 1107
+ 895 1
s 519
* 1110 5
s 1111
= 1109 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 512
= 17 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
= 169 726
imp 1126 89
all 1127
imp 1128 89
* 168 812
s 1130
= 7 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 5
= 838 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 325
imp 1129 1145
all 1146
all 1147
imp 1148 89
imp 1125 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
spec 1155 1 697
imp 735 962
imp 718 1159
all 1160
all 1161
imp 1162 89
imp 942 1163
imp 1164 89
spec 922 17 697
mp 942 697 697
+ 283 1
= 1168 719
imp 1169 89
all 1170
imp 1171 89
* 283 512
s 1173
= 7 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 5
= 364 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
= 127 1180
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1178 1192
imp 1193 89
imp 1187 1194
imp 1172 1195
= 364 760
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 758 1201
imp 1202 89
imp 1039 1203
imp 1129 1204
all 1205
spec 1206 5 697
spec 1196 1 1207
mp 718 1208 697
* 283 726
s 1210
= 7 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 5
= 812 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
imp 1224 1187
imp 1172 1225
imp 1144 1039
imp 1129 1227
all 1228
spec 1229 5 697
spec 1226 1 1230
mp 718 1231 697
mp 735 1232 697
mp 955 1209 1233
intro 1234
intro 1235
gen 1236
gen 1237
mp 1162 1167 1238
intro 1239
mp 1165 1166 1240
intro 1241
mp 924 1158 1242
intro 1243
intro 1244
mp 966 697 697
intro 1246
intro 1247
mp 968 697 1248
intro 1249
dne 1250
mp 966 1245 1251
intro 1252
intro 1167
intro 1254
mp 968 697 1255
intro 1256
dne 1257
mp 942 1253 1258
intro 1259
mp 969 1260 697
mp 1157 697 1261
intro 1262
gen 1263
mp 971 1108 1264
intro 1265
dne 1266
mp 927 697 1267
intro 1268
gen 1269
mp 773 893 1270
intro 1271
dne 1272
intro 1273
mp 673 697 697
intro 1275
intro 1276
mp 675 697 1277
intro 1278
dne 1279
mp 673 1274 1280
intro 1281
mp 667 697 697
intro 1283
intro 1284
mp 675 697 1285
intro 1286
dne 1287
mp 667 1282 1288
intro 1289
mp 676 697 697
intro 1291
intro 1292
mp 678 697 1293
intro 1294
dne 1295
mp 676 1290 1296
intro 1297
mp 229 697 697
intro 1299
intro 1300
mp 678 697 1301
intro 1302
dne 1303
mp 229 1298 1304
intro 1305
mp 679 1306 697
mp 748 697 1307
intro 1308
gen 1309
mp 681 699 1310
intro 1311
dne 1312
gen 1313
gen 1314
gen 1315
gen 1316
intro 1317
= 169 127
imp 1319 89
all 1320
imp 1321 89
imp 767 962
imp 1322 1323
all 1324
all 1325
imp 1326 89
all 1327
imp 1328 89
imp 264 1329
all 1330
= 25 17
imp 1332 89
all 1333
imp 1334 89
spec 1330 5 697
spec 92 5 697
mp 1335 1336 1337
intro 1338
= 169 561
imp 1340 89
all 1341
imp 1342 89
imp 1343 1323
all 1344
all 1345
imp 1346 89
all 1347
imp 1348 89
imp 423 1349
imp 1330 1350
all 1351
= 2 17
imp 1353 89
all 1354
imp 1355 89
= 169 0
imp 1357 89
all 1358
imp 1359 89
imp 1360 651
all 1361
all 1362
imp 1363 89
all 1364
imp 1365 89
imp 1356 1366
ind 1330
= 512 948
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 946 1373
imp 1374 89
= 0 318
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 307 1380
imp 1381 89
imp 1375 1382
imp 1360 1383
all 1384
all 1385
spec 1364 0 697
= 169 17
imp 1388 89
all 1389
imp 1390 89
spec 181 5 697
= 1168 0
imp 1393 89
all 1394
imp 1395 89
= 1168 5
imp 1397 89
all 1398
imp 1399 89
imp 97 1400
imp 1396 1401
= 562 17
imp 1403 89
all 1404
imp 1405 89
= 562 5
imp 1407 89
all 1408
imp 1409 89
imp 108 1410
imp 1406 1411
all 1412
spec 125 6 697
spec 1413 0 1414
spec 1402 5 1415
mp 1360 1416 697
spec 97 5 697
mp 1356 1417 1418
mp 1391 1392 1419
intro 1420
dne 1421
intro 1422
intro 1423
gen 1424
gen 1425
mp 1386 1387 1426
intro 1427
intro 1428
mp 1367 1368 1429
mp 264 697 697
= 169 563
imp 1432 89
all 1433
imp 1434 89
imp 735 535
imp 1435 1436
all 1437
all 1438
imp 1439 89
all 1440
imp 1441 89
= 519 1180
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1178 1447
imp 1448 89
imp 1449 89
all 1450
imp 767 89
all 1452
imp 1453 89
= 726 318
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 307 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
all 1464
spec 335 364 697
spec 1465 127 1466
spec 1454 5 1467
= 169 895
imp 1469 89
all 1470
imp 1471 89
imp 821 1046
imp 1472 1473
all 1474
all 1475
imp 1476 89
all 1477
imp 1478 89
* 561 364
s 1480
= 169 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 17
= 5 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1203 1046
imp 752 1495
all 1496
all 1497
imp 1498 89
imp 1494 1499
imp 1500 89
imp 1501 89
all 1502
= 216 364
imp 1504 89
all 1505
imp 1506 89
= 59 512
imp 1508 89
all 1509
imp 1510 89
imp 782 1511
imp 229 1512
all 1513
* 563 512
s 1515
= 169 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 17
= 5 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
= 512 728
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 725 1534
imp 1535 89
= 112 728
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 725 1541
imp 1542 89
imp 1536 1543
imp 718 1544
all 1545
all 1546
imp 1547 89
imp 1529 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 782 1553
imp 1514 1554
imp 1507 1555
= 216 512
imp 1557 89
all 1558
imp 1559 89
= 59 519
imp 1561 89
all 1562
imp 1563 89
imp 264 1564
imp 229 1565
all 1566
* 283 519
s 1568
= 169 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 17
= 5 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
= 519 814
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 811 1587
imp 1588 89
= 112 814
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 811 1594
imp 1595 89
imp 1589 1596
imp 511 1597
all 1598
all 1599
imp 1600 89
imp 1582 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 978 1606
imp 1567 1607
imp 1560 1608
all 1609
= 719 521
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 518 1615
imp 1616 89
imp 1617 535
imp 511 1618
all 1619
all 1620
imp 1621 89
imp 507 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 264 1627
imp 500 1628
imp 493 1629
all 1630
all 1631
spec 551 5 697
spec 1632 112 1633
spec 1610 17 1634
spec 1556 1 1635
mp 359 1636 697
= 8 519
imp 1638 89
all 1639
imp 1640 89
imp 1641 1511
imp 229 1642
spec 1643 1 697
mp 229 1644 697
= 128 512
imp 1646 89
all 1647
imp 1648 89
= 25 364
imp 1650 89
all 1651
imp 1652 89
imp 778 108
imp 1653 1654
spec 125 1 697
spec 124 112 1656
spec 1655 364 1657
mp 363 1658 697
mp 1649 1659 697
mp 978 1645 1660
intro 1661
intro 1662
gen 1663
mp 371 1637 1664
= 801 127
imp 1666 89
all 1667
imp 1668 89
= 25 719
imp 1670 89
all 1671
imp 1672 89
imp 837 108
imp 1673 1674
spec 124 512 1656
spec 1675 112 1676
* 561 519
s 1678
= 7 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 5
= 719 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
= 8 719
imp 1693 89
all 1694
imp 1695 89
imp 1692 1696
= 8 726
imp 1698 89
all 1699
imp 1700 89
imp 735 1701
all 1702
= 812 318
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 307 1708
imp 1709 89
= 8 812
imp 1711 89
all 1712
imp 1713 89
imp 1710 1714
all 1715
all 1716
spec 556 512 697
spec 1717 364 1718
spec 1703 17 1719
spec 1697 1 1720
mp 1449 1721 697
mp 1641 1677 1722
mp 1669 1723 697
mp 363 1665 1724
= 169 1110
imp 1726 89
all 1727
imp 1728 89
imp 1144 1543
imp 1729 1730
all 1731
all 1732
imp 1733 89
all 1734
imp 1735 89
spec 1734 1 697
= 5 364
imp 1738 89
= 1168 519
imp 1740 89
all 1741
imp 1742 89
* 283 719
s 1744
= 7 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 5
= 512 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
= 127 1751
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1749 1763
imp 1764 89
imp 1758 1765
imp 1743 1766
= 364 814
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 811 1772
imp 1773 89
imp 1589 1774
imp 914 1775
all 1776
spec 1777 5 697
spec 1767 1 1778
mp 752 1779 697
* 283 812
s 1781
= 7 1782
imp 1783 89
all 1784
imp 1785 89
* 1 1782
+ 1787 5
= 838 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
imp 1795 1758
imp 1743 1796
* 168 838
s 1798
= 7 1799
imp 1800 89
all 1801
imp 1802 89
v n12
* 1 1799
+ 1805 5
= 1804 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1803 1811
imp 1812 89
imp 1813 1589
imp 914 1814
all 1815
spec 1816 5 697
spec 1797 1 1817
mp 752 1818 697
mp 821 1819 697
mp 1203 1780 1820
intro 1821
= 25 512
imp 1823 89
all 1824
imp 1825 89
= 17 1
imp 1827 89
imp 1828 1400
imp 121 1829
spec 210 5 697
spec 1830 364 1831
= 1168 6
imp 1833 89
all 1834
imp 1835 89
imp 1836 121
spec 252 5 697
spec 1837 364 1838
mp 1472 1839 697
mp 1826 1832 1840
mp 1739 1841 697
mp 752 1822 1842
mp 1046 697 1843
intro 1844
* 6 719
s 1846
= 169 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 17
= 127 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
= 1 17
refl 5
law 1862
subst 1861 5 364 697 1863
* 895 726
s 1865
= 7 1866
imp 1867 89
all 1868
imp 1869 89
* 1 1866
+ 1871 5
= 812 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1870 1877
imp 1878 89
* 1110 719
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 5
= 127 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
= 562 1866
imp 1895 89
all 1896
imp 1897 89
+ 1871 127
= 812 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
* 1110 812
s 1907
= 894 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 364
= 838 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
= 7 1908
imp 1922 89
all 1923
imp 1924 89
+ 1913 5
= 838 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
= 127 1
imp 1933 1934
imp 1921 1935
s 719
* 1937 838
s 1938
= 169 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 17
= 1804 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 7 1939
imp 1953 89
all 1954
imp 1955 89
+ 1944 5
= 1804 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 1964 104
imp 1952 1965
all 1966
* 283 1804
s 1968
= 169 1969
imp 1970 89
all 1971
imp 1972 89
v n13
* 1 1969
+ 1975 17
= 1974 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1973 1981
imp 1982 89
= 7 1969
imp 1984 89
all 1985
imp 1986 89
+ 1975 5
= 1974 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 104
imp 1983 1996
all 1997
all 1998
v n14
= 2000 462
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 460 2005
imp 2006 89
= 2000 617
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 616 2012
imp 2013 89
imp 2014 104
imp 2007 2015
all 2016
all 2017
all 2018
spec 630 726 697
spec 2019 719 2020
spec 1999 364 2021
spec 1967 112 2022
spec 1936 1 2023
mp 1906 2024 697
mp 1879 2025 697
subst 1894 112 1 2026 697
intro 2027
* 6 812
s 2029
= 169 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 17
= 838 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
= 1 512
refl 364
law 2045
subst 2044 364 5 1864 2046
subst 2043 5 364 2047 697
mp 1879 2028 2048
subst 1860 364 5 1864 2049
mp 1046 697 2050
intro 2051
mp 1739 1845 2052
intro 2053
dne 2054
intro 2055
intro 2056
gen 2057
gen 2058
mp 1476 1737 2059
intro 2060
intro 2061
mp 1498 697 697
intro 2063
intro 2064
mp 1500 697 2065
intro 2066
dne 2067
mp 1498 2062 2068
intro 2069
mp 1494 697 697
intro 2071
intro 2072
mp 1500 697 2073
intro 2074
dne 2075
mp 1494 2070 2076
intro 2077
mp 1501 2078 697
mp 1736 697 2079
intro 2080
gen 2081
mp 1503 1725 2082
intro 2083
dne 2084
mp 1479 697 2085
intro 2086
gen 2087
mp 1451 1468 2088
intro 2089
dne 2090
mp 1442 697 2091
intro 2092
gen 2093
mp 1328 1431 2094
intro 2095
dne 2096
intro 2097
= 25 168
imp 2099 89
all 2100
imp 2101 89
imp 186 108
imp 2102 2103
spec 124 193 1656
spec 2104 17 2105
spec 102 1 697
mp 102 2106 2107
mp 423 2108 697
mp 264 2098 2109
intro 2110
intro 2111
gen 2112
mp 1352 1430 2113
mp 1331 1339 2114
intro 2115
intro 2116
intro 2117
gen 2118
gen 2119
gen 2120
gen 2121
mp 664 1318 2122
intro 2123
+ 470 5
= 2125 364
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 616 2130
imp 2131 89
+ 470 17
= 2133 364
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 460 2138
imp 2139 89
= 1168 1481
imp 2141 89
all 2142
imp 2143 89
* 1481 1
+ 2145 112
= 2146 512
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
= 7 1481
imp 2154 89
all 2155
imp 2156 89
+ 2145 5
= 2158 512
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 1827
imp 2153 2166
* 1516 1
+ 2168 17
= 2169 519
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 1520 2174
imp 2175 89
= 7 1516
imp 2177 89
all 2178
imp 2179 89
+ 2168 5
= 2181 519
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 104
imp 2176 2189
all 2190
= 587 719
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 586 2196
imp 2197 89
= 289 719
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 287 2203
imp 2204 89
imp 2205 104
imp 2198 2206
all 2207
all 2208
spec 606 127 697
spec 2209 302 2210
spec 2191 5 2211
spec 2167 1 2212
+ 1486 5
= 512 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2157 2219
imp 2220 89
imp 2221 2165
* 514 1
+ 2223 5
= 2224 519
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 518 2229
imp 2230 89
imp 528 2231
all 2232
= 719 318
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 307 2238
imp 2239 89
= 309 719
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 307 2245
imp 2246 89
imp 2240 2247
all 2248
all 2249
spec 611 127 697
spec 2250 112 2251
spec 2233 17 2252
spec 2222 5 2253
mp 469 2254 697
mp 2140 2213 2255
spec 2222 1 2253
mp 624 2257 697
mp 2132 2256 2258
intro 2259
intro 2260
gen 2261
gen 2262
gen 2263
gen 2264
gen 2265
mp 631 2124 2266
intro 2267
mp 307 697 697
intro 2269
intro 2270
mp 324 697 2271
intro 2272
dne 2273
mp 307 697 2274
mp 322 697 697
intro 2276
intro 2277
mp 324 697 2278
intro 2279
dne 2280
spec 2135 1 697
* 428 5
+ 2283 17
= 2284 1
= 1 364
refl 127
law 2287
subst 2286 127 318 697 2288
= 2284 42
= 470 461
spec 66 303 697
spec 2291 1 2292
refl 309
law 2294
subst 2290 308 317 2293 2295
subst 2285 318 127 2289 2296
mp 310 2282 2297
intro 2298
mp 2137 697 2299
intro 2300
gen 2301
mp 321 2281 2302
intro 2303
dne 2304
mp 313 2275 2305
intro 2306
intro 2307
gen 2308
gen 2309
gen 2310
gen 2311
mp 612 2268 2312
intro 2313
imp 573 89
all 2315
= 112 17
+ 568 17
= 569 2318
+ 1 127
= 2320 1100
= 127 112
imp 2321 2322
+ 1 364
= 2324 13
= 364 5
imp 2325 2326
all 2327
spec 46 112 697
spec 2328 17 2329
spec 2323 568 2330
* 563 17
+ 2332 127
= 2333 1
= 512 1
* 563 1
+ 2336 112
+ 2332 112
= 2337 2338
= 1 5
imp 264 1827
imp 121 2341
spec 214 5 697
spec 2342 1 2343
= 1168 563
imp 2345 89
all 2346
imp 2347 89
= 562 895
imp 2349 89
all 2350
imp 2351 89
+ 700 112
= 2353 512
+ 2336 127
= 2355 512
imp 2356 204
imp 2354 2357
imp 2352 2358
= 894 1110
imp 2360 89
all 2361
imp 2362 89
+ 896 127
= 2364 519
* 895 1
+ 2366 364
= 2367 519
imp 2368 204
imp 2365 2369
imp 2363 2370
all 2371
= 1109 1937
imp 2373 89
all 2374
imp 2375 89
+ 1111 364
= 2377 719
* 1110 1
+ 2379 17
= 2380 719
imp 2381 204
imp 2378 2382
imp 2376 2383
all 2384
all 2385
s 726
= 562 2387
imp 2388 89
all 2389
imp 2390 89
* 1937 5
+ 2392 112
= 2393 726
* 1937 1
+ 2395 17
= 2396 726
imp 2397 204
imp 2394 2398
imp 2391 2399
all 2400
all 2401
all 2402
= 569 812
= 572 812
imp 2405 204
imp 2404 2406
imp 567 2407
all 2408
all 2409
all 2410
all 2411
spec 581 364 697
spec 2412 127 2413
spec 2403 17 2414
spec 2386 112 2415
spec 2372 1 2416
spec 2359 5 2417
mp 2348 2418 697
mp 573 2419 697
mp 570 2420 697
mp 108 2344 2421
= 894 895
imp 2423 89
all 2424
imp 2425 89
= 2333 512
= 2337 512
imp 2428 264
imp 2427 2429
imp 2426 2430
= 1109 1110
imp 2432 89
all 2433
imp 2434 89
+ 896 364
= 2436 519
+ 2366 127
= 2438 519
imp 2439 204
imp 2437 2440
imp 2435 2441
all 2442
+ 1110 1
= 2444 1937
imp 2445 89
all 2446
imp 2447 89
+ 1111 512
= 2449 719
imp 2450 2382
imp 2448 2451
all 2452
all 2453
spec 2403 112 2414
spec 2454 17 2455
spec 2443 5 2456
spec 2431 1 2457
mp 567 2458 697
mp 570 2459 697
mp 573 2460 697
mp 204 2422 2461
subst 1861 5 1 2462 1863
refl 1
law 2464
subst 2340 1 5 2463 2465
refl 2318
law 2467
subst 2339 5 1 2466 2468
= 1 2353
refl 572
law 2471
subst 2470 572 364 697 2472
subst 2335 572 2318 2469 2473
subst 2334 364 2318 2474 697
mp 2319 2331 2475
mp 2317 697 2476
intro 2477
gen 2478
mp 2316 697 2479
intro 2480
dne 2481
mp 37 697 2482
intro 2483
gen 2484
mp 590 697 2485
intro 2486
dne 2487
intro 2488
mp 598 697 697
intro 2490
intro 2491
mp 600 697 2492
intro 2493
dne 2494
mp 598 2489 2495
intro 2496
mp 287 697 697
intro 2498
intro 2499
mp 600 697 2500
intro 2501
dne 2502
mp 287 2497 2503
intro 2504
mp 601 2505 697
intro 2506
mp 591 697 697
intro 2508
intro 2509
mp 593 697 2510
intro 2511
dne 2512
mp 591 2507 2513
intro 2514
mp 586 697 697
intro 2516
intro 2517
mp 593 697 2518
intro 2519
dne 2520
mp 586 2515 2521
intro 2522
mp 594 2523 697
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 607 2314 2530
intro 2531
s 2333
+ 2533 1
= 2534 2333
imp 2535 89
all 2536
imp 2537 89
spec 181 569 697
+ 2353 1
= 2540 2333
imp 2541 89
all 2542
imp 2543 89
= 2534 2353
imp 2545 89
all 2546
imp 2547 89
* 895 112
+ 2549 364
s 2550
+ 2551 1
* 895 17
+ 2553 127
= 2552 2554
imp 2555 89
all 2556
imp 2557 89
+ 2554 1
= 2559 5
imp 2560 89
all 2561
imp 2562 89
= 2552 5
imp 2564 89
all 2565
imp 2566 89
imp 2563 2567
imp 2558 2568
* 1110 127
+ 2570 512
s 2571
+ 2572 1
= 2573 17
imp 2574 89
all 2575
imp 2576 89
= 2573 5
imp 2578 89
all 2579
imp 2580 89
imp 108 2581
imp 2577 2582
all 2583
s 569
spec 125 2585 697
spec 2584 572 2586
spec 2569 569 2587
+ 2332 563
+ 2589 1
= 2590 2353
imp 2591 89
all 2592
imp 2593 89
= 2534 2589
imp 2595 89
all 2596
imp 2597 89
+ 2549 895
= 2552 2599
imp 2600 89
all 2601
imp 2602 89
+ 2599 1
= 2604 5
imp 2605 89
all 2606
imp 2607 89
imp 2608 2567
imp 2603 2609
+ 568 561
spec 2584 2611 2586
spec 2610 572 2612
+ 2332 561
+ 2614 1
= 2615 2589
imp 2616 89
all 2617
imp 2618 89
= 2534 2614
imp 2620 89
all 2621
imp 2622 89
+ 2549 563
= 2552 2624
imp 2625 89
all 2626
imp 2627 89
+ 2624 1
= 2629 5
imp 2630 89
all 2631
imp 2632 89
imp 2633 2567
imp 2628 2634
+ 568 283
spec 2584 2636 2586
spec 2635 2611 2637
= 2585 2636
= 2533 1
imp 2640 2567
spec 110 2585 697
spec 2641 2636 2642
= 1 2614
addS 568 112
law 2645
refl 2636
law 2647
subst 2644 2636 2585 2646 2648
mp 2639 2643 2649
mp 2623 2638 2650
+ 2332 1
= 2652 2332
imp 2653 89
all 2654
imp 2655 89
+ 2549 1
= 2657 2549
imp 2658 89
all 2659
imp 2660 89
= 894 5
imp 2662 89
all 2663
imp 2664 89
+ 2549 5
= 2629 2666
imp 2667 89
all 2668
imp 2669 89
imp 2665 2670
imp 2661 2671
+ 2570 1
= 2673 2570
imp 2674 89
all 2675
imp 2676 89
+ 2570 17
+ 2678 1
+ 2570 5
= 2679 2680
imp 2681 89
all 2682
imp 2683 89
imp 108 2684
imp 2677 2685
all 2686
* 1937 364
+ 2688 1
= 2689 112
imp 2690 89
all 2691
imp 2692 89
+ 2688 17
+ 2694 1
= 2695 135
imp 2696 89
all 2697
imp 2698 89
imp 108 2699
imp 2693 2700
all 2701
all 2702
spec 144 568 697
spec 2703 568 2704
spec 2687 283 2705
spec 2672 561 2706
spec 92 568 697
mp 2656 2707 2708
mp 567 2709 697
mp 2619 2651 2710
mp 2598 2613 2711
+ 700 1
= 2713 2353
imp 2714 89
all 2715
imp 2716 89
= 2590 700
imp 2718 89
all 2719
imp 2720 89
= 2604 2553
imp 2722 89
all 2723
imp 2724 89
+ 2553 1
= 2726 5
imp 2727 89
all 2728
imp 2729 89
imp 2730 2608
imp 2725 2731
+ 2570 1110
+ 2733 1
= 2734 17
imp 2735 89
all 2736
imp 2737 89
= 2734 5
imp 2739 89
all 2740
imp 2741 89
imp 108 2742
imp 2738 2743
all 2744
spec 125 2611 697
spec 2745 571 2746
spec 2732 572 2747
* 563 168
+ 2749 1
= 2750 700
imp 2751 89
all 2752
imp 2753 89
= 2590 2749
imp 2755 89
all 2756
imp 2757 89
* 895 283
= 2604 2759
imp 2760 89
all 2761
imp 2762 89
+ 2759 1
= 2764 5
imp 2765 89
all 2766
imp 2767 89
imp 2768 2608
imp 2763 2769
* 561 6
spec 2745 2771 2746
spec 2770 571 2772
= 2611 2771
= 2589 1
imp 2775 2608
spec 110 2611 697
spec 2776 2771 2777
= 1 2749
mulS 561 5
law 2780
refl 2771
law 2782
subst 2779 2771 2611 2781 2783
mp 2774 2778 2784
mp 2758 2773 2785
= 894 563
imp 2787 89
all 2788
imp 2789 89
= 1109 895
imp 2791 89
all 2792
imp 2793 89
= 2764 896
imp 2795 89
all 2796
imp 2797 89
imp 1400 2798
imp 2794 2799
= 2444 1110
imp 2801 89
all 2802
imp 2803 89
* 1110 17
+ 2805 1
= 2806 1111
imp 2807 89
all 2808
imp 2809 89
imp 108 2810
imp 2804 2811
all 2812
+ 1937 1
= 2814 112
imp 2815 89
all 2816
imp 2817 89
* 1937 17
+ 2819 1
= 2820 148
imp 2821 89
all 2822
imp 2823 89
imp 108 2824
imp 2818 2825
all 2826
all 2827
spec 157 561 697
spec 2828 561 2829
spec 2813 6 2830
spec 2800 1 2831
spec 92 561 697
mp 2790 2832 2833
mp 186 2834 697
mp 2754 2786 2835
mp 2721 2748 2836
= 572 572
spec 2715 17 697
mp 2838 2839 2472
intro 2840
mp 2717 2837 2841
mp 2594 2712 2842
mp 2548 2588 2843
= 572 569
= 2353 1
imp 2846 2563
spec 110 572 697
spec 2847 569 2848
= 1 2333
refl 569
law 2851
subst 2850 569 364 697 2852
subst 2846 364 569 2853 697
mp 2845 2849 2854
mp 2544 2844 2855
mp 2538 2539 2856
intro 2857
imp 204 89
spec 559 1 697
spec 558 5 2860
mp 2859 2861 697
mp 186 2858 2862
intro 2863
dne 2864
intro 2865
intro 2866
intro 2867
gen 2868
gen 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 582 2532 2874
intro 2875
imp 2340 89
spec 210 1 697
spec 209 5 2878
imp 272 264
spec 206 5 697
spec 2880 1 2881
mp 200 2882 697
mp 204 2879 2883
imp 1827 121
spec 110 5 697
spec 2885 1 2886
subst 2340 1 5 697 2465
mp 104 2887 2888
mp 108 697 2889
intro 2890
mp 2877 2884 2891
intro 2892
gen 2893
gen 2894
mp 560 2876 2895
intro 2896
+ 5 317
= 2898 127
spec 1651 317 697
* 5 428
+ 17 2901
= 2902 1
= 25 42
spec 15 5 697
spec 2904 317 2905
subst 2903 318 127 2289 2906
mp 2899 2900 2907
intro 2908
mp 1653 697 2909
intro 2910
gen 2911
mp 321 2281 2912
intro 2913
dne 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 557 2897 2920
intro 2921
= 7 127
imp 2923 89
all 2924
imp 2925 89
* 6 364
s 2927
* 2928 1
* 1481 17
s 2930
= 2929 2931
imp 2932 89
all 2933
imp 2934 89
imp 2926 2935
all 2936
imp 2937 89
all 2938
imp 204 368
imp 229 2940
all 2941
* 6 512
s 2943
* 2944 1
* 1174 17
s 2946
= 2945 2947
imp 2948 89
all 2949
imp 2950 89
imp 423 2951
all 2952
imp 2953 89
all 2954
imp 2955 89
imp 2942 2956
imp 359 2957
spec 442 17 697
spec 2958 5 2959
mp 493 2960 697
mp 500 2961 697
+ 1486 112
= 5 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2144 2968
imp 2969 89
imp 767 1046
imp 752 2971
all 2972
all 2973
imp 2974 89
imp 2970 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
s 2283
* 427 364
+ 2982 17
* 2981 2983
+ 364 2984
= 2985 462
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 460 2990
imp 2991 89
* 1516 112
s 2993
* 1515 519
+ 2995 127
* 2994 2996
+ 519 2997
= 2998 521
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 518 3003
imp 3004 89
imp 528 3005
imp 511 3006
all 3007
all 3008
imp 3009 89
imp 2992 3010
imp 3011 89
s 308
* 302 127
+ 3014 5
* 3013 3015
+ 127 3016
spec 2978 3017 697
= 25 427
imp 3019 89
all 3020
imp 3021 89
imp 121 1836
spec 175 5 697
spec 3023 302 3024
= 128 427
imp 3026 89
all 3027
imp 3028 89
= 25 127
imp 3030 89
all 3031
imp 3032 89
= 113 364
imp 3034 89
all 3035
imp 3036 89
imp 778 121
imp 3037 3038
= 128 17
imp 3040 89
all 3041
imp 3042 89
imp 108 635
imp 3043 3044
all 3045
spec 125 5 697
spec 3046 112 3047
spec 3039 302 3048
mp 3033 3049 697
* 51 127
+ 3051 1
= 3052 427
imp 3053 89
all 3054
imp 3055 89
= 128 3051
imp 3057 89
all 3058
imp 3059 89
* 51 364
= 774 3061
imp 3062 89
all 3063
imp 3064 89
+ 3061 1
= 3066 5
imp 3067 89
all 3068
imp 3069 89
imp 3070 778
imp 3065 3071
= 786 17
imp 3073 89
all 3074
imp 3075 89
imp 108 790
imp 3076 3077
all 3078
* 51 112
spec 125 112 697
spec 3079 3080 3081
spec 3072 302 3082
= 112 3080
imp 1934 778
spec 110 112 697
spec 3085 3080 3086
= 1 3051
spec 56 112 697
refl 3080
law 3090
subst 3088 3080 112 3089 3091
mp 3084 3087 3092
mp 3060 3083 3093
= 128 127
imp 3095 89
all 3096
imp 3097 89
= 216 283
imp 3099 89
all 3100
imp 3101 89
= 216 561
imp 3103 89
all 3104
imp 3105 89
= 3066 568
imp 3107 89
all 3108
imp 3109 89
imp 778 3110
imp 3106 3111
= 216 563
imp 3113 89
all 3114
imp 3115 89
* 51 17
+ 3117 1
= 3118 700
imp 3119 89
all 3120
imp 3121 89
imp 108 3122
imp 3116 3123
all 3124
= 3118 148
imp 3126 89
all 3127
imp 3128 89
imp 108 3129
imp 493 3130
all 3131
all 3132
spec 157 51 697
spec 3133 168 3134
spec 3125 112 3135
spec 3112 112 3136
spec 220 17 697
mp 3102 3137 3138
spec 92 112 697
mp 3098 3139 3140
mp 3056 3094 3141
mp 3029 3050 3142
mp 3022 3025 3143
mp 460 697 3144
* 1 3015
+ 3146 127
* 3147 303
+ 3148 5
= 3017 3149
spec 2987 3147 697
s 470
* 3152 2983
+ 364 3153
* 1 2983
+ 3155 364
* 3156 428
+ 3157 17
= 3154 3158
s 2145
* 1480 512
+ 3161 5
* 3160 3162
+ 512 3163
* 1 3162
+ 3165 512
* 3166 1481
+ 3167 5
= 3164 3168
all 3169
s 2168
* 1515 17
+ 3172 5
* 3171 3173
+ 17 3174
* 1 3173
+ 3176 17
* 3177 1516
+ 3178 5
= 3175 3179
all 3180
all 3181
spec 455 302 697
spec 3182 127 3183
spec 3170 5 3184
spec 3159 1 3185
mp 3150 3151 3186
intro 3187
mp 2989 3145 3188
intro 3189
mp 2992 697 3190
= 2223 2997
imp 3192 89
all 3193
imp 3194 89
= 719 1575
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 1573 3200
imp 3201 89
* 1569 1
= 3203 5
imp 3204 89
all 3205
imp 3206 89
+ 719 5
= 3208 1575
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 1573 3213
imp 3214 89
imp 3207 3215
imp 3202 3216
+ 3161 112
* 2931 3218
* 561 719
s 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 17
= 726 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 3221 1
= 3235 5
imp 3236 89
all 3237
imp 3238 89
+ 726 5
= 3240 3227
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3225 3245
imp 3246 89
imp 3239 3247
imp 3234 3248
all 3249
= 169 1211
imp 3251 89
all 3252
imp 3253 89
+ 1216 17
= 812 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
* 1211 1
= 3263 5
imp 3264 89
all 3265
imp 3266 89
+ 812 5
= 3268 3255
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3254 3273
imp 3274 89
imp 3267 3275
imp 3262 3276
all 3277
all 3278
= 838 462
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 460 3284
imp 3285 89
+ 838 5
= 3287 462
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 460 3292
imp 3293 89
imp 474 3294
imp 3286 3295
all 3296
all 3297
all 3298
spec 488 512 697
spec 3299 364 3300
spec 3279 5 3301
spec 3250 1 3302
spec 3217 3219 3303
mp 528 3304 697
= 2223 2994
imp 3306 89
all 3307
imp 3308 89
* 895 519
s 3310
* 3311 127
s 3312
= 3203 3313
imp 3314 89
all 3315
imp 3316 89
* 3313 5
= 3203 3318
imp 3319 89
all 3320
imp 3321 89
imp 3317 3322
= 3235 17
imp 3324 89
all 3325
imp 3326 89
= 3235 69
imp 3328 89
all 3329
imp 3330 89
imp 3327 3331
all 3332
spec 249 2928 697
spec 3333 2931 3334
spec 3323 3218 3335
= 7 512
imp 3337 89
all 3338
imp 3339 89
* 6 519
s 3341
* 3342 1
= 3343 3313
imp 3344 89
all 3345
imp 3346 89
imp 3340 3347
spec 3348 5 697
mp 511 3349 697
mp 3309 3336 3350
mp 3195 3305 3351
intro 3352
intro 3353
gen 3354
gen 3355
mp 3009 3191 3356
intro 3357
mp 3012 3018 3358
intro 3359
mp 2980 697 3360
intro 3361
gen 3362
mp 2939 2962 3363
intro 3364
dne 3365
intro 3366
intro 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
mp 552 2922 3373
intro 3374
mp 460 697 697
intro 3376
intro 3377
mp 468 697 3378
intro 3379
dne 3380
mp 460 697 3381
mp 466 697 697
intro 3383
intro 3384
mp 468 697 3385
intro 3386
dne 3387
+ 512 17
= 3389 2963
imp 3390 89
all 3391
imp 3392 89
= 2145 17
imp 3394 89
all 3395
+ 519 112
+ 1521 127
= 3397 3398
imp 3399 89
all 3400
imp 3401 89
* 8 1481
+ 3403 112
= 3389 3404
spec 3400 8 697
* 18 1516
+ 3407 127
= 1100 3408
* 5 1481
+ 3410 112
= 1 519
refl 512
law 3413
subst 3412 512 3411 697 3414
* 17 1516
+ 3416 127
+ 3417 1
= 3418 3408
= 1 112
* 1516 5
= 1 3421
refl 2145
law 3423
subst 3422 2145 17 697 3424
refl 17
law 3426
subst 3420 17 2145 3425 3427
+ 3417 3421
= 3429 1
* 127 364
* 1 3431
* 1 364
* 5 3431
* 5 364
+ 3435 112
+ 3434 3436
+ 5 3437
+ 3433 3438
+ 3432 3439
+ 1 3440
= 1 3408
= 3408 1
+ 3434 3435
+ 5 3444
+ 3433 3445
+ 3432 3446
+ 1 3447
+ 3448 112
* 364 512
* 5 3450
* 5 512
* 17 3450
* 17 512
+ 3453 3454
+ 17 3455
+ 3452 3456
+ 3451 3457
+ 5 3458
+ 3459 127
= 3460 1
+ 3447 112
+ 1 3462
+ 3458 127
+ 5 3464
= 3465 8
= 3464 1
+ 3446 112
+ 3432 3468
+ 3457 127
+ 3451 3470
+ 3451 1
= 3471 3472
= 3470 1
+ 3445 112
+ 3433 3475
+ 3456 127
+ 3452 3477
+ 3452 1
= 3478 3479
= 3477 1
+ 3444 112
+ 5 3482
+ 3455 127
+ 17 3484
= 3485 25
+ 3455 1
+ 3454 1
+ 3453 3488
= 3487 3489
* 512 519
* 112 3491
+ 3492 5
+ 3493 1
+ 3492 8
= 3494 3495
all 3496
spec 23 3434 697
spec 3497 3435 3498
spec 3490 112 3499
refl 3483
law 3501
subst 3486 3482 3437 3500 3502
+ 3456 1
+ 17 3487
= 3504 3505
+ 112 8
= 159 3507
all 3508
spec 23 5 697
spec 3509 3444 3510
spec 3506 112 3511
subst 3481 3483 3438 3503 3512
refl 3476
law 3514
subst 3480 3475 3438 3513 3515
+ 3457 1
+ 3452 3504
= 3517 3518
* 17 519
+ 3520 5
+ 3521 1
+ 3520 8
= 3522 3523
all 3524
spec 23 3433 697
spec 3525 3445 3526
spec 3519 112 3527
subst 3474 3476 3439 3516 3528
refl 3469
law 3530
subst 3473 3468 3439 3529 3531
+ 3458 1
+ 3451 3517
= 3533 3534
* 17 3491
+ 3536 5
+ 3537 1
+ 3536 8
= 3538 3539
all 3540
spec 23 3432 697
spec 3541 3446 3542
spec 3535 112 3543
subst 3467 3469 3440 3532 3544
refl 3463
law 3546
subst 3466 3462 3440 3545 3547
+ 3459 1
+ 5 3533
= 3549 3550
spec 23 1 697
spec 22 3447 3552
spec 3551 112 3553
subst 3461 3463 3441 3548 3554
= 3408 2320
= 3407 1
+ 3431 364
+ 51 3558
* 13 3559
+ 5 17
+ 3450 512
+ 51 3562
* 3561 3563
= 3564 1
+ 3432 3433
+ 1 3566
+ 3567 3445
+ 3451 3452
+ 5 3569
+ 3570 3456
= 3571 1
+ 3566 3445
+ 1 3573
+ 3569 3456
+ 5 3575
= 3576 8
+ 3569 1
+ 3451 3479
= 3578 3579
spec 3541 3433 3542
spec 3580 3445 3581
refl 3574
law 3583
subst 3577 3573 3447 3582 3584
+ 3570 1
+ 5 3578
= 3586 3587
spec 22 3566 3552
spec 3588 3445 3589
subst 3572 3574 3448 3585 3590
* 1 3559
* 5 3559
+ 3592 3593
* 5 3563
* 17 3563
+ 3595 3596
= 3597 1
+ 3567 3593
+ 3570 3596
= 3600 3586
= 3596 1
* 5 51
* 5 3558
+ 3603 3604
* 17 51
* 17 3562
+ 3606 3607
= 3608 1
+ 5 3604
+ 17 3607
= 3611 25
+ 3450 1
* 17 3613
+ 3453 70
= 3614 3615
* 112 8
+ 148 238
= 3617 3618
all 3619
spec 74 5 697
spec 3620 3431 3621
spec 3616 364 3622
refl 3610
law 3624
subst 3612 3604 3444 3623 3625
+ 1 3607
= 3608 3627
spec 53 5 697
refl 3605
law 3630
subst 3628 3603 5 3629 3631
subst 3609 3610 3445 3626 3632
* 17 216
+ 3606 70
= 3634 3635
spec 3620 51 3621
spec 3636 3558 3637
subst 3602 3605 3445 3633 3638
refl 3599
law 3640
subst 3601 3593 3445 3639 3641
+ 1 3596
= 3597 3643
= 3595 1
* 1 3558
+ 52 3646
* 5 3562
+ 3603 3648
= 3649 1
+ 1 3646
+ 5 3648
= 3652 8
* 5 3613
+ 3451 59
= 3654 3655
spec 74 1 697
spec 73 3431 3657
spec 3656 364 3658
refl 3651
law 3660
subst 3653 3646 3566 3659 3661
+ 1 3648
= 3649 3663
spec 53 1 697
refl 3647
law 3666
subst 3664 52 1 3665 3667
subst 3650 3651 3567 3662 3668
* 5 216
+ 3603 59
= 3670 3671
spec 73 51 3657
spec 3672 3558 3673
subst 3645 3647 3567 3669 3674
refl 3594
law 3676
subst 3644 3592 3567 3675 3677
subst 3598 3599 3568 3642 3678
* 3561 1
+ 59 70
= 3680 3681
spec 80 1 697
spec 79 5 3683
spec 3682 3559 3684
subst 3565 3594 3568 3679 3685
subst 3565 3568 3448 3591 3686
* 13 1481
* 3561 1516
= 3689 3680
= 1516 1
+ 3558 51
+ 3562 51
= 3693 1
+ 51 364
+ 3431 3695
+ 3450 216
+ 51 3613
= 3697 3698
+ 3491 8
+ 3491 1
+ 5 3701
= 3700 3702
all 3703
spec 34 3431 697
spec 3704 51 3705
spec 3699 364 3706
+ 364 51
+ 3431 3708
+ 512 51
+ 3450 3710
= 3711 3613
+ 1 512
= 786 3713
spec 15 364 697
spec 3714 51 3715
refl 3709
law 3717
subst 3712 3708 3695 3716 3718
+ 3562 1
+ 3450 786
= 3720 3721
+ 3491 5
+ 3723 1
= 3724 3700
all 3725
spec 23 3431 697
spec 3726 364 3727
spec 3722 51 3728
subst 3694 3709 3696 3719 3729
subst 3694 3696 3559 3707 3730
s 3558
= 1 3693
+ 3558 0
s 3734
+ 3562 0
s 3736
= 3737 193
add0 3558
law 3739
refl 3735
law 3741
subst 3738 3734 3558 3740 3742
addS 3558 0
law 3744
subst 3694 3735 3732 3743 3745
refl 3692
law 3747
subst 3733 3692 3732 3746 3748
= 1516 193
= 1515 1
+ 51 127
* 3752 364
* 3695 512
= 3754 1
+ 364 3431
spec 3714 3431 3715
+ 3061 3431
* 51 512
+ 3759 3450
+ 1 3450
= 3760 3761
spec 56 364 697
refl 3758
law 3764
subst 3762 3061 364 3763 3765
* 3695 1
* 364 1
+ 55 3768
= 3767 3769
+ 51 5
* 3771 1
+ 55 59
= 3772 3773
all 3774
spec 80 51 697
spec 3775 127 3776
spec 3770 364 3777
subst 3755 3758 3756 3766 3778
subst 3755 3756 3558 3757 3779
* 1 512
= 1515 3781
= 563 1
+ 127 51
= 774 2324
spec 15 127 697
spec 3785 51 3786
= 1 3708
= 3708 1
+ 127 0
s 3790
+ 364 0
s 3792
= 3793 193
add0 127
law 3795
refl 3791
law 3797
subst 3794 3790 127 3796 3798
addS 127 0
law 3800
subst 3789 3791 561 3799 3801
refl 3784
law 3803
subst 3788 3784 561 3802 3804
subst 3783 3784 3752 3787 3805
refl 1480
law 3807
subst 3782 561 3752 3806 3808
subst 3751 3753 3558 3780 3809
refl 1481
law 3811
subst 3750 1480 3558 3810 3812
subst 3691 3732 3692 3749 3813
subst 3691 3692 3559 3731 3814
refl 3688
law 3816
subst 3690 1481 3559 3815 3817
= 3407 1521
spec 2904 1 2905
refl 3403
law 3821
subst 3819 8 13 3820 3822
subst 3557 3688 3560 3818 3823
subst 3557 3560 3448 3687 3824
refl 3404
law 3826
subst 3556 3403 3448 3825 3827
subst 3443 3449 3441 3555 3828
subst 3442 3404 3441 3829 3827
+ 3438 3567
+ 3454 127
+ 3453 3832
+ 17 3833
+ 3834 3570
= 3835 1
+ 3433 3437
+ 3432 3837
+ 1 3838
+ 5 3839
+ 3452 3833
+ 3451 3841
+ 5 3842
+ 17 3843
= 3844 1
+ 5 3838
+ 1 3846
+ 17 3842
+ 5 3848
= 3849 8
= 3848 1
+ 5 3837
+ 3432 3852
+ 17 3841
+ 3451 3854
= 3855 3472
+ 17 3479
+ 3452 25
= 3857 3858
+ 5 113
= 3507 3860
all 3861
spec 34 5 697
spec 3862 3433 3863
spec 3859 3437 3864
refl 3853
law 3866
subst 3856 3852 3439 3865 3867
+ 17 3472
+ 3451 25
= 3869 3870
spec 3862 3432 3863
spec 3871 3837 3872
subst 3851 3853 3440 3868 3873
refl 3847
law 3875
subst 3850 3846 3440 3874 3876
spec 3862 1 3863
spec 32 3838 3878
subst 3845 3847 3441 3877 3879
+ 3437 3567
+ 5 3881
+ 3833 3570
+ 17 3883
= 3884 25
= 3883 1
+ 3433 3436
+ 3432 3887
+ 1 3888
+ 3434 3889
+ 3452 3832
+ 3451 3891
+ 5 3892
+ 3453 3893
= 3894 1
+ 3434 3888
+ 1 3896
+ 3453 3892
+ 5 3898
= 3899 8
= 3898 1
+ 3434 3887
+ 3432 3902
+ 3453 3891
+ 3451 3904
= 3905 3472
+ 3453 3479
+ 3453 1
+ 3452 3908
= 3907 3909
+ 3492 1
+ 5 3911
= 3495 3912
all 3913
spec 34 3434 697
spec 3914 3433 3915
spec 3910 3436 3916
refl 3903
law 3918
subst 3906 3902 3837 3917 3919
+ 3453 3472
+ 3451 3908
= 3921 3922
spec 3914 3432 3915
spec 3923 3887 3924
subst 3901 3903 3838 3920 3925
refl 3897
law 3927
subst 3900 3896 3838 3926 3928
+ 3453 8
+ 5 3908
= 3930 3931
spec 3914 1 3915
spec 3932 3888 3933
subst 3895 3897 3839 3929 3934
+ 3436 3567
+ 3434 3936
+ 3832 3570
+ 3453 3938
= 3939 3908
= 3938 1
+ 3433 112
+ 3432 3942
+ 1 3943
+ 3435 3944
+ 3452 127
+ 3451 3946
+ 5 3947
+ 3454 3948
= 3949 1
+ 3435 3943
+ 1 3951
+ 3454 3947
+ 5 3953
= 3954 8
= 3953 1
+ 3435 3942
+ 3432 3957
+ 3454 3946
+ 3451 3959
= 3960 3472
+ 3454 3479
+ 3452 3488
= 3962 3963
* 112 519
+ 3965 8
+ 3965 1
+ 5 3967
= 3966 3968
all 3969
spec 34 3435 697
spec 3970 3433 3971
spec 3964 112 3972
refl 3958
law 3974
subst 3961 3957 3887 3973 3975
+ 3454 3472
+ 3451 3488
= 3977 3978
spec 3970 3432 3971
spec 3979 3942 3980
subst 3956 3958 3888 3976 3981
refl 3952
law 3983
subst 3955 3951 3888 3982 3984
+ 3454 8
+ 5 3488
= 3986 3987
spec 3970 1 3971
spec 3988 3943 3989
subst 3950 3952 3889 3985 3990
+ 112 3567
+ 3435 3992
+ 127 3570
+ 3454 3994
= 3995 3488
= 3994 1
+ 112 3566
+ 1 3998
+ 127 3569
+ 5 4000
= 4001 8
= 4000 1
+ 112 3433
+ 3432 4004
+ 127 3452
+ 3451 4006
= 4007 3472
= 128 2320
spec 15 112 697
spec 4009 3433 4010
refl 4005
law 4012
subst 4008 4004 3942 4011 4013
+ 127 3472
+ 3451 128
= 4015 4016
+ 364 8
+ 5 774
= 4018 4019
all 4020
spec 34 112 697
spec 4021 3432 4022
spec 4017 3433 4023
subst 4003 4005 3943 4014 4024
refl 3999
law 4026
subst 4002 3998 3943 4025 4027
+ 127 8
+ 5 128
= 4029 4030
spec 4021 1 4022
spec 4031 3566 4032
subst 3997 3999 3944 4028 4033
refl 3993
law 4035
subst 3996 3992 3944 4034 4036
+ 3832 1
+ 3454 128
= 4038 4039
+ 3965 5
+ 4041 1
= 4042 3966
all 4043
spec 23 3435 697
spec 4044 112 4045
spec 4040 3567 4046
subst 3941 3993 3945 4037 4047
subst 3941 3945 3889 3991 4048
refl 3937
law 4050
subst 3940 3936 3889 4049 4051
+ 3833 1
+ 3453 4038
= 4053 4054
spec 3497 3436 3498
spec 4055 3567 4056
subst 3886 3937 3890 4052 4057
subst 3886 3890 3839 3935 4058
refl 3882
law 4060
subst 3885 3881 3839 4059 4061
+ 3834 1
+ 17 4053
= 4063 4064
spec 3509 3437 3510
spec 4065 3567 4066
subst 3836 3882 3840 4062 4067
subst 3836 3840 3441 3880 4068
+ 3438 2145
+ 3834 3421
= 4071 4063
= 3421 1
* 3559 1
* 3563 5
= 4075 1
* 3558 1
+ 55 4077
* 51 5
* 3562 5
+ 4079 4080
= 4081 1
+ 1 4077
+ 5 4080
= 4084 8
= 4080 1
* 3431 1
+ 4087 3768
* 3450 5
* 512 5
+ 4089 4090
= 4091 1
+ 3432 3768
+ 3451 4090
= 4094 3472
* 512 1
= 4096 3781
spec 66 364 697
spec 4097 1 4098
refl 4093
law 4100
subst 4095 3768 3433 4099 4101
+ 1 4090
= 4091 4103
= 4089 1
* 127 3433
* 364 3452
= 4107 1
* 1 127
* 4109 364
* 3435 1
* 5 3768
= 4111 4112
spec 86 1 697
spec 85 127 4114
spec 4113 364 4115
* 127 1
* 4117 364
* 364 5
* 4119 512
= 4120 3781
= 3768 3433
spec 66 127 697
spec 4122 1 4123
refl 4118
law 4125
subst 4121 4117 4109 4124 4126
= 1 4120
* 4119 1
* 364 59
= 4129 4130
* 4090 1
* 512 59
= 4132 4133
all 4134
spec 86 127 697
spec 4135 1 4136
spec 4131 364 4137
subst 4128 4118 4106 4138 4126
subst 4108 4118 4110 4127 4139
subst 4108 4110 3432 4116 4140
* 127 3768
* 364 4090
= 4143 3768
refl 4142
law 4145
subst 4144 3768 3433 4099 4146
* 3450 1
* 364 4096
= 4148 4149
spec 4135 364 4136
spec 4150 1 4151
subst 4105 4142 4106 4147 4152
subst 4105 4106 3432 4141 4153
refl 4088
law 4155
subst 4104 4087 3432 4154 4156
subst 4092 4093 3566 4102 4157
* 3562 1
+ 4148 4096
= 4159 4160
* 3723 1
* 3491 1
+ 4163 59
= 4162 4164
all 4165
spec 80 3431 697
spec 4166 364 4167
spec 4161 1 4168
subst 4086 4088 3566 4158 4169
refl 4083
law 4171
subst 4085 4077 3566 4170 4172
+ 1 4080
= 4081 4174
spec 56 1 697
refl 4078
law 4177
subst 4175 55 1 4176 4178
subst 4082 4083 3567 4173 4179
* 3563 1
+ 55 4159
= 4181 4182
spec 3775 3558 3776
spec 4183 1 4184
subst 4076 4078 3567 4180 4185
= 3421 64
subst 4187 1481 3559 3815 3424
subst 4073 4074 3567 4186 4188
refl 4070
law 4190
subst 4072 2145 3567 4189 4191
+ 1 3421
= 3429 4193
= 3417 1
= 3417 2320
= 3416 1
= 3416 70
refl 3410
law 4199
subst 4198 1481 3559 3815 4200
subst 4197 3593 3445 3639 4201
refl 3411
law 4203
subst 4196 3410 3445 4202 4204
subst 4195 3475 3438 3513 4205
+ 3411 2145
refl 4207
law 4208
subst 4194 3411 3438 4206 4209
subst 3430 4070 3831 4192 4210
subst 3430 3831 3441 4069 4211
subst 3430 3441 3404 3830 4212
subst 3419 2145 17 3428 4213
subst 3409 3411 512 3415 4214
mp 3405 3406 4215
intro 4216
mp 3402 697 4217
intro 4218
gen 4219
mp 3396 697 4220
intro 4221
dne 4222
mp 3393 697 4223
intro 4224
gen 4225
mp 465 3388 4226
intro 4227
dne 4228
mp 479 3382 4229
intro 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
gen 4237
mp 489 3375 4238
intro 4239
s 568
* 127 112
+ 4242 17
* 4241 4243
+ 112 4244
= 4245 1
* 5 112
* 1 4247
* 17 112
* 1 4249
* 112 112
* 17 4251
* 1 4252
+ 17 4249
+ 5 4254
+ 4253 4255
+ 4250 4256
+ 4248 4257
+ 64 4258
* 5 4243
+ 4260 112
* 4261 561
+ 4262 17
= 1 4263
= 4263 1
+ 4253 4254
+ 4250 4266
+ 4248 4267
+ 64 4268
+ 4269 5
* 5 17
* 17 127
* 5 4272
* 112 127
* 5 4274
* 127 127
* 112 4276
* 5 4277
+ 112 4274
+ 4278 4279
+ 4275 4280
+ 4273 4281
+ 4271 4282
+ 4283 17
= 4284 1
+ 4268 5
+ 64 4286
+ 4282 17
+ 4271 4288
+ 4271 1
= 4289 4290
= 4288 1
+ 4267 5
+ 4248 4293
+ 4281 17
+ 4273 4295
+ 4273 1
= 4296 4297
= 4295 1
+ 4266 5
+ 4250 4300
+ 4280 17
+ 4275 4302
+ 4275 1
= 4303 4304
= 4302 1
+ 4254 5
+ 4253 4307
+ 4279 17
+ 4278 4309
+ 4278 1
= 4310 4311
= 4309 1
+ 5 4249
+ 17 4314
+ 112 25
+ 17 113
= 4316 4317
all 4031
spec 34 17 697
spec 4319 5 4320
spec 4318 4249 4321
+ 4249 5
+ 17 4323
+ 4274 17
+ 112 4325
= 4326 113
+ 4274 1
+ 1 4274
= 4328 4329
spec 15 4249 697
spec 4330 5 4331
refl 4324
law 4333
subst 4327 4323 4314 4332 4334
+ 4279 1
+ 112 4328
= 4336 4337
+ 881 1
= 4339 4029
all 4340
spec 23 17 697
spec 4341 4249 4342
spec 4338 5 4343
subst 4313 4324 4315 4335 4344
subst 4313 4315 4255 4322 4345
refl 4308
law 4347
subst 4312 4307 4255 4346 4348
+ 4280 1
+ 4278 4336
= 4350 4351
* 364 364
* 127 4353
* 17 4354
+ 4355 5
+ 4356 1
+ 4355 8
= 4357 4358
all 4359
spec 23 4253 697
spec 4360 4254 4361
spec 4352 5 4362
subst 4306 4308 4256 4349 4363
refl 4301
law 4365
subst 4305 4300 4256 4364 4366
+ 4281 1
+ 4275 4350
= 4368 4369
* 17 3431
+ 4371 5
+ 4372 1
+ 4371 8
= 4373 4374
all 4375
spec 23 4250 697
spec 4376 4266 4377
spec 4370 5 4378
subst 4299 4301 4257 4367 4379
refl 4294
law 4381
subst 4298 4293 4257 4380 4382
+ 4282 1
+ 4273 4368
= 4384 4385
* 112 364
* 17 4387
+ 4388 5
+ 4389 1
+ 4388 8
= 4390 4391
all 4392
spec 23 4248 697
spec 4393 4267 4394
spec 4386 5 4395
subst 4292 4294 4258 4383 4396
refl 4287
law 4398
subst 4291 4286 4258 4397 4399
+ 4283 1
+ 4271 4384
= 4401 4402
+ 4323 1
+ 4249 8
= 4404 4405
all 4406
spec 23 64 697
spec 4407 4268 4408
spec 4403 5 4409
subst 4285 4287 4259 4400 4410
= 4263 42
= 4262 1
+ 4250 17
+ 64 4414
+ 51 112
* 4415 4416
+ 4275 112
+ 4271 4418
* 4419 3752
= 4420 1
+ 64 4248
+ 4422 4267
+ 4271 4273
+ 4424 1
+ 4271 4297
= 4425 4426
spec 4407 4248 4408
spec 4427 4267 4428
* 64 4416
* 4414 4416
+ 4430 4431
* 4271 3752
* 4418 3752
+ 4433 4434
= 4435 1
+ 4422 4431
+ 4424 4434
= 4438 4425
= 4434 1
+ 4250 4253
+ 4441 4254
+ 4275 4278
+ 4443 1
+ 4275 4311
= 4444 4445
spec 4376 4253 4377
spec 4446 4254 4447
* 4250 4416
* 17 4416
+ 4449 4450
* 4275 3752
* 112 3752
+ 4452 4453
= 4454 1
+ 4441 4450
+ 4443 4453
= 4457 4444
= 4453 1
+ 3606 4249
* 112 51
+ 4461 4274
= 4462 4329
spec 53 17 697
refl 4460
law 4465
subst 4463 3606 17 4464 4466
* 112 216
+ 4461 238
= 4468 4469
* 127 8
* 127 5
+ 4472 4117
= 4471 4473
all 4474
spec 74 17 697
spec 4475 51 4476
spec 4470 112 4477
subst 4459 4460 4254 4467 4478
refl 4456
law 4480
subst 4458 4450 4254 4479 4481
+ 1 4453
= 4454 4483
= 4452 1
* 4250 51
* 4250 112
+ 4486 4487
* 4275 51
* 4275 127
+ 4489 4490
= 4491 1
+ 4250 4487
+ 4275 4490
= 4494 4304
= 4490 1
* 4249 112
* 1 4497
* 4274 127
* 5 4499
= 4500 59
* 4274 1
* 112 4117
= 4502 4503
* 4472 1
* 127 59
= 4505 4506
all 4507
spec 86 17 697
spec 4508 112 4509
spec 4504 112 4510
refl 4498
law 4512
subst 4501 4497 4252 4511 4513
* 4275 1
* 5 4502
= 4515 4516
spec 85 4249 4114
spec 4517 112 4518
subst 4496 4498 4253 4514 4519
refl 4493
law 4521
subst 4495 4487 4253 4520 4522
+ 1 4490
= 4491 4524
spec 53 4250 697
refl 4488
law 4527
subst 4525 4486 4250 4526 4528
subst 4492 4493 4441 4523 4529
* 4275 216
+ 4489 4515
= 4531 4532
* 4371 8
* 4371 5
* 4371 1
+ 4535 4536
= 4534 4537
all 4538
spec 74 4250 697
spec 4539 51 4540
spec 4533 112 4541
subst 4485 4488 4441 4530 4542
refl 4451
law 4544
subst 4484 4449 4441 4543 4545
subst 4455 4456 4442 4482 4546
* 4418 1
+ 4515 238
= 4548 4549
* 4372 1
+ 4536 59
= 4551 4552
all 4553
spec 80 4250 697
spec 4554 17 4555
spec 4550 4416 4556
subst 4440 4451 4442 4547 4557
subst 4440 4442 4267 4448 4558
refl 4437
law 4560
subst 4439 4431 4267 4559 4561
+ 1 4434
= 4435 4563
= 4433 1
* 64 51
* 64 112
+ 4566 4567
* 4271 51
* 4271 127
+ 4569 4570
= 4571 1
+ 64 4567
+ 4271 4570
= 4574 4290
* 4271 1
* 5 70
= 4576 4577
spec 85 5 4114
spec 4578 112 4579
refl 4573
law 4581
subst 4575 4567 4248 4580 4582
+ 1 4570
= 4571 4584
spec 53 64 697
refl 4568
law 4587
subst 4585 4566 64 4586 4588
subst 4572 4573 4422 4583 4589
* 4271 216
+ 4569 4576
= 4591 4592
* 4249 8
* 4249 5
* 4249 1
+ 4595 4596
= 4594 4597
all 4598
spec 74 64 697
spec 4599 51 4600
spec 4593 112 4601
subst 4565 4568 4422 4590 4602
refl 4432
law 4604
subst 4564 4430 4422 4603 4605
subst 4436 4437 4423 4562 4606
* 4419 1
+ 4576 4548
= 4608 4609
* 4323 1
+ 4596 59
= 4611 4612
all 4613
spec 80 64 697
spec 4614 4414 4615
spec 4610 4416 4616
subst 4421 4432 4423 4607 4617
subst 4421 4423 4269 4429 4618
* 4415 283
* 4419 561
= 4621 4608
= 561 1
+ 112 51
spec 4009 51 4010
= 1 3784
= 3784 1
+ 112 0
s 4628
= 3791 193
add0 112
law 4631
refl 4629
law 4633
subst 4630 4628 112 4632 4634
addS 112 0
law 4636
subst 4627 4629 283 4635 4637
refl 4624
law 4639
subst 4626 4624 283 4638 4640
subst 4623 4624 4416 4625 4641
refl 4620
law 4643
subst 4622 283 4416 4642 4644
* 1 561
= 4262 4646
= 4261 1
+ 64 4250
+ 4649 17
+ 4271 4275
+ 4651 1
+ 4271 4304
= 4652 4653
spec 4407 4250 4408
spec 4654 17 4655
= 4261 1100
= 4260 1
* 1 4314
* 5 25
+ 4271 59
= 4660 4661
spec 73 5 3657
spec 4662 4249 4663
= 4260 59
= 4243 1
= 4243 42
= 4117 4109
spec 66 112 697
spec 4668 17 4669
refl 445
law 4671
subst 4667 348 4249 4670 4672
subst 4666 4323 4314 4332 4673
refl 448
law 4675
subst 4665 445 4314 4674 4676
subst 4658 4659 4649 4664 4677
refl 449
law 4679
subst 4657 448 4649 4678 4680
subst 4648 4650 4415 4656 4681
refl 450
law 4683
subst 4647 449 4415 4682 4684
subst 4413 4620 4417 4645 4685
subst 4413 4417 4269 4619 4686
refl 451
law 4688
subst 4412 450 4269 4687 4689
subst 4265 4270 4259 4411 4690
subst 4264 451 4259 4691 4689
+ 4253 4314
+ 4250 4693
+ 4248 4694
+ 64 4695
+ 17 4696
+ 17 4274
+ 4278 4698
+ 4275 4699
+ 4273 4700
+ 4271 4701
+ 112 4702
= 4703 1
+ 17 4695
+ 64 4705
+ 112 4701
+ 4271 4707
= 4708 4290
= 4707 1
+ 17 4694
+ 4248 4711
+ 112 4700
+ 4273 4713
= 4714 4297
= 4713 1
+ 17 4693
+ 4250 4717
+ 112 4699
+ 4275 4719
= 4720 4304
= 4719 1
+ 4253 4315
+ 112 4698
+ 4278 4724
= 4725 4311
refl 4723
law 4727
subst 4726 4315 4255 4322 4728
+ 112 4311
+ 4278 113
= 4730 4731
spec 4319 4253 4320
spec 4732 4314 4733
subst 4722 4723 4256 4729 4734
refl 4718
law 4736
subst 4721 4717 4256 4735 4737
+ 112 4304
+ 4275 113
= 4739 4740
spec 4319 4250 4320
spec 4741 4693 4742
subst 4716 4718 4257 4738 4743
refl 4712
law 4745
subst 4715 4711 4257 4744 4746
+ 112 4297
+ 4273 113
= 4748 4749
spec 4319 4248 4320
spec 4750 4694 4751
subst 4710 4712 4258 4747 4752
refl 4706
law 4754
subst 4709 4705 4258 4753 4755
+ 112 4290
+ 4271 113
= 4757 4758
spec 4319 64 4320
spec 4759 4695 4760
subst 4704 4706 4259 4756 4761
= 4245 113
= 4244 1
* 1 112
+ 1 4765
+ 51 4766
* 4767 4314
* 5 127
+ 5 4769
+ 51 4770
* 4771 4698
= 4772 1
+ 4248 4441
+ 64 4774
+ 4314 4775
+ 4273 4443
+ 4271 4777
+ 4698 4778
= 4779 1
+ 4253 4249
+ 4250 4781
+ 4248 4782
+ 64 4783
+ 5 4784
+ 4278 4274
+ 4275 4786
+ 4273 4787
+ 4271 4788
+ 17 4789
= 4790 1
+ 5 4783
+ 64 4792
+ 17 4788
+ 4271 4794
= 4795 4290
= 4794 1
+ 5 4782
+ 4248 4798
+ 17 4787
+ 4273 4800
= 4801 4297
= 4800 1
+ 5 4781
+ 4250 4804
+ 17 4786
+ 4275 4806
= 4807 4304
+ 17 4311
+ 4278 25
= 4809 4810
spec 3862 4253 3863
spec 4811 4249 4812
refl 4805
law 4814
subst 4808 4804 4693 4813 4815
+ 17 4304
+ 4275 25
= 4817 4818
spec 3862 4250 3863
spec 4819 4781 4820
subst 4803 4805 4694 4816 4821
refl 4799
law 4823
subst 4802 4798 4694 4822 4824
+ 17 4297
+ 4273 25
= 4826 4827
spec 3862 4248 3863
spec 4828 4782 4829
subst 4797 4799 4695 4825 4830
refl 4793
law 4832
subst 4796 4792 4695 4831 4833
+ 17 4290
+ 4271 25
= 4835 4836
spec 3862 64 3863
spec 4837 4783 4838
subst 4791 4793 4696 4834 4839
+ 4249 4775
+ 5 4841
+ 4274 4778
+ 17 4843
= 4844 25
= 4843 1
+ 4249 4774
+ 64 4847
+ 4274 4777
+ 4271 4849
= 4850 4290
= 4849 1
+ 4249 4441
+ 4248 4853
+ 4274 4443
+ 4273 4855
= 4856 4297
= 4855 1
+ 4249 4253
+ 4250 4859
+ 4274 4278
+ 4275 4861
= 4862 4304
spec 4330 4253 4331
refl 4860
law 4865
subst 4863 4859 4781 4864 4866
+ 4274 4304
+ 4275 4328
= 4868 4869
+ 3431 8
+ 3431 1
+ 5 4872
= 4871 4873
all 4874
spec 34 4249 697
spec 4875 4250 4876
spec 4870 4253 4877
subst 4858 4860 4782 4867 4878
refl 4854
law 4880
subst 4857 4853 4782 4879 4881
+ 4274 4297
+ 4273 4328
= 4883 4884
spec 4875 4248 4876
spec 4885 4441 4886
subst 4852 4854 4783 4882 4887
refl 4848
law 4889
subst 4851 4847 4783 4888 4890
+ 4274 4290
+ 4271 4328
= 4892 4893
spec 4875 64 4876
spec 4894 4774 4895
subst 4846 4848 4784 4891 4896
refl 4842
law 4898
subst 4845 4841 4784 4897 4899
+ 4698 1
+ 17 4328
= 4901 4902
spec 3509 4249 3510
spec 4903 4775 4904
subst 4780 4842 4785 4900 4905
subst 4780 4785 4696 4840 4906
* 51 4314
* 4766 4314
+ 4908 4909
* 51 4698
* 4770 4698
+ 4911 4912
= 4913 1
+ 4314 4909
+ 4698 4912
= 4916 4901
= 4912 1
+ 4248 4253
+ 4649 4919
+ 4273 4278
+ 4651 4921
= 4922 1
+ 4250 4919
+ 64 4924
+ 4275 4921
+ 4271 4926
= 4927 4290
+ 4275 4297
+ 4273 4304
= 4929 4930
+ 4371 1
+ 5 4932
= 4374 4933
all 4934
spec 34 4250 697
spec 4935 4248 4936
spec 4931 4253 4937
refl 4925
law 4939
subst 4928 4924 4774 4938 4940
spec 4654 4919 4655
subst 4923 4925 4775 4941 4942
* 4765 4314
+ 4659 4944
* 5 4698
* 4769 4698
+ 4946 4947
= 4948 1
+ 4649 4944
+ 4651 4947
= 4951 4652
= 4947 1
* 4765 5
* 4765 4249
+ 4954 4955
* 4769 17
* 4769 4274
+ 4957 4958
= 4959 1
+ 4248 4955
+ 4273 4958
= 4962 4297
= 4958 1
* 112 4249
* 1 4965
* 127 4274
* 5 4967
= 4968 59
= 4967 1
* 348 112
* 4242 127
= 4972 4109
refl 4971
law 4974
subst 4973 348 4249 4670 4975
= 1 4972
* 4242 1
* 127 238
= 4978 4979
all 4131
spec 86 112 697
spec 4981 17 4982
spec 4980 112 4983
subst 4977 4971 4965 4984 4975
subst 4970 4971 4497 4976 4985
subst 4970 4497 4252 4511 4986
refl 4966
law 4988
subst 4969 4965 4252 4987 4989
* 4769 1
* 5 4117
= 4991 4992
spec 85 112 4114
spec 4993 4249 4994
subst 4964 4966 4253 4990 4995
refl 4961
law 4997
subst 4963 4955 4253 4996 4998
+ 1 4958
= 4959 5000
= 4957 1
* 1 148
* 5 146
= 5004 59
spec 4668 5 4669
refl 5003
law 5007
subst 5005 148 4247 5006 5008
spec 4993 5 4994
subst 5002 5003 4248 5009 5010
refl 4956
law 5012
subst 5001 4954 4248 5011 5013
subst 4960 4961 4919 4999 5014
* 4769 25
+ 4957 4991
= 5016 5017
* 17 364
* 5019 8
* 5019 5
* 5019 1
+ 5021 5022
= 5020 5023
all 5024
spec 74 4765 697
spec 5025 5 5026
spec 5018 4249 5027
subst 4953 4956 4919 5015 5028
refl 4950
law 5030
subst 4952 4944 4919 5029 5031
+ 1 4947
= 4948 5033
refl 4945
law 5035
subst 5034 4659 4649 4664 5036
subst 4949 4950 4920 5032 5037
* 4770 1
+ 59 4991
= 5039 5040
spec 79 4765 3683
spec 5041 4314 5042
subst 4918 4945 4920 5038 5043
subst 4918 4920 4775 4943 5044
refl 4915
law 5046
subst 4917 4909 4775 5045 5047
+ 1 4912
= 4913 5049
= 4911 1
* 51 4249
+ 4079 5052
* 51 4274
+ 3117 5054
= 5055 1
+ 5 5052
+ 17 5054
= 5058 25
spec 56 4249 697
refl 5057
law 5061
subst 5059 5052 4249 5060 5062
+ 1 5054
= 5055 5064
spec 56 5 697
refl 5053
law 5067
subst 5065 4079 5 5066 5068
subst 5056 5057 4314 5063 5069
* 51 25
+ 3117 55
= 5071 5072
* 51 8
+ 4079 55
= 5074 5075
all 5076
spec 74 51 697
spec 5077 5 5078
spec 5073 4249 5079
subst 5051 5053 4314 5070 5080
refl 4910
law 5082
subst 5050 4908 4314 5081 5083
subst 4914 4915 4776 5048 5084
* 4771 1
+ 55 5039
= 5086 5087
spec 3775 4766 3776
spec 5088 4314 5089
subst 4773 4910 4776 5085 5090
subst 4773 4776 4696 4907 5091
* 4767 445
* 4771 4243
= 5094 5086
refl 5093
law 5096
subst 5095 445 4314 4674 5097
* 1 4243
= 4244 5099
= 4241 1
+ 4766 51
+ 4770 51
= 5103 1
+ 51 4765
+ 1 5105
+ 5 216
+ 51 8
= 5107 5108
spec 34 1 697
spec 33 51 5110
spec 5109 4765 5111
+ 4765 51
+ 1 5113
+ 4769 51
+ 5 5115
= 5116 8
+ 4769 1
+ 1 4769
= 5118 5119
spec 15 4765 697
spec 5120 51 5121
refl 5114
law 5123
subst 5117 5113 5105 5122 5124
+ 4770 1
+ 5 5118
= 5126 5127
spec 22 4765 3552
spec 5128 51 5129
subst 5104 5114 5106 5125 5130
subst 5104 5106 4767 5112 5131
s 4766
= 1 5103
+ 4766 0
s 5135
+ 4770 0
s 5137
= 5138 193
add0 4766
law 5140
refl 5136
law 5142
subst 5139 5135 4766 5141 5143
addS 4766 0
law 5145
subst 5104 5136 5133 5144 5146
refl 5102
law 5148
subst 5134 5102 5133 5147 5149
= 4241 193
= 568 1
* 4416 1
* 3752 5
= 5154 1
+ 55 238
+ 4079 4472
= 5157 1
+ 1 238
+ 5 4472
= 5160 8
spec 4668 1 4669
refl 5159
law 5163
subst 5161 238 4765 5162 5164
+ 1 4472
= 5157 5166
refl 5156
law 5168
subst 5167 55 1 4176 5169
subst 5158 5159 4766 5165 5170
* 3752 1
+ 55 4117
= 5172 5173
spec 3775 112 3776
spec 5174 1 5175
subst 5155 5156 4766 5171 5176
= 568 64
refl 288
law 5179
subst 5178 283 4416 4642 5180
subst 5152 5153 4766 5177 5181
refl 444
law 5183
subst 5151 288 4766 5182 5184
subst 5101 5133 5102 5150 5185
subst 5101 5102 4767 5132 5186
refl 446
law 5188
subst 5100 444 4767 5187 5189
subst 4764 5093 4768 5098 5190
subst 4764 4768 4696 5092 5191
refl 447
law 5193
subst 4763 446 4696 5192 5194
subst 4246 4697 4259 4762 5195
subst 4246 4259 451 4692 5196
gen 5197
gen 5198
gen 5199
gen 5200
mp 456 4240 5201
intro 5202
imp 423 2935
all 5204
imp 5205 89
all 5206
imp 5207 89
imp 204 5208
all 5209
spec 5209 1 697
spec 92 1 697
mp 92 5211 5212
intro 5213
imp 287 2935
all 5215
imp 5216 89
all 5217
imp 5218 89
imp 379 5219
imp 5209 5220
all 5221
= 7 0
imp 5223 89
all 5224
imp 5225 89
imp 5226 434
all 5227
imp 5228 89
all 5229
imp 5230 89
imp 97 5231
ind 5209
* 6 112
s 5234
* 5235 1
* 303 0
s 5237
= 5236 5238
imp 5239 89
all 5240
imp 5241 89
imp 5226 5242
all 5243
spec 5229 0 697
spec 181 1 697
imp 97 186
imp 1360 5247
= 1168 17
imp 5249 89
all 5250
imp 5251 89
imp 108 1400
imp 5252 5253
all 5254
spec 125 193 697
spec 5255 0 5256
spec 5248 1 5257
mp 5226 5258 697
spec 97 1 697
mp 97 5259 5260
mp 180 5246 5261
intro 5262
dne 5263
intro 5264
gen 5265
mp 5244 5245 5266
intro 5267
intro 5268
mp 5232 5233 5269
spec 2104 5 2105
mp 102 5271 2107
mp 379 5272 697
mp 204 697 5273
= 7 561
imp 5275 89
all 5276
imp 5277 89
* 1516 17
s 5279
= 2945 5280
imp 5281 89
all 5282
imp 5283 89
imp 5278 5284
all 5285
imp 5286 89
all 5287
imp 5288 89
* 384 5
= 5290 3160
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
= 169 112
imp 5297 89
all 5298
imp 5299 89
= 113 112
imp 5301 89
all 5302
imp 5303 89
* 514 5
= 5305 3171
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 2926 5312
imp 3098 5313
imp 1514 5314
imp 1507 5315
imp 978 1564
imp 229 5317
all 5318
* 754 5
s 3203
= 5320 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 379 5328
imp 1653 5329
imp 5319 5330
imp 1560 5331
all 5332
= 216 519
imp 5334 89
all 5335
imp 5336 89
= 59 719
imp 5338 89
all 5339
imp 5340 89
imp 363 5341
imp 229 5342
all 5343
* 721 5
* 1745 1
s 5346
= 5345 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 379 5354
imp 375 5355
imp 5344 5356
imp 5337 5357
all 5358
all 5359
spec 400 112 697
spec 5360 17 5361
spec 5333 17 5362
spec 5316 5 5363
mp 359 5364 697
mp 371 5365 697
spec 92 17 697
mp 5304 5366 5367
mp 5300 5368 697
= 7 563
imp 5370 89
all 5371
imp 5372 89
* 3311 17
s 5374
= 3343 5375
imp 5376 89
all 5377
imp 5378 89
imp 5373 5379
all 5380
imp 5381 89
all 5382
imp 5383 89
= 7 895
imp 5385 89
all 5386
imp 5387 89
* 1847 1
* 1881 17
s 5390
= 5389 5391
imp 5392 89
all 5393
imp 5394 89
imp 5388 5395
all 5396
imp 5397 89
all 5398
imp 5399 89
* 127 5375
+ 5401 17
* 3311 5402
s 5403
= 3343 5404
imp 5405 89
all 5406
imp 5407 89
imp 5373 5408
all 5409
* 17 3160
+ 5411 1
spec 5398 5412 697
* 721 1
= 5414 5
imp 5415 89
all 5416
imp 5417 89
s 3421
* 2994 5419
* 112 5419
+ 5421 5
* 1516 5422
s 5423
= 1 5404
* 3311 1
s 5426
* 127 5427
+ 5428 1
* 3311 5429
s 5430
* 3313 5427
= 5431 5432
* 1881 1
s 5434
* 5 5435
+ 5436 1
* 1881 5437
s 5438
* 1881 5
s 5440
* 5441 5435
= 5439 5442
all 5443
spec 411 1516 697
spec 5444 112 5445
spec 5433 5 5446
refl 5424
law 5448
subst 5425 5424 5420 5447 5449
= 1 127
imp 5451 89
* 3313 5375
= 3343 5453
imp 5454 89
all 5455
imp 5456 89
* 1881 364
s 5458
= 5414 5459
imp 5460 89
all 5461
imp 5462 89
* 5459 5
= 5414 5464
imp 5465 89
all 5466
imp 5467 89
imp 5463 5468
= 3263 17
imp 5470 89
all 5471
imp 5472 89
= 3263 69
imp 5474 89
all 5475
imp 5476 89
imp 5473 5477
all 5478
* 193 512
s 5480
spec 249 5481 697
spec 5479 2994 5482
spec 5469 5419 5483
= 7 364
imp 5485 89
all 5486
imp 5487 89
= 5389 5459
imp 5489 89
all 5490
imp 5491 89
imp 3340 5492
spec 5493 1 697
spec 209 127 2878
spec 252 1 697
spec 251 127 5496
mp 5373 5497 697
mp 782 5495 5498
mp 5452 5499 697
mp 5488 5494 5500
mp 3347 5484 5501
mp 5457 697 5502
intro 5503
* 1881 112
s 5505
* 5459 5506
= 5389 5507
imp 5508 89
all 5509
imp 5510 89
subst 2340 1 127 697 2465
* 895 719
s 5513
* 5514 1
= 5515 5
imp 5516 89
all 5517
imp 5518 89
* 5419 2994
= 1 5453
* 3313 1
* 1 3313
= 5522 5523
spec 66 2994 697
spec 5524 5419 5525
refl 5420
law 5527
subst 5521 5420 5520 5526 5528
* 563 519
s 5530
* 5531 1
= 5532 5375
imp 5533 89
all 5534
imp 5535 89
= 5515 5506
imp 5537 89
all 5538
imp 5539 89
* 5506 5
= 5515 5541
imp 5542 89
all 5543
imp 5544 89
imp 5540 5545
* 1110 726
s 5547
* 5548 1
= 5549 17
imp 5550 89
all 5551
imp 5552 89
= 5549 69
imp 5554 89
all 5555
imp 5556 89
imp 5553 5557
all 5558
* 561 512
s 5560
spec 249 5561 697
spec 5559 5419 5562
spec 5546 2994 5563
* 5561 17
= 5565 5419
spec 5534 17 697
mp 5566 5567 697
intro 5568
mp 5536 5564 5569
subst 5519 5520 5420 5529 5570
subst 5511 127 1 5512 5571
mp 5457 697 5572
intro 5573
mp 5452 5504 5574
intro 5575
dne 5576
subst 5418 5420 5424 5450 5577
intro 5578
gen 5579
mp 5410 5413 5580
intro 5581
mp 5400 697 5582
intro 5583
gen 5584
mp 5293 697 5585
intro 5586
dne 5587
mp 5384 697 5588
intro 5589
gen 5590
mp 5296 5369 5591
intro 5592
dne 5593
mp 5289 697 5594
intro 5595
gen 5596
mp 5207 5274 5597
intro 5598
dne 5599
intro 5600
intro 5601
gen 5602
mp 5222 5270 5603
mp 5210 5214 5604
intro 5605
intro 5606
gen 5607
gen 5608
mp 443 5203 5609
intro 5610
s 148
* 17 5612
+ 5613 5
* 112 5614
s 5615
= 5616 1
* 17 17
* 5 5618
* 1 5619
* 1 17
+ 5621 4271
+ 5620 5622
+ 51 5623
s 348
* 5625 5612
= 1 5626
= 5626 1
+ 51 4271
+ 51 5621
* 5629 5630
+ 51 4249
+ 51 4247
* 5632 5633
= 5634 1
+ 5620 4271
+ 5630 5636
* 5 4252
+ 5638 4249
+ 5633 5639
= 5640 1
+ 5621 5636
+ 51 5642
+ 4247 5639
+ 51 5644
= 5645 216
+ 5638 1
+ 4247 5647
+ 4247 1
+ 5638 5649
= 5648 5650
+ 4272 8
+ 4272 1
+ 5 5653
= 5652 5654
all 5655
spec 34 5621 697
spec 5656 5620 5657
spec 5651 4271 5658
refl 5643
law 5660
subst 5646 5642 5623 5659 5661
+ 5633 1
+ 51 5649
= 5663 5664
+ 3771 1
= 5666 5108
all 5667
spec 23 51 697
spec 5668 5621 5669
spec 5665 5636 5670
subst 5641 5643 5624 5662 5671
* 51 5630
* 4271 5630
+ 5673 5674
* 51 5633
* 4249 5633
+ 5676 5677
= 5678 1
+ 5630 5674
+ 5633 5677
= 5681 5663
= 5677 1
+ 4271 5620
+ 4249 1
+ 1 4249
= 5685 5686
spec 15 4271 697
spec 5687 5620 5688
* 4271 5621
+ 4569 5690
* 4249 51
* 4249 4247
+ 5692 5693
= 5694 1
+ 4271 5690
+ 4249 5693
= 5697 5685
= 5693 1
* 1 5618
* 5 5700
* 5 4251
* 17 5702
= 5703 1
* 64 5618
spec 4578 5618 4579
* 59 5618
* 69 4251
* 1 4251
= 5708 5709
= 70 5621
spec 66 5 697
spec 5711 1 5712
refl 5707
law 5714
subst 5710 59 64 5713 5715
= 1 5708
* 148 1
* 112 59
= 5718 5719
all 5720
spec 86 5 697
spec 5721 1 5722
spec 84 5618 5723
subst 5717 5707 5701 5724 5715
subst 5704 5707 5705 5716 5725
subst 5704 5705 5620 5706 5726
* 17 5621
* 5 5728
* 112 4247
* 17 5730
= 5731 70
= 5730 1
* 5621 17
* 4247 1
* 5 238
= 5735 5736
spec 85 17 4114
spec 5737 17 5738
* 70 17
* 148 112
= 5741 4765
= 238 4765
spec 66 17 697
spec 5743 1 5744
refl 5740
law 5746
subst 5742 70 5621 5745 5747
= 1 5741
spec 4508 1 4509
spec 5720 17 5750
subst 5749 5740 5728 5751 5747
subst 5733 5740 5734 5748 5752
subst 5733 5734 5700 5739 5753
refl 5729
law 5755
subst 5732 5728 5700 5754 5756
* 17 238
= 4596 5758
spec 5721 17 5722
spec 5759 5621 5760
subst 5699 5729 5701 5757 5761
subst 5699 5701 5620 5727 5762
refl 5696
law 5764
subst 5698 5690 5620 5763 5765
+ 1 5693
= 5694 5767
spec 53 4271 697
refl 5691
law 5770
subst 5768 4569 4271 5769 5771
subst 5695 5696 5684 5766 5772
* 4249 216
+ 5692 4596
= 5774 5775
* 4274 8
* 4274 5
+ 5778 4502
= 5777 5779
all 5780
spec 74 4271 697
spec 5781 51 5782
spec 5776 5621 5783
subst 5683 5691 5684 5773 5784
subst 5683 5684 5636 5689 5785
refl 5680
law 5787
subst 5682 5674 5636 5786 5788
+ 1 5677
= 5678 5790
= 5676 1
* 51 51
* 51 5621
+ 5793 5794
* 51 4247
+ 5793 5796
= 5797 1
+ 51 5794
+ 51 5796
= 5800 216
spec 56 5621 697
refl 5799
law 5803
subst 5801 5794 5621 5802 5804
+ 1 5796
= 5797 5806
spec 56 51 697
refl 5795
law 5809
subst 5807 5793 51 5808 5810
subst 5798 5799 5630 5805 5811
* 51 216
+ 5793 55
= 5813 5814
spec 5077 51 5078
spec 5815 5621 5816
subst 5792 5795 5630 5812 5817
refl 5675
law 5819
subst 5791 5673 5630 5818 5820
subst 5679 5680 5637 5789 5821
* 5632 1
+ 55 4596
= 5823 5824
spec 3775 4271 3776
spec 5825 5630 5826
subst 5635 5675 5637 5822 5827
subst 5635 5637 5624 5672 5828
* 5629 402
* 5632 5612
= 5831 5823
= 5612 1
+ 5621 51
+ 1 4247
= 5649 5835
spec 15 5621 697
spec 5836 51 5837
s 5621
+ 4247 51
= 1 5840
= 5840 1
+ 5621 0
s 5843
+ 4247 0
s 5845
= 5846 193
add0 5621
law 5848
refl 5844
law 5850
subst 5847 5843 5621 5849 5851
addS 5621 0
law 5853
subst 5842 5844 5839 5852 5854
refl 5834
law 5856
subst 5841 5834 5839 5855 5857
= 5612 193
refl 402
law 5860
subst 5859 70 5621 5745 5861
subst 5833 5839 5834 5858 5862
subst 5833 5834 5630 5838 5863
refl 5830
law 5865
subst 5832 402 5630 5864 5866
* 1 5612
= 5626 5868
= 5625 1
+ 4271 51
spec 5687 51 5688
s 4271
+ 4249 51
= 1 5874
= 5874 1
+ 4271 0
s 5877
+ 4249 0
s 5879
= 5880 193
add0 4271
law 5882
refl 5878
law 5884
subst 5881 5877 4271 5883 5885
addS 4271 0
law 5887
subst 5876 5878 5873 5886 5888
refl 5871
law 5890
subst 5875 5871 5873 5889 5891
= 5625 193
spec 5743 5 5744
refl 407
law 5895
subst 5893 69 4271 5894 5896
subst 5870 5873 5871 5892 5897
subst 5870 5871 5629 5872 5898
refl 408
law 5900
subst 5869 407 5629 5899 5901
subst 5628 5830 5631 5867 5902
subst 5628 5631 5624 5829 5903
subst 5627 408 5624 5904 5901
+ 5623 51
+ 4247 4249
+ 5638 5907
+ 5908 51
= 5909 1
+ 51 5622
+ 5620 5911
+ 5638 216
+ 51 5647
= 5913 5914
* 17 4277
+ 5916 8
+ 5916 1
+ 5 5918
= 5917 5919
all 5920
spec 34 5620 697
spec 5921 51 5922
spec 5915 5622 5923
+ 5622 51
+ 5620 5925
+ 5907 51
+ 5638 5927
= 5928 5647
= 5927 1
+ 5621 5629
+ 4247 216
= 5932 5664
spec 5656 51 5657
spec 5933 4271 5934
+ 5621 5871
+ 4247 5874
= 5937 5649
refl 5936
law 5939
subst 5938 5871 5629 5872 5940
+ 5907 1
+ 4247 5685
= 5942 5943
+ 4272 5
+ 5945 1
= 5946 5652
all 5947
spec 23 5621 697
spec 5948 4271 5949
spec 5944 51 5950
subst 5930 5936 5931 5941 5951
subst 5930 5931 5911 5935 5952
refl 5926
law 5954
subst 5929 5925 5911 5953 5955
+ 5908 1
+ 5638 5942
= 5957 5958
+ 5916 5
+ 5960 1
= 5961 5917
all 5962
spec 23 5620 697
spec 5963 5622 5964
spec 5959 51 5965
subst 5910 5926 5912 5956 5966
subst 5910 5912 5624 5924 5967
s 5623
= 1 5909
+ 5623 0
s 5971
+ 5908 0
s 5973
= 5974 193
add0 5623
law 5976
refl 5972
law 5978
subst 5975 5971 5623 5977 5979
addS 5623 0
law 5981
subst 5910 5972 5969 5980 5982
refl 5906
law 5984
subst 5970 5906 5969 5983 5985
= 5616 193
= 5615 1
* 1 4271
+ 5989 5
+ 1 5990
* 17 5991
* 5 4249
+ 5993 17
+ 5 5994
* 112 5995
= 5996 1
* 17 5990
+ 70 5998
* 112 5994
+ 148 6000
= 6001 1
+ 5621 5998
+ 4247 6000
= 6004 5649
= 6000 1
* 17 5989
+ 6007 69
* 112 5993
+ 6009 348
= 6010 1
+ 5620 69
+ 5638 348
= 6013 5647
refl 6012
law 6015
subst 6014 69 4271 5894 6016
+ 1 348
= 6010 6018
= 6009 1
* 17 4271
* 1 6021
* 5 4965
= 6023 59
= 4965 1
* 4271 17
spec 5759 17 5760
* 69 17
= 4971 4765
refl 6028
law 6030
subst 6029 69 4271 5894 6031
= 1 4971
* 348 1
* 112 70
= 6034 6035
spec 4508 5 4509
spec 6036 17 6037
subst 6033 6028 6021 6038 6031
subst 6025 6028 6026 6032 6039
subst 6025 6026 5619 6027 6040
refl 6022
law 6042
subst 6024 6021 5619 6041 6043
* 5621 4271
spec 5737 4271 5738
* 70 4271
* 148 4249
= 6048 4250
refl 6047
law 6050
subst 6049 70 5621 5745 6051
= 1 6048
spec 5720 4271 5750
subst 6053 6047 6007 6054 6051
subst 6020 6047 6045 6052 6055
subst 6020 6045 6022 6046 6056
subst 6020 6022 5620 6044 6057
refl 6008
law 6059
subst 6019 6007 5620 6058 6060
subst 6011 6012 5636 6017 6061
+ 5993 1
* 112 6063
+ 6009 238
= 6064 6065
spec 4475 5989 4476
spec 6066 5 6067
subst 6006 6008 5636 6062 6068
refl 6003
law 6070
subst 6005 5998 5636 6069 6071
+ 1 6000
= 6001 6073
refl 5999
law 6075
subst 6074 70 5621 5745 6076
subst 6002 6003 5642 6072 6077
spec 4475 1 4476
spec 3619 5990 6079
subst 5997 5999 5642 6078 6080
subst 5997 5642 5623 5659 6081
= 5615 238
= 5614 1
+ 5990 1
+ 5994 5
= 6086 1
+ 5989 13
+ 5993 8
+ 5 6063
= 6089 6090
* 17 4274
+ 6092 8
+ 6092 1
+ 5 6094
= 6093 6095
all 6096
spec 34 5989 697
spec 6097 1 6098
spec 6091 5 6099
+ 5989 8
+ 5993 18
= 6102 6063
refl 6101
law 6104
subst 6103 8 13 3820 6105
+ 5994 1
+ 5993 25
= 6107 6108
+ 6092 5
+ 6110 1
= 6111 6093
all 6112
spec 23 5989 697
spec 6113 5 6114
spec 6109 1 6115
subst 6087 6101 6088 6106 6116
subst 6087 6088 5991 6100 6117
= 5614 13
= 5613 1
* 5 5630
* 17 5633
= 6122 1
+ 5 5989
spec 2904 5989 2905
* 5 5621
+ 3603 6126
* 17 4247
+ 3606 6128
= 6129 1
+ 5 6126
+ 17 6128
= 6132 25
= 6128 1
* 64 17
spec 4578 17 4579
* 59 17
* 69 112
= 6138 4765
refl 6137
law 6140
subst 6139 59 64 5713 6141
= 1 6138
spec 84 17 5723
subst 6143 6137 6126 6144 6141
subst 6134 6137 6135 6142 6145
subst 6134 6135 5989 6136 6146
refl 6131
law 6148
subst 6133 6126 5989 6147 6149
+ 1 6128
= 6129 6151
refl 6127
law 6153
subst 6152 3603 5 3629 6154
subst 6130 6131 6124 6150 6155
spec 3636 5621 3637
subst 6123 6127 6124 6156 6157
subst 6123 6124 5990 6125 6158
= 5613 70
refl 403
law 6161
subst 6160 402 5630 5864 6162
subst 6120 6121 5990 6159 6163
refl 404
law 6165
subst 6119 403 5990 6164 6166
subst 6084 6085 5991 6118 6167
refl 405
law 6169
subst 6083 404 5991 6168 6170
subst 5988 5992 5623 6082 6171
refl 406
law 6173
subst 5987 405 5623 6172 6174
subst 5617 5969 5906 5986 6175
subst 5617 5906 5624 5968 6176
subst 5617 5624 408 5905 6177
gen 6178
gen 6179
gen 6180
mp 412 5611 6181
intro 6182
* 1174 5
* 5561 1
s 6185
= 6184 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
= 58 364
imp 6194 89
all 6195
spec 1513 193 697
spec 220 1 697
mp 220 6197 6198
= 113 127
imp 6200 89
all 6201
imp 6202 89
imp 635 186
imp 1322 6204
spec 5255 17 5256
spec 6205 112 6206
+ 193 5
= 6208 17
spec 421 5 697
+ 6 17
= 6211 1
+ 51 13
+ 168 5
= 1 6214
= 6214 1
+ 51 17
+ 6217 5
= 6218 1
+ 51 18
= 6220 216
refl 5108
law 6222
subst 6221 8 13 3820 6223
+ 6217 1
+ 51 25
= 6225 6226
spec 5668 5 5669
spec 6227 1 6228
subst 6219 5108 6213 6224 6229
= 6214 13
= 168 1
+ 5 51
spec 2904 51 2905
+ 17 51
= 1 6235
= 6235 1
+ 5 0
s 6238
+ 17 0
s 6240
= 6241 193
add0 5
law 6243
refl 6239
law 6245
subst 6242 6238 5 6244 6246
addS 5 0
law 6248
subst 6237 6239 6 6247 6249
refl 6233
law 6251
subst 6236 6233 6 6250 6252
subst 6232 6233 3771 6234 6253
refl 7
law 6255
subst 6231 6 3771 6254 6256
subst 6216 5666 6213 6230 6257
subst 6215 7 6213 6258 6256
+ 216 5
spec 5668 1 5669
spec 5667 5 6261
= 6211 42
= 6 1
+ 1 51
spec 15 1 697
spec 14 51 6266
= 1 6233
= 6233 1
+ 1 0
s 6270
= 6239 193
add0 1
law 6273
refl 6271
law 6275
subst 6272 6270 1 6274 6276
addS 1 0
law 6278
subst 6269 6271 193 6277 6279
refl 6265
law 6281
subst 6268 6265 193 6280 6282
subst 6264 6265 216 6267 6283
refl 6208
law 6285
subst 6263 193 216 6284 6286
subst 6212 6260 6213 6262 6287
subst 6212 6213 7 6259 6288
subst 6212 7 17 697 6289
mp 6209 6210 6290
intro 6291
mp 423 6207 6292
mp 6203 6293 697
mp 2926 6199 6294
* 1679 5
s 5532
= 6296 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
* 1174 1
* 1173 1173
* 1173 6306
s 6307
= 6305 6308
imp 6309 89
all 6310
= 216 1173
imp 6312 89
all 6313
imp 6314 89
spec 346 380 697
= 216 568
imp 6317 89
all 6318
imp 6319 89
imp 229 6320
imp 3106 6321
spec 236 168 697
spec 6322 364 6323
mp 3102 6324 3138
mp 1560 6325 697
mp 6315 6316 6326
* 563 719
s 6328
* 6329 5
s 5515
= 6330 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
* 561 17
* 561 1678
* 6339 6340
+ 6341 5
* 1679 6342
= 6343 6297
imp 6344 89
all 6345
imp 6346 89
* 283 5
* 283 1173
* 6348 6349
+ 6350 1
spec 6336 6351 697
* 1174 6351
* 5561 6350
s 6354
= 6353 6355
spec 6345 6350 697
= 6343 1
* 1174 6350
+ 6359 6305
* 1679 6341
+ 6361 6296
= 6362 1
+ 6359 6308
* 1678 1678
* 1678 6365
s 6366
+ 6361 6367
= 6368 1
* 513 6350
s 6370
+ 6359 6371
* 1568 6341
s 6373
+ 6361 6374
= 6375 1
+ 1174 513
* 6377 6350
s 6378
+ 1679 1568
* 6380 6341
s 6381
* 1 6341
s 6383
= 6382 6384
= 1 5531
= 5531 1
+ 283 168
* 6388 512
s 6389
+ 561 283
* 6391 519
s 6392
= 6393 1
+ 1173 513
s 6395
= 1 6380
+ 1679 1
+ 1678 1
s 6399
= 6398 6400
spec 11 1173 697
spec 6401 513 6402
refl 6377
law 6404
subst 6397 6377 6396 6403 6405
= 6393 193
* 6391 1
+ 571 288
= 6408 6409
+ 563 5
* 6411 1
+ 2336 59
= 6412 6413
all 6414
spec 80 283 697
spec 6415 168 6416
spec 6410 512 6417
refl 6390
law 6419
subst 6407 6389 6395 6418 6420
subst 6394 6396 6377 6406 6421
* 1 519
s 6423
= 5531 6424
+ 283 17
s 6426
= 1 6391
addS 283 17
law 6429
refl 6388
law 6431
subst 6428 6388 6427 6430 6432
= 563 193
+ 561 112
= 1 6435
refl 6426
law 6437
subst 6436 6426 127 697 6438
refl 561
law 6440
subst 6434 127 6426 6439 6441
subst 3783 6427 6388 6433 6442
refl 5561
law 6444
subst 6425 561 6388 6443 6445
subst 6387 6390 6377 6422 6446
subst 6386 5561 6377 6447 6445
refl 6379
law 6449
subst 6385 6377 5561 6448 6450
+ 6359 6370
s 6452
+ 6361 6373
s 6454
= 6455 193
= 1 6381
* 6380 1
* 1679 1
* 1568 1
+ 6459 6460
= 6458 6461
+ 6329 5
* 6463 1
* 6329 1
+ 6465 59
= 6464 6466
all 6467
spec 80 1174 697
spec 6468 513 6469
spec 6462 6350 6470
refl 6378
law 6472
subst 6457 6378 6452 6471 6473
refl 6453
law 6475
subst 6456 6452 6378 6474 6476
addS 6359 6370
law 6478
subst 6376 6453 6379 6477 6479
subst 6376 6379 6355 6451 6480
+ 6361 193
= 6368 6482
= 1 6373
= 6373 1
* 168 6348
* 512 6349
* 6486 6487
* 519 6340
* 1 6489
= 6490 6366
* 283 6339
= 1 6492
= 6492 1
* 168 5
* 283 6495
* 283 17
* 561 6497
= 6498 571
refl 6496
law 6500
subst 6499 6495 512 697 6501
+ 5993 4247
+ 4271 6503
+ 5 6504
= 1 6498
= 6498 1
+ 5 4271
* 4416 6508
* 3752 4254
= 6510 1
+ 6508 6503
+ 4254 1
+ 17 5685
= 6513 6514
spec 3509 4271 3510
spec 6515 6503 6516
* 51 6508
* 112 6508
+ 6518 6519
* 51 4254
* 127 4254
+ 6521 6522
= 6523 1
+ 6508 6519
+ 4254 6522
= 6526 6513
= 6522 1
+ 4247 5993
+ 1 4272
= 5653 6530
spec 15 4247 697
spec 6531 5993 6532
* 112 4271
+ 148 6534
* 127 4249
+ 146 6536
= 6537 1
+ 4247 6534
+ 4272 6536
= 6540 5653
= 6536 1
* 5 348
* 17 4242
= 6544 70
refl 6543
law 6546
subst 6545 348 4249 4670 6547
* 4247 17
* 4272 1
* 17 4117
= 6550 6551
spec 5721 112 5722
spec 6552 17 6553
* 148 17
* 146 112
= 6556 4765
refl 6555
law 6558
subst 6557 148 4247 5006 6559
= 1 6556
* 146 1
* 127 70
= 6562 6563
spec 4981 5 4982
spec 6564 17 6565
subst 6561 6555 6534 6566 6559
subst 6542 6555 6549 6560 6567
subst 6542 6549 6543 6554 6568
subst 6542 6543 5993 6548 6569
refl 6539
law 6571
subst 6541 6534 5993 6570 6572
+ 1 6536
= 6537 6574
refl 6535
law 6576
subst 6575 148 4247 5006 6577
subst 6538 6539 6529 6573 6578
* 127 25
+ 146 4117
= 6580 6581
* 364 8
+ 4119 3768
= 6583 6584
all 6585
spec 74 112 697
spec 6586 5 6587
spec 6582 4271 6588
subst 6528 6535 6529 6579 6589
subst 6528 6529 6503 6533 6590
refl 6525
law 6592
subst 6527 6519 6503 6591 6593
+ 1 6522
= 6523 6595
= 6521 1
* 51 4271
+ 4079 6598
+ 3117 5052
= 6600 1
+ 5 6598
+ 17 5052
= 6603 25
spec 56 4271 697
refl 6602
law 6606
subst 6604 6598 4271 6605 6607
+ 1 5052
= 6600 6609
refl 6599
law 6611
subst 6610 4079 5 5066 6612
subst 6601 6602 6508 6608 6613
spec 5073 4271 5079
subst 6597 6599 6508 6614 6615
refl 6520
law 6617
subst 6596 6518 6508 6616 6618
subst 6524 6525 6512 6594 6619
spec 5174 6508 5175
subst 6511 6520 6512 6620 6621
subst 6511 6512 6505 6517 6622
* 4416 6495
* 3752 6497
= 6625 5172
= 6497 1
* 6217 5
* 4416 17
= 6629 1
+ 4079 69
+ 3117 348
= 6632 1
+ 5 69
+ 17 348
= 6635 25
refl 6634
law 6637
subst 6636 69 4271 5894 6638
= 6632 6018
refl 6631
law 6641
subst 6640 4079 5 5066 6642
subst 6633 6634 6508 6639 6643
= 5153 5156
spec 3775 17 3776
spec 6645 5 6646
subst 6630 6631 6508 6644 6647
= 6497 5621
= 283 1
spec 1101 51 1102
= 1 4624
= 4624 1
= 4629 193
add0 17
law 6655
refl 6241
law 6657
subst 6654 6240 17 6656 6658
addS 17 0
law 6660
subst 6653 6241 168 6659 6661
refl 6235
law 6663
subst 6652 6235 168 6662 6664
subst 6650 6235 6217 6651 6665
refl 6495
law 6667
subst 6649 168 6217 6666 6668
subst 6627 6628 6508 6648 6669
refl 6624
law 6671
subst 6626 6495 6508 6670 6672
* 1 6497
= 6498 6674
subst 6675 283 4416 4642 6501
subst 6507 6624 6509 6673 6676
subst 6507 6509 6505 6623 6677
subst 6506 6496 6505 6678 6501
+ 5 4247
* 6217 6680
+ 17 4272
* 4416 6682
= 6683 1
+ 4271 5993
+ 6680 6685
+ 4249 6092
+ 6682 6687
= 6688 1
+ 4247 6685
+ 5 6690
+ 4272 6687
+ 17 6692
= 6693 25
= 6692 1
+ 4271 6529
+ 4272 6092
+ 4249 6697
= 6698 5685
refl 6696
law 6700
subst 6699 6529 6503 6533 6701
+ 4272 5685
+ 4249 5653
= 6703 6704
+ 4387 8
+ 4387 1
+ 5 6707
= 6706 6708
all 6709
spec 34 4247 697
spec 6710 4271 6711
spec 6705 5993 6712
subst 6695 6696 6504 6702 6713
refl 6691
law 6715
subst 6694 6690 6504 6714 6716
+ 6682 1
+ 17 5653
= 6718 6719
spec 3509 4247 3510
spec 6720 6685 6721
subst 6689 6691 6505 6717 6722
* 51 6680
* 17 6680
+ 6724 6725
* 51 6682
* 112 6682
+ 6727 6728
= 6729 1
+ 6680 6725
+ 6682 6728
= 6732 6718
= 6728 1
+ 69 6128
* 112 4272
+ 348 6736
= 6737 1
+ 4271 6128
+ 4249 6736
= 6740 5685
= 6736 1
* 4271 112
spec 5759 112 5760
* 348 127
= 6745 4109
refl 6138
law 6747
subst 6746 69 4271 5894 6748
= 1 6745
spec 6036 112 6037
subst 6750 6138 6128 6751 6748
subst 6742 6138 6743 6749 6752
subst 6742 6743 5993 6744 6753
refl 6739
law 6755
subst 6741 6128 5993 6754 6756
+ 1 6736
= 6737 6758
refl 6735
law 6760
subst 6759 69 4271 5894 6761
subst 6738 6739 6685 6757 6762
* 112 25
+ 348 238
= 6764 6765
spec 4475 5 4476
spec 6766 4247 6767
subst 6734 6735 6685 6763 6768
refl 6731
law 6770
subst 6733 6725 6685 6769 6771
+ 1 6728
= 6729 6773
= 6727 1
+ 4079 5796
* 51 4272
+ 3117 6777
= 6778 1
+ 5 5796
+ 17 6777
= 6781 25
spec 56 4247 697
refl 6780
law 6784
subst 6782 5796 4247 6783 6785
+ 1 6777
= 6778 6787
refl 6776
law 6789
subst 6788 4079 5 5066 6790
subst 6779 6780 6680 6786 6791
spec 5073 4247 5079
subst 6775 6776 6680 6792 6793
refl 6726
law 6795
subst 6774 6724 6680 6794 6796
subst 6730 6731 6686 6772 6797
spec 6645 6680 6646
subst 6684 6726 6686 6798 6799
subst 6684 6686 6505 6723 6800
* 6217 6348
* 4416 6339
= 6803 5153
= 6339 1
* 4416 5
* 3752 17
= 6807 1
+ 4079 148
+ 3117 146
= 6810 1
+ 5 148
+ 17 146
= 6813 25
refl 6812
law 6815
subst 6814 148 4247 5006 6816
+ 1 146
= 6810 6818
refl 6809
law 6820
subst 6819 4079 5 5066 6821
subst 6811 6812 6680 6817 6822
spec 5174 5 5175
subst 6808 6809 6680 6823 6824
= 6339 5621
refl 6348
law 6827
subst 6826 283 4416 4642 6828
subst 6805 6806 6680 6825 6829
refl 6802
law 6831
subst 6804 6348 6680 6830 6832
* 1 6339
= 6492 6834
refl 6486
law 6836
subst 6835 168 6217 6666 6837
subst 6494 6802 6681 6833 6838
subst 6494 6681 6505 6801 6839
subst 6494 6505 6496 6679 6840
subst 6494 6496 1173 6502 6841
subst 6493 6486 1173 6842 6837
* 1678 1
= 6844 6366
= 1 6489
= 6489 1
* 512 283
* 6848 1173
* 519 561
* 6850 1678
* 1 1678
= 6851 6852
* 519 1
= 6854 6423
spec 66 512 697
spec 6855 283 6856
refl 6849
law 6858
subst 6853 6848 1173 6857 6859
= 1 6851
* 6850 1
* 519 571
= 6862 6863
* 719 5
* 6865 1
* 719 59
= 6866 6867
all 6868
spec 86 512 697
spec 6869 283 6870
spec 6864 1173 6871
subst 6861 6849 6487 6872 6859
subst 6847 6849 6306 6860 6873
refl 6487
law 6875
subst 6846 6487 6306 6874 6876
refl 6307
law 6878
subst 6845 6306 6487 6877 6879
subst 6491 1173 6486 6843 6880
* 6339 1
* 1568 6882
* 6492 6854
= 6883 6884
* 3220 59
* 719 1
* 568 6887
= 6886 6888
all 6889
* 2332 59
* 700 70
= 6891 6892
all 6893
all 6894
spec 354 168 697
spec 6895 512 6896
spec 6890 6348 6897
spec 6885 6349 6898
subst 6485 6488 6307 6881 6899
refl 6370
law 6901
subst 6484 6370 6307 6900 6902
refl 6364
law 6904
subst 6483 6307 6370 6903 6905
subst 6369 6372 6355 6481 6906
+ 6361 1
= 6362 6908
refl 6360
law 6910
subst 6909 6305 6308 697 6911
subst 6363 6364 6355 6907 6912
+ 6341 1
* 1679 6914
+ 6361 6459
= 6915 6916
* 6329 8
+ 6330 6465
= 6918 6919
all 6920
spec 74 1174 697
spec 6921 6350 6922
spec 6917 1 6923
subst 6358 6360 6355 6913 6924
mp 6356 6357 6925
intro 6926
mp 6347 6352 6927
intro 6928
mp 6338 697 6929
intro 6930
gen 6931
mp 6311 6327 6932
intro 6933
dne 6934
mp 6304 697 6935
intro 6936
gen 6937
mp 6196 6295 6938
intro 6939
dne 6940
mp 6193 697 6941
intro 6942
gen 6943
mp 378 697 6944
intro 6945
dne 6946
intro 6947
intro 6948
intro 6949
intro 6950
gen 6951
gen 6952
gen 6953
gen 6954
mp 401 6183 6955
intro 6956
* 4242 69
= 6958 1
* 112 83
* 112 69
* 127 6961
= 6962 1
* 112 4577
* 146 148
= 1 6965
spec 6564 70 6565
refl 350
law 6968
subst 6966 350 6964 6967 6969
= 6962 4117
= 6961 1
* 17 148
= 1 6973
= 6973 1
= 6973 70
refl 4577
law 6977
subst 6976 70 5621 5745 6978
subst 6975 6126 5989 6147 6979
subst 6974 4577 5989 6980 6978
* 17 64
= 6534 1
* 1 69
= 6543 59
refl 6984
law 6986
subst 6985 69 4271 5894 6987
* 5621 5
spec 5737 5 5738
* 70 5
= 6555 5621
refl 6991
law 6993
subst 6992 70 5621 5745 6994
= 1 6555
spec 5720 5 5750
subst 6996 6991 6982 6997 6994
subst 6983 6991 6989 6995 6998
subst 6983 6989 6984 6990 6999
subst 6983 6984 5989 6988 7000
= 6961 238
refl 83
law 7003
subst 7002 59 64 5713 7004
subst 6972 6982 5989 7001 7005
subst 6972 5989 4577 6981 7006
refl 6960
law 7008
subst 6971 83 4577 7007 7009
subst 6963 6964 350 6970 7010
spec 4980 59 4983
subst 6959 6960 350 7011 7012
gen 7013
gen 7014
gen 7015
gen 7016
mp 355 6957 7017
intro 7018
spec 337 1 697
mp 229 7020 697
* 168 1
* 17 5618
s 7023
= 7022 7024
imp 7025 89
all 7026
imp 7027 89
s 59
* 6 7029
= 7030 341
spec 7026 7029 697
s 64
* 193 7033
* 1 1
* 1 7035
s 7036
= 7034 7037
subst 1861 5 193 697 1863
s 6
* 6 5
s 7041
* 7040 7042
= 7043 1
+ 7035 7036
+ 7035 7045
+ 7035 7046
+ 1 7047
+ 1 7048
+ 1 7049
+ 51 7050
+ 51 7051
* 193 193
* 193 7053
s 7054
* 6 6
* 6 7056
s 7057
= 1 7058
= 7058 1
+ 7051 51
+ 339 340
+ 339 7062
+ 339 7063
+ 5 7064
+ 5 7065
+ 5 7066
+ 51 7067
+ 7068 51
= 7069 1
+ 7050 51
+ 51 7071
+ 7067 51
+ 51 7073
= 7074 216
= 7073 1
+ 51 7049
+ 1 7077
spec 5109 7049 5111
+ 7049 51
+ 1 7080
+ 7066 51
+ 5 7082
= 7083 8
= 7082 1
+ 51 7048
+ 1 7086
spec 5109 7048 5111
+ 7048 51
+ 1 7089
+ 7065 51
+ 5 7091
= 7092 8
= 7091 1
+ 51 7047
+ 1 7095
spec 5109 7047 5111
+ 7047 51
+ 1 7098
+ 7064 51
+ 5 7100
= 7101 8
= 7100 1
+ 51 7046
+ 7035 7104
+ 339 216
+ 339 1
+ 51 7107
= 7106 7108
+ 5618 8
+ 5618 1
+ 5 7111
= 7110 7112
all 7113
spec 34 7035 697
spec 7114 51 7115
spec 7109 7046 7116
+ 7046 51
+ 7035 7118
+ 7063 51
+ 339 7120
= 7121 7107
= 7120 1
+ 51 7045
+ 7035 7124
spec 7109 7045 7116
+ 7045 51
+ 7035 7127
+ 7062 51
+ 339 7129
= 7130 7107
= 7129 1
+ 51 7036
+ 7035 7133
spec 7109 7036 7116
+ 7036 51
+ 7035 7136
+ 340 51
+ 339 7138
= 7139 7107
+ 340 1
+ 1 340
= 7141 7142
spec 15 7036 697
spec 7143 51 7144
refl 7137
law 7146
subst 7140 7136 7133 7145 7147
+ 7062 1
+ 339 7141
= 7149 7150
+ 5618 5
+ 7152 1
= 7153 7110
all 7154
spec 23 7035 697
spec 7155 7036 7156
spec 7151 51 7157
subst 7132 7137 7134 7148 7158
subst 7132 7134 7124 7135 7159
refl 7128
law 7161
subst 7131 7127 7124 7160 7162
+ 7063 1
+ 339 7149
= 7164 7165
spec 7155 7045 7156
spec 7166 51 7167
subst 7123 7128 7125 7163 7168
subst 7123 7125 7104 7126 7169
refl 7119
law 7171
subst 7122 7118 7104 7170 7172
+ 7064 1
+ 339 7164
= 7174 7175
spec 7155 7046 7156
spec 7176 51 7177
subst 7103 7119 7105 7173 7178
subst 7103 7105 7095 7117 7179
refl 7099
law 7181
subst 7102 7098 7095 7180 7182
+ 7065 1
+ 5 7174
= 7184 7185
spec 22 7047 3552
spec 7186 51 7187
subst 7094 7099 7096 7183 7188
subst 7094 7096 7086 7097 7189
refl 7090
law 7191
subst 7093 7089 7086 7190 7192
+ 7066 1
+ 5 7184
= 7194 7195
spec 22 7048 3552
spec 7196 51 7197
subst 7085 7090 7087 7193 7198
subst 7085 7087 7077 7088 7199
refl 7081
law 7201
subst 7084 7080 7077 7200 7202
+ 7067 1
+ 5 7194
= 7204 7205
spec 22 7049 3552
spec 7206 51 7207
subst 7076 7081 7078 7203 7208
subst 7076 7078 7051 7079 7209
refl 7072
law 7211
subst 7075 7071 7051 7210 7212
+ 7068 1
+ 51 7204
= 7214 7215
spec 5668 7050 5669
spec 7216 51 7217
subst 7070 7072 7052 7213 7218
s 7051
= 1 7069
+ 7051 0
s 7222
+ 7068 0
s 7224
= 7225 193
add0 7051
law 7227
refl 7223
law 7229
subst 7226 7222 7051 7228 7230
addS 7051 0
law 7232
subst 7070 7223 7220 7231 7233
refl 7061
law 7235
subst 7221 7061 7220 7234 7236
= 7058 193
= 7057 1
+ 1 7035
+ 1 7240
+ 51 7241
* 216 7242
+ 5 339
+ 5 7244
+ 51 7245
* 3771 7246
= 7247 1
+ 1 7046
+ 7242 7249
+ 5 7063
+ 7246 7251
= 7252 1
+ 7241 7249
+ 51 7254
+ 7245 7251
+ 51 7256
= 7257 216
= 7256 1
+ 7240 7249
+ 1 7260
+ 7244 7251
+ 5 7262
= 7263 8
= 7262 1
+ 7035 7249
+ 1 7266
+ 339 7251
+ 5 7268
= 7269 8
+ 339 8
+ 5 7107
= 7271 7272
spec 7114 1 7115
spec 7273 7046 7274
refl 7267
law 7276
subst 7270 7266 7048 7275 7277
+ 7244 1
= 7279 7272
spec 22 7035 3552
spec 7280 7249 7281
subst 7265 7267 7049 7278 7282
refl 7261
law 7284
subst 7264 7260 7049 7283 7285
+ 7245 1
+ 5 7279
= 7287 7288
spec 22 7240 3552
spec 7289 7249 7290
subst 7259 7261 7050 7286 7291
refl 7255
law 7293
subst 7258 7254 7050 7292 7294
+ 7246 1
+ 51 7287
= 7296 7297
spec 5668 7241 5669
spec 7298 7249 7299
subst 7253 7255 7051 7295 7300
* 51 7242
* 1 7242
+ 7302 7303
* 51 7246
* 5 7246
+ 7305 7306
= 7307 1
+ 7242 7303
+ 7246 7306
= 7310 7296
= 7306 1
* 1 7241
+ 52 7313
* 5 7245
+ 3603 7315
= 7316 1
+ 1 7313
+ 5 7315
= 7319 8
= 7315 1
* 1 7240
+ 7035 7322
* 5 7244
+ 339 7324
= 7325 7107
* 5 8
+ 339 59
= 7327 7328
spec 73 1 3657
spec 7329 7035 7330
refl 7323
law 7332
subst 7326 7322 7045 7331 7333
spec 7329 7240 7330
subst 7321 7323 7046 7334 7335
refl 7318
law 7337
subst 7320 7313 7046 7336 7338
+ 1 7315
= 7316 7340
refl 7314
law 7342
subst 7341 52 1 3665 7343
subst 7317 7318 7249 7339 7344
spec 3672 7241 3673
subst 7312 7314 7249 7345 7346
refl 7309
law 7348
subst 7311 7303 7249 7347 7349
+ 1 7306
= 7307 7351
= 7305 1
* 51 7241
+ 5793 7354
* 51 7245
+ 5793 7356
= 7357 1
+ 51 7354
+ 51 7356
= 7360 216
= 7356 1
* 51 7240
+ 55 7363
* 51 7244
+ 4079 7365
= 7366 1
+ 1 7363
+ 5 7365
= 7369 8
= 7365 1
* 51 7035
+ 55 7372
* 51 339
+ 4079 7374
= 7375 1
+ 1 7372
+ 5 7374
= 7378 8
spec 56 7035 697
refl 7377
law 7381
subst 7379 7372 7035 7380 7382
+ 1 7374
= 7375 7384
refl 7373
law 7386
subst 7385 55 1 4176 7387
subst 7376 7377 7240 7383 7388
spec 5077 1 5078
spec 5076 7035 7390
subst 7371 7373 7240 7389 7391
refl 7368
law 7393
subst 7370 7363 7240 7392 7394
+ 1 7365
= 7366 7396
refl 7364
law 7398
subst 7397 55 1 4176 7399
subst 7367 7368 7241 7395 7400
spec 5076 7240 7390
subst 7362 7364 7241 7401 7402
refl 7359
law 7404
subst 7361 7354 7241 7403 7405
+ 1 7356
= 7357 7407
refl 7355
law 7409
subst 7408 5793 51 5808 7410
subst 7358 7359 7242 7406 7411
spec 5815 7241 5816
subst 7353 7355 7242 7412 7413
refl 7304
law 7415
subst 7352 7302 7242 7414 7416
subst 7308 7309 7250 7350 7417
spec 3775 1 3776
spec 3774 7242 7419
subst 7248 7304 7250 7418 7420
subst 7248 7250 7051 7301 7421
* 216 7053
* 3771 7056
= 7424 3772
= 7056 1
* 216 216
* 3771 3771
= 7428 1
+ 216 7240
spec 5667 7240 6261
* 1 216
+ 5813 7432
* 51 3771
* 5 3771
+ 7434 7435
= 7436 1
+ 216 7432
+ 3771 7435
= 7439 5666
= 7435 1
+ 52 7035
+ 3603 339
+ 1 339
= 7443 7444
refl 7442
law 7446
subst 7445 52 1 3665 7447
spec 3672 1 3673
subst 7441 7442 7240 7448 7449
refl 7438
law 7451
subst 7440 7432 7240 7450 7452
+ 1 7435
= 7436 7454
= 7434 1
+ 5793 4079
= 7457 1
+ 51 55
+ 51 4079
= 7460 216
refl 7459
law 7462
subst 7461 55 1 4176 7463
+ 1 4079
= 7457 7465
refl 5814
law 7467
subst 7466 5793 51 5808 7468
subst 7458 7459 216 7464 7469
spec 5815 1 5816
subst 7456 5814 216 7470 7471
refl 7433
law 7473
subst 7455 5813 216 7472 7474
subst 7437 7438 7430 7453 7475
spec 3774 216 7419
subst 7429 7433 7430 7476 7477
subst 7429 7430 7242 7431 7478
* 216 193
* 3771 6
= 7481 3772
refl 7480
law 7483
subst 7482 193 216 6284 7484
* 1 6
= 7056 7486
refl 7053
law 7488
subst 7487 193 216 6284 7489
subst 7426 7480 7427 7485 7490
subst 7426 7427 7242 7479 7491
refl 7423
law 7493
subst 7425 7053 7242 7492 7494
* 1 7056
= 7057 7496
refl 7054
law 7498
subst 7497 193 216 6284 7499
subst 7239 7423 7243 7495 7500
subst 7239 7243 7051 7422 7501
refl 7055
law 7503
subst 7238 7054 7051 7502 7504
subst 7060 7220 7061 7237 7505
subst 7060 7061 7052 7219 7506
subst 7059 7055 7052 7507 7504
+ 51 216
+ 51 7240
* 7509 7510
+ 51 3771
+ 51 7244
* 7512 7513
= 7514 1
+ 1 7249
+ 51 7516
+ 7510 7517
+ 5 7251
+ 51 7519
+ 7513 7520
= 7521 1
+ 7240 7517
+ 51 7523
+ 7244 7520
+ 51 7525
= 7526 216
= 7525 1
+ 7035 7517
+ 1 7529
+ 339 7520
+ 5 7531
= 7532 8
= 7531 1
+ 7035 7516
+ 51 7535
+ 339 7519
+ 51 7537
= 7538 216
= 7537 1
spec 7273 7249 7274
subst 7540 7267 7049 7278 7541
refl 7536
law 7543
subst 7539 7535 7049 7542 7544
spec 7109 7516 7116
subst 7534 7536 7077 7545 7546
refl 7530
law 7548
subst 7533 7529 7077 7547 7549
spec 7280 7517 7281
subst 7528 7530 7078 7550 7551
subst 7528 7078 7051 7079 7552
refl 7524
law 7554
subst 7527 7523 7051 7553 7555
+ 7513 1
+ 51 7279
= 7557 7558
spec 5668 7240 5669
spec 7559 7517 7560
subst 7522 7524 7052 7556 7561
* 51 7510
* 216 7510
+ 7563 7564
* 51 7513
* 3771 7513
+ 7566 7567
= 7568 1
+ 7510 7564
+ 7513 7567
= 7571 7557
= 7567 1
+ 1 7045
+ 7510 7574
+ 5 7062
+ 7513 7576
= 7577 1
+ 7240 7574
+ 51 7579
+ 7244 7576
+ 51 7581
= 7582 216
= 7581 1
+ 7035 7574
+ 1 7585
+ 339 7576
+ 5 7587
= 7588 8
spec 7273 7045 7274
refl 7586
law 7591
subst 7589 7585 7249 7590 7592
spec 7280 7574 7281
subst 7584 7586 7516 7593 7594
refl 7580
law 7596
subst 7583 7579 7516 7595 7597
spec 7559 7574 7560
subst 7578 7580 7517 7598 7599
* 1 7510
+ 7563 7601
* 5 7513
+ 7566 7603
= 7604 1
+ 7510 7601
+ 7513 7603
= 7607 7557
= 7603 1
+ 52 7322
+ 3603 7324
= 7611 1
+ 1 7322
+ 5 7324
= 7614 8
refl 7613
law 7616
subst 7615 7322 7045 7331 7617
+ 1 7324
= 7611 7619
refl 7610
law 7621
subst 7620 52 1 3665 7622
subst 7612 7613 7574 7618 7623
spec 3672 7240 3673
subst 7609 7610 7574 7624 7625
refl 7606
law 7627
subst 7608 7601 7574 7626 7628
+ 1 7603
= 7604 7630
= 7566 1
+ 5793 7363
+ 5793 7365
= 7634 1
+ 51 7363
+ 51 7365
= 7637 216
refl 7636
law 7639
subst 7638 7363 7240 7392 7640
= 7634 7396
refl 7633
law 7643
subst 7642 5793 51 5808 7644
subst 7635 7636 7510 7641 7645
spec 5815 7240 5816
subst 7632 7633 7510 7646 7647
refl 7602
law 7649
subst 7631 7563 7510 7648 7650
subst 7605 7606 7575 7629 7651
spec 3774 7510 7419
subst 7573 7602 7575 7652 7653
subst 7573 7575 7517 7600 7654
refl 7570
law 7656
subst 7572 7564 7517 7655 7657
+ 1 7567
= 7568 7659
refl 7565
law 7661
subst 7660 7563 7510 7648 7662
subst 7569 7570 7518 7658 7663
* 7512 1
+ 55 3772
= 7665 7666
spec 3775 216 3776
spec 7667 7510 7668
subst 7515 7565 7518 7664 7669
subst 7515 7518 7052 7562 7670
* 193 1
s 7672
* 7509 7673
* 7512 7042
= 7675 7665
= 7042 1
+ 7240 51
+ 7244 51
= 7679 1
+ 51 7035
+ 1 7681
spec 5109 7035 5111
+ 7035 51
+ 1 7684
+ 339 51
+ 5 7686
= 7687 8
= 7107 7444
spec 15 7035 697
spec 7689 51 7690
refl 7685
law 7692
subst 7688 7684 7681 7691 7693
spec 7280 51 7281
subst 7680 7685 7682 7694 7695
subst 7680 7682 7510 7683 7696
s 7240
= 1 7679
+ 7240 0
s 7700
+ 7244 0
s 7702
= 7703 193
add0 7240
law 7705
refl 7701
law 7707
subst 7704 7700 7240 7706 7708
addS 7240 0
law 7710
subst 7680 7701 7698 7709 7711
refl 7678
law 7713
subst 7699 7678 7698 7712 7714
= 7042 193
= 7041 1
* 216 1
* 3771 5
= 7719 1
+ 55 7035
+ 4079 339
= 7722 7444
refl 7721
law 7724
subst 7723 55 1 4176 7725
spec 3774 1 7419
subst 7720 7721 7240 7726 7727
= 7041 64
refl 7672
law 7730
subst 7729 193 216 6284 7731
subst 7717 7718 7240 7728 7732
refl 7673
law 7734
subst 7716 7672 7240 7733 7735
subst 7677 7698 7678 7715 7736
subst 7677 7678 7510 7697 7737
refl 7674
law 7739
subst 7676 7673 7510 7738 7740
* 1 7042
= 7043 7742
s 193
= 7040 1
+ 216 51
+ 3771 51
= 7747 1
+ 51 6265
+ 51 6233
= 7750 216
refl 7749
law 7752
subst 7751 6265 216 6267 7753
spec 5667 51 6261
subst 7748 7749 7509 7754 7755
s 216
= 1 7747
+ 216 0
s 7759
+ 3771 0
s 7761
= 7762 193
add0 216
law 7764
refl 7760
law 7766
subst 7763 7759 216 7765 7767
addS 216 0
law 7769
subst 7748 7760 7757 7768 7770
refl 7746
law 7772
subst 7758 7746 7757 7771 7773
= 7040 193
refl 7744
law 7776
subst 7775 193 216 6284 7777
subst 7745 7757 7746 7774 7778
subst 7745 7746 7509 7756 7779
* 7744 7673
refl 7781
law 7782
subst 7743 7744 7509 7780 7783
subst 7044 7674 7511 7741 7784
subst 7044 7511 7052 7671 7785
subst 7044 7052 7055 7508 7786
subst 7038 193 5 7039 7787
mp 7031 7032 7788
intro 7789
mp 7028 697 7790
intro 7791
gen 7792
mp 196 7021 7793
intro 7794
dne 7795
intro 7796
gen 7797
mp 347 7019 7798
intro 7799
spec 198 1 697
= 0 1
imp 7802 89
imp 229 7803
spec 189 0 697
spec 7804 1 7805
mp 229 7806 697
subst 2340 1 0 697 2465
mp 7802 7807 7808
intro 7809
mp 192 7801 7810
intro 7811
gen 7812
mp 338 7800 7813
intro 7814
imp 316 89
all 7816
= 2125 17
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 616 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
* 193 5
spec 300 7828 697
spec 7827 17 7829
imp 624 89
all 7831
imp 7832 89
spec 7831 1 697
imp 2132 624
* 381 1
+ 7836 5
= 7837 512
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 946 7842
imp 7843 89
imp 7844 1375
all 7845
= 309 519
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 307 7851
imp 7852 89
= 519 318
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 307 7858
imp 7859 89
imp 7853 7860
all 7861
all 7862
spec 329 112 697
spec 7863 17 7864
spec 7846 5 7865
spec 7835 1 7866
mp 316 7867 697
mp 325 7834 7868
intro 7869
mp 7833 697 7870
intro 7871
gen 7872
mp 7817 7830 7873
intro 7874
dne 7875
gen 7876
gen 7877
gen 7878
mp 336 7815 7879
intro 7880
mp 315 697 2271
intro 7882
dne 7883
mp 307 697 7884
mp 313 697 697
intro 7886
intro 7887
mp 315 697 7888
intro 7889
dne 7890
spec 464 1 697
= 364 1
= 1 2284
subst 7894 309 127 697 2295
subst 7893 309 318 2296 7895
mp 319 7892 7896
intro 7897
mp 466 697 7898
intro 7899
gen 7900
mp 312 7891 7901
intro 7902
dne 7903
mp 322 7885 7904
intro 7905
intro 7906
gen 7907
gen 7908
gen 7909
gen 7910
mp 330 7881 7911
intro 7912
= 289 168
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 287 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 299 7923
all 7924
= 7 168
imp 7926 89
all 7927
imp 7928 89
+ 7022 5
= 7930 0
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
ind 299
+ 58 0
= 7942 0
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 220 7947
imp 7948 89
spec 7938 0 697
mp 220 697 6198
* 193 0
+ 7952 0
= 7953 0
spec 7944 0 697
* 6 0
+ 7956 0
= 7957 1
mul0 193
law 7959
add0 7952
law 7961
subst 7958 7952 0 7960 7962
mp 7954 7955 7963
intro 7964
mp 7946 7951 7965
intro 7966
mp 7949 7950 7967
intro 7968
mp 7940 7941 7969
+ 571 5
= 7971 283
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 5278 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
mp 293 697 697
intro 7982
intro 7983
mp 295 697 7984
intro 7985
dne 7986
+ 2336 5
= 7988 561
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 5373 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
= 6 283
imp 7999 89
s 168
+ 8001 1
= 8002 561
imp 8003 89
all 8004
imp 8005 89
+ 571 168
= 8007 283
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8006 8012
imp 8013 89
spec 7996 6 697
imp 6232 89
s 283
+ 8017 1
= 8018 5
imp 8019 89
all 8020
imp 8021 89
imp 8016 8022
imp 1400 8023
spec 210 6 697
spec 8024 283 8025
mp 1343 8026 697
mp 8000 8027 697
mp 8006 697 8028
+ 288 6
= 8030 168
spec 8009 1 697
+ 568 168
= 8033 1
s 289
s 2318
= 8036 193
refl 8035
law 8038
subst 8037 289 17 697 8039
addS 288 5
law 8041
subst 8034 8035 168 8040 8042
mp 8031 8032 8043
intro 8044
mp 8011 8029 8045
intro 8046
mp 8014 8015 8047
intro 8048
mp 7998 697 8049
intro 8050
+ 571 0
= 8052 283
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 3106 8057
imp 8058 89
spec 7996 0 697
spec 220 112 697
mp 3106 697 8061
* 283 193
+ 8063 0
= 8064 168
spec 8054 193 697
+ 2771 0
= 8067 1
+ 288 283
= 2611 1
+ 64 1
+ 64 168
= 8071 8072
= 1 561
= 1 168
refl 6
law 8076
subst 8075 6 283 697 8077
refl 283
law 8079
subst 8074 283 6 8078 8080
+ 58 6
refl 8082
law 8083
subst 8073 6 283 8081 8084
subst 8070 8030 168 8043 8085
mulS 283 1
law 8087
add0 8063
law 8089
subst 8068 8063 8069 8088 8090
subst 8068 8069 168 8086 8091
mp 8065 8066 8092
intro 8093
mp 8056 8062 8094
intro 8095
mp 8059 8060 8096
intro 8097
mp 7998 697 8098
intro 8099
mp 8000 8051 8100
intro 8101
dne 8102
mp 7998 697 8103
intro 8104
gen 8105
mp 292 7987 8106
intro 8107
dne 8108
intro 8109
mp 295 697 2500
intro 8111
dne 8112
mp 287 8110 8113
mp 7981 697 8114
intro 8115
gen 8116
mp 298 697 8117
intro 8118
dne 8119
intro 8120
gen 8121
mp 7925 7970 8122
gen 8123
mp 301 7913 8124
intro 8125
= 8 283
imp 8127 89
all 8128
imp 8129 89
imp 8130 268
imp 229 8131
all 8132
imp 8133 272
imp 8134 89
imp 8135 89
imp 229 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 280 8141
all 8142
= 8 0
imp 8144 89
all 8145
imp 8146 89
imp 8147 268
imp 229 8148
all 8149
imp 8150 200
imp 8151 89
imp 8152 89
imp 229 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
ind 280
= 59 168
imp 8160 89
all 8161
imp 8162 89
imp 8147 8163
imp 229 8164
all 8165
imp 102 89
imp 8166 8167
imp 8168 89
imp 8169 89
imp 220 8170
imp 8171 89
spec 8156 193 697
= 216 0
imp 8174 89
all 8175
imp 8176 89
spec 181 0 697
imp 108 229
imp 225 8179
all 8180
spec 125 51 697
spec 8181 1 8182
spec 8180 0 8183
mp 229 8184 697
mp 8147 8185 697
mp 8177 8178 8186
intro 8187
dne 8188
intro 8189
intro 8190
gen 8191
mp 8166 697 8192
mp 102 8193 2107
intro 8194
mp 8169 7951 8195
intro 8196
mp 8172 8173 8197
intro 8198
mp 8158 8159 8199
= 8 561
imp 8201 89
all 8202
imp 8203 89
imp 8204 268
imp 229 8205
all 8206
imp 635 89
imp 8207 8208
imp 8209 89
imp 8210 89
imp 229 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
* 5 168
= 216 8217
imp 8218 89
all 8219
imp 8220 89
* 17 283
= 59 8222
imp 8223 89
all 8224
imp 8225 89
imp 8130 8226
imp 229 8227
all 8228
= 113 8217
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8229 8234
imp 8235 89
imp 8236 89
imp 8221 8237
imp 8238 89
spec 8214 7486 697
= 216 168
imp 8241 89
all 8242
imp 8243 89
spec 236 1 697
spec 235 6 8245
mp 229 8246 697
spec 220 5 697
mp 8244 8247 8248
mp 8221 697 8249
imp 8075 89
= 70 112
imp 8252 89
all 8253
imp 8254 89
= 70 148
imp 8256 89
all 8257
imp 8258 89
imp 8255 8259
spec 249 1 697
spec 248 5 8261
spec 8260 168 8262
imp 363 416
imp 229 8264
spec 8265 1 697
mp 229 8266 697
spec 251 17 5496
spec 209 168 2878
mp 8130 8269 697
mp 8251 8270 697
mp 287 8268 8271
mp 264 8267 8272
mp 268 8263 8273
mp 8226 697 8274
intro 8275
= 64 8217
spec 8224 5 697
= 5621 8222
subst 2340 1 168 697 2465
* 1 283
= 288 8281
spec 66 168 697
spec 8282 5 8283
subst 8279 168 1 8280 8284
mp 8277 8278 8285
intro 8286
mp 8226 697 8287
intro 8288
mp 8251 8276 8289
intro 8290
dne 8291
intro 8292
intro 8293
gen 8294
mp 8229 697 8295
= 8 8217
imp 8297 89
all 8298
imp 8299 89
spec 1093 1 1094
spec 3045 7486 8301
mp 121 8302 697
spec 259 1 697
spec 258 6 8304
mp 8244 8305 8248
mp 8300 8303 8306
mp 8233 8296 8307
intro 8308
mp 8236 8250 8309
intro 8310
mp 8239 8240 8311
intro 8312
intro 8313
mp 121 697 697
intro 8315
intro 8316
mp 273 697 8317
intro 8318
dne 8319
mp 121 8314 8320
intro 8321
mp 271 697 697
intro 8323
intro 8324
mp 273 697 8325
intro 8326
dne 8327
mp 271 8322 8328
intro 8329
mp 274 697 697
intro 8331
intro 8332
mp 276 697 8333
intro 8334
dne 8335
mp 274 8330 8336
intro 8337
mp 276 697 1301
intro 8339
dne 8340
mp 229 8338 8341
intro 8342
mp 277 8343 697
mp 8216 697 8344
intro 8345
gen 8346
mp 279 697 8347
intro 8348
dne 8349
intro 8350
gen 8351
mp 8143 8200 8352
gen 8353
mp 282 8126 8354
intro 8355
+ 3606 1
= 8357 69
imp 8358 89
all 8359
imp 8360 89
= 25 3606
imp 8362 89
all 8363
imp 8364 89
= 113 4461
imp 8366 89
all 8367
imp 8368 89
+ 4461 1
= 8370 5
imp 8371 89
all 8372
imp 8373 89
imp 8374 121
imp 8369 8375
spec 3046 3603 3047
spec 8376 59 8377
= 5 3603
spec 2885 3603 2886
= 1 3606
refl 3603
law 8382
subst 8381 3603 5 3629 8383
mp 8379 8380 8384
mp 8365 8378 8385
= 8370 148
imp 8387 89
all 8388
imp 8389 89
imp 229 8390
imp 5304 8391
= 147 4472
imp 8393 89
all 8394
imp 8395 89
imp 108 8396
imp 3098 8397
all 8398
= 774 112
imp 8400 89
all 8401
imp 8402 89
* 364 17
+ 8404 1
= 8405 148
imp 8406 89
all 8407
imp 8408 89
imp 108 8409
imp 8403 8410
all 8411
all 8412
spec 157 5 697
spec 8413 5 8414
spec 8399 51 8415
spec 8392 1 8416
mp 1335 8417 1337
mp 229 8418 697
mp 8361 8386 8419
intro 8420
gen 8421
gen 8422
mp 260 8356 8423
intro 8424
+ 6235 1
= 8426 6233
imp 8427 89
all 8428
imp 8429 89
= 4339 18
imp 8431 89
all 8432
imp 8433 89
imp 8434 3043
all 8435
spec 166 5 697
spec 8436 1 8437
spec 164 51 8438
= 169 6233
imp 8440 89
all 8441
imp 8442 89
= 8426 168
imp 8444 89
all 8445
imp 8446 89
+ 4624 1
= 8448 283
imp 8449 89
all 8450
imp 8451 89
= 8448 5
imp 8453 89
all 8454
imp 8455 89
imp 1400 8456
imp 8452 8457
+ 3784 1
= 8459 17
imp 8460 89
all 8461
imp 8462 89
= 8459 5
imp 8464 89
all 8465
imp 8466 89
imp 108 8467
imp 8463 8468
all 8469
spec 125 6233 697
spec 8470 6 8471
spec 8458 6265 8472
= 6233 6
imp 6237 8456
spec 110 6233 697
spec 8475 6 8476
subst 8075 6 3771 6254 8077
subst 6237 3771 6 8478 6234
mp 8474 8477 8479
mp 8447 8473 8480
= 7 6233
imp 8482 89
all 8483
imp 8484 89
= 1168 168
imp 8486 89
all 8487
imp 8488 89
imp 186 1400
imp 8489 8490
spec 1413 193 1414
spec 8491 6265 8492
mp 173 8493 697
= 193 6265
imp 6264 186
spec 110 193 697
spec 8496 6265 8497
subst 6268 6265 216 6267 6282
subst 6264 216 6265 8499 6284
mp 8495 8498 8500
mp 8485 8494 8501
mp 8443 8481 8502
mp 8430 8439 8503
intro 8504
gen 8505
gen 8506
mp 253 8425 8507
intro 8508
= 4117 348
imp 8510 89
all 8511
imp 8512 89
* 112 64
= 8514 69
spec 8511 64 697
* 127 4271
= 8517 1
* 238 5
* 4472 17
= 8520 5621
refl 8519
law 8522
subst 8521 238 17 697 8523
= 1 8520
spec 4981 1 4982
spec 4507 5 8526
subst 8525 8519 8514 8527 8523
subst 8518 8519 69 8524 8528
mp 8515 8516 8529
intro 8530
mp 8513 697 8531
intro 8532
gen 8533
mp 241 697 8534
intro 8535
dne 8536
intro 8537
gen 8538
gen 8539
gen 8540
mp 250 8509 8541
intro 8542
+ 5793 1
= 8544 69
imp 8545 89
all 8546
imp 8547 89
= 216 5793
imp 8549 89
all 8550
imp 8551 89
= 8544 5
imp 8553 89
all 8554
imp 8555 89
imp 8556 229
imp 8552 8557
spec 8181 5793 8182
spec 8558 59 8559
= 51 5793
= 51 1
imp 8562 229
spec 110 51 697
spec 8563 5793 8564
= 1 5793
refl 5793
law 8567
subst 8566 5793 51 5808 8568
mp 8561 8565 8569
mp 8552 8560 8570
= 8544 148
imp 8572 89
all 8573
imp 8574 89
imp 229 8575
imp 493 8576
= 3118 4472
imp 8578 89
all 8579
imp 8580 89
imp 108 8581
imp 359 8582
all 8583
spec 3133 5 3134
spec 8584 51 8585
spec 8577 1 8586
mp 225 8587 697
mp 229 8588 697
mp 8548 8571 8589
intro 8590
intro 8591
gen 8592
gen 8593
mp 237 8543 8594
intro 8595
imp 97 220
spec 175 0 697
spec 8597 1 8598
mp 97 8599 5260
gen 8600
mp 221 8596 8601
intro 8602
spec 1413 1 1414
spec 5254 5 8604
spec 1830 1 1831
mp 108 8606 697
mp 187 8607 697
mp 186 8605 8608
mp 204 8609 697
mp 1391 1392 8610
intro 8611
dne 8612
intro 8613
intro 8614
gen 8615
gen 8616
mp 215 8603 8617
intro 8618
mp 192 7801 697
= 562 112
imp 8621 89
all 8622
imp 8623 89
spec 8622 1 697
+ 561 5
= 8626 1
= 1 133
refl 135
law 8629
subst 8628 135 17 697 8630
subst 3420 17 135 8631 3427
= 8626 128
+ 51 1100
+ 112 193
+ 127 6
= 1 8636
= 8636 1
+ 112 216
+ 127 3771
= 8640 1
+ 51 113
+ 51 881
= 8643 216
spec 4009 1 4010
refl 8642
law 8646
subst 8644 113 1100 8645 8647
+ 127 216
+ 51 128
= 8649 8650
spec 4021 51 4022
spec 8651 1 8652
subst 8641 8642 8634 8648 8653
= 8636 128
refl 8635
law 8656
subst 8655 193 216 6284 8657
subst 8638 8639 8634 8654 8658
subst 8637 8635 8634 8659 8657
+ 4416 1
+ 3752 5
= 8662 1
+ 3752 1
= 8664 8650
spec 5668 112 5669
spec 8665 1 8666
subst 8663 8642 8634 8648 8667
= 8626 13
refl 1168
law 8670
subst 8669 283 4416 4642 8671
subst 8627 8661 8634 8668 8672
subst 8627 8634 8635 8660 8673
subst 8633 193 5 7039 8674
subst 8627 135 17 8632 8675
mp 5249 8625 8676
intro 8677
mp 8624 697 8678
intro 8679
gen 8680
mp 196 8620 8681
intro 8682
dne 8683
mp 5252 697 8684
intro 8685
= 112 1
= 112 113
= 1 4628
refl 6240
law 8690
subst 8689 6240 17 6656 8691
subst 8688 0 1 7808 8692
subst 8687 25 5 697 8693
mp 37 697 8694
intro 8695
dne 8696
mp 5252 697 8697
intro 8698
mp 192 8686 8699
intro 8700
dne 8701
mp 5252 697 8702
intro 8703
gen 8704
mp 107 697 8705
intro 8706
dne 8707
intro 8708
intro 8709
gen 8710
gen 8711
mp 211 8619 8712
intro 8713
imp 186 89
= 8 168
imp 8716 89
all 8717
imp 8718 89
imp 8715 8719
all 8720
imp 206 8721
all 8722
imp 97 89
imp 8724 8147
all 8725
ind 206
mp 97 697 5260
intro 8728
dne 8729
intro 8730
gen 8731
mp 8726 8727 8732
= 25 283
imp 8734 89
all 8735
imp 8736 89
spec 175 1 697
spec 174 17 8738
imp 8208 363
spec 8740 1 697
= 562 6
imp 8742 89
all 8743
imp 8744 89
imp 635 8745
spec 175 17 697
spec 8746 1 8747
mp 121 8748 697
subst 1410 193 5 7039 8749
mp 5252 697 8750
intro 8751
mp 272 8741 8752
mp 264 8739 8753
subst 8204 193 5 7039 8754
mp 8737 697 8755
intro 8756
gen 8757
mp 196 8620 8758
intro 8759
dne 8760
mp 8719 697 8761
intro 8762
spec 97 6 697
subst 8130 0 1 7808 8764
mp 8719 697 8765
intro 8766
mp 192 8763 8767
intro 8768
dne 8769
intro 8770
gen 8771
intro 8772
gen 8773
mp 8723 8733 8774
mp 207 8714 8775
intro 8776
= 193 0
imp 8778 89
= 6 193
imp 8780 89
all 8781
imp 8782 89
imp 8779 8783
imp 198 8784
all 8785
= 0 0
imp 8787 89
= 0 193
imp 8789 89
all 8790
imp 8791 89
imp 8788 8792
ind 198
refl 0
law 8795
mp 8787 697 8796
intro 8797
dne 8798
intro 8799
mp 8793 8794 8800
= 193 193
spec 8781 1 697
refl 193
law 8804
mp 8802 8803 8805
intro 8806
intro 8807
intro 8808
gen 8809
mp 8786 8801 8810
mp 199 8777 8811
intro 8812
mp 186 8605 697
spec 110 1 697
spec 109 5 8815
subst 1861 5 1 697 1863
mp 2340 8816 8817
mp 204 8814 8818
mp 1391 1392 8819
intro 8820
intro 8821
gen 8822
gen 8823
mp 190 8813 8824
intro 8825
nz 1
law 8827
+ 5 193
= 8829 6238
+ 1 6
= 8831 6270
= 6 0
imp 8832 8833
+ 1 168
= 8835 13
= 168 5
imp 8836 8837
all 8838
spec 46 193 697
spec 8839 0 8840
spec 8834 5 8841
+ 17 6
= 8843 1
= 1 6240
refl 6238
law 8846
subst 8845 6238 5 6244 8847
subst 6216 5 6238 8848 697
+ 17 3771
= 8850 1
+ 17 216
= 8852 6226
spec 3862 51 3863
spec 8853 1 8854
subst 8851 5108 6213 6224 8855
= 8843 25
refl 8829
law 8858
subst 8857 193 216 6284 8859
subst 8844 5107 6213 8856 8860
subst 8844 6213 7 6259 8861
subst 8844 7 6238 8849 8862
mp 8830 8842 8863
mp 8778 8828 8864
mp 89 697 8865
intro 8866
gen 8867
mp 179 697 8868
intro 8869
dne 8870
intro 8871
gen 8872
mp 182 8826 8873
intro 8874
spec 8487 1 697
+ 283 5
= 8877 193
= 1 135
refl 25
law 8880
subst 8879 25 5 697 8881
subst 1861 5 25 8882 1863
= 8877 1
+ 51 42
s 25
s 135
= 1 8887
= 8887 1
+ 42 51
+ 5 112
+ 8891 51
= 8892 1
+ 1 6217
spec 5109 17 5111
+ 1 6235
+ 5 4624
= 8897 8
refl 8896
law 8899
subst 8898 6235 6217 6651 8900
+ 8891 1
= 8902 3860
spec 22 17 3552
spec 8903 51 8904
subst 8893 8896 8894 8901 8905
subst 8893 8894 8885 8895 8906
s 42
= 1 8892
+ 42 0
s 8910
+ 8891 0
s 8912
= 8913 193
add0 42
law 8915
refl 8911
law 8917
subst 8914 8910 42 8916 8918
addS 42 0
law 8920
subst 8893 8911 8908 8919 8921
refl 8890
law 8923
subst 8909 8890 8908 8922 8924
= 8887 193
spec 1101 1 1102
refl 8886
law 8928
subst 8926 25 42 8927 8929
subst 8889 8908 8890 8925 8930
subst 8889 8890 8885 8907 8931
subst 8888 8886 8885 8932 8929
+ 4416 5
= 8934 1
+ 51 135
= 8936 216
refl 6226
law 8938
subst 8937 25 42 8927 8939
= 8661 8642
spec 5668 17 5669
spec 8941 1 8942
subst 8935 6226 8885 8940 8943
= 8877 13
refl 169
law 8946
subst 8945 168 6217 6666 8947
subst 8884 6225 8885 8944 8948
subst 8884 8885 8886 8933 8949
subst 8878 25 5 8883 8950
mp 170 8876 8951
intro 8952
mp 8489 697 8953
intro 8954
gen 8955
mp 107 697 8956
intro 8957
dne 8958
intro 8959
gen 8960
gen 8961
mp 176 8875 8962
intro 8963
spec 130 1 697
+ 113 5
= 8966 18
= 4339 113
= 881 112
imp 8968 8969
= 669 8
= 668 5
imp 8971 8972
all 8973
spec 40 113 697
spec 8974 17 8975
spec 8970 5 8976
+ 881 17
= 8978 1
+ 1 8891
+ 133 5
= 1 8981
= 8981 1
+ 17 127
+ 8984 5
= 8985 1
+ 5 1100
spec 32 112 3878
+ 17 881
= 8989 25
refl 3860
law 8991
subst 8990 113 1100 8645 8992
+ 8984 1
+ 17 128
= 8994 8995
spec 3509 112 3510
spec 8996 1 8997
subst 8986 3860 8987 8993 8998
subst 8986 8987 8980 8988 8999
= 8981 13
spec 4009 5 4010
refl 159
law 9003
subst 9001 135 8891 9002 9004
subst 8983 8902 8980 9000 9005
subst 8982 159 8980 9006 9004
+ 1100 5
+ 5 127
+ 9009 17
= 9010 1
+ 1 135
+ 5 133
= 9013 8
refl 9012
law 9015
subst 9014 135 8891 9002 9016
+ 9009 1
= 9018 4030
spec 22 112 3552
spec 9019 5 9020
subst 9011 9012 8980 9017 9021
= 8978 42
refl 8966
law 9024
subst 9023 113 1100 8645 9025
subst 8979 9008 8980 9022 9026
subst 8979 8980 159 9007 9027
subst 8979 159 18 697 9028
mp 8967 8977 9029
mp 114 8965 9030
intro 9031
mp 132 697 9032
intro 9033
gen 9034
mp 162 697 9035
intro 9036
dne 9037
intro 9038
gen 9039
gen 9040
gen 9041
mp 167 8964 9042
intro 9043
* 364 112
+ 9045 1
= 9046 146
imp 9047 89
all 9048
imp 9049 89
* 512 127
+ 9051 1
= 9052 9045
imp 9053 89
all 9054
imp 9055 89
+ 4247 4117
+ 9045 9057
= 9058 146
spec 9054 9057 697
+ 4272 64
+ 9051 9061
= 9062 4765
= 1 3389
refl 475
law 9065
subst 9064 475 127 697 9066
subst 2286 127 475 9067 2288
* 3389 5
+ 4272 9069
+ 9051 9070
* 3389 1
= 9071 9072
= 1 881
refl 113
law 9075
subst 9074 113 17 697 9076
subst 3420 17 113 9077 3427
= 9071 1
+ 4247 4387
+ 3433 9080
+ 64 9081
* 475 113
* 3389 881
= 1 9084
= 9084 1
+ 5 364
* 9087 1100
+ 17 512
* 9089 9009
= 9090 1
+ 64 4247
+ 3433 4387
+ 9092 9093
+ 4271 4272
* 127 512
+ 3452 9096
+ 9095 9097
= 9098 1
+ 4247 9093
+ 64 9100
+ 4272 9097
+ 4271 9102
= 9103 4290
+ 4272 3479
+ 3452 5653
= 9105 9106
spec 6710 3433 6711
spec 9107 4387 9108
refl 9101
law 9110
subst 9104 9100 9081 9109 9111
+ 9095 1
+ 4271 5653
= 9113 9114
spec 4407 4247 4408
spec 9115 9093 9116
subst 9099 9101 9082 9112 9117
* 5 1100
* 364 1100
+ 9119 9120
* 17 9009
* 512 9009
+ 9122 9123
= 9124 1
+ 9092 9120
+ 9095 9123
= 9127 9113
= 9123 1
+ 3768 9045
+ 4090 9051
= 9131 1
+ 3433 9045
+ 3452 9051
= 9134 3479
spec 4097 112 4098
refl 9133
law 9137
subst 9135 9045 4387 9136 9138
+ 1 9051
= 9131 9140
refl 9130
law 9142
subst 9141 3768 3433 4099 9143
subst 9132 9133 9093 9139 9144
* 512 8
+ 4090 4096
= 9146 9147
* 519 8
* 519 5
+ 9150 6854
= 9149 9151
all 9152
spec 74 364 697
spec 9153 1 9154
spec 9148 112 9155
subst 9129 9130 9093 9145 9156
refl 9126
law 9158
subst 9128 9120 9093 9157 9159
+ 1 9123
= 9124 9161
= 9122 1
+ 59 4247
+ 69 4272
= 9165 6530
refl 9164
law 9167
subst 9166 59 64 5713 9168
spec 3620 1 3621
spec 72 112 9170
subst 9163 9164 9092 9169 9171
refl 9121
law 9173
subst 9162 9119 9092 9172 9174
subst 9125 9126 9094 9160 9175
* 9089 1
+ 70 4096
= 9177 9178
* 135 1
+ 238 59
= 9180 9181
all 9182
spec 80 5 697
spec 9183 364 9184
spec 9179 1100 9185
subst 9091 9121 9094 9176 9186
subst 9091 9094 9082 9118 9187
* 9087 113
* 9089 881
= 9190 9177
refl 9189
law 9192
subst 9191 113 1100 8645 9193
* 1 881
= 9084 9195
spec 3714 5 3715
refl 9083
law 9198
subst 9196 475 9087 9197 9199
subst 9086 9189 9088 9194 9200
subst 9086 9088 9082 9188 9201
subst 9085 9083 9082 9202 9199
+ 3433 4247
+ 64 9204
+ 4387 9205
+ 3452 4272
+ 4271 9207
+ 9096 9208
= 9209 1
+ 4387 9204
+ 64 9211
+ 9096 9207
+ 4271 9213
= 9214 4290
= 9213 1
+ 4387 4247
+ 3433 9217
+ 9096 4272
+ 3452 9219
= 9220 3479
+ 9096 1
+ 1 9096
= 9222 9223
spec 15 4387 697
spec 9224 4247 9225
refl 9218
law 9227
subst 9221 9217 9080 9226 9228
+ 9096 3479
+ 3452 9222
= 9230 9231
* 364 519
+ 9233 8
+ 9233 1
+ 5 9235
= 9234 9236
all 9237
spec 34 4387 697
spec 9238 3433 9239
spec 9232 4247 9240
subst 9216 9218 9081 9229 9241
refl 9212
law 9243
subst 9215 9211 9081 9242 9244
+ 9096 4290
+ 4271 9222
= 9246 9247
spec 9238 64 9239
spec 9248 9204 9249
subst 9210 9212 9082 9245 9250
* 475 1
+ 4247 9252
+ 4387 9253
+ 9096 9070
= 9255 9222
= 9070 1
+ 64 3433
+ 4247 9258
+ 4271 3452
+ 4272 9260
= 9261 1
+ 4247 3433
+ 64 9263
+ 4272 3452
+ 4271 9265
= 9266 4290
spec 6531 3433 6532
refl 9264
law 9269
subst 9267 9263 9204 9268 9270
+ 4272 4290
= 9272 9114
spec 6710 64 6711
spec 9273 3433 9274
subst 9262 9264 9205 9271 9275
= 9070 5653
= 9069 1
* 9087 1
* 9089 5
= 9280 1
+ 59 3768
+ 69 4090
= 9283 1
+ 64 3768
+ 4271 4090
= 9286 4290
refl 9285
law 9288
subst 9287 3768 3433 4099 9289
= 9283 4103
refl 9282
law 9292
subst 9291 59 64 5713 9293
subst 9284 9285 9258 9290 9294
spec 9179 1 9185
subst 9281 9282 9258 9295 9296
= 9069 64
refl 9252
law 9299
subst 9298 475 9087 9197 9300
subst 9278 9279 9258 9297 9301
refl 9253
law 9303
subst 9277 9252 9258 9302 9304
subst 9257 9259 9205 9276 9305
refl 9254
law 9307
subst 9256 9253 9205 9306 9308
+ 1 9070
= 9071 9310
+ 9045 9253
refl 9312
law 9313
subst 9311 9045 4387 9136 9314
subst 9079 9254 9206 9309 9315
subst 9079 9206 9082 9251 9316
subst 9079 9082 9083 9203 9317
subst 9073 113 17 9078 9318
subst 9063 475 127 9068 9319
mp 9059 9060 9320
intro 9321
mp 9056 697 9322
intro 9323
gen 9324
mp 116 697 9325
intro 9326
dne 9327
mp 9050 697 9328
intro 9329
gen 9330
mp 131 697 9331
intro 9332
dne 9333
intro 9334
intro 9335
gen 9336
gen 9337
gen 9338
gen 9339
mp 158 9044 9340
intro 9341
+ 364 112
+ 9343 1
= 9344 133
imp 9345 89
all 9346
imp 9347 89
+ 512 127
+ 9349 1
= 9350 9343
imp 9351 89
all 9352
imp 9353 89
+ 9343 8
= 9355 133
spec 9352 8 697
+ 9349 18
= 9358 1100
+ 3389 1
= 9358 9360
= 9358 1
+ 112 364
+ 5 9363
+ 1 9364
+ 475 113
+ 3389 881
= 1 9367
= 9367 1
+ 9087 1100
+ 9089 9009
= 9371 1
+ 1 9363
+ 5 9373
spec 32 9363 3878
+ 364 1100
+ 5 9376
+ 512 9009
+ 17 9378
= 9379 25
= 9378 1
+ 1 9343
+ 5 9349
= 9383 8
spec 3714 112 3715
refl 9382
law 9386
subst 9384 9343 9363 9385 9387
+ 512 8
+ 5 786
= 9389 9390
+ 519 8
+ 5 801
= 9392 9393
all 9394
spec 34 364 697
spec 9395 1 9396
spec 9391 112 9397
subst 9381 9382 9373 9388 9398
refl 9377
law 9400
subst 9380 9376 9373 9399 9401
+ 9089 1
+ 17 786
= 9403 9404
spec 3509 364 3510
spec 9405 1100 9406
subst 9372 9377 9374 9402 9407
subst 9372 9374 9365 9375 9408
+ 9087 113
+ 9089 881
= 9411 9403
refl 9410
law 9413
subst 9412 113 1100 8645 9414
+ 1 881
= 9367 9416
refl 9366
law 9418
subst 9417 475 9087 9197 9419
subst 9369 9410 9370 9415 9420
subst 9369 9370 9365 9409 9421
subst 9368 9366 9365 9422 9419
+ 9363 13
+ 127 512
+ 9425 3561
= 9426 1
+ 1 9087
+ 112 9428
+ 5 9089
+ 127 9430
= 9431 1
+ 112 9087
+ 1 9433
+ 127 9089
+ 5 9435
= 9436 8
+ 127 25
= 9438 8995
spec 4021 5 4022
spec 9439 364 9440
refl 9434
law 9442
subst 9437 9433 9364 9441 9443
spec 4031 9087 4032
subst 9432 9434 9365 9444 9445
+ 364 13
+ 112 9447
+ 512 3561
+ 127 9449
= 9450 128
= 9449 1
+ 1 475
+ 5 3389
= 9454 8
refl 9453
law 9456
subst 9455 475 9087 9197 9457
spec 9391 5 9397
subst 9452 9453 9428 9458 9459
refl 9448
law 9461
subst 9451 9447 9428 9460 9462
+ 9425 1
+ 127 786
= 9464 9465
+ 475 1
= 9467 4018
all 9468
spec 23 112 697
spec 9469 364 9470
spec 9466 13 9471
subst 9427 9448 9429 9463 9472
subst 9427 9429 9365 9446 9473
+ 9363 8
+ 9425 18
= 9476 9464
refl 9475
law 9478
subst 9477 8 13 3820 9479
+ 1 18
= 9358 9481
refl 9355
law 9483
subst 9482 9343 9363 9385 9484
subst 9362 9475 9424 9480 9485
subst 9362 9424 9365 9474 9486
subst 9362 9365 9366 9423 9487
subst 9361 113 17 9078 9488
subst 9359 475 127 9068 9489
mp 9356 9357 9490
intro 9491
mp 9354 697 9492
intro 9493
gen 9494
mp 116 697 9495
intro 9496
dne 9497
mp 9348 697 9498
intro 9499
gen 9500
mp 131 697 9501
intro 9502
dne 9503
intro 9504
intro 9505
gen 9506
gen 9507
gen 9508
gen 9509
mp 145 9342 9510
intro 9511
= 4029 17
spec 8401 8 697
+ 364 18
= 9515 1
= 9515 13
= 1 668
subst 9518 881 112 697 888
refl 112
law 9520
subst 5451 112 881 9519 9521
+ 1 9009
+ 668 5
= 1 9524
= 9524 1
+ 1097 5
= 9527 1
+ 5 2320
spec 32 127 3878
+ 17 475
= 9531 25
spec 3785 1 3786
refl 4030
law 9534
subst 9532 128 2320 9533 9535
+ 1097 1
+ 17 774
= 9537 9538
spec 3509 127 3510
spec 9539 1 9540
subst 9528 4030 9529 9536 9541
subst 9528 9529 9523 9530 9542
= 9524 13
spec 3785 5 3786
refl 4339
law 9546
subst 9544 881 9009 9545 9547
subst 9526 9018 9523 9543 9548
subst 9525 4339 9523 9549 9547
+ 127 13
+ 364 3561
= 9552 1
+ 5 668
= 9554 8
refl 9416
law 9556
subst 9555 881 9009 9545 9557
all 9391
spec 34 127 697
spec 9559 1 9560
spec 4020 5 9561
subst 9553 9416 9523 9558 9562
= 9515 774
refl 4029
law 9565
subst 9564 8 13 3820 9566
subst 9516 9551 9523 9563 9567
subst 9516 9523 4339 9550 9568
subst 9517 881 112 9522 9569
subst 9516 113 17 9078 9570
mp 9513 9514 9571
intro 9572
mp 8403 697 9573
intro 9574
gen 9575
mp 116 697 9576
intro 9577
dne 9578
mp 3043 697 9579
intro 9580
gen 9581
mp 116 697 9582
intro 9583
dne 9584
intro 9585
intro 9586
gen 9587
gen 9588
gen 9589
mp 126 9512 9590
intro 9591
= 6238 1
spec 106 0 697
= 6240 1
subst 9595 5 1 697 6244
mp 9593 9594 9596
intro 9597
intro 9598
gen 9599
gen 9600
mp 111 9592 9601
intro 9602
= 6265 193
spec 100 51 697
= 1 6
subst 9606 193 216 6284 8805
subst 6269 216 193 9607 6267
mp 9604 9605 9608
intro 9609
gen 9610
mp 103 9603 9611
intro 9612
spec 95 1 697
spec 3 1 697
mp 3 9614 9615
intro 9616
gen 9617
mp 98 9613 9618
intro 9619
= 6270 1
spec 90 0 697
mp 9621 9622 6274
intro 9623
gen 9624
mp 93 9620 9625
intro 9626
* 69 193
* 5 193
* 17 9629
= 9628 9630
imp 84 9631
all 9632
* 59 0
* 1 0
* 5 9635
= 9634 9636
ind 84
* 69 0
= 9639 1
* 5 0
* 17 0
= 9642 70
= 1 9641
mul0 1
law 9645
refl 9635
law 9647
subst 9644 9635 0 9646 9648
refl 9641
law 9650
subst 9643 0 9635 9649 9651
= 1 9642
mul0 5
law 9654
subst 9653 9641 0 9655 9651
subst 7802 9641 9636 9652 9656
mul0 59
law 9658
subst 9640 0 9636 9657 9659
mp 9637 9638 9660
* 348 6
= 9662 1
+ 82 69
* 348 5
+ 9665 348
= 9666 1
+ 83 69
+ 6961 348
= 9669 1
+ 59 5
* 17 9671
+ 69 17
* 112 9673
= 9674 238
* 17 6
= 1 9676
mulS 5 1
law 9678
refl 9629
law 9680
subst 9677 9629 9671 9679 9681
refl 9672
law 9683
subst 9675 9671 9629 9682 9684
= 1 9674
+ 69 1
* 112 9687
+ 6961 238
= 9688 9689
spec 4475 59 4476
spec 9690 5 9691
subst 9686 9672 9668 9692 9684
subst 9670 9672 9630 9685 9693
= 9666 6018
refl 9664
law 9696
subst 9695 82 83 697 9697
subst 9667 9668 9630 9694 9698
mulS 69 1
law 9700
subst 9663 9664 9630 9699 9701
intro 9702
gen 9703
mp 9633 9661 9704
gen 9705
gen 9706
mp 87 9627 9707
intro 9708
+ 112 17
* 9710 5
= 9711 1
* 1 18
* 5 9710
= 9714 1
+ 5621 64
+ 4247 4271
= 9717 1
+ 70 64
+ 148 4271
+ 148 1
= 9720 9721
spec 66 1 697
spec 65 5 9723
refl 9719
law 9725
subst 9722 64 59 9724 9726
+ 1 4271
= 9717 9728
spec 65 17 9723
refl 9716
law 9731
subst 9729 5621 70 9730 9732
subst 9718 9719 77 9727 9733
* 5 113
+ 4247 59
= 9735 9736
spec 73 17 3657
spec 9737 5 9738
subst 9715 9716 77 9734 9739
* 9710 1
* 1 9710
= 9741 9742
spec 66 18 697
spec 9743 1 9744
subst 9712 9713 77 9740 9745
gen 9746
gen 9747
gen 9748
mp 81 9709 9749
intro 9750
* 17 8829
* 17 193
+ 69 9753
= 9752 9754
imp 72 9755
all 9756
* 5 6270
+ 59 9641
= 9758 9759
ind 72
* 17 6238
= 9762 1
= 69 1
+ 59 0
+ 69 0
= 9766 9687
refl 9765
law 9768
subst 9767 0 9641 9656 9769
= 1 9766
add0 59
law 9772
subst 9771 9765 59 9773 9769
subst 9764 9765 9759 9770 9774
= 9762 70
refl 9758
law 9777
subst 9776 6270 1 6274 9778
subst 9763 59 9759 9775 9779
mp 9760 9761 9780
* 112 8843
= 9782 1
* 17 9
s 18
* 112 9785
= 9786 1
+ 68 17
* 112 18
+ 9789 112
= 9790 1
+ 71 17
+ 348 148
+ 9793 112
= 9794 1
+ 70 17
+ 69 9796
+ 148 112
+ 348 9798
+ 348 1
= 9799 9800
* 112 6
= 1 9802
mulS 17 1
law 9804
refl 9753
law 9806
subst 9803 9753 9796 9805 9807
refl 9797
law 9809
subst 9801 9796 9753 9808 9810
+ 9793 1
+ 348 9721
= 9812 9813
+ 4242 5
+ 9815 1
+ 4242 8
= 9816 9817
all 9818
spec 23 69 697
spec 9819 70 9820
spec 9814 17 9821
subst 9795 9797 9754 9811 9822
= 9790 1100
refl 9788
law 9825
subst 9824 68 71 697 9826
subst 9791 9792 9754 9823 9827
mulS 17 8
law 9829
subst 9787 9788 9754 9828 9830
= 9782 238
addS 5 1
law 9833
refl 9752
law 9835
subst 9832 8829 9 9834 9836
subst 9783 9784 9754 9831 9837
intro 9838
gen 9839
mp 9757 9781 9840
gen 9841
gen 9842
mp 75 9751 9843
intro 9844
= 9629 7828
imp 65 9846
all 9847
= 9635 48
ind 65
= 9641 1
* 0 5
= 1 9852
spec 49 1 697
refl 48
law 9855
subst 9853 48 0 9854 9856
subst 9851 0 48 9857 9646
mp 9849 9850 9858
= 9676 1
= 9673 1
+ 64 5
* 6 17
= 1 9863
spec 62 1 697
spec 61 5 9865
refl 7828
law 9867
subst 9864 7828 9862 9866 9868
= 9673 42
refl 9671
law 9871
subst 9870 59 64 697 9872
subst 9861 9862 7828 9869 9873
subst 9860 9671 7828 9874 9679
intro 9875
gen 9876
mp 9848 9859 9877
gen 9878
mp 67 9845 9879
intro 9880
* 6 193
+ 9629 193
= 9882 9883
imp 61 9884
all 9885
+ 9635 0
= 7952 9887
ind 61
= 7956 1
+ 9641 0
= 1 9891
add0 9635
law 9893
refl 9887
law 9895
subst 9892 9887 9635 9894 9896
subst 7802 9635 9887 9897 9649
subst 9890 0 9887 9898 7960
mp 9888 9889 9899
* 168 6
= 9901 1
+ 6495 168
= 9903 1
+ 60 6
+ 69 5
+ 9906 168
= 9907 1
+ 60 5
s 9909
+ 9906 17
s 9911
= 9912 1
+ 9671 1
s 9914
+ 9673 5
s 9916
= 9917 1
+ 9671 193
+ 9673 6
= 9920 8831
refl 9919
law 9922
subst 9921 9671 9629 9682 9923
= 1 9920
addS 9671 1
law 9926
subst 9925 9919 9915 9927 9923
subst 9918 9919 9883 9924 9928
= 9912 193
+ 9906 1
+ 9687 5
= 9931 9932
+ 445 1
+ 9800 5
= 9934 9935
all 9936
spec 29 59 697
spec 9937 1 9938
spec 9933 5 9939
refl 9910
law 9941
subst 9930 9909 9914 9940 9942
subst 9913 9915 9883 9929 9943
addS 60 5
law 9945
subst 9908 9910 9883 9944 9946
= 9903 8835
subst 9948 58 60 697 8084
subst 9904 9905 9883 9947 9949
mulS 6 1
law 9951
subst 9902 8082 9883 9950 9952
intro 9953
gen 9954
mp 9886 9900 9955
gen 9956
mp 63 9881 9957
intro 9958
* 51 193
= 9960 193
imp 56 9961
all 9962
* 51 0
= 9964 0
ind 56
mul0 51
law 9967
mp 9965 9966 9968
* 51 6
= 9970 1
+ 55 51
+ 4079 51
= 9973 1
+ 55 0
s 9975
+ 4079 0
s 9977
= 9978 1
s 55
s 4079
= 9981 193
refl 9980
law 9983
subst 9982 55 1 697 9984
= 9978 193
add0 55
law 9987
refl 9976
law 9989
subst 9986 9975 55 9988 9990
subst 9979 9980 193 9985 9991
addS 55 0
law 9993
subst 9974 9976 193 9992 9994
mulS 51 1
law 9996
subst 9971 9972 193 9995 9997
intro 9998
gen 9999
mp 9963 9969 10000
mp 57 9959 10001
intro 10002
= 3603 1
+ 9635 1
+ 9641 5
= 10006 1
= 10006 13
refl 10005
law 10009
subst 10008 9635 0 9646 10010
subst 10007 2 1 9615 10011
mulS 1 0
law 10013
subst 10004 10005 1 10012 10014
gen 10015
mp 54 10003 10016
intro 10017
* 0 193
= 10019 0
imp 49 10020
all 10021
* 0 0
= 10023 0
ind 49
mul0 0
law 10026
mp 10024 10025 10027
* 0 6
= 10029 1
+ 48 0
+ 9852 0
= 10032 1
add0 48
law 10034
subst 10033 48 0 697 10035
mulS 0 1
law 10037
subst 10030 10031 0 10036 10038
intro 10039
gen 10040
mp 10022 10028 10041
mp 50 10018 10042
intro 10043
= 113 25
imp 10045 2317
= 128 8
= 127 5
imp 10047 10048
all 10049
spec 40 17 697
spec 10050 5 10051
spec 10046 1 10052
= 135 1
= 8891 1
spec 14 5 6266
subst 10055 13 8 10056 697
subst 10054 42 8 10057 8927
mp 36 10053 10058
intro 10059
gen 10060
gen 10061
gen 10062
mp 47 10044 10063
intro 10064
+ 17 193
= 10066 8829
imp 10067 37
imp 38 10068
all 10069
= 6238 6270
imp 10071 104
ind 38
subst 9595 6270 1 6274 697
subst 1827 6238 1 10074 8848
intro 10075
mp 10072 10073 10076
= 8886 9
inj 25 8
law 10079
+ 112 6
= 10081 1
subst 10082 8829 9 9834 697
= 1 10081
addS 17 1
law 10085
refl 10066
law 10087
subst 10084 10066 8886 10086 10088
subst 8889 10066 9 10083 10089
mp 10078 10080 10090
mp 36 697 10091
intro 10092
intro 10093
gen 10094
mp 10070 10077 10095
gen 10096
gen 10097
mp 41 10065 10098
intro 10099
+ 112 18
= 10101 1
+ 9710 5
= 10103 1
+ 3561 1
+ 17 112
+ 10106 1
= 10107 4317
spec 3509 17 3510
spec 10108 1 10109
= 10103 13
spec 1101 5 1102
refl 19
law 10113
subst 10111 18 3561 10112 10114
subst 10104 10105 31 10110 10115
= 1 10103
+ 9710 1
= 10118 4316
spec 4341 5 4342
spec 10119 1 10120
subst 10117 19 20 10121 10114
subst 10102 19 31 10116 10122
gen 10123
gen 10124
gen 10125
mp 35 10100 10126
intro 10127
+ 17 13
+ 135 17
= 1 10130
spec 4341 1 4342
spec 3508 5 10132
refl 26
law 10134
subst 10131 26 10129 10133 10135
= 10101 113
refl 20
law 10138
subst 10137 8 13 3820 10139
subst 10102 10129 26 10136 10140
subst 10104 20 26 10141 10121
gen 10142
gen 10143
gen 10144
mp 30 10128 10145
intro 10146
+ 18 193
+ 17 8829
= 10148 10149
imp 21 10150
all 10151
+ 8 0
+ 5 6270
= 10153 10154
ind 21
+ 18 0
= 10157 1
= 18 25
= 1 6238
refl 6270
law 10161
subst 10160 6270 1 6274 10162
refl 8
law 10164
subst 10159 1 6270 10163 10165
add0 8
law 10167
subst 10158 8 10154 10166 10168
mp 10155 10156 10169
+ 9710 6
= 10171 1
s 19
s 10103
= 10174 1
s 20
s 10101
= 10177 1
+ 17 9
+ 112 9785
= 10180 113
= 1 8843
subst 10182 8829 9 9834 8859
refl 10179
law 10184
subst 10181 9 8829 10183 10185
= 1 10180
addS 17 8
law 10188
subst 10187 10179 10176 10189 10185
subst 10178 10179 10149 10186 10190
= 10174 193
refl 10173
law 10193
subst 10192 19 20 697 10194
subst 10175 10176 10149 10191 10195
addS 18 1
law 10197
subst 10172 10173 10149 10196 10198
intro 10199
gen 10200
mp 10152 10170 10201
gen 10202
gen 10203
mp 24 10147 10204
intro 10205
= 8829 6208
imp 14 10207
all 10208
= 6270 2
ind 14
+ 0 5
= 1 10212
refl 2
law 10214
subst 10213 2 1 9615 10215
subst 9593 1 2 10216 6274
mp 10210 10211 10217
= 9785 1
s 13
= 1 6211
spec 11 1 697
spec 10 5 10222
subst 10221 6208 10220 10223 6286
= 9785 193
refl 9
law 10226
subst 10225 8 13 697 10227
subst 10219 10220 6208 10224 10228
subst 8844 9 6208 10229 9834
intro 10230
gen 10231
mp 10209 10218 10232
gen 10233
mp 16 10206 10234
intro 10235
+ 6 193
s 8829
= 10237 10238
imp 10 10239
all 10240
+ 193 0
= 10242 6271
ind 10
+ 6 0
= 10245 1
subst 8780 1 6270 10163 8805
add0 193
law 10248
subst 10246 193 6271 10247 10249
mp 10243 10244 10250
+ 168 6
= 10252 1
s 7
s 6214
= 10255 1
s 9
s 9785
= 10258 193
refl 10257
law 10260
subst 10259 9 8829 10183 10261
= 10255 193
refl 10254
law 10264
subst 10263 7 9 697 10265
subst 10256 10257 10238 10262 10266
addS 6 1
law 10268
subst 10253 10254 10238 10267 10269
intro 10270
gen 10271
mp 10241 10251 10272
gen 10273
mp 12 10236 10274
intro 10275
+ 0 193
= 10277 193
imp 3 10278
all 10279
+ 0 0
= 10281 0
ind 3
add0 0
law 10284
mp 10282 10283 10285
+ 0 6
= 10287 1
s 2
s 10212
= 10290 193
refl 10289
law 10292
subst 10291 2 1 697 10293
addS 0 1
law 10295
subst 10288 10289 193 10294 10296
intro 10297
gen 10298
mp 10280 10286 10299
mp 4 10276 10300"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) :=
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
