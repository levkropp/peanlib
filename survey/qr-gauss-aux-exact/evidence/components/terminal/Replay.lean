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
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n5
v n3
+ 28 28
s 29
= 27 30
* 5 3
= 32 27
imp 33 7
all 34
imp 35 7
imp 36 7
* 1 11
s 38
= 4 39
imp 40 7
all 41
imp 42 7
v n2
* 3 39
+ 45 1
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
s 44
+ 54 3
v n8
= 55 56
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
* 54 28
s 63
= 62 64
imp 65 7
all 66
imp 67 7
v n4
* 3 64
+ 70 11
= 69 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 68 76
imp 77 7
v n9
* 11 79
s 80
+ 81 3
s 54
* 83 28
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 69 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 78 98
imp 60 99
all 100
all 101
s 27
+ 103 3
s 5
* 105 11
s 106
= 104 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 27
= 44 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 120 7
imp 102 121
imp 122 7
imp 123 7
imp 53 124
imp 125 7
imp 126 7
all 127
imp 128 7
imp 129 7
all 130
imp 131 7
+ 1 3
= 133 39
imp 134 7
all 135
imp 136 7
+ 45 0
= 44 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 137 143
imp 144 7
v n10
= 146 0
* 79 54
= 3 148
imp 147 149
v n11
= 133 151
imp 152 7
all 153
imp 154 7
= 62 151
imp 156 7
all 157
imp 158 7
* 151 3
+ 160 11
s 28
* 146 162
= 161 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 159 168
imp 169 7
imp 155 170
imp 171 7
imp 150 172
imp 173 7
s 79
+ 175 3
= 176 11
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
all 184
imp 185 7
s 61
+ 187 3
= 188 85
imp 189 7
all 190
imp 191 7
+ 90 61
= 69 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 192 198
imp 199 7
imp 186 200
imp 186 7
= 62 85
imp 203 7
all 204
imp 205 7
+ 90 11
= 69 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 206 212
imp 213 7
imp 202 214
imp 215 7
imp 201 216
imp 217 7
imp 78 218
imp 60 219
all 220
all 221
s 69
+ 223 3
= 224 107
imp 225 7
all 226
imp 227 7
+ 112 69
= 44 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 228 234
imp 235 7
imp 236 7
imp 222 237
imp 238 7
imp 239 7
imp 145 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
= 55 5
imp 249 7
all 250
imp 251 7
+ 56 56
* 11 253
s 254
+ 255 3
= 256 85
imp 257 7
all 258
imp 259 7
+ 90 254
= 69 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 260 266
imp 267 7
imp 78 268
imp 252 269
all 270
all 271
+ 162 3
* 223 11
s 274
= 273 275
imp 276 7
all 277
imp 278 7
* 3 275
+ 280 28
= 44 281
imp 282 7
all 283
imp 284 7
imp 285 7
imp 279 286
imp 287 7
imp 288 7
imp 272 289
imp 290 7
imp 291 7
imp 53 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
* 13 11
+ 69 301
* 13 3
+ 44 303
= 302 304
imp 305 7
all 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 300 311
imp 248 312
imp 132 313
imp 37 314
imp 31 315
imp 26 316
all 317
all 318
all 319
all 320
all 321
all 322
* 54 13
s 324
= 62 325
imp 326 7
all 327
imp 328 7
* 3 325
+ 330 11
= 56 331
imp 332 7
all 333
imp 334 7
imp 335 7
imp 329 336
imp 337 7
imp 338 78
imp 252 339
all 340
all 341
imp 342 7
imp 288 343
imp 344 7
imp 345 7
all 346
imp 347 7
imp 348 7
all 349
imp 350 7
all 351
all 352
all 353
all 354
= 4 28
imp 356 7
all 357
imp 358 7
= 12 69
imp 360 7
all 361
imp 362 7
= 3 28
imp 19 364
imp 363 365
all 366
imp 367 7
imp 359 368
imp 369 7
* 69 11
+ 27 371
* 69 3
+ 0 373
= 372 374
imp 375 7
all 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 381 7
= 2 0
= 11 0
imp 383 384
= 133 2
imp 386 7
all 387
imp 388 7
= 62 2
imp 390 7
all 391
imp 392 7
* 2 44
+ 394 3
= 395 28
imp 396 7
imp 393 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 389 402
imp 403 7
imp 385 404
imp 405 7
* 11 56
s 407
+ 408 3
= 409 85
imp 410 7
all 411
imp 412 7
+ 90 407
= 69 414
imp 415 7
all 416
imp 417 7
imp 418 7
imp 413 419
imp 420 7
imp 78 421
imp 252 422
all 423
all 424
imp 425 289
imp 426 7
imp 427 7
imp 53 428
imp 429 7
imp 430 7
all 431
imp 432 7
imp 433 7
all 434
imp 435 7
* 44 44
* 27 11
+ 437 438
* 27 3
+ 5 440
= 439 441
imp 442 7
all 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 448 7
all 449
imp 450 7
+ 44 371
+ 1 373
= 452 453
imp 454 7
all 455
imp 456 7
imp 457 7
all 458
imp 459 7
imp 451 460
imp 460 451
imp 462 7
imp 461 463
imp 464 7
imp 436 465
imp 406 466
imp 382 467
imp 370 468
all 469
all 470
all 471
all 472
= 4 69
imp 474 7
all 475
imp 476 7
= 12 27
imp 478 7
all 479
imp 480 7
= 3 69
imp 19 482
imp 481 483
all 484
imp 485 7
imp 477 486
imp 487 7
+ 5 438
+ 0 440
= 489 490
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
= 133 69
imp 499 7
all 500
imp 501 7
+ 1 44
= 503 28
imp 502 504
+ 69 3
= 506 1
imp 507 7
all 508
imp 509 7
= 44 0
imp 510 511
imp 512 7
imp 505 513
imp 514 7
= 395 69
imp 516 7
imp 393 517
imp 518 7
imp 519 7
all 520
imp 521 7
imp 389 522
imp 523 7
imp 385 524
imp 525 7
imp 252 99
all 527
all 528
imp 529 289
imp 530 7
imp 531 7
imp 53 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
+ 44 438
+ 69 440
= 541 542
imp 543 7
all 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
+ 1 440
= 541 551
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 550 558
imp 540 559
imp 526 560
imp 515 561
imp 498 562
imp 488 563
all 564
all 565
all 566
all 567
all 568
imp 569 7
imp 473 570
imp 571 7
imp 572 7
imp 355 573
imp 574 7
= 4 13
imp 576 7
all 577
imp 578 7
= 12 56
imp 580 7
all 581
imp 582 7
= 3 13
imp 19 584
imp 583 585
all 586
imp 587 7
imp 579 588
imp 589 7
= 69 0
imp 383 591
* 2 27
+ 593 3
= 594 13
imp 595 7
imp 393 596
imp 597 7
imp 598 7
all 599
imp 600 7
imp 389 601
imp 602 7
imp 592 603
imp 604 7
= 5 162
= 303 5
imp 607 7
all 608
imp 609 7
imp 610 7
= 55 79
imp 612 7
all 613
imp 614 7
* 11 146
s 616
+ 617 3
= 618 85
imp 619 7
all 620
imp 621 7
+ 90 616
= 69 623
imp 624 7
all 625
imp 626 7
imp 627 7
imp 622 628
imp 629 7
imp 78 630
imp 615 631
all 632
all 633
s 13
* 635 11
s 636
= 104 637
imp 638 7
all 639
imp 640 7
* 3 637
+ 642 27
= 44 643
imp 644 7
all 645
imp 646 7
imp 647 7
imp 641 648
imp 649 7
imp 650 7
imp 634 651
imp 652 7
imp 653 7
imp 53 654
imp 655 7
imp 656 7
all 657
imp 658 7
imp 659 7
all 660
imp 661 7
= 151 0
* 146 54
= 3 664
imp 663 665
v n12
= 133 667
imp 668 7
all 669
imp 670 7
= 62 667
imp 672 7
all 673
imp 674 7
* 667 3
+ 676 11
* 151 162
= 677 678
imp 679 7
all 680
imp 681 7
imp 682 7
imp 675 683
imp 684 7
imp 671 685
imp 686 7
imp 666 687
imp 688 7
s 146
+ 690 3
= 691 11
imp 692 7
all 693
imp 694 7
imp 695 7
imp 689 696
imp 697 7
imp 698 7
all 699
imp 700 7
imp 701 200
imp 701 7
imp 703 214
imp 704 7
imp 702 705
imp 706 7
imp 78 707
imp 615 708
all 709
all 710
= 224 637
imp 712 7
all 713
imp 714 7
+ 642 69
= 44 716
imp 717 7
all 718
imp 719 7
imp 720 7
imp 715 721
imp 722 7
imp 723 7
imp 711 724
imp 725 7
imp 726 7
imp 145 727
imp 728 7
imp 729 7
all 730
imp 731 7
imp 732 7
all 733
imp 734 7
* 56 11
+ 69 736
* 56 3
+ 44 738
= 737 739
imp 740 7
all 741
imp 742 7
imp 743 7
all 744
imp 745 7
imp 436 746
imp 735 747
imp 662 748
imp 611 749
imp 606 750
imp 605 751
imp 590 752
all 753
all 754
all 755
all 756
all 757
all 758
all 759
imp 760 7
imp 355 761
imp 762 7
imp 575 763
imp 323 764"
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
= 226 5
imp 227 89
all 228
imp 229 89
imp 230 207
all 231
= 226 6
imp 233 89
all 234
imp 235 89
all 236
s 122
= 7 238
imp 239 89
all 240
imp 241 89
* 238 1
+ 243 5
= 244 17
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
imp 251 89
all 252
imp 253 89
all 254
all 255
= 7 122
imp 257 89
all 258
imp 259 89
+ 69 1
= 261 122
imp 262 89
imp 260 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 230 271
all 272
all 273
= 17 0
= 1 122
imp 275 276
= 226 122
imp 278 89
all 279
imp 280 89
* 122 1
+ 282 5
= 283 137
imp 284 89
all 285
imp 286 89
imp 287 89
imp 260 288
imp 289 89
imp 281 290
imp 291 89
imp 277 292
imp 293 89
imp 265 294
all 295
all 296
all 297
all 298
= 5 0
= 1 17
imp 300 301
= 226 17
imp 303 89
all 304
imp 305 89
= 7 17
imp 307 89
all 308
imp 309 89
+ 70 5
= 311 122
imp 312 89
all 313
imp 314 89
imp 315 89
imp 310 316
imp 317 89
imp 306 318
imp 319 89
imp 302 320
imp 321 89
imp 322 89
all 323
imp 324 89
all 325
all 326
imp 210 310
all 328
all 329
s 137
+ 331 1
v n5
s 333
= 332 334
imp 335 89
all 336
imp 337 89
* 331 5
+ 339 122
= 340 333
* 331 1
+ 342 17
= 343 333
imp 344 214
imp 341 345
imp 338 346
all 347
all 348
all 349
all 350
all 351
all 352
+ 238 1
= 354 333
imp 355 89
all 356
imp 357 89
* 137 122
+ 359 17
= 360 333
imp 361 89
imp 358 362
imp 363 89
= 7 333
imp 365 89
all 366
imp 367 89
* 137 5
+ 369 1
= 370 333
imp 371 89
imp 368 372
imp 373 89
= 122 5
= 17 1
imp 376 89
imp 375 377
imp 378 89
imp 374 379
imp 364 380
all 381
all 382
all 383
all 384
all 385
all 386
imp 275 300
= 7 137
imp 389 89
all 390
imp 391 89
* 122 17
+ 393 1
= 394 137
imp 395 89
imp 392 396
imp 397 89
imp 398 89
all 399
imp 400 89
imp 281 401
imp 402 89
imp 388 403
imp 404 89
imp 294 265
imp 405 406
imp 281 407
all 408
all 409
all 410
all 411
imp 294 262
imp 405 413
all 414
all 415
all 416
all 417
imp 265 405
all 419
all 420
all 421
all 422
imp 300 201
imp 306 268
imp 425 89
imp 424 426
imp 427 89
imp 428 89
all 429
imp 430 89
all 431
all 432
imp 183 118
all 434
all 435
s 51
= 437 0
= 1 5
imp 438 439
= 226 437
imp 441 89
all 442
imp 443 89
= 7 437
imp 445 89
all 446
imp 447 89
* 437 1
+ 449 5
= 450 17
imp 451 89
all 452
imp 453 89
imp 454 89
imp 448 455
imp 456 89
imp 444 457
imp 458 89
imp 440 459
imp 460 89
= 1 51
imp 202 462
imp 461 463
all 464
all 465
+ 1 1
= 5 467
imp 468 89
all 469
imp 470 89
= 449 5
imp 472 89
all 473
imp 474 89
imp 471 475
imp 475 471
imp 477 89
imp 476 478
imp 479 89
all 480
= 8 0
imp 482 89
all 483
imp 484 89
imp 485 201
all 486
= 282 17
imp 488 89
all 489
imp 490 89
= 282 18
imp 492 89
all 493
imp 494 89
= 282 5
imp 496 89
all 497
imp 498 89
imp 495 499
imp 491 500
all 501
all 502
all 503
imp 495 491
imp 499 505
all 506
all 507
all 508
+ 17 158
+ 0 282
= 510 511
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
= 70 5
imp 519 89
all 520
imp 521 89
imp 518 522
all 523
all 524
+ 122 369
* 137 1
+ 17 527
= 526 528
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
+ 17 369
+ 122 527
= 536 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 535 544
all 545
all 546
all 547
+ 137 282
= 510 549
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 322 556
all 557
all 558
all 559
= 25 69
imp 561 89
all 562
imp 563 89
imp 230 564
all 565
all 566
imp 202 118
imp 522 568
all 569
all 570
+ 17 137
* 333 5
+ 572 573
+ 17 122
* 333 1
+ 575 576
= 574 577
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
+ 137 573
+ 122 576
= 585 586
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 584 593
all 594
all 595
all 596
all 597
imp 593 584
all 599
all 600
all 601
all 602
imp 522 518
all 604
all 605
+ 122 17
+ 607 527
= 526 608
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 499
imp 499 615
imp 617 89
imp 616 618
imp 619 89
all 620
all 621
all 622
+ 575 1
= 624 5
imp 625 89
all 626
imp 627 89
imp 196 628
imp 535 629
all 630
all 631
all 632
+ 5 122
= 179 634
imp 635 89
all 636
imp 637 89
imp 638 118
imp 535 639
all 640
all 641
all 642
= 179 122
imp 644 89
all 645
imp 646 89
imp 260 114
imp 647 648
imp 535 649
all 650
all 651
all 652
+ 122 573
+ 17 576
= 654 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
= 585 655
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 662 669
imp 593 670
all 671
all 672
all 673
all 674
+ 17 282
= 510 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
all 684
* 0 5
+ 122 686
+ 17 48
= 687 688
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 114
imp 114 695
imp 697 89
imp 696 698
imp 699 89
all 700
all 701
= 137 0
= 5 122
imp 703 704
= 226 333
imp 706 89
all 707
imp 708 89
= 179 333
imp 710 89
all 711
imp 712 89
+ 576 17
= 714 137
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 709 721
imp 722 89
imp 705 723
imp 724 89
imp 703 301
+ 576 5
= 727 122
imp 728 89
all 729
imp 730 89
imp 731 89
imp 368 732
imp 733 89
imp 709 734
imp 735 89
imp 726 736
imp 737 89
v n6
* 739 5
+ 333 740
* 739 1
+ 137 742
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 114
imp 114 750
imp 752 89
imp 751 753
imp 754 89
imp 738 755
imp 725 756
all 757
all 758
all 759
all 760
all 761
imp 275 704
+ 282 17
= 764 137
imp 765 89
all 766
imp 767 89
imp 768 89
imp 647 769
imp 770 89
imp 281 771
imp 772 89
imp 763 773
imp 774 89
imp 294 114
imp 775 776
all 777
all 778
all 779
all 780
= 311 0
imp 782 89
all 783
imp 784 89
imp 785 89
imp 310 786
imp 787 89
imp 306 788
imp 789 89
imp 424 790
imp 791 89
imp 792 201
all 793
all 794
= 70 122
imp 796 89
all 797
imp 798 89
imp 201 799
imp 799 201
imp 801 89
imp 800 802
imp 803 89
imp 322 804
all 805
all 806
all 807
+ 137 69
+ 122 70
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 300 276
= 311 137
imp 819 89
all 820
imp 821 89
imp 822 89
imp 310 823
imp 824 89
imp 306 825
imp 826 89
imp 818 827
imp 828 89
imp 829 301
all 830
imp 196 831
imp 817 832
all 833
all 834
all 835
imp 461 201
all 837
imp 471 838
imp 838 471
imp 840 89
imp 839 841
imp 842 89
all 843
imp 471 89
imp 461 462
all 846
imp 845 847
imp 847 845
imp 849 89
imp 848 850
imp 851 89
all 852
* 437 5
+ 854 51
= 449 855
imp 856 89
all 857
all 858
imp 858 89
imp 860 89
all 861
= 855 467
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
+ 449 51
= 5 869
imp 870 89
all 871
imp 872 89
imp 845 873
imp 873 845
imp 875 89
imp 874 876
imp 877 89
all 878
imp 475 89
imp 873 880
all 881
= 5 437
imp 883 89
imp 522 884
imp 873 885
all 886
all 887
* 0 0
+ 889 1
= 890 0
imp 891 89
all 892
imp 893 89
* 51 51
= 226 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
imp 196 89
imp 903 214
all 904
all 905
* 5 5
s 907
+ 908 1
* 6 6
= 909 910
imp 911 89
all 912
imp 913 89
all 914
+ 907 1
= 916 907
imp 917 89
all 918
imp 919 89
imp 914 89
imp 920 921
imp 922 89
all 923
= 916 17
imp 925 89
all 926
imp 927 89
= 179 910
imp 929 89
all 930
imp 931 89
imp 932 89
imp 928 933
imp 934 89
= 916 238
imp 936 89
all 937
imp 938 89
s 238
+ 940 1
= 941 910
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 935 951
all 952
all 953
imp 935 89
all 955
imp 956 89
all 957
= 5 51
imp 959 89
+ 437 1
= 961 5
imp 962 89
all 963
imp 964 89
= 59 17
imp 966 89
all 967
imp 968 89
imp 462 89
imp 970 439
imp 969 971
all 972
imp 973 89
imp 965 974
imp 975 89
imp 976 89
imp 197 977
imp 960 978
imp 522 979
all 980
all 981
= 961 17
imp 983 89
all 984
imp 985 89
imp 196 977
imp 986 987
imp 522 988
all 989
all 990
= 332 122
imp 992 89
all 993
imp 994 89
s 156
+ 996 1
= 997 158
imp 998 89
all 999
imp 1000 89
imp 118 1001
imp 306 1002
imp 995 1003
all 1004
all 1005
all 1006
all 1007
= 7 907
imp 1009 89
all 1010
imp 1011 89
imp 965 1012
all 1013
imp 935 310
imp 986 1015
all 1016
all 1017
all 1015
imp 965 1019
all 1020
imp 439 89
imp 1022 89
imp 970 1023
imp 1024 89
imp 1025 89
imp 969 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 977 1031
imp 965 1032
all 1033
= 48 5
imp 1035 89
all 1036
imp 1037 89
imp 1038 201
all 1039
imp 300 89
imp 202 1041
imp 522 1042
all 1043
all 1044
imp 310 89
imp 965 1046
imp 1047 89
imp 1048 89
imp 969 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 977 1054
imp 965 1055
all 1056
* 17 17
+ 1058 1
= 1059 122
imp 1060 89
all 1061
imp 1062 89
= 916 122
imp 1064 89
all 1065
imp 1066 89
= 354 910
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1073 89
imp 1074 118
imp 1063 1075
all 1076
all 1077
all 1078
all 1075
imp 969 89
imp 1080 1081
imp 965 1082
all 1083
imp 1084 89
imp 965 1085
imp 1086 89
imp 976 1087
imp 1087 976
imp 1089 89
imp 1088 1090
imp 1091 89
all 1092
= 59 122
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 214 1098
imp 965 1099
all 1100
imp 970 301
imp 1097 1102
all 1103
imp 1104 89
imp 986 1105
imp 1106 89
imp 1101 1107
imp 932 1108
imp 986 1109
all 1110
all 1111
= 961 437
imp 1113 89
all 1114
imp 1115 89
= 59 437
imp 1117 89
all 1118
imp 1119 89
= 1 437
imp 970 1121
imp 1120 1122
all 1123
imp 1124 89
imp 1116 1125
imp 1126 89
imp 1121 89
imp 847 1128
imp 1128 847
imp 1130 89
imp 1129 1131
imp 1132 89
imp 976 1133
all 1134
imp 438 201
+ 854 1
= 1137 17
imp 1138 89
imp 448 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 444 1144
imp 1145 89
imp 1136 1146
imp 1147 89
s 467
= 5 1149
imp 1148 1150
imp 884 1151
imp 1107 1152
all 1153
all 1154
= 179 238
imp 1156 89
all 1157
imp 1158 89
+ 243 17
= 1160 137
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
= 244 137
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 242 1172
imp 1173 89
imp 1174 114
imp 1167 1175
all 1176
all 1177
all 1178
all 1179
* 178 122
s 1181
= 7 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 5
= 137 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
* 1182 1
+ 1196 5
= 1197 137
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1186 1202
imp 1203 89
imp 1195 1204
all 1205
all 1206
all 1207
all 1208
* 238 137
s 1210
= 179 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 17
= 333 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
= 7 1211
imp 1225 89
all 1226
imp 1227 89
+ 1216 5
= 333 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 114
imp 1224 1237
all 1238
all 1239
all 1240
all 1241
all 1242
* 51 5
s 1244
= 961 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 51
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
= 179 0
imp 1259 89
all 1260
imp 1261 89
* 5 739
s 1263
+ 1264 1
s 178
* 1266 122
s 1267
= 1265 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 1263
= 137 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
imp 1195 1281
imp 1262 1282
all 1283
all 1284
= 354 1245
imp 1286 89
all 1287
imp 1288 89
+ 1250 122
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 89
imp 1285 1298
imp 1299 89
imp 1300 89
imp 1258 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 462
all 1310
all 1311
imp 1204 1195
all 1313
all 1314
all 1315
all 1316
imp 1195 89
all 1318
imp 1319 89
all 1320
all 1321
all 1322
s 739
= 179 1324
imp 1325 89
all 1326
imp 1327 89
v n7
* 5 1329
s 1330
+ 1331 1
= 1332 1268
imp 1333 89
all 1334
imp 1335 89
+ 1273 1330
= 137 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1195 1344
imp 1328 1345
all 1346
all 1347
s 331
* 1349 5
s 1350
= 354 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 122
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
imp 1364 89
imp 1348 1365
imp 1366 89
imp 1367 89
imp 1258 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
= 179 1329
imp 1377 89
all 1378
imp 1379 89
v n8
* 5 1381
s 1382
+ 1383 1
= 1384 1268
imp 1385 89
all 1386
imp 1387 89
+ 1273 1382
= 137 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 1195 1396
imp 1380 1397
all 1398
all 1399
* 334 5
s 1401
= 354 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 122
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
imp 1400 1416
imp 1417 89
imp 1418 89
imp 1258 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
* 1 122
= 5 1428
imp 1429 89
imp 1427 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1376 1435
all 1436
all 1437
all 1438
= 332 1402
imp 1440 89
all 1441
imp 1442 89
+ 1407 137
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 1400 1452
imp 1453 89
imp 1454 89
imp 1258 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1427 114
imp 1463 1464
all 1465
all 1466
all 1467
all 1468
* 5 333
s 1470
+ 1471 1
= 1472 1268
imp 1473 89
all 1474
imp 1475 89
+ 1273 1470
= 137 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1195 1484
imp 1262 1485
all 1486
all 1487
imp 1258 89
imp 1488 1489
imp 1490 89
imp 1491 89
imp 1258 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
all 1500
= 226 69
imp 1502 89
all 1503
imp 1504 89
imp 230 1505
imp 306 1506
all 1507
all 1508
= 282 69
imp 1510 89
all 1511
imp 1512 89
imp 491 1513
all 1514
all 1515
all 1516
= 8 122
imp 1518 89
all 1519
imp 1520 89
imp 1521 969
imp 230 1522
all 1523
imp 131 89
imp 1524 1525
imp 1526 89
imp 1527 89
imp 230 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
all 1533
all 1534
* 5 907
s 1536
= 58 1537
imp 1538 89
all 1539
imp 1540 89
imp 230 1541
all 1542
* 393 59
* 158 70
= 1544 1545
all 1546
all 1547
all 1548
all 1549
= 226 137
imp 1551 89
all 1552
imp 1553 89
= 8 137
imp 1555 89
all 1556
imp 1557 89
= 59 333
imp 1559 89
all 1560
imp 1561 89
imp 1558 1562
imp 230 1563
all 1564
= 25 122
imp 1566 89
all 1567
imp 1568 89
* 178 333
s 1570
* 1571 5
* 238 333
s 1573
* 1574 1
s 1575
= 1572 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 310 1583
imp 1569 1584
imp 1565 1585
imp 1554 1586
all 1587
all 1588
all 1589
all 1590
s 70
* 5 1592
+ 1593 1
* 17 1594
s 1595
s 69
* 1597 1592
= 1596 1598
all 1599
all 1600
all 1601
imp 214 1097
imp 230 1603
all 1604
* 6 137
s 1606
* 1607 1
* 1211 17
s 1609
= 1608 1610
imp 1611 89
all 1612
imp 1613 89
imp 260 1614
all 1615
imp 1616 89
all 1617
imp 1618 89
imp 1605 1619
imp 306 1620
all 1621
all 1622
s 243
+ 393 5
* 1624 1625
+ 17 1626
* 1 1625
+ 1628 17
* 1629 238
+ 1630 5
= 1627 1631
all 1632
all 1633
all 1634
all 1635
* 1211 1
= 1637 5
imp 1638 89
all 1639
imp 1640 89
+ 333 5
= 1642 1217
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1215 1647
imp 1648 89
imp 1641 1649
imp 1224 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 59 137
imp 1657 89
all 1658
imp 1659 89
imp 1521 1660
imp 230 1661
all 1662
= 5 1217
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1215 1668
imp 1669 89
* 178 739
s 1671
= 7 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 5
= 1329 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
= 122 1678
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1676 1690
imp 1691 89
imp 1685 1692
imp 713 1693
all 1694
all 1695
imp 1696 89
imp 1670 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1521 1702
imp 1663 1703
imp 281 1704
all 1705
all 1706
all 1707
all 1708
imp 1195 1558
all 1710
all 1711
all 1712
all 1713
= 138 5
imp 1715 89
all 1716
imp 1717 89
* 178 137
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 122 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1685 1733
imp 713 1734
all 1735
all 1736
imp 1737 89
all 1738
imp 1739 89
imp 1718 1740
imp 1524 1741
imp 230 1742
all 1743
all 1744
all 1745
all 1746
s 339
= 354 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 122
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
= 179 739
imp 1762 89
all 1763
imp 1764 89
* 178 1329
s 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 5
= 1381 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 1195
imp 1765 1781
all 1782
all 1783
imp 1784 89
imp 1761 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
all 1793
all 1794
all 1795
all 1796
* 178 1381
s 1798
= 7 1799
imp 1800 89
all 1801
imp 1802 89
v n9
* 1 1799
+ 1805 5
= 1804 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1803 1811
imp 1812 89
imp 1813 1685
imp 713 1814
all 1815
all 1816
= 333 1726
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1724 1822
imp 1823 89
imp 1824 1685
imp 647 1825
imp 1817 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 1765 1345
all 1835
all 1836
imp 1761 89
imp 1837 1838
imp 1839 89
imp 1840 89
imp 1258 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
* 122 333
s 1850
+ 1851 1
= 1852 1351
imp 1853 89
all 1854
imp 1855 89
+ 1356 1850
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1348 1865
imp 1866 89
imp 1867 89
imp 1258 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1849 1876
all 1877
all 1878
all 1879
* 5 51
s 1881
+ 1882 1
= 1883 1268
imp 1884 89
all 1885
imp 1886 89
+ 1273 1881
= 137 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1195 1895
imp 713 1896
all 1897
all 1898
* 238 5
s 1900
= 961 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 51
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 89
imp 1899 1915
imp 1916 89
imp 1917 89
imp 1258 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
all 1926
imp 275 201
+ 158 1
= 1929 137
imp 1930 89
imp 392 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 281 1936
imp 1937 89
imp 1928 1938
imp 1939 89
imp 1940 114
imp 405 1941
all 1942
all 1943
all 1944
all 1945
= 179 51
imp 1947 89
all 1948
imp 1949 89
imp 1950 1485
all 1951
all 1952
s 854
= 354 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 122
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 89
imp 1953 1968
imp 1969 89
imp 1970 89
imp 1258 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
all 1979
= 961 739
imp 1981 89
all 1982
imp 1983 89
= 59 1329
imp 1985 89
all 1986
imp 1987 89
= 1 739
imp 970 1989
imp 1988 1990
all 1991
imp 1992 89
imp 1984 1993
imp 1994 89
+ 122 122
s 1996
= 333 1997
= 742 333
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
= 179 1381
imp 2004 89
all 2005
imp 2006 89
* 5 1804
s 2008
+ 2009 1
= 2010 1268
imp 2011 89
all 2012
imp 2013 89
+ 1273 2008
= 137 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 1195 2022
imp 2007 2023
all 2024
all 2025
+ 334 1
* 1324 5
s 2028
= 2027 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 333
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2026 2043
imp 2044 89
imp 2045 89
imp 1258 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
= 226 1245
imp 2055 89
all 2056
imp 2057 89
+ 1250 0
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
v n10
= 2067 0
* 1804 178
= 1 2069
imp 2068 2070
v n11
= 226 2072
imp 2073 89
all 2074
imp 2075 89
= 7 2072
imp 2077 89
all 2078
imp 2079 89
* 2072 1
+ 2081 5
* 2067 238
= 2082 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2080 2088
imp 2089 89
imp 2076 2090
imp 2091 89
imp 2071 2092
imp 2093 89
s 1804
+ 2095 1
= 2096 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
s 6
+ 2107 1
= 2108 1268
imp 2109 89
all 2110
imp 2111 89
+ 1273 6
= 137 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2106 2120
imp 2106 89
= 7 1268
imp 2123 89
all 2124
imp 2125 89
+ 1273 5
= 137 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2122 2134
imp 2135 89
imp 2121 2136
imp 2137 89
imp 1195 2138
imp 2007 2139
all 2140
all 2141
= 332 2029
imp 2143 89
all 2144
imp 2145 89
+ 2034 137
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 2142 2155
imp 2156 89
imp 2157 89
imp 2066 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
+ 1381 1381
* 5 2167
s 2168
+ 2169 1
= 2170 1268
imp 2171 89
all 2172
imp 2173 89
+ 1273 2168
= 137 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
imp 1195 2182
imp 1765 2183
all 2184
all 2185
imp 2186 1838
imp 2187 89
imp 2188 89
imp 1258 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
* 1329 5
+ 137 2198
* 1329 1
+ 17 2200
= 2199 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2197 2208
imp 2166 2209
imp 2054 2210
imp 2003 2211
imp 1998 2212
imp 1995 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
= 961 1329
imp 2221 89
all 2222
imp 2223 89
= 59 1381
imp 2225 89
all 2226
imp 2227 89
= 1 1329
imp 970 2229
imp 2228 2230
all 2231
imp 2232 89
imp 2224 2233
imp 2234 89
imp 438 703
* 437 333
+ 2237 1
= 2238 1329
imp 2239 89
imp 448 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 444 2245
imp 2246 89
imp 2236 2247
imp 2248 89
= 739 238
= 2200 739
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
= 179 1804
imp 2256 89
all 2257
imp 2258 89
* 5 2067
s 2260
+ 2261 1
= 2262 1268
imp 2263 89
all 2264
imp 2265 89
+ 1273 2260
= 137 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 1195 2274
imp 2259 2275
all 2276
all 2277
s 1329
* 2279 5
s 2280
= 2027 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 333
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2278 2295
imp 2296 89
imp 2297 89
imp 1258 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 2072 0
* 2067 178
= 1 2308
imp 2307 2309
v n12
= 226 2311
imp 2312 89
all 2313
imp 2314 89
= 7 2311
imp 2316 89
all 2317
imp 2318 89
* 2311 1
+ 2320 5
* 2072 238
= 2321 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2319 2327
imp 2328 89
imp 2315 2329
imp 2330 89
imp 2310 2331
imp 2332 89
s 2067
+ 2334 1
= 2335 5
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 2120
imp 2345 89
imp 2347 2134
imp 2348 89
imp 2346 2349
imp 2350 89
imp 1195 2351
imp 2259 2352
all 2353
all 2354
= 332 2281
imp 2356 89
all 2357
imp 2358 89
+ 2286 137
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 2367 89
imp 2355 2368
imp 2369 89
imp 2370 89
imp 2066 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1765 1397
all 2380
all 2381
imp 2382 1838
imp 2383 89
imp 2384 89
imp 1258 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
* 1381 5
+ 137 2394
* 1381 1
+ 17 2396
= 2395 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2393 2404
imp 2379 2405
imp 2306 2406
imp 2255 2407
imp 2250 2408
imp 2249 2409
imp 2235 2410
imp 2220 2411
all 2412
all 2413
all 2414
all 2415
all 2416
all 2417
all 2418
all 2411
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
hyp
= 961 122
imp 2428 89
all 2429
imp 2430 89
imp 970 276
imp 1660 2432
all 2433
imp 2434 89
imp 2431 2435
imp 2436 89
+ 333 369
+ 0 527
= 2438 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 438 300
* 437 17
+ 2449 1
= 2450 122
imp 2451 89
imp 448 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 444 2457
imp 2458 89
imp 2448 2459
imp 2460 89
+ 1058 573
+ 739 576
= 2462 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
+ 51 527
= 536 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2473 2481
imp 2481 2473
imp 2483 89
imp 2482 2484
imp 2485 89
imp 2393 2486
imp 2461 2487
imp 2447 2488
imp 2437 2489
all 2490
all 2491
all 2492
all 2493
= 961 137
imp 2495 89
all 2496
imp 2497 89
= 1 137
imp 970 2499
imp 1562 2500
all 2501
imp 2502 89
imp 2498 2503
imp 2504 89
+ 739 573
+ 0 576
= 2506 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
+ 51 17
= 2516 122
imp 1554 2517
= 138 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 275
imp 2523 89
imp 2518 2524
imp 2525 89
= 2450 137
imp 2527 89
imp 448 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 444 2533
imp 2534 89
imp 2448 2535
imp 2536 89
imp 1765 2023
all 2538
all 2539
imp 2540 1838
imp 2541 89
imp 2542 89
imp 1258 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
+ 17 573
+ 137 576
= 2552 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
+ 51 576
= 2552 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2561 2569
imp 2551 2570
imp 2537 2571
imp 2526 2572
imp 2515 2573
imp 2505 2574
all 2575
all 2576
all 2577
all 2578
all 2579
imp 2580 89
imp 2494 2581
imp 2582 89
imp 2583 89
imp 1797 2584
mp 1797 2427 2427
intro 2586
intro 2587
mp 2585 2427 2588
intro 2589
dne 2590
mp 1797 2427 2591
= 961 1381
imp 2593 89
all 2594
imp 2595 89
= 59 1804
imp 2597 89
all 2598
imp 2599 89
= 1 1381
imp 970 2601
imp 2600 2602
all 2603
imp 2604 89
imp 2596 2605
imp 2606 89
= 333 0
imp 438 2608
* 437 739
+ 2610 1
= 2611 1381
imp 2612 89
imp 448 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 444 2618
imp 2619 89
imp 2609 2620
imp 2621 89
= 1329 331
= 2396 1329
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
= 179 2067
imp 2629 89
all 2630
imp 2631 89
* 5 2072
s 2633
+ 2634 1
= 2635 1268
imp 2636 89
all 2637
imp 2638 89
+ 1273 2633
= 137 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 1195 2647
imp 2632 2648
all 2649
all 2650
+ 1324 1
s 1381
* 2653 5
s 2654
= 2652 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 739
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 2651 2669
imp 2670 89
imp 2671 89
imp 1258 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
= 2311 0
* 2072 178
= 1 2682
imp 2681 2683
v n13
= 226 2685
imp 2686 89
all 2687
imp 2688 89
= 7 2685
imp 2690 89
all 2691
imp 2692 89
* 2685 1
+ 2694 5
* 2311 238
= 2695 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2693 2701
imp 2702 89
imp 2689 2703
imp 2704 89
imp 2684 2705
imp 2706 89
s 2072
+ 2708 1
= 2709 5
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 2120
imp 2719 89
imp 2721 2134
imp 2722 89
imp 2720 2723
imp 2724 89
imp 1195 2725
imp 2632 2726
all 2727
all 2728
= 2027 2655
imp 2730 89
all 2731
imp 2732 89
+ 2660 333
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 89
imp 2729 2742
imp 2743 89
imp 2744 89
imp 2066 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 1380 2023
all 2754
all 2755
imp 2756 1416
imp 2757 89
imp 2758 89
imp 1258 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
* 1804 5
+ 333 2768
* 1804 1
+ 17 2770
= 2769 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2767 2778
imp 2753 2779
imp 2680 2780
imp 2628 2781
imp 2623 2782
imp 2622 2783
imp 2607 2784
imp 2220 2785
= 961 1804
imp 2787 89
all 2788
imp 2789 89
= 59 2067
imp 2791 89
all 2792
imp 2793 89
= 1 1804
imp 970 2795
imp 2794 2796
all 2797
imp 2798 89
imp 2790 2799
imp 2800 89
= 739 0
imp 438 2802
* 437 1329
+ 2804 1
= 2805 1804
imp 2806 89
imp 448 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 444 2812
imp 2813 89
imp 2803 2814
imp 2815 89
= 1381 334
= 2770 1381
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
= 179 2072
imp 2823 89
all 2824
imp 2825 89
* 5 2311
s 2827
+ 2828 1
= 2829 1268
imp 2830 89
all 2831
imp 2832 89
+ 1273 2827
= 137 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 1195 2841
imp 2826 2842
all 2843
all 2844
+ 2279 1
* 2095 5
s 2847
= 2846 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 1329
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2845 2862
imp 2863 89
imp 2864 89
imp 1258 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 2685 0
* 2311 178
= 1 2875
imp 2874 2876
v n14
= 226 2878
imp 2879 89
all 2880
imp 2881 89
= 7 2878
imp 2883 89
all 2884
imp 2885 89
* 2878 1
+ 2887 5
* 2685 238
= 2888 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2886 2894
imp 2895 89
imp 2882 2896
imp 2897 89
imp 2877 2898
imp 2899 89
s 2311
+ 2901 1
= 2902 5
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 2120
imp 2912 89
imp 2914 2134
imp 2915 89
imp 2913 2916
imp 2917 89
imp 1195 2918
imp 2826 2919
all 2920
all 2921
= 332 2848
imp 2923 89
all 2924
imp 2925 89
+ 2853 137
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2922 2935
imp 2936 89
imp 2937 89
imp 2066 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 1765 2275
all 2947
all 2948
imp 2949 1838
imp 2950 89
imp 2951 89
imp 1258 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 2067 5
+ 739 2961
* 2067 1
+ 17 2963
= 2962 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2960 2971
imp 2946 2972
imp 2873 2973
imp 2822 2974
imp 2817 2975
imp 2816 2976
imp 2801 2977
imp 2220 2978
all 2979
= 961 2067
imp 2981 89
all 2982
imp 2983 89
= 59 2072
imp 2985 89
all 2986
imp 2987 89
= 1 2067
imp 970 2989
imp 2988 2990
all 2991
imp 2992 89
imp 2984 2993
imp 2994 89
= 1329 0
imp 438 2996
* 437 1381
+ 2998 1
= 2999 2067
imp 3000 89
imp 448 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 444 3006
imp 3007 89
imp 2997 3008
imp 3009 89
= 1804 1324
= 2963 1804
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
= 179 2311
imp 3017 89
all 3018
imp 3019 89
* 5 2685
s 3021
+ 3022 1
= 3023 1268
imp 3024 89
all 3025
imp 3026 89
+ 1273 3021
= 137 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 1195 3035
imp 3020 3036
all 3037
all 3038
* 2334 5
s 3040
= 2027 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 333
= 17 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3054 89
imp 3039 3055
imp 3056 89
imp 3057 89
imp 1258 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 2878 0
* 2685 178
= 1 3068
imp 3067 3069
v n15
= 226 3071
imp 3072 89
all 3073
imp 3074 89
= 7 3071
imp 3076 89
all 3077
imp 3078 89
* 3071 1
+ 3080 5
* 2878 238
= 3081 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3079 3087
imp 3088 89
imp 3075 3089
imp 3090 89
imp 3070 3091
imp 3092 89
s 2685
+ 3094 1
= 3095 5
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 2120
imp 3105 89
imp 3107 2134
imp 3108 89
imp 3106 3109
imp 3110 89
imp 1195 3111
imp 3020 3112
all 3113
all 3114
= 332 3041
imp 3116 89
all 3117
imp 3118 89
+ 3046 137
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 3115 3128
imp 3129 89
imp 3130 89
imp 2066 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 1765 2648
all 3140
all 3141
imp 3142 1838
imp 3143 89
imp 3144 89
imp 1258 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
* 2072 5
+ 137 3154
+ 17 2081
= 3155 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3153 3163
imp 3139 3164
imp 3066 3165
imp 3016 3166
imp 3011 3167
imp 3010 3168
imp 2995 3169
imp 2220 3170
all 3171
all 3172
= 961 2072
imp 3174 89
all 3175
imp 3176 89
= 59 2311
imp 3178 89
all 3179
imp 3180 89
= 1 2072
imp 970 3182
imp 3181 3183
all 3184
imp 3185 89
imp 3177 3186
imp 3187 89
= 1381 0
imp 438 3189
* 437 1804
+ 3191 1
= 3192 2072
imp 3193 89
imp 448 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 444 3199
imp 3200 89
imp 3190 3201
imp 3202 89
= 2067 238
= 2081 2067
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
= 179 2685
imp 3210 89
all 3211
imp 3212 89
* 5 2878
s 3214
+ 3215 1
= 3216 1268
imp 3217 89
all 3218
imp 3219 89
+ 1273 3214
= 137 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 1195 3228
imp 3213 3229
all 3230
all 3231
* 2708 5
s 3233
= 2027 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 333
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3232 3248
imp 3249 89
imp 3250 89
imp 1258 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 3071 0
* 2878 178
= 1 3261
imp 3260 3262
v n16
= 226 3264
imp 3265 89
all 3266
imp 3267 89
= 7 3264
imp 3269 89
all 3270
imp 3271 89
* 3264 1
+ 3273 5
* 3071 238
= 3274 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3272 3280
imp 3281 89
imp 3268 3282
imp 3283 89
imp 3263 3284
imp 3285 89
s 2878
+ 3287 1
= 3288 5
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 2120
imp 3298 89
imp 3300 2134
imp 3301 89
imp 3299 3302
imp 3303 89
imp 1195 3304
imp 3213 3305
all 3306
all 3307
= 332 3234
imp 3309 89
all 3310
imp 3311 89
+ 3239 137
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
imp 3320 89
imp 3308 3321
imp 3322 89
imp 3323 89
imp 2066 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
* 2311 5
+ 137 3333
+ 17 2320
= 3334 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 2393 3342
imp 3332 3343
imp 3259 3344
imp 3209 3345
imp 3204 3346
imp 3203 3347
imp 3188 3348
imp 2220 3349
all 3350
all 3351
all 3352
= 961 2311
imp 3354 89
all 3355
imp 3356 89
= 59 2685
imp 3358 89
all 3359
imp 3360 89
= 1 2311
imp 970 3362
imp 3361 3363
all 3364
imp 3365 89
imp 3357 3366
imp 3367 89
= 2238 2311
imp 3369 89
imp 448 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 444 3375
imp 3376 89
imp 2236 3377
imp 3378 89
= 2072 238
= 2320 2072
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
* 5 3071
s 3386
+ 3387 1
= 3388 1268
imp 3389 89
all 3390
imp 3391 89
+ 1273 3386
= 137 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 1195 3400
imp 2259 3401
all 3402
all 3403
imp 3404 2295
imp 3405 89
imp 3406 89
imp 1258 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 3264 0
* 3071 178
= 1 3417
imp 3416 3418
v n17
= 226 3420
imp 3421 89
all 3422
imp 3423 89
= 7 3420
imp 3425 89
all 3426
imp 3427 89
* 3420 1
+ 3429 5
* 3264 238
= 3430 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3428 3436
imp 3437 89
imp 3424 3438
imp 3439 89
imp 3419 3440
imp 3441 89
imp 3442 2340
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 2120
imp 3447 89
imp 3449 2134
imp 3450 89
imp 3448 3451
imp 3452 89
imp 1195 3453
imp 2259 3454
all 3455
all 3456
imp 3457 2368
imp 3458 89
imp 3459 89
imp 2066 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
* 2685 5
+ 137 3469
+ 17 2694
= 3470 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 2393 3478
imp 3468 3479
imp 3415 3480
imp 3385 3481
imp 3380 3482
imp 3379 3483
imp 3368 3484
imp 2220 3485
all 3486
all 3487
all 3488
all 3489
= 961 2685
imp 3491 89
all 3492
imp 3493 89
= 59 2878
imp 3495 89
all 3496
imp 3497 89
= 1 2685
imp 970 3499
imp 3498 3500
all 3501
imp 3502 89
imp 3494 3503
imp 3504 89
= 2238 2685
imp 3506 89
imp 448 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 444 3512
imp 3513 89
imp 2236 3514
imp 3515 89
= 2311 238
= 2694 739
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
= 3420 0
imp 3523 2309
v n18
= 226 3525
imp 3526 89
all 3527
imp 3528 89
= 7 3525
imp 3530 89
all 3531
imp 3532 89
* 3525 1
+ 3534 5
= 3535 2322
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3529 3542
imp 3543 89
imp 3524 3544
imp 3545 89
imp 3546 2340
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 2120
imp 3551 89
imp 3553 2134
imp 3554 89
imp 3552 3555
imp 3556 89
imp 1195 3557
imp 2259 3558
all 3559
all 3560
imp 3561 2368
imp 3562 89
imp 3563 89
imp 2066 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
* 2878 5
+ 137 3573
+ 17 2887
= 3574 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 2393 3582
imp 3572 3583
imp 2306 3584
imp 3522 3585
imp 3517 3586
imp 3516 3587
imp 3505 3588
imp 2220 3589
all 3590
all 3591
all 3592
all 3593
all 3594
spec 2418 739 2427
spec 3595 333 3596
spec 3490 137 3597
spec 3353 122 3598
spec 3173 17 3599
spec 2980 5 3600
spec 2786 1 3601
mp 2220 3602 2427
mp 2235 3603 2427
mp 2249 3604 2427
mp 2250 3605 2427
mp 2255 3606 2427
mp 2306 3607 2427
mp 2379 3608 2427
mp 2393 3609 2427
intro 3610
intro 3611
intro 3612
intro 3613
intro 3614
intro 3615
intro 3616
gen 3617
gen 3618
gen 3619
gen 3620
gen 3621
gen 3622
gen 3623
mp 2426 2592 3624
intro 3625
intro 3626
intro 3627
intro 3628
= 739 437
imp 3630 89
+ 1804 1804
* 5 3632
s 3633
+ 3634 1
= 3635 1268
imp 3636 89
all 3637
imp 3638 89
+ 1273 3633
= 137 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 1195 3647
imp 1765 3648
all 3649
all 3650
imp 3651 1838
imp 3652 89
imp 3653 89
imp 1258 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
+ 137 137
s 3663
= 739 3664
+ 333 333
s 3666
= 1329 3667
+ 2067 2067
* 5 3669
s 3670
+ 3671 1
= 3672 1268
imp 3673 89
all 3674
imp 3675 89
+ 1273 3670
= 137 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3676 3682
imp 3683 89
imp 1195 3684
imp 1380 3685
all 3686
all 3687
imp 3688 1416
imp 3689 89
imp 3690 89
imp 1258 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 2778
imp 2753 3700
imp 2680 3701
imp 2628 3702
imp 3668 3703
imp 2607 3704
+ 739 739
s 3706
= 1381 3707
+ 2072 2072
* 5 3709
s 3710
+ 3711 1
= 3712 1268
imp 3713 89
all 3714
imp 3715 89
+ 1273 3710
= 137 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 1195 3724
imp 1765 3725
all 3726
all 3727
imp 3728 1838
imp 3729 89
imp 3730 89
imp 1258 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 2971
imp 2946 3740
imp 2873 3741
imp 2822 3742
imp 3708 3743
imp 2801 3744
all 3745
+ 1329 1329
s 3747
= 1804 3748
+ 2311 2311
* 5 3750
s 3751
+ 3752 1
= 3753 1268
imp 3754 89
all 3755
imp 3756 89
+ 1273 3751
= 137 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 1195 3765
imp 1765 3766
all 3767
all 3768
imp 3769 1838
imp 3770 89
imp 3771 89
imp 1258 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 3163
imp 3139 3781
imp 3066 3782
imp 3016 3783
imp 3749 3784
imp 2995 3785
all 3786
all 3787
= 2067 1997
imp 2007 3229
all 3790
all 3791
imp 3792 2043
imp 3793 89
imp 3794 89
imp 1258 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3286 2101
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 2120
imp 3808 89
imp 3810 2134
imp 3811 89
imp 3809 3812
imp 3813 89
imp 1195 3814
imp 2007 3815
all 3816
all 3817
imp 3818 2155
imp 3819 89
imp 3820 89
imp 2066 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 2197 3342
imp 3829 3830
imp 3803 3831
imp 3209 3832
imp 3789 3833
imp 3188 3834
all 3835
all 3836
all 3837
= 2072 1997
= 2320 333
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3416 2070
= 3430 2083
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3428 3850
imp 3851 89
imp 3424 3852
imp 3853 89
imp 3845 3854
imp 3855 89
imp 3856 2101
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 2120
imp 3861 89
imp 3863 2134
imp 3864 89
imp 3862 3865
imp 3866 89
imp 1195 3867
imp 2007 3868
all 3869
all 3870
imp 3871 2155
imp 3872 89
imp 3873 89
imp 2066 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 2197 3478
imp 3882 3883
imp 2054 3884
imp 3844 3885
imp 3839 3886
imp 3368 3887
all 3888
all 3889
all 3890
all 3891
spec 2219 739 2427
spec 3892 333 3893
spec 3838 137 3894
spec 3788 17 3895
spec 3746 5 3896
spec 3705 1 3897
mp 2235 3898 2427
= 1329 437
imp 3900 89
= 1137 1381
imp 3902 89
imp 448 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 444 3908
imp 3909 89
imp 1136 3910
imp 3911 89
= 1329 1149
imp 3912 3913
imp 3901 3914
imp 2607 3915
spec 1154 739 2427
spec 3916 137 3917
mp 2235 3918 2427
mp 3631 3919 2427
mp 2249 3920 2427
mp 3665 3899 3921
mp 2255 3922 2427
mp 2306 3923 2427
mp 2379 3924 2427
imp 1380 1485
all 3926
all 3927
imp 3928 1452
imp 3929 89
imp 3930 89
imp 1258 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
+ 122 51
+ 3663 51
= 3940 3941
+ 3666 1
= 138 3943
= 137 3666
imp 3944 3945
+ 333 1
= 3947 8
= 333 5
imp 3948 3949
all 3950
spec 40 122 2427
spec 3951 3663 3952
spec 3946 51 3953
+ 137 51
= 3955 1
= 331 1
= 1329 1
= 3667 1
+ 51 3663
+ 3666 51
= 1 3961
= 3961 1
+ 51 137
+ 137 3964
+ 333 226
+ 51 3947
= 3966 3967
+ 739 8
+ 739 1
+ 5 3970
= 3969 3971
all 3972
spec 34 137 2427
spec 3973 51 3974
spec 3968 137 3975
+ 137 3955
+ 333 51
+ 333 3978
= 3979 3947
+ 1 333
= 3947 3981
spec 15 137 2427
spec 3982 51 3983
refl 3977
law 3985
subst 3980 3955 3964 3984 3986
+ 333 3947
= 3943 3988
+ 739 5
+ 3990 1
= 3991 3969
all 3992
spec 23 137 2427
spec 3993 137 3994
spec 3989 51 3995
subst 3963 3977 3965 3987 3996
subst 3963 3965 3960 3976 3997
refl 3941
law 3999
subst 3962 3941 3960 3998 4000
+ 3663 0
s 4002
+ 3666 0
s 4004
= 4005 203
add0 3663
law 4007
refl 4003
law 4009
subst 4006 4002 3663 4008 4010
addS 3663 0
law 4012
subst 3963 4003 3664 4011 4013
subst 3962 3941 3664 4014 4000
subst 3959 3941 3960 3998 4015
subst 3959 3960 3941 4001 4016
subst 3958 3664 3941 4017 3921
refl 739
law 4019
subst 2229 739 238 2427 4020
subst 3957 739 3941 4018 4021
+ 51 122
= 1 331
+ 1 137
= 138 4025
spec 15 122 2427
spec 4026 51 4027
= 1 3955
+ 122 0
s 4030
+ 137 0
s 4032
= 4033 203
add0 122
law 4035
refl 4031
law 4037
subst 4034 4030 122 4036 4038
addS 122 0
law 4040
subst 3956 4031 238 4039 4041
refl 3940
law 4043
subst 4029 3940 238 4042 4044
subst 3957 3940 4023 4028 4045
refl 238
law 4047
subst 4024 238 4023 4046 4048
subst 3956 4023 238 4049 4028
subst 3956 238 3941 4022 4050
mp 3942 3954 4051
subst 3939 122 3663 4052 2427
mp 3662 3925 4053
mp 2404 2427 4054
intro 4055
+ 333 69
= 4057 810
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
subst 2229 739 437 2427 4020
+ 333 854
+ 17 449
= 4066 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 1765 1896
all 4075
all 4076
= 961 1748
imp 4078 89
all 4079
imp 4080 89
+ 1753 51
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 89
imp 4077 4090
imp 4091 89
imp 4092 89
imp 1258 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4077 1838
imp 4102 89
imp 4103 89
imp 1258 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 1380 1896
all 4113
all 4114
imp 4115 1452
imp 4116 89
imp 4117 89
imp 1258 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4115 1416
imp 4127 89
imp 4128 89
imp 1258 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 114
imp 4126 4138
imp 2007 1896
all 4140
all 4141
imp 4142 2155
imp 4143 89
imp 4144 89
imp 1258 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
= 354 2029
imp 4154 89
all 4155
imp 4156 89
+ 2034 122
= 17 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
imp 4142 4166
imp 4167 89
imp 4168 89
imp 1258 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 114
imp 4153 4178
all 4179
all 4139
all 4181
spec 1468 51 2427
spec 4182 5 4183
spec 4180 1 4184
spec 4139 51 4185
+ 51 51
= 3940 4187
= 138 226
= 137 51
imp 4189 4190
spec 3951 51 3952
spec 4191 51 4192
= 1 4187
= 4187 1
+ 51 0
s 4196
= 4197 203
add0 51
law 4199
refl 4197
law 4201
subst 4198 4196 51 4200 4202
addS 51 0
law 4204
subst 4195 4197 437 4203 4205
refl 4187
law 4207
subst 4194 4187 437 4206 4208
subst 3958 437 4187 4209 2427
subst 3957 739 4187 4210 4021
subst 3956 238 4187 4211 4050
mp 4188 4193 4212
subst 3939 122 51 4213 2427
mp 4112 4186 4214
spec 1926 5 2427
mp 4101 4215 4216
refl 1
law 4218
subst 439 1 51 4217 4219
+ 17 854
+ 51 449
= 4221 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 1950 2275
all 4230
all 4231
+ 2653 1
= 4233 1954
imp 4234 89
all 4235
imp 4236 89
+ 1959 1381
= 17 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4237 4243
imp 4244 89
imp 4245 89
imp 4232 4246
imp 4247 89
imp 4248 89
imp 1258 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
= 2027 1954
imp 4258 89
all 4259
imp 4260 89
+ 1959 333
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 89
imp 4232 4270
imp 4271 89
imp 4272 89
imp 1258 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 1950 2648
all 4282
all 4283
= 2652 1954
imp 4285 89
all 4286
imp 4287 89
+ 1959 739
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4288 4294
imp 4295 89
imp 4296 89
imp 4284 4297
imp 4298 89
imp 4299 89
imp 1258 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4284 1968
imp 4309 89
imp 4310 89
imp 1258 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
= 122 1
imp 4319 4320
imp 4308 4321
imp 1950 2842
all 4323
all 4324
= 332 1954
imp 4326 89
all 4327
imp 4328 89
+ 1959 137
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 4325 4338
imp 4339 89
imp 4340 89
imp 1258 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4325 1968
imp 4350 89
imp 4351 89
imp 1258 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 114
imp 4349 4361
all 4362
imp 1380 3036
all 4364
all 4365
imp 4366 1452
imp 4367 89
imp 4368 89
imp 1258 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4366 1416
imp 4378 89
imp 4379 89
imp 1258 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 114
imp 4377 4389
all 4390
all 4391
spec 1468 333 2427
spec 4392 51 4393
spec 4363 17 4394
spec 4322 333 4395
imp 713 2648
all 4397
all 4398
= 2652 1901
imp 4400 89
all 4401
imp 4402 89
+ 1906 739
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4399 4412
imp 4413 89
imp 4414 89
imp 1258 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
= 51 0
imp 438 4424
* 437 51
+ 4426 1
= 4427 437
imp 4428 89
imp 448 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 444 4434
imp 4435 89
imp 4425 4436
imp 4437 89
= 2238 437
imp 4439 89
imp 448 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 444 4445
imp 4446 89
imp 2236 4447
imp 4448 89
= 2611 437
imp 4450 89
imp 448 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 444 4456
imp 4457 89
imp 2609 4458
imp 4459 89
= 1137 437
imp 4461 89
imp 448 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 444 4467
imp 4468 89
imp 1136 4469
imp 4470 89
= 333 1
imp 4471 4472
imp 4460 4473
= 2450 437
imp 4475 89
imp 448 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 444 4481
imp 4482 89
imp 2448 4483
imp 4484 89
imp 4471 114
imp 4485 4486
all 4487
= 394 437
imp 4489 89
imp 392 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 281 4495
imp 4496 89
imp 388 4497
imp 4498 89
= 1929 437
imp 4500 89
imp 392 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 281 4506
imp 4507 89
imp 1928 4508
imp 4509 89
imp 4510 114
imp 4499 4511
all 4512
all 4513
spec 1945 437 2427
spec 4514 437 4515
spec 4488 137 4516
spec 4474 51 4517
= 2611 5
imp 4519 89
imp 448 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 444 4525
imp 4526 89
imp 2609 4527
imp 4528 89
subst 4529 739 437 2427 2427
mp 4449 4518 4530
+ 4426 0
= 4532 437
imp 4533 89
imp 444 4534
imp 4535 89
imp 4431 4438
imp 4464 4485
all 4538
= 261 437
imp 4540 89
imp 260 4541
imp 4542 89
imp 4543 4499
all 4544
all 4545
spec 422 437 2427
spec 4546 437 4547
spec 4539 51 4548
spec 4537 0 4549
= 4187 437
spec 442 51 2427
refl 437
law 4553
subst 1121 437 4187 4209 4554
mp 4551 4552 4555
intro 4556
mp 444 2427 4557
= 4532 1
+ 4187 0
add0 4187
law 4561
+ 1 0
= 4532 4563
= 4426 1
* 4187 51
= 4566 1
+ 895 895
= 4568 1
+ 51 895
= 4570 226
spec 56 51 2427
refl 4570
law 4573
subst 4571 895 51 4572 4574
+ 1 895
= 4568 4576
refl 4568
law 4578
subst 4577 895 51 4572 4579
subst 4569 4570 4187 4575 4580
* 4187 1
+ 55 55
= 4582 4583
+ 51 5
* 4585 1
+ 55 59
= 4586 4587
all 4588
spec 80 51 2427
spec 4589 51 4590
spec 4584 51 4591
subst 4567 4568 4187 4581 4592
= 4426 52
refl 4426
law 4595
subst 4594 437 4187 4209 4596
subst 4565 4566 4187 4593 4597
refl 4532
law 4599
subst 4564 4426 4187 4598 4600
subst 4559 4560 4187 4562 4601
subst 4559 4187 437 4555 4602
mp 4533 4558 4603
intro 4604
mp 4536 4550 4605
mp 4438 4531 4606
subst 4423 137 51 4607 2427
mp 4281 4396 4608
spec 1979 333 2427
mp 4257 4609 4610
refl 17
law 4612
subst 276 17 333 4611 4613
imp 438 1989
= 450 1329
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 448 4620
imp 4621 89
imp 444 4622
imp 4623 89
imp 4615 4624
imp 4625 89
imp 4626 89
all 4627
imp 300 2229
= 311 1381
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 310 4634
imp 4635 89
imp 306 4636
imp 4637 89
imp 4629 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
spec 326 333 2427
spec 4643 437 4644
+ 1381 854
= 4646 4222
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
+ 1804 854
= 4654 4067
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 438 2229
= 450 1381
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 448 4667
imp 4668 89
imp 444 4669
imp 4670 89
imp 4662 4671
imp 4672 89
imp 4673 462
= 1329 467
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4674
imp 4679 4680
imp 4680 4679
imp 4682 89
imp 4681 4683
spec 852 739 2427
mp 4681 2427 2427
intro 4686
intro 4687
mp 4684 4685 4688
intro 4689
dne 4690
= 449 1329
imp 4692 89
all 4693
imp 4694 89
refl 1329
law 4696
subst 2601 1329 437 2427 4697
subst 2228 437 1329 4698 2427
mp 2627 2427 4699
intro 4700
imp 4678 4695
imp 4695 4678
imp 4703 89
imp 4702 4704
spec 480 739 2427
mp 4702 2427 2427
intro 4707
intro 4708
mp 4705 4706 4709
intro 4710
dne 4711
mp 4678 4712 2427
mp 4695 4701 4713
intro 4714
mp 4679 4691 4715
spec 4674 1 4716
mp 4626 4717 2427
+ 1381 449
= 4221 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
+ 122 854
= 4727 4067
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
+ 122 449
= 4221 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4734 4742
all 4743
spec 547 437 2427
spec 4744 1 4745
spec 4743 739 4746
+ 1804 449
= 4221 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4673 4755
imp 300 2601
= 311 1804
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 310 4762
imp 4763 89
imp 306 4764
imp 4765 89
imp 4757 4766
imp 4767 89
+ 2067 282
= 510 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4768 4776
all 4777
spec 559 739 2427
spec 4778 437 4779
spec 4756 1 4780
mp 4626 4781 2427
mp 4726 4747 4782
subst 4661 1 51 4718 4783
mp 4653 2427 4784
intro 4785
gen 4786
mp 4628 4645 4787
intro 4788
dne 4789
subst 4229 333 17 4614 4790
subst 4074 51 1 4220 4791
subst 4064 437 739 4065 4792
mp 2404 2427 4793
intro 4794
mp 3631 4056 4795
intro 4796
dne 4797
intro 4798
intro 4799
intro 4800
intro 4801
intro 4802
intro 4803
intro 4804
intro 4805
gen 4806
gen 4807
gen 4808
gen 4809
gen 4810
gen 4811
gen 4812
mp 2419 3629 4813
intro 4814
imp 1950 1282
all 4816
all 4817
imp 4818 1968
imp 4819 89
imp 4820 89
imp 1258 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
spec 56 1 2427
* 122 137
s 4831
+ 4832 1
= 4833 1954
imp 4834 89
all 4835
imp 4836 89
+ 1959 4831
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 4818 4846
imp 4847 89
imp 4848 89
imp 1258 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1309 4857
spec 1879 1 2427
spec 1878 0 4859
spec 4858 51 4860
spec 1500 1 2427
mp 1500 4861 4862
subst 4829 55 1 4830 4863
gen 4864
mp 1980 4815 4865
intro 4866
imp 275 89
mp 402 2427 2427
intro 4869
intro 4870
mp 404 2427 4871
intro 4872
dne 4873
= 0 17
imp 4875 89
= 2 122
imp 4877 89
all 4878
imp 4879 89
= 0 1
imp 4881 89
imp 4882 230
imp 107 4883
spec 220 0 2427
spec 4884 17 4885
spec 107 17 2427
mp 4880 4886 4887
refl 0
law 4889
subst 201 0 17 2427 4890
mp 275 2427 4891
intro 4892
mp 4876 4888 4893
mp 281 4874 4894
= 157 333
imp 4896 89
imp 368 4897
imp 4898 89
imp 4899 89
all 4900
= 122 0
imp 4902 300
imp 4901 89
imp 1554 4904
imp 4905 89
imp 4903 4906
mp 4905 2427 2427
intro 4908
intro 4909
mp 4907 2427 4910
intro 4911
dne 4912
= 0 122
imp 4914 89
= 2 137
imp 4916 89
all 4917
imp 4918 89
spec 4884 122 4885
spec 107 122 2427
mp 4919 4920 4921
subst 201 0 122 2427 4890
mp 4902 2427 4923
intro 4924
mp 4915 4922 4925
mp 1554 4913 4926
= 122 17
imp 4928 197
+ 359 5
= 4930 333
imp 4931 89
imp 713 4932
imp 4933 89
= 354 739
imp 4935 89
all 4936
imp 4937 89
* 333 137
+ 4939 17
= 4940 739
imp 4941 89
imp 4938 4942
imp 4943 89
= 7 739
imp 4945 89
all 4946
imp 4947 89
* 333 122
+ 4949 1
= 4950 739
imp 4951 89
imp 4948 4952
imp 4953 89
= 137 122
imp 4955 377
imp 4956 89
imp 4954 4957
imp 4944 4958
= 332 1329
imp 4960 89
all 4961
imp 4962 89
* 739 333
+ 4964 122
= 4965 1329
imp 4966 89
imp 4963 4967
imp 4968 89
= 7 1329
imp 4970 89
all 4971
imp 4972 89
+ 740 1
= 4974 1329
imp 4975 89
imp 4973 4976
imp 4977 89
imp 4320 89
imp 3949 4979
imp 4980 89
imp 4978 4981
imp 4969 4982
all 4983
= 354 1381
imp 4985 89
all 4986
imp 4987 89
* 1329 739
+ 4989 17
= 4990 1381
imp 4991 89
imp 4988 4992
imp 4993 89
= 7 1381
imp 4995 89
all 4996
imp 4997 89
+ 2198 1
= 4999 1381
imp 5000 89
imp 4998 5001
imp 5002 89
= 739 5
imp 5004 377
imp 5005 89
imp 5003 5006
imp 4994 5007
all 5008
all 5009
= 354 1804
imp 5011 89
all 5012
imp 5013 89
* 1381 122
+ 5015 17
= 5016 1804
imp 5017 89
imp 5014 5018
imp 5019 89
= 7 1804
imp 5021 89
all 5022
imp 5023 89
+ 2394 1
= 5025 1804
imp 5026 89
imp 5024 5027
imp 5028 89
imp 5029 379
imp 5020 5030
all 5031
all 5032
all 5033
= 360 2067
imp 5035 89
imp 358 5036
imp 5037 89
= 370 2067
imp 5039 89
imp 368 5040
imp 5041 89
imp 5042 379
imp 5038 5043
all 5044
all 5045
all 5046
all 5047
spec 386 333 2427
spec 5048 137 5049
spec 5034 122 5050
spec 5010 5 5051
spec 4984 17 5052
spec 4959 1 5053
mp 4934 5054 2427
mp 4899 5055 2427
mp 4928 2427 2427
intro 5057
intro 5058
mp 4929 5056 5059
intro 5060
dne 5061
intro 5062
mp 4896 2427 2427
intro 5064
intro 5065
mp 4898 2427 5066
intro 5067
dne 5068
mp 4896 5063 5069
intro 5070
mp 368 2427 2427
intro 5072
intro 5073
mp 4898 2427 5074
intro 5075
dne 5076
mp 368 5071 5077
intro 5078
mp 4899 5079 2427
mp 4928 2427 5080
intro 5081
gen 5082
mp 4901 4927 5083
intro 5084
dne 5085
intro 5086
mp 395 2427 2427
intro 5088
intro 5089
mp 397 2427 5090
intro 5091
dne 5092
mp 395 5087 5093
intro 5094
mp 392 2427 2427
intro 5096
intro 5097
mp 397 2427 5098
intro 5099
dne 5100
mp 392 5095 5101
intro 5102
mp 398 5103 2427
mp 37 2427 5104
intro 5105
gen 5106
mp 400 4895 5107
intro 5108
dne 5109
mp 114 2427 5110
intro 5111
mp 1928 2427 2427
intro 5113
intro 5114
mp 1939 2427 5115
intro 5116
dne 5117
mp 275 5118 2427
subst 439 1 0 5119 4219
mp 388 2427 2427
intro 5121
intro 5122
mp 404 2427 5123
intro 5124
dne 5125
mp 275 5126 2427
subst 376 0 1 5120 5127
mp 114 2427 5128
intro 5129
mp 4868 5112 5130
intro 5131
dne 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
gen 5138
mp 1946 4867 5139
intro 5140
= 179 334
imp 5142 89
all 5143
imp 5144 89
imp 5145 1896
all 5146
all 5147
* 940 5
s 5149
= 961 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 51
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5163 89
imp 5148 5164
imp 5165 89
imp 5166 89
imp 1258 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1926 5175
all 5176
imp 1262 1896
all 5178
all 5179
imp 5180 1489
imp 5181 89
imp 5182 89
imp 1258 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
ind 1926
spec 1500 51 2427
mp 5191 5192 5193
imp 1328 1896
all 5195
all 5196
imp 5197 1365
imp 5198 89
imp 5199 89
imp 1258 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
* 122 51
s 5209
+ 5210 1
= 5211 1351
imp 5212 89
all 5213
imp 5214 89
+ 1356 5209
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 5197 5224
imp 5225 89
imp 5226 89
imp 1258 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 4112 5235
all 5236
spec 1879 51 2427
spec 5237 1 5238
spec 5236 51 5239
mp 1926 5240 2427
subst 5208 895 51 4572 5241
intro 5242
gen 5243
mp 5177 5194 5244
mp 1927 5141 5245
intro 5246
= 179 2279
imp 5248 89
all 5249
imp 5250 89
imp 5251 1397
all 5252
all 5253
* 137 739
s 5255
+ 5256 1
s 334
* 5258 5
s 5259
= 5257 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5255
= 17 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 89
imp 5254 5274
imp 5275 89
imp 5276 89
imp 1258 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
= 179 2653
imp 5286 89
all 5287
imp 5288 89
imp 5289 2023
all 5290
all 5291
* 333 1329
s 5293
+ 5294 1
s 1324
* 5296 5
s 5297
= 5295 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 5293
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
imp 5311 89
imp 5292 5312
imp 5313 89
imp 5314 89
imp 1258 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 7 1571
imp 5324 89
all 5325
imp 5326 89
* 1 1571
+ 5328 5
= 739 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 1195
imp 5289 5337
all 5338
all 5339
imp 5340 89
imp 5311 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
s 2279
* 5349 5
s 5350
= 354 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 122
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
= 179 2095
imp 5365 89
all 5366
imp 5367 89
imp 1685 1195
imp 5368 5369
all 5370
all 5371
imp 5372 89
imp 5364 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
* 17 137
= 1804 1773
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 1771 5387
imp 5388 89
imp 5389 1195
imp 1765 5390
all 5391
all 5392
imp 5393 89
imp 1761 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
all 5402
all 5403
spec 1796 5 2427
spec 5404 1 5405
spec 1794 238 5406
spec 5381 5382 5407
imp 5368 2275
all 5409
all 5410
* 739 1381
s 5412
+ 5413 1
= 5414 5351
imp 5415 89
all 5416
imp 5417 89
+ 5356 5412
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 89
imp 5411 5427
imp 5428 89
imp 5429 89
imp 1258 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 179 2334
imp 5439 89
all 5440
imp 5441 89
imp 5442 2648
all 5443
all 5444
* 1329 1804
s 5446
+ 5447 1
s 2653
* 5449 5
s 5450
= 5448 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 5446
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
imp 5464 89
imp 5445 5465
imp 5466 89
imp 5467 89
imp 1258 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
= 122 1251
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 1249 5481
imp 5482 89
= 333 1188
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 1186 5488
imp 5489 89
= 333 2267
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 2266 5495
imp 5496 89
imp 5490 5497
imp 5368 5498
all 5499
all 5500
= 122 5419
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5418 5506
imp 5507 89
imp 5508 89
imp 5501 5509
imp 5510 89
imp 5511 89
imp 5483 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
spec 5474 5 2427
spec 5515 1 2427
* 51 122
s 5520
= 961 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 51
= 137 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
= 226 1324
imp 5535 89
all 5536
imp 5537 89
= 226 2279
imp 5539 89
all 5540
imp 5541 89
* 51 137
s 5543
= 7 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 5
= 333 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
* 51 17
s 5558
= 7 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 5
= 122 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
imp 5557 5572
imp 5542 5573
spec 5339 0 2427
spec 5574 51 5575
spec 236 333 2427
mp 5538 5576 5577
mp 5534 5578 2427
mp 1258 2427 5579
= 5 1329
imp 5581 89
* 1266 333
s 5583
= 2010 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 2008
= 739 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
+ 1266 1
= 5598 2653
imp 5599 89
all 5600
imp 5601 89
= 941 2095
imp 5603 89
all 5604
imp 5605 89
* 940 739
s 5607
= 7 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 5
= 1329 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
* 940 137
s 5622
= 7 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5
= 333 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5621 5636
imp 5606 5637
* 1 1381
imp 1780 5336
imp 5442 5640
all 5641
spec 5642 6 2427
spec 5638 5639 5643
= 354 5
imp 5645 89
all 5646
imp 5647 89
= 941 6
imp 5649 89
all 5650
imp 5651 89
imp 5648 5652
spec 185 6 2427
spec 5653 1329 5654
mp 2007 5655 2427
mp 5602 5644 5656
* 238 739
s 5658
= 7 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5
= 1329 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
= 2262 5608
imp 5673 89
all 5674
imp 5675 89
+ 5613 2260
= 1329 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5676 5682
imp 5683 89
imp 5672 5684
imp 5014 5685
* 1266 1329
s 5687
= 2635 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 2633
= 1381 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 1780 5701
imp 2632 5702
all 5703
spec 5704 5 2427
spec 5686 1 5705
mp 2007 5706 2427
all 5642
= 179 2708
imp 5709 89
all 5710
imp 5711 89
imp 5712 1814
all 5713
all 5714
= 354 2095
imp 5716 89
all 5717
imp 5718 89
imp 1236 5672
imp 5719 5720
imp 5715 5721
= 179 2901
imp 5723 89
all 5724
imp 5725 89
* 178 1804
s 5727
= 7 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 5
= 2067 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
imp 5741 1780
imp 5726 5742
all 5743
all 5744
imp 5336 1780
imp 5442 5746
imp 5745 5747
all 5748
* 178 2067
s 5750
= 7 5751
imp 5752 89
all 5753
imp 5754 89
* 1 5751
+ 5756 5
= 2072 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5755 5762
imp 5763 89
imp 5764 1813
imp 713 5765
all 5766
all 5767
imp 1685 1813
imp 647 5769
imp 5768 5770
all 5771
all 5772
* 178 2072
s 5774
= 7 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 5
= 2311 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
= 2067 1678
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 1676 5793
imp 5794 89
imp 5788 5795
imp 713 5796
all 5797
all 5798
= 1381 1726
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 1724 5804
imp 5805 89
imp 5806 5741
imp 647 5807
imp 5799 5808
all 5809
all 5810
all 5811
* 178 2311
s 5813
= 7 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 5
= 2685 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 1685
imp 713 5828
all 5829
all 5830
imp 1824 5764
imp 647 5832
imp 5831 5833
all 5834
all 5835
all 5836
all 5837
= 2878 1806
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 1803 5843
imp 5844 89
imp 5845 1685
imp 713 5846
all 5847
all 5848
= 2311 1678
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 1676 5854
imp 5855 89
imp 1824 5856
imp 647 5857
imp 5849 5858
all 5859
all 5860
all 5861
all 5862
all 5863
spec 1833 333 2427
spec 5864 137 5865
spec 5838 122 5866
spec 5812 17 5867
spec 5773 2279 5868
spec 5749 5 5869
spec 5722 1 5870
mp 5708 5871 2427
mp 5289 5872 2427
mp 1195 5873 2427
mp 5336 5707 5874
mp 5597 5657 5875
intro 5876
= 25 1381
imp 5878 89
all 5879
imp 5880 89
imp 377 5648
imp 131 5882
spec 220 5 2427
spec 5883 1329 5884
= 354 6
imp 5886 89
all 5887
imp 5888 89
imp 5889 131
spec 435 5 2427
spec 5890 1329 5891
mp 5289 5892 2427
mp 5881 5885 5893
mp 5582 5894 2427
mp 2007 5877 5895
mp 2022 2427 5896
intro 5897
* 17 2067
s 5899
+ 5900 1
* 2107 137
s 5902
= 5901 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 5899
= 333 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
refl 5
law 5917
subst 301 5 1329 2427 5918
s 2095
* 5920 137
s 5921
= 2262 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 2260
= 333 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
* 2653 122
s 5936
= 7 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 5
= 137 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
= 2846 5937
imp 5951 89
all 5952
imp 5953 89
+ 5942 1329
= 137 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
* 2095 137
s 5963
= 4233 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 1381
= 333 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
= 7 5964
imp 5978 89
all 5979
imp 5980 89
+ 5969 5
= 333 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 3958
imp 5977 5990
* 2334 333
s 5992
= 179 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 739 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 739 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 114
imp 6006 6019
all 6020
= 179 5659
imp 6022 89
all 6023
imp 6024 89
+ 5664 17
= 1329 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 5672 114
imp 6033 6034
all 6035
all 6036
= 1381 1217
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 1215 6042
imp 6043 89
= 1381 1229
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 1228 6049
imp 6050 89
imp 6051 114
imp 6044 6052
all 6053
all 6054
all 6055
spec 1242 122 2427
spec 6056 17 6057
spec 6037 1329 6058
spec 6021 739 6059
spec 5991 1 6060
* 2653 333
s 6062
= 2846 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 1329
= 739 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
= 4233 2653
imp 6077 89
all 6078
imp 6079 89
= 2096 2095
imp 6081 89
all 6082
imp 6083 89
* 2095 739
s 6085
= 7 6086
imp 6087 89
all 6088
imp 6089 89
* 1 6086
+ 6091 5
= 1329 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
imp 6099 5989
imp 6084 6100
spec 5642 1329 2427
spec 6101 739 6102
spec 102 2279 2427
mp 6080 6103 6104
mp 6076 6105 2427
mp 5962 6061 6106
= 179 1607
imp 6108 89
all 6109
imp 6110 89
* 1 1607
+ 6112 17
= 333 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
subst 6120 5 1329 2427 2427
mp 5950 6107 6121
subst 5935 739 1 6122 2427
subst 5916 1329 5 5919 6123
mp 2022 2427 6124
intro 6125
mp 5582 5898 6126
intro 6127
dne 6128
intro 6129
intro 6130
gen 6131
gen 6132
mp 5292 2427 6133
mp 5311 6134 2427
intro 6135
mp 5314 5580 6136
intro 6137
mp 5317 5519 6138
intro 6139
mp 5517 5518 6140
intro 6141
intro 6142
mp 5340 2427 2427
intro 6144
intro 6145
mp 5342 2427 6146
intro 6147
dne 6148
mp 5340 6143 6149
intro 6150
mp 5311 2427 2427
intro 6152
intro 6153
mp 5342 2427 6154
intro 6155
dne 6156
mp 5311 6151 6157
intro 6158
mp 5343 6159 2427
mp 5476 2427 6160
intro 6161
gen 6162
mp 5345 2427 6163
intro 6164
dne 6165
mp 5438 2427 6166
intro 6167
gen 6168
mp 5348 5408 6169
intro 6170
dne 6171
intro 6172
mp 1761 2427 2427
intro 6174
intro 6175
mp 1839 2427 6176
intro 6177
dne 6178
mp 1761 6173 6179
intro 6180
mp 1837 2427 2427
intro 6182
intro 6183
mp 1839 2427 6184
intro 6185
dne 6186
mp 1837 6181 6187
intro 6188
mp 1840 2427 2427
intro 6190
intro 6191
mp 1842 2427 6192
intro 6193
dne 6194
mp 1840 6189 6195
intro 6196
mp 1258 2427 2427
intro 6198
intro 6199
mp 1842 2427 6200
intro 6201
dne 6202
mp 1258 6197 6203
intro 6204
mp 1843 6205 2427
mp 5323 2427 6206
intro 6207
gen 6208
mp 1845 2427 6209
intro 6210
dne 6211
mp 5285 2427 6212
intro 6213
gen 6214
mp 1848 2427 6215
intro 6216
dne 6217
intro 6218
gen 6219
gen 6220
gen 6221
mp 1880 5247 6222
intro 6223
* 238 1329
s 6225
= 7 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 5
= 1381 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 89
all 6240
imp 1813 89
all 6242
imp 6243 89
= 2067 1188
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 1186 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
all 6254
spec 1322 739 2427
spec 6255 333 6256
spec 6244 5 6257
= 179 6226
imp 6259 89
all 6260
imp 6261 89
+ 6231 17
= 1381 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
* 331 1381
s 6271
= 7 6272
imp 6273 89
all 6274
imp 6275 89
* 1 6272
+ 6277 5
= 1804 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6276 6283
imp 6284 89
= 179 1574
imp 6286 89
all 6287
imp 6288 89
* 1 1574
+ 6290 17
= 739 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 7 1574
imp 6299 89
all 6300
imp 6301 89
+ 6290 5
= 739 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
* 331 739
s 6311
= 179 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 17
= 1329 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
= 7 6312
imp 6326 89
all 6327
imp 6328 89
+ 6317 5
= 1329 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 114
imp 6325 6338
* 334 1329
s 6340
= 179 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 17
= 1381 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
= 7 6341
imp 6355 89
all 6356
imp 6357 89
+ 6346 5
= 1381 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 114
imp 6354 6367
all 6368
* 238 1381
s 6370
= 179 6371
imp 6372 89
all 6373
imp 6374 89
* 1 6371
+ 6376 17
= 1804 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6375 6382
imp 6383 89
= 7 6371
imp 6385 89
all 6386
imp 6387 89
+ 6376 5
= 1804 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6388 6394
imp 6395 89
imp 6396 114
imp 6384 6397
all 6398
all 6399
= 2067 1217
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 1215 6405
imp 6406 89
= 2067 1229
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 1228 6412
imp 6413 89
imp 6414 114
imp 6407 6415
all 6416
all 6417
all 6418
spec 1242 333 2427
spec 6419 137 6420
spec 6400 17 6421
spec 6369 1 6422
spec 6339 5 6423
= 354 137
imp 6425 89
all 6426
imp 6427 89
= 332 333
imp 6429 89
all 6430
imp 6431 89
imp 6285 6337
imp 6432 6433
imp 1765 5742
all 6435
spec 6436 17 2427
spec 6434 1 6437
mp 6428 6438 2427
mp 6239 6439 2427
mp 6310 6424 6440
mp 6298 6441 2427
subst 6285 1 5 6442 2427
mp 6270 2427 6443
intro 6444
gen 6445
mp 6241 6258 6446
intro 6447
dne 6448
intro 6449
intro 6450
intro 6451
gen 6452
gen 6453
gen 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 1834 6224 6459
intro 6460
imp 1558 969
imp 230 6462
all 6463
+ 333 17
+ 6465 1
= 6466 5
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
imp 6473 89
imp 230 6474
imp 6475 89
imp 6476 89
all 6477
+ 739 122
+ 6479 1
= 6480 5
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 1524 6485
imp 6486 89
imp 6487 89
imp 230 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
spec 1534 123 2427
spec 6493 5 6494
imp 1813 1195
imp 1380 6496
all 6497
all 6498
imp 6499 89
imp 1451 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 1780 1733
imp 1765 6509
all 6510
all 6511
imp 6512 89
all 6513
= 3947 5
imp 6515 89
all 6516
imp 6517 89
= 8 333
imp 6519 89
all 6520
imp 6521 89
imp 6522 969
imp 230 6523
all 6524
= 3970 5
imp 6526 89
all 6527
imp 6528 89
imp 1813 1733
imp 1380 6530
all 6531
all 6532
imp 6533 89
all 6534
imp 6535 89
imp 6529 6536
imp 6525 6537
imp 230 6538
+ 1329 1
= 6540 5
imp 6541 89
all 6542
imp 6543 89
imp 5741 1733
imp 713 6545
all 6546
all 6547
imp 6548 89
all 6549
imp 6550 89
imp 6544 6551
imp 1524 6552
imp 230 6553
all 6554
+ 1381 1
= 6556 5
imp 6557 89
all 6558
imp 6559 89
= 2072 1678
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 1676 6565
imp 6566 89
imp 6567 1733
imp 713 6568
all 6569
all 6570
imp 6571 89
all 6572
imp 6573 89
imp 6560 6574
imp 1524 6575
imp 230 6576
all 6577
all 6578
spec 1746 137 2427
spec 6579 122 6580
spec 6555 17 6581
spec 6539 1 6582
mp 230 6583 2427
mp 6464 6584 2427
= 3947 6465
imp 6586 89
all 6587
imp 6588 89
= 3970 6479
imp 6590 89
all 6591
imp 6592 89
imp 6484 6529
imp 6593 6594
= 6540 17
imp 6596 89
all 6597
imp 6598 89
imp 118 6544
imp 6599 6600
all 6601
+ 137 5
spec 135 137 2427
spec 6602 6603 6604
spec 6595 1 6605
= 6603 6603
spec 6587 5 2427
refl 6603
law 6609
mp 6607 6608 6610
intro 6611
mp 6589 6606 6612
mp 6470 6613 2427
mp 6518 6585 6614
imp 5741 1195
imp 2007 6616
all 6617
all 6618
imp 6619 89
imp 2042 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
* 334 122
s 6629
= 332 6630
imp 6631 89
all 6632
imp 6633 89
* 1 6630
+ 6635 137
= 5 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6634 6641
imp 6642 89
= 137 5329
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 5327 6648
imp 6649 89
= 122 5329
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 5327 6655
imp 6656 89
imp 6650 6657
imp 1380 6658
all 6659
all 6660
imp 6661 89
imp 6643 6662
imp 6663 89
imp 6664 89
all 6665
imp 6522 1097
imp 230 6667
all 6668
= 8 739
imp 6670 89
all 6671
imp 6672 89
imp 6673 1660
imp 230 6674
all 6675
* 1324 137
s 6677
= 179 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 17
= 5 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
= 333 1678
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 1676 6696
imp 6697 89
imp 6698 1692
imp 2007 6699
all 6700
all 6701
imp 6702 89
imp 6691 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 1521 6708
imp 6676 6709
imp 281 6710
imp 1521 1562
imp 230 6712
all 6713
= 5 6291
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6289 6719
imp 6720 89
= 739 1773
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 1771 6726
imp 6727 89
= 122 1773
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 1771 6733
imp 6734 89
imp 6728 6735
imp 713 6736
all 6737
all 6738
imp 6739 89
imp 6721 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 1558 6745
imp 6714 6746
imp 1554 6747
all 6748
spec 1708 1 2427
spec 1707 5 6750
spec 6749 122 6751
spec 6711 17 6752
mp 306 6753 2427
mp 6669 6754 2427
= 6480 17
imp 6756 89
all 6757
imp 6758 89
= 123 6479
imp 6760 89
all 6761
imp 6762 89
+ 1329 137
= 138 6764
imp 6765 89
all 6766
imp 6767 89
+ 6764 1
= 6769 5
imp 6770 89
all 6771
imp 6772 89
imp 6773 1718
imp 6768 6774
= 3947 17
imp 6776 89
all 6777
imp 6778 89
imp 118 6518
imp 6779 6780
all 6781
spec 135 17 2427
spec 6782 6465 6783
spec 6775 5 6784
+ 17 333
= 6786 6465
spec 6761 333 2427
+ 1 122
= 123 6789
spec 15 17 2427
spec 6790 333 6791
mp 6787 6788 6792
intro 6793
mp 6763 6785 6794
mp 6759 6795 2427
mp 127 6755 6796
= 2652 2281
imp 6798 89
all 6799
imp 6800 89
+ 2286 739
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 5764 1195
imp 2259 6810
all 6811
all 6812
imp 6813 89
imp 6809 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
spec 6820 1 2427
imp 1813 6657
imp 1380 6824
all 6825
all 6826
imp 6827 89
imp 6643 6828
imp 6829 89
spec 6623 17 2427
mp 6643 2427 2427
= 333 5665
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 5663 6837
imp 6838 89
= 137 5665
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 5663 6844
imp 6845 89
imp 6839 6846
imp 4988 6847
= 333 1773
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 1771 6853
imp 6854 89
imp 6728 6855
imp 2259 6856
all 6857
spec 6858 5 2427
spec 6848 1 6859
mp 1380 6860 2427
* 238 1804
s 6862
= 7 6863
imp 6864 89
all 6865
imp 6866 89
* 1 6863
+ 6868 5
= 2067 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6867 6874
imp 6875 89
imp 6876 6839
imp 4988 6877
imp 5764 6728
imp 2259 6879
all 6880
spec 6881 5 2427
spec 6878 1 6882
mp 1380 6883 2427
mp 1813 6884 2427
mp 6650 6861 6885
intro 6886
intro 6887
gen 6888
gen 6889
mp 6827 6832 6890
intro 6891
mp 6830 6831 6892
intro 6893
mp 6625 6823 6894
intro 6895
intro 6896
mp 6661 2427 2427
intro 6898
intro 6899
mp 6663 2427 6900
intro 6901
dne 6902
mp 6661 6897 6903
intro 6904
intro 6832
intro 6906
mp 6663 2427 6907
intro 6908
dne 6909
mp 6643 6905 6910
intro 6911
mp 6664 6912 2427
mp 6822 2427 6913
intro 6914
gen 6915
mp 6666 6797 6916
intro 6917
dne 6918
mp 6628 2427 6919
intro 6920
gen 6921
mp 6514 6615 6922
intro 6923
dne 6924
intro 6925
mp 6470 2427 2427
intro 6927
intro 6928
mp 6472 2427 6929
intro 6930
dne 6931
mp 6470 6926 6932
intro 6933
mp 6464 2427 2427
intro 6935
intro 6936
mp 6472 2427 6937
intro 6938
dne 6939
mp 6464 6934 6940
intro 6941
mp 6473 2427 2427
intro 6943
intro 6944
mp 6475 2427 6945
intro 6946
dne 6947
mp 6473 6942 6948
intro 6949
mp 230 2427 2427
intro 6951
intro 6952
mp 6475 2427 6953
intro 6954
dne 6955
mp 230 6950 6956
intro 6957
mp 6476 6958 2427
mp 6508 2427 6959
intro 6960
gen 6961
mp 6478 6495 6962
intro 6963
dne 6964
gen 6965
gen 6966
gen 6967
gen 6968
mp 1797 6461 6969
intro 6970
= 179 137
imp 6972 89
all 6973
imp 6974 89
imp 1780 6657
imp 6975 6976
all 6977
all 6978
imp 6979 89
all 6980
imp 6981 89
imp 1521 6982
all 6983
= 25 17
imp 6985 89
all 6986
imp 6987 89
spec 6983 5 2427
spec 102 5 2427
mp 6988 6989 6990
intro 6991
= 179 331
imp 6993 89
all 6994
imp 6995 89
imp 6996 6976
all 6997
all 6998
imp 6999 89
all 7000
imp 7001 89
imp 260 7002
imp 6983 7003
all 7004
= 2 17
imp 7006 89
all 7007
imp 7008 89
imp 1262 1734
all 7010
all 7011
imp 7012 89
all 7013
imp 7014 89
imp 7009 7015
ind 6983
= 0 1188
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 1186 7022
imp 7023 89
imp 5336 7024
imp 1262 7025
all 7026
all 7027
spec 7013 0 2427
= 179 17
imp 7030 89
all 7031
imp 7032 89
spec 191 5 2427
= 354 0
imp 7035 89
all 7036
imp 7037 89
imp 107 5648
imp 7038 7039
= 332 17
imp 7041 89
all 7042
imp 7043 89
= 332 5
imp 7045 89
all 7046
imp 7047 89
imp 118 7048
imp 7044 7049
all 7050
spec 135 6 2427
spec 7051 0 7052
spec 7040 5 7053
mp 1262 7054 2427
spec 107 5 2427
mp 7009 7055 7056
mp 7033 7034 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
gen 7063
mp 7028 7029 7064
intro 7065
intro 7066
mp 7016 7017 7067
mp 1521 2427 2427
imp 1813 1692
imp 5145 7070
all 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
imp 5672 89
all 7077
imp 1780 89
all 7079
imp 7080 89
= 1804 1188
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 1186 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
all 7091
spec 1322 333 2427
spec 7092 137 7093
spec 7081 5 7094
imp 5741 6735
imp 1328 7096
all 7097
all 7098
imp 7099 89
all 7100
imp 7101 89
* 331 333
s 7103
= 179 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 17
= 5 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
imp 6855 6735
imp 1765 7118
all 7119
all 7120
imp 7121 89
imp 7117 7122
imp 7123 89
imp 7124 89
all 7125
= 59 739
imp 7127 89
all 7128
imp 7129 89
imp 6522 7130
imp 230 7131
all 7132
* 334 739
s 7134
= 179 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 17
= 5 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
= 739 1806
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 1803 7153
imp 7154 89
= 122 1806
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 1803 7160
imp 7161 89
imp 7155 7162
imp 1380 7163
all 7164
all 7165
imp 7166 89
imp 7148 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 6522 7172
imp 7133 7173
imp 709 7174
= 226 739
imp 7176 89
all 7177
imp 7178 89
imp 1521 1988
imp 230 7180
all 7181
= 5 6263
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 6262 7187
imp 7188 89
= 1329 5734
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 5732 7194
imp 7195 89
= 122 5734
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 5732 7201
imp 7202 89
imp 7196 7203
imp 713 7204
all 7205
all 7206
imp 7207 89
imp 7189 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 6673 7213
imp 7182 7214
imp 7179 7215
all 7216
= 1381 1678
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 1676 7222
imp 7223 89
imp 7224 1692
imp 713 7225
all 7226
all 7227
imp 7228 89
imp 1670 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 1521 7234
imp 1663 7235
imp 281 7236
all 7237
all 7238
spec 1708 5 2427
spec 7239 122 7240
spec 7217 17 7241
spec 7175 1 7242
mp 1554 7243 2427
= 8 1329
imp 7245 89
all 7246
imp 7247 89
imp 7248 7130
imp 230 7249
spec 7250 1 2427
mp 230 7251 2427
= 138 739
imp 7253 89
all 7254
imp 7255 89
= 25 333
imp 7257 89
all 7258
imp 7259 89
imp 6518 118
imp 7260 7261
spec 135 1 2427
spec 134 122 7263
spec 7262 333 7264
mp 1558 7265 2427
mp 7256 7266 2427
mp 6673 7252 7267
intro 7268
intro 7269
gen 7270
mp 1565 7244 7271
= 6540 137
imp 7273 89
all 7274
imp 7275 89
imp 6560 118
imp 5881 7277
spec 134 739 7263
spec 7278 122 7279
* 331 1329
s 7281
= 7 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 5
= 1381 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
= 8 1381
imp 7296 89
all 7297
imp 7298 89
imp 7295 7299
= 8 1804
imp 7301 89
all 7302
imp 7303 89
imp 1813 7304
all 7305
= 8 2067
imp 7307 89
all 7308
imp 7309 89
imp 6251 7310
all 7311
all 7312
spec 1713 739 2427
spec 7313 333 7314
spec 7306 17 7315
spec 7300 1 7316
mp 5672 7317 2427
mp 7248 7280 7318
mp 7276 7319 2427
mp 1558 7272 7320
imp 5764 7162
imp 5251 7322
all 7323
all 7324
imp 7325 89
all 7326
imp 7327 89
spec 7326 1 2427
= 5 333
imp 7330 89
= 354 1329
imp 7332 89
all 7333
imp 7334 89
= 739 6389
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 6388 7340
imp 7341 89
= 137 6389
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 6388 7347
imp 7348 89
imp 7342 7349
imp 7335 7350
= 333 5734
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 5732 7356
imp 7357 89
imp 7196 7358
imp 2007 7359
all 7360
spec 7361 5 2427
spec 7351 1 7362
mp 1765 7363 2427
* 238 2067
s 7365
= 7 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 5
= 2072 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
imp 7379 7342
imp 7335 7380
imp 5788 7196
imp 2007 7382
all 7383
spec 7384 5 2427
spec 7381 1 7385
mp 1765 7386 2427
mp 5741 7387 2427
mp 6855 7364 7388
intro 7389
= 25 739
imp 7391 89
all 7392
imp 7393 89
spec 5883 333 5884
spec 5890 333 5891
mp 1328 7396 2427
mp 7394 7395 7397
mp 7331 7398 2427
mp 1765 7390 7399
mp 6735 2427 7400
intro 7401
* 6 1381
s 7403
= 179 7404
imp 7405 89
all 7406
imp 7407 89
* 1 7404
+ 7409 17
= 137 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
subst 301 5 333 2427 5918
* 1324 1804
s 7419
= 7 7420
imp 7421 89
all 7422
imp 7423 89
* 1 7420
+ 7425 5
= 2067 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
* 2279 1381
s 7434
= 7 7435
imp 7436 89
all 7437
imp 7438 89
* 1 7435
+ 7440 5
= 137 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7439 7446
imp 7447 89
= 332 7420
imp 7449 89
all 7450
imp 7451 89
+ 7425 137
= 2067 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
* 2279 2067
s 7461
= 2027 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 333
= 2072 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
= 7 7462
imp 7476 89
all 7477
imp 7478 89
+ 7467 5
= 2072 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
= 137 1
imp 7487 7488
imp 7475 7489
* 2653 2072
s 7491
= 179 7492
imp 7493 89
all 7494
imp 7495 89
* 1 7492
+ 7497 17
= 2311 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
= 7 7492
imp 7506 89
all 7507
imp 7508 89
+ 7497 5
= 2311 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
imp 7517 114
imp 7505 7518
all 7519
* 238 2311
s 7521
= 179 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 17
= 2685 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
= 7 7522
imp 7536 89
all 7537
imp 7538 89
+ 7527 5
= 2685 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
imp 7547 114
imp 7535 7548
all 7549
all 7550
= 2878 1217
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 1215 7556
imp 7557 89
= 2878 1229
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 1228 7563
imp 7564 89
imp 7565 114
imp 7558 7566
all 7567
all 7568
all 7569
spec 1242 1804 2427
spec 7570 1381 7571
spec 7551 333 7572
spec 7520 122 7573
spec 7490 1 7574
mp 7460 7575 2427
mp 7433 7576 2427
subst 7448 122 1 7577 2427
intro 7578
* 6 2067
s 7580
= 179 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 17
= 2072 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
refl 333
law 7595
subst 1989 333 5 7418 7596
subst 7594 5 333 7597 2427
mp 7433 7579 7598
subst 7417 333 5 7418 7599
mp 6735 2427 7600
intro 7601
mp 7331 7402 7602
intro 7603
dne 7604
intro 7605
intro 7606
gen 7607
gen 7608
mp 7099 7329 7609
intro 7610
intro 7611
mp 7121 2427 2427
intro 7613
intro 7614
mp 7123 2427 7615
intro 7616
dne 7617
mp 7121 7612 7618
intro 7619
mp 7117 2427 2427
intro 7621
intro 7622
mp 7123 2427 7623
intro 7624
dne 7625
mp 7117 7620 7626
intro 7627
mp 7124 7628 2427
mp 7328 2427 7629
intro 7630
gen 7631
mp 7126 7321 7632
intro 7633
dne 7634
mp 7102 2427 7635
intro 7636
gen 7637
mp 7078 7095 7638
intro 7639
dne 7640
mp 7076 2427 7641
intro 7642
gen 7643
mp 6981 7069 7644
intro 7645
dne 7646
intro 7647
= 25 178
imp 7649 89
all 7650
imp 7651 89
imp 196 118
imp 7652 7653
spec 134 203 7263
spec 7654 17 7655
spec 112 1 2427
mp 112 7656 7657
mp 260 7658 2427
mp 1521 7648 7659
intro 7660
intro 7661
gen 7662
mp 7005 7068 7663
mp 6984 6992 7664
intro 7665
intro 7666
intro 7667
gen 7668
gen 7669
gen 7670
gen 7671
mp 1747 6971 7672
intro 7673
mp 1192 2427 2427
intro 7675
intro 7676
mp 1194 2427 7677
intro 7678
dne 7679
+ 5 1187
= 7681 137
spec 7258 1187 2427
* 5 1211
+ 17 7684
= 7685 1
= 1 333
refl 137
law 7688
subst 7687 137 1188 2427 7689
= 25 42
spec 15 5 2427
spec 7691 1187 7692
subst 7686 1188 137 7690 7693
mp 7682 7683 7694
intro 7695
mp 7260 2427 7696
intro 7697
gen 7698
mp 1191 7680 7699
intro 7700
dne 7701
intro 7702
gen 7703
gen 7704
gen 7705
gen 7706
mp 1714 7674 7707
intro 7708
* 6 333
s 7710
* 7711 1
* 7104 17
s 7713
= 7712 7714
imp 7715 89
all 7716
imp 7717 89
imp 392 7718
all 7719
imp 7720 89
all 7721
imp 214 1562
imp 230 7723
all 7724
* 6 739
s 7726
* 7727 1
* 5659 17
s 7729
= 7728 7730
imp 7731 89
all 7732
imp 7733 89
imp 260 7734
all 7735
imp 7736 89
all 7737
imp 7738 89
imp 7725 7739
imp 1554 7740
spec 1622 17 2427
spec 7741 5 7742
mp 281 7743 2427
mp 1663 7744 2427
= 354 7104
imp 7746 89
all 7747
imp 7748 89
+ 7109 122
= 5 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 1780 6735
imp 1765 7758
all 7759
all 7760
imp 7761 89
imp 7757 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
* 1211 5
s 7768
* 1210 333
+ 7770 17
* 7769 7771
+ 333 7772
= 7773 1217
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 1215 7778
imp 7779 89
* 7135 122
s 7781
* 7134 1329
+ 7783 137
* 7782 7784
+ 1329 7785
= 7786 1678
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 1676 7791
imp 7792 89
imp 1685 7793
imp 713 7794
all 7795
all 7796
imp 7797 89
imp 7780 7798
imp 7799 89
s 1196
* 1181 137
+ 7802 5
* 7801 7803
+ 137 7804
spec 7765 7805 2427
= 25 1210
imp 7807 89
all 7808
imp 7809 89
imp 131 5889
spec 185 5 2427
spec 7811 1181 7812
= 138 1210
imp 7814 89
all 7815
imp 7816 89
= 25 137
imp 7818 89
all 7819
imp 7820 89
= 123 333
imp 7822 89
all 7823
imp 7824 89
imp 6518 131
imp 7825 7826
= 138 17
imp 7828 89
all 7829
imp 7830 89
imp 118 1718
imp 7831 7832
all 7833
spec 135 5 2427
spec 7834 122 7835
spec 7827 1181 7836
mp 7821 7837 2427
+ 5543 1
= 7839 1210
imp 7840 89
all 7841
imp 7842 89
= 138 5543
imp 7844 89
all 7845
imp 7846 89
* 51 333
= 3947 7848
imp 7849 89
all 7850
imp 7851 89
+ 7848 1
= 7853 5
imp 7854 89
all 7855
imp 7856 89
imp 7857 6518
imp 7852 7858
= 3970 17
imp 7860 89
all 7861
imp 7862 89
imp 118 6529
imp 7863 7864
all 7865
spec 135 122 2427
spec 7866 5520 7867
spec 7859 1181 7868
= 122 5520
imp 7488 6518
spec 120 122 2427
spec 7871 5520 7872
= 1 5543
spec 56 122 2427
refl 5520
law 7876
subst 7874 5520 122 7875 7877
mp 7870 7873 7878
mp 7847 7869 7879
= 138 137
imp 7881 89
all 7882
imp 7883 89
= 226 238
imp 7885 89
all 7886
imp 7887 89
= 226 331
imp 7889 89
all 7890
imp 7891 89
= 7853 339
imp 7893 89
all 7894
imp 7895 89
imp 6518 7896
imp 7892 7897
= 226 334
imp 7899 89
all 7900
imp 7901 89
+ 5558 1
= 7903 1401
imp 7904 89
all 7905
imp 7906 89
imp 118 7907
imp 7902 7908
all 7909
= 7903 158
imp 7911 89
all 7912
imp 7913 89
imp 118 7914
imp 281 7915
all 7916
all 7917
spec 167 51 2427
spec 7918 178 7919
spec 7910 122 7920
spec 7898 122 7921
spec 236 17 2427
mp 7888 7922 7923
spec 102 122 2427
mp 7884 7924 7925
mp 7843 7880 7926
mp 7817 7838 7927
mp 7810 7813 7928
mp 1215 2427 7929
* 1 7803
+ 7931 137
* 7932 1182
+ 7933 5
= 7805 7934
spec 7775 7932 2427
s 1637
* 7937 7771
+ 333 7938
* 1 7771
+ 7940 333
* 7941 1211
+ 7942 17
= 7939 7943
* 7104 1
s 7945
* 7103 739
+ 7947 5
* 7946 7948
+ 739 7949
* 1 7948
+ 7951 739
* 7952 7104
+ 7953 5
= 7950 7954
all 7955
* 7135 1
s 7957
* 7134 17
+ 7959 5
* 7958 7960
+ 17 7961
* 1 7960
+ 7963 17
* 7964 7135
+ 7965 5
= 7962 7966
all 7967
all 7968
spec 1635 1181 2427
spec 7969 137 7970
spec 7956 5 7971
spec 7944 1 7972
mp 7935 7936 7973
intro 7974
mp 7777 7930 7975
intro 7976
mp 7780 2427 7977
* 1672 1
= 7979 7785
imp 7980 89
all 7981
imp 7982 89
* 6226 1
= 7984 5
imp 7985 89
all 7986
imp 7987 89
+ 1381 5
= 7989 6263
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 6262 7994
imp 7995 89
imp 7988 7996
imp 6270 7997
+ 7947 122
* 7714 7999
= 179 6272
imp 8001 89
all 8002
imp 8003 89
+ 6277 17
= 1804 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
* 6272 1
= 8013 5
imp 8014 89
all 8015
imp 8016 89
+ 1804 5
= 8018 8005
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8004 8023
imp 8024 89
imp 8017 8025
imp 8012 8026
all 8027
= 179 6863
imp 8029 89
all 8030
imp 8031 89
+ 6868 17
= 2067 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
* 6863 1
= 8041 5
imp 8042 89
all 8043
imp 8044 89
+ 2067 5
= 8046 8033
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8032 8051
imp 8052 89
imp 8045 8053
imp 8040 8054
all 8055
all 8056
= 2072 1217
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 1215 8062
imp 8063 89
+ 2072 5
= 8065 1217
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 1215 8070
imp 8071 89
imp 1641 8072
imp 8064 8073
all 8074
all 8075
all 8076
spec 1655 739 2427
spec 8077 333 8078
spec 8057 5 8079
spec 8028 1 8080
spec 7998 8000 8081
mp 1685 8082 2427
= 7979 7782
imp 8084 89
all 8085
imp 8086 89
* 1324 1329
s 8088
* 8089 137
s 8090
= 7984 8091
imp 8092 89
all 8093
imp 8094 89
* 8091 5
= 7984 8096
imp 8097 89
all 8098
imp 8099 89
imp 8095 8100
= 8013 17
imp 8102 89
all 8103
imp 8104 89
= 8013 69
imp 8106 89
all 8107
imp 8108 89
imp 8105 8109
all 8110
spec 1516 7711 2427
spec 8111 7714 8112
spec 8101 7999 8113
* 6 1329
s 8115
* 8116 1
= 8117 8091
imp 8118 89
all 8119
imp 8120 89
imp 4948 8121
spec 8122 5 2427
mp 713 8123 2427
mp 8087 8114 8124
mp 7983 8083 8125
intro 8126
intro 8127
gen 8128
gen 8129
mp 7797 7978 8130
intro 8131
mp 7800 7806 8132
intro 8133
mp 7767 2427 8134
intro 8135
gen 8136
mp 7722 7745 8137
intro 8138
dne 8139
intro 8140
intro 8141
intro 8142
gen 8143
gen 8144
gen 8145
gen 8146
mp 1709 7709 8147
intro 8148
mp 1215 2427 2427
intro 8150
intro 8151
mp 1223 2427 8152
intro 8153
dne 8154
mp 1215 2427 8155
mp 1221 2427 2427
intro 8157
intro 8158
mp 1223 2427 8159
intro 8160
dne 8161
+ 739 17
= 8163 7750
imp 8164 89
all 8165
imp 8166 89
= 7945 17
imp 8168 89
all 8169
+ 1329 122
+ 7140 137
= 8171 8172
imp 8173 89
all 8174
imp 8175 89
* 8 7104
+ 8177 122
= 8163 8178
spec 8174 8 2427
* 18 7135
+ 8181 137
= 6789 8182
* 5 7104
+ 8184 122
subst 2229 739 8185 2427 4020
* 17 7135
+ 8187 137
+ 8188 1
= 8189 8182
* 7135 5
= 1 8191
refl 7945
law 8193
subst 8192 7945 17 2427 8194
subst 276 17 7945 8195 4613
+ 8188 8191
= 8197 1
* 137 333
* 1 8199
* 1 333
* 5 8199
+ 1470 122
+ 8202 8203
+ 5 8204
+ 8201 8205
+ 8200 8206
+ 1 8207
= 1 8182
= 8182 1
+ 8202 1470
+ 5 8211
+ 8201 8212
+ 8200 8213
+ 1 8214
+ 8215 122
* 333 739
* 5 8217
* 17 8217
* 17 739
+ 8219 8220
+ 17 8221
+ 1263 8222
+ 8218 8223
+ 5 8224
+ 8225 137
= 8226 1
+ 8214 122
+ 1 8228
+ 8224 137
+ 5 8230
= 8231 8
= 8230 1
+ 8213 122
+ 8200 8234
+ 8223 137
+ 8218 8236
+ 8218 1
= 8237 8238
= 8236 1
+ 8212 122
+ 8201 8241
+ 8222 137
+ 1263 8243
+ 1263 1
= 8244 8245
= 8243 1
+ 8211 122
+ 5 8248
+ 8221 137
+ 17 8250
= 8251 25
+ 8221 1
+ 8220 1
+ 8219 8254
= 8253 8255
* 739 1329
* 122 8257
+ 8258 5
+ 8259 1
+ 8258 8
= 8260 8261
all 8262
spec 23 8202 2427
spec 8263 1470 8264
spec 8256 122 8265
refl 8249
law 8267
subst 8252 8248 8204 8266 8268
+ 8222 1
+ 17 8253
= 8270 8271
+ 122 8
= 169 8273
all 8274
spec 23 5 2427
spec 8275 8211 8276
spec 8272 122 8277
subst 8247 8249 8205 8269 8278
refl 8242
law 8280
subst 8246 8241 8205 8279 8281
+ 8223 1
+ 1263 8270
= 8283 8284
* 17 1329
+ 8286 5
+ 8287 1
+ 8286 8
= 8288 8289
all 8290
spec 23 8201 2427
spec 8291 8212 8292
spec 8285 122 8293
subst 8240 8242 8206 8282 8294
refl 8235
law 8296
subst 8239 8234 8206 8295 8297
+ 8224 1
+ 8218 8283
= 8299 8300
* 17 8257
+ 8302 5
+ 8303 1
+ 8302 8
= 8304 8305
all 8306
spec 23 8200 2427
spec 8307 8213 8308
spec 8301 122 8309
subst 8233 8235 8207 8298 8310
refl 8229
law 8312
subst 8232 8228 8207 8311 8313
+ 8225 1
+ 5 8299
= 8315 8316
spec 23 1 2427
spec 22 8214 8318
spec 8317 122 8319
subst 8227 8229 8208 8314 8320
= 8182 4025
= 8181 1
+ 8199 333
+ 51 8324
* 13 8325
+ 5 17
+ 8217 739
+ 51 8328
* 8327 8329
= 8330 1
+ 8200 8201
+ 1 8332
+ 8333 8212
+ 8218 1263
+ 5 8335
+ 8336 8222
= 8337 1
+ 8332 8212
+ 1 8339
+ 8335 8222
+ 5 8341
= 8342 8
+ 8335 1
+ 8218 8245
= 8344 8345
spec 8307 8201 8308
spec 8346 8212 8347
refl 8340
law 8349
subst 8343 8339 8214 8348 8350
+ 8336 1
+ 5 8344
= 8352 8353
spec 22 8332 8318
spec 8354 8212 8355
subst 8338 8340 8215 8351 8356
* 1 8325
* 5 8325
+ 8358 8359
* 5 8329
* 17 8329
+ 8361 8362
= 8363 1
+ 8333 8359
+ 8336 8362
= 8366 8352
= 8362 1
* 5 8324
+ 1881 8369
* 17 51
* 17 8328
+ 8371 8372
= 8373 1
+ 5 8369
+ 17 8372
= 8376 25
+ 8217 1
* 17 8378
+ 8219 70
= 8379 8380
* 122 8
+ 158 282
= 8382 8383
all 8384
spec 74 5 2427
spec 8385 8199 8386
spec 8381 333 8387
refl 8375
law 8389
subst 8377 8369 8211 8388 8390
+ 1 8372
= 8373 8392
spec 53 5 2427
refl 8370
law 8395
subst 8393 1881 5 8394 8396
subst 8374 8375 8212 8391 8397
* 17 226
+ 8371 70
= 8399 8400
spec 8385 51 8386
spec 8401 8324 8402
subst 8368 8370 8212 8398 8403
refl 8365
law 8405
subst 8367 8359 8212 8404 8406
+ 1 8362
= 8363 8408
= 8361 1
* 1 8324
+ 52 8411
* 5 8328
+ 1881 8413
= 8414 1
+ 1 8411
+ 5 8413
= 8417 8
* 5 8378
+ 8218 59
= 8419 8420
spec 74 1 2427
spec 73 8199 8422
spec 8421 333 8423
refl 8416
law 8425
subst 8418 8411 8332 8424 8426
+ 1 8413
= 8414 8428
spec 53 1 2427
refl 8412
law 8431
subst 8429 52 1 8430 8432
subst 8415 8416 8333 8427 8433
* 5 226
+ 1881 59
= 8435 8436
spec 73 51 8422
spec 8437 8324 8438
subst 8410 8412 8333 8434 8439
refl 8360
law 8441
subst 8409 8358 8333 8440 8442
subst 8364 8365 8334 8407 8443
* 8327 1
+ 59 70
= 8445 8446
spec 80 1 2427
spec 79 5 8448
spec 8447 8325 8449
subst 8331 8360 8334 8444 8450
subst 8331 8334 8215 8357 8451
* 13 7104
* 8327 7135
= 8454 8445
= 7135 1
+ 8324 51
+ 8328 51
= 8458 1
+ 51 333
+ 8199 8460
+ 8217 226
+ 51 8378
= 8462 8463
+ 8257 8
+ 8257 1
+ 5 8466
= 8465 8467
all 8468
spec 34 8199 2427
spec 8469 51 8470
spec 8464 333 8471
+ 8199 3978
+ 739 51
+ 8217 8474
= 8475 8378
+ 1 739
= 3970 8477
spec 15 333 2427
spec 8478 51 8479
refl 8473
law 8481
subst 8476 3978 8460 8480 8482
+ 8328 1
+ 8217 3970
= 8484 8485
+ 8257 5
+ 8487 1
= 8488 8465
all 8489
spec 23 8199 2427
spec 8490 333 8491
spec 8486 51 8492
subst 8459 8473 8461 8483 8493
subst 8459 8461 8325 8472 8494
s 8324
= 1 8458
+ 8324 0
s 8498
+ 8328 0
s 8500
= 8501 203
add0 8324
law 8503
refl 8499
law 8505
subst 8502 8498 8324 8504 8506
addS 8324 0
law 8508
subst 8459 8499 8496 8507 8509
refl 8457
law 8511
subst 8497 8457 8496 8510 8512
= 7135 203
= 7134 1
* 3964 333
* 8460 739
= 8517 1
+ 333 8199
spec 8478 8199 8479
+ 7848 8199
* 51 739
+ 8522 8217
+ 1 8217
= 8523 8524
spec 56 333 2427
refl 8521
law 8527
subst 8525 7848 333 8526 8528
* 8460 1
+ 55 576
= 8530 8531
spec 4589 137 4590
spec 8532 333 8533
subst 8518 8521 8519 8529 8534
subst 8518 8519 8324 8520 8535
* 1 739
= 7134 8537
= 334 1
= 1 3978
= 3978 1
+ 333 0
s 8542
= 8543 203
add0 137
law 8545
refl 4033
law 8547
subst 8544 4032 137 8546 8548
addS 137 0
law 8550
subst 8541 4033 331 8549 8551
refl 3955
law 8553
subst 8540 3955 331 8552 8554
subst 8539 3955 3964 3984 8555
refl 7103
law 8557
subst 8538 331 3964 8556 8558
subst 8515 8516 8324 8536 8559
refl 7104
law 8561
subst 8514 7103 8324 8560 8562
subst 8456 8496 8457 8513 8563
subst 8456 8457 8325 8495 8564
refl 8453
law 8566
subst 8455 7104 8325 8565 8567
= 8181 7140
spec 7691 1 7692
refl 8177
law 8571
subst 8569 8 13 8570 8572
subst 8323 8453 8326 8568 8573
subst 8323 8326 8215 8452 8574
refl 8178
law 8576
subst 8322 8177 8215 8575 8577
subst 8210 8216 8208 8321 8578
subst 8209 8178 8208 8579 8577
+ 8205 8333
+ 8220 137
+ 8219 8582
+ 17 8583
+ 8584 8336
= 8585 1
+ 8201 8204
+ 8200 8587
+ 1 8588
+ 5 8589
+ 1263 8583
+ 8218 8591
+ 5 8592
+ 17 8593
= 8594 1
+ 5 8588
+ 1 8596
+ 17 8592
+ 5 8598
= 8599 8
= 8598 1
+ 5 8587
+ 8200 8602
+ 17 8591
+ 8218 8604
= 8605 8238
+ 17 8245
+ 1263 25
= 8607 8608
+ 5 123
= 8273 8610
all 8611
spec 34 5 2427
spec 8612 8201 8613
spec 8609 8204 8614
refl 8603
law 8616
subst 8606 8602 8206 8615 8617
+ 17 8238
+ 8218 25
= 8619 8620
spec 8612 8200 8613
spec 8621 8587 8622
subst 8601 8603 8207 8618 8623
refl 8597
law 8625
subst 8600 8596 8207 8624 8626
spec 8612 1 8613
spec 32 8588 8628
subst 8595 8597 8208 8627 8629
+ 8204 8333
+ 5 8631
+ 8583 8336
+ 17 8633
= 8634 25
= 8633 1
+ 8201 8203
+ 8200 8637
+ 1 8638
+ 8202 8639
+ 1263 8582
+ 8218 8641
+ 5 8642
+ 8219 8643
= 8644 1
+ 8202 8638
+ 1 8646
+ 8219 8642
+ 5 8648
= 8649 8
= 8648 1
+ 8202 8637
+ 8200 8652
+ 8219 8641
+ 8218 8654
= 8655 8238
+ 8219 8245
+ 8219 1
+ 1263 8658
= 8657 8659
+ 8258 1
+ 5 8661
= 8261 8662
all 8663
spec 34 8202 2427
spec 8664 8201 8665
spec 8660 8203 8666
refl 8653
law 8668
subst 8656 8652 8587 8667 8669
+ 8219 8238
+ 8218 8658
= 8671 8672
spec 8664 8200 8665
spec 8673 8637 8674
subst 8651 8653 8588 8670 8675
refl 8647
law 8677
subst 8650 8646 8588 8676 8678
+ 8219 8
+ 5 8658
= 8680 8681
spec 8664 1 8665
spec 8682 8638 8683
subst 8645 8647 8589 8679 8684
+ 8203 8333
+ 8202 8686
+ 8582 8336
+ 8219 8688
= 8689 8658
= 8688 1
+ 8201 122
+ 8200 8692
+ 1 8693
+ 1470 8694
+ 1263 137
+ 8218 8696
+ 5 8697
+ 8220 8698
= 8699 1
+ 1470 8693
+ 1 8701
+ 8220 8697
+ 5 8703
= 8704 8
= 8703 1
+ 1470 8692
+ 8200 8707
+ 8220 8696
+ 8218 8709
= 8710 8238
+ 8220 8245
+ 1263 8254
= 8712 8713
* 122 1329
+ 8715 8
+ 8715 1
+ 5 8717
= 8716 8718
all 8719
spec 34 1470 2427
spec 8720 8201 8721
spec 8714 122 8722
refl 8708
law 8724
subst 8711 8707 8637 8723 8725
+ 8220 8238
+ 8218 8254
= 8727 8728
spec 8720 8200 8721
spec 8729 8692 8730
subst 8706 8708 8638 8726 8731
refl 8702
law 8733
subst 8705 8701 8638 8732 8734
+ 8220 8
+ 5 8254
= 8736 8737
spec 8720 1 8721
spec 8738 8693 8739
subst 8700 8702 8639 8735 8740
+ 122 8333
+ 1470 8742
+ 137 8336
+ 8220 8744
= 8745 8254
= 8744 1
+ 122 8332
+ 1 8748
+ 137 8335
+ 5 8750
= 8751 8
= 8750 1
+ 122 8201
+ 8200 8754
+ 137 1263
+ 8218 8756
= 8757 8238
spec 4026 8201 4027
refl 8755
law 8760
subst 8758 8754 8692 8759 8761
+ 137 8238
+ 8218 138
= 8763 8764
+ 333 8
+ 5 3947
= 8766 8767
all 8768
spec 34 122 2427
spec 8769 8200 8770
spec 8765 8201 8771
subst 8753 8755 8693 8762 8772
refl 8749
law 8774
subst 8752 8748 8693 8773 8775
+ 137 8
+ 5 138
= 8777 8778
spec 8769 1 8770
spec 8779 8332 8780
subst 8747 8749 8694 8776 8781
refl 8743
law 8783
subst 8746 8742 8694 8782 8784
+ 8582 1
+ 8220 138
= 8786 8787
+ 8715 5
+ 8789 1
= 8790 8716
all 8791
spec 23 1470 2427
spec 8792 122 8793
spec 8788 8333 8794
subst 8691 8743 8695 8785 8795
subst 8691 8695 8639 8741 8796
refl 8687
law 8798
subst 8690 8686 8639 8797 8799
+ 8583 1
+ 8219 8786
= 8801 8802
spec 8263 8203 8264
spec 8803 8333 8804
subst 8636 8687 8640 8800 8805
subst 8636 8640 8589 8685 8806
refl 8632
law 8808
subst 8635 8631 8589 8807 8809
+ 8584 1
+ 17 8801
= 8811 8812
spec 8275 8204 8276
spec 8813 8333 8814
subst 8586 8632 8590 8810 8815
subst 8586 8590 8208 8630 8816
+ 8205 7945
+ 8584 8191
= 8819 8811
= 8191 1
* 8325 1
* 8329 5
= 8823 1
* 8324 1
+ 55 8825
* 8328 5
+ 1244 8827
= 8828 1
+ 1 8825
+ 5 8827
= 8831 8
= 8827 1
* 8199 1
+ 8834 576
* 8217 5
+ 8836 740
= 8837 1
+ 8200 576
+ 8218 740
= 8840 8238
= 742 8537
spec 66 333 2427
spec 8842 1 8843
refl 8839
law 8845
subst 8841 576 8201 8844 8846
+ 1 740
= 8837 8848
= 8836 1
* 137 8201
* 333 1263
= 8852 1
* 1 137
* 8854 333
* 1470 1
* 5 576
= 8856 8857
spec 86 1 2427
spec 85 137 8859
spec 8858 333 8860
* 527 333
* 573 739
= 8863 8537
= 576 8201
spec 66 137 2427
spec 8865 1 8866
refl 8862
law 8868
subst 8864 527 8854 8867 8869
= 1 8863
* 573 1
* 333 59
= 8872 8873
* 740 1
* 739 59
= 8875 8876
all 8877
spec 86 137 2427
spec 8878 1 8879
spec 8874 333 8880
subst 8871 8862 8851 8881 8869
subst 8853 8862 8855 8870 8882
subst 8853 8855 8200 8861 8883
* 137 576
* 333 740
= 8886 576
refl 8885
law 8888
subst 8887 576 8201 8844 8889
* 8217 1
* 333 742
= 8891 8892
spec 8878 333 8879
spec 8893 1 8894
subst 8850 8885 8851 8890 8895
subst 8850 8851 8200 8884 8896
refl 8835
law 8898
subst 8849 8834 8200 8897 8899
subst 8838 8839 8332 8847 8900
* 8328 1
+ 8891 742
= 8902 8903
* 8487 1
* 8257 1
+ 8906 59
= 8905 8907
all 8908
spec 80 8199 2427
spec 8909 333 8910
spec 8904 1 8911
subst 8833 8835 8332 8901 8912
refl 8830
law 8914
subst 8832 8825 8332 8913 8915
+ 1 8827
= 8828 8917
refl 8826
law 8919
subst 8918 55 1 4830 8920
subst 8829 8830 8333 8916 8921
* 8329 1
+ 55 8902
= 8923 8924
spec 4589 8324 4590
spec 8925 1 8926
subst 8824 8826 8333 8922 8927
= 8191 64
subst 8929 7104 8325 8565 8194
subst 8821 8822 8333 8928 8930
refl 8818
law 8932
subst 8820 7945 8333 8931 8933
+ 1 8191
= 8197 8935
= 8188 1
= 8188 4025
= 8187 1
= 8187 70
refl 8184
law 8941
subst 8940 7104 8325 8565 8942
subst 8939 8359 8212 8404 8943
refl 8185
law 8945
subst 8938 8184 8212 8944 8946
subst 8937 8241 8205 8279 8947
+ 8185 7945
refl 8949
law 8950
subst 8936 8185 8205 8948 8951
subst 8198 8818 8581 8934 8952
subst 8198 8581 8208 8817 8953
subst 8198 8208 8178 8580 8954
subst 8190 7945 17 8196 8955
subst 8183 8185 739 8186 8956
mp 8179 8180 8957
intro 8958
mp 8176 2427 8959
intro 8960
gen 8961
mp 8170 2427 8962
intro 8963
dne 8964
mp 8167 2427 8965
intro 8966
gen 8967
mp 1220 8162 8968
intro 8969
dne 8970
mp 1646 8156 8971
intro 8972
intro 8973
intro 8974
gen 8975
gen 8976
gen 8977
gen 8978
gen 8979
mp 1656 8149 8980
intro 8981
* 1748 360
+ 122 8983
= 8984 1
* 5 122
* 1 8986
* 17 122
* 1 8988
* 122 122
* 17 8990
* 1 8991
+ 17 8988
+ 5 8993
+ 8992 8994
+ 8989 8995
+ 8987 8996
+ 64 8997
* 5 360
+ 8999 122
* 9000 331
+ 9001 17
= 1 9002
= 9002 1
+ 8992 8993
+ 8989 9005
+ 8987 9006
+ 64 9007
+ 9008 5
* 5 17
* 5 5382
* 5 4831
* 137 137
* 122 9013
* 5 9014
+ 122 4831
+ 9015 9016
+ 9012 9017
+ 9011 9018
+ 9010 9019
+ 9020 17
= 9021 1
+ 9007 5
+ 64 9023
+ 9019 17
+ 9010 9025
+ 9010 1
= 9026 9027
= 9025 1
+ 9006 5
+ 8987 9030
+ 9018 17
+ 9011 9032
+ 9011 1
= 9033 9034
= 9032 1
+ 9005 5
+ 8989 9037
+ 9017 17
+ 9012 9039
+ 9012 1
= 9040 9041
= 9039 1
+ 8993 5
+ 8992 9044
+ 9016 17
+ 9015 9046
+ 9015 1
= 9047 9048
= 9046 1
+ 5 8988
+ 17 9051
+ 122 25
+ 17 123
= 9053 9054
all 8779
spec 34 17 2427
spec 9056 5 9057
spec 9055 8988 9058
+ 8988 5
+ 17 9060
+ 4831 17
+ 122 9062
= 9063 123
+ 4831 1
+ 1 4831
= 9065 9066
spec 15 8988 2427
spec 9067 5 9068
refl 9061
law 9070
subst 9064 9060 9051 9069 9071
+ 9016 1
+ 122 9065
= 9073 9074
+ 6603 1
= 9076 8777
all 9077
spec 23 17 2427
spec 9078 8988 9079
spec 9075 5 9080
subst 9050 9061 9052 9072 9081
subst 9050 9052 8994 9059 9082
refl 9045
law 9084
subst 9049 9044 8994 9083 9085
+ 9017 1
+ 9015 9073
= 9087 9088
* 333 333
* 137 9090
* 17 9091
+ 9092 5
+ 9093 1
+ 9092 8
= 9094 9095
all 9096
spec 23 8992 2427
spec 9097 8993 9098
spec 9089 5 9099
subst 9043 9045 8995 9086 9100
refl 9038
law 9102
subst 9042 9037 8995 9101 9103
+ 9018 1
+ 9012 9087
= 9105 9106
* 17 8199
+ 9108 5
+ 9109 1
+ 9108 8
= 9110 9111
all 9112
spec 23 8989 2427
spec 9113 9005 9114
spec 9107 5 9115
subst 9036 9038 8996 9104 9116
refl 9031
law 9118
subst 9035 9030 8996 9117 9119
+ 9019 1
+ 9011 9105
= 9121 9122
* 17 1850
+ 9124 5
+ 9125 1
+ 9124 8
= 9126 9127
all 9128
spec 23 8987 2427
spec 9129 9006 9130
spec 9123 5 9131
subst 9029 9031 8997 9120 9132
refl 9024
law 9134
subst 9028 9023 8997 9133 9135
+ 9020 1
+ 9010 9121
= 9137 9138
+ 9060 1
+ 8988 8
= 9140 9141
all 9142
spec 23 64 2427
spec 9143 9007 9144
spec 9139 5 9145
subst 9022 9024 8998 9136 9146
= 9002 42
= 9001 1
+ 8989 17
+ 64 9150
* 9151 4023
+ 9012 122
+ 9010 9153
* 9154 3964
= 9155 1
+ 64 8987
+ 9157 9006
+ 9010 9011
+ 9159 1
+ 9010 9034
= 9160 9161
spec 9143 8987 9144
spec 9162 9006 9163
* 64 4023
* 9150 4023
+ 9165 9166
* 9010 3964
* 9153 3964
+ 9168 9169
= 9170 1
+ 9157 9166
+ 9159 9169
= 9173 9160
= 9169 1
+ 8989 8992
+ 9176 8993
+ 9012 9015
+ 9178 1
+ 9012 9048
= 9179 9180
spec 9113 8992 9114
spec 9181 8993 9182
* 8989 4023
* 17 4023
+ 9184 9185
* 9012 3964
* 122 3964
+ 9187 9188
= 9189 1
+ 9176 9185
+ 9178 9188
= 9192 9179
= 9188 1
+ 8371 8988
+ 5209 4831
= 9196 9066
spec 53 17 2427
refl 9195
law 9199
subst 9197 8371 17 9198 9200
* 122 226
+ 5209 282
= 9202 9203
* 137 8
+ 369 527
= 9205 9206
all 9207
spec 74 17 2427
spec 9208 51 9209
spec 9204 122 9210
subst 9194 9195 8993 9201 9211
refl 9191
law 9213
subst 9193 9185 8993 9212 9214
+ 1 9188
= 9189 9216
= 9187 1
* 8989 51
* 8989 122
+ 9219 9220
* 9012 51
* 9012 137
+ 9222 9223
= 9224 1
+ 8989 9220
+ 9012 9223
= 9227 9041
= 9223 1
* 8988 122
* 1 9230
* 4831 137
* 5 9232
= 9233 59
* 4831 1
* 122 527
= 9235 9236
* 369 1
* 137 59
= 9238 9239
all 9240
spec 86 17 2427
spec 9241 122 9242
spec 9237 122 9243
refl 9231
law 9245
subst 9234 9230 8991 9244 9246
* 9012 1
* 5 9235
= 9248 9249
spec 85 8988 8859
spec 9250 122 9251
subst 9229 9231 8992 9247 9252
refl 9226
law 9254
subst 9228 9220 8992 9253 9255
+ 1 9223
= 9224 9257
spec 53 8989 2427
refl 9221
law 9260
subst 9258 9219 8989 9259 9261
subst 9225 9226 9176 9256 9262
* 9012 226
+ 9222 9248
= 9264 9265
* 9108 8
* 9108 5
* 9108 1
+ 9268 9269
= 9267 9270
all 9271
spec 74 8989 2427
spec 9272 51 9273
spec 9266 122 9274
subst 9218 9221 9176 9263 9275
refl 9186
law 9277
subst 9217 9184 9176 9276 9278
subst 9190 9191 9177 9215 9279
* 9153 1
+ 9248 282
= 9281 9282
* 9109 1
+ 9269 59
= 9284 9285
all 9286
spec 80 8989 2427
spec 9287 17 9288
spec 9283 4023 9289
subst 9175 9186 9177 9280 9290
subst 9175 9177 9006 9183 9291
refl 9172
law 9293
subst 9174 9166 9006 9292 9294
+ 1 9169
= 9170 9296
= 9168 1
* 64 51
* 64 122
+ 9299 9300
* 9010 51
* 9010 137
+ 9302 9303
= 9304 1
+ 64 9300
+ 9010 9303
= 9307 9027
* 9010 1
* 5 70
= 9309 9310
spec 85 5 8859
spec 9311 122 9312
refl 9306
law 9314
subst 9308 9300 8987 9313 9315
+ 1 9303
= 9304 9317
spec 53 64 2427
refl 9301
law 9320
subst 9318 9299 64 9319 9321
subst 9305 9306 9157 9316 9322
* 9010 226
+ 9302 9309
= 9324 9325
* 8988 8
* 8988 5
* 8988 1
+ 9328 9329
= 9327 9330
all 9331
spec 74 64 2427
spec 9332 51 9333
spec 9326 122 9334
subst 9298 9301 9157 9323 9335
refl 9167
law 9337
subst 9297 9165 9157 9336 9338
subst 9171 9172 9158 9295 9339
* 9154 1
+ 9309 9281
= 9341 9342
* 9060 1
+ 9329 59
= 9344 9345
all 9346
spec 80 64 2427
spec 9347 9150 9348
spec 9343 4023 9349
subst 9156 9167 9158 9340 9350
subst 9156 9158 9008 9164 9351
* 9151 238
* 9154 331
= 9354 9341
refl 9353
law 9356
subst 9355 238 4023 4046 9357
* 1 331
= 9001 9359
= 9000 1
+ 64 8989
+ 9362 17
+ 9010 9012
+ 9364 1
+ 9010 9041
= 9365 9366
spec 9143 8989 9144
spec 9367 17 9368
= 9000 6789
= 8999 1
* 1 9051
* 5 25
+ 9010 59
= 9373 9374
spec 73 5 8422
spec 9375 8988 9376
= 8999 59
= 360 1
= 360 42
= 527 8854
spec 66 122 2427
spec 9381 17 9382
refl 1625
law 9384
subst 9380 393 8988 9383 9385
subst 9379 9060 9051 9069 9386
refl 1628
law 9388
subst 9378 1625 9051 9387 9389
subst 9371 9372 9362 9377 9390
refl 1629
law 9392
subst 9370 1628 9362 9391 9393
subst 9361 9363 9151 9369 9394
refl 1630
law 9396
subst 9360 1629 9151 9395 9397
subst 9149 9353 9152 9358 9398
subst 9149 9152 9008 9352 9399
refl 1631
law 9401
subst 9148 1630 9008 9400 9402
subst 9004 9009 8998 9147 9403
subst 9003 1631 8998 9404 9402
+ 8992 9051
+ 8989 9406
+ 8987 9407
+ 64 9408
+ 17 9409
+ 17 4831
+ 9015 9411
+ 9012 9412
+ 9011 9413
+ 9010 9414
+ 122 9415
= 9416 1
+ 17 9408
+ 64 9418
+ 122 9414
+ 9010 9420
= 9421 9027
= 9420 1
+ 17 9407
+ 8987 9424
+ 122 9413
+ 9011 9426
= 9427 9034
= 9426 1
+ 17 9406
+ 8989 9430
+ 122 9412
+ 9012 9432
= 9433 9041
= 9432 1
+ 8992 9052
+ 122 9411
+ 9015 9437
= 9438 9048
refl 9436
law 9440
subst 9439 9052 8994 9059 9441
+ 122 9048
+ 9015 123
= 9443 9444
spec 9056 8992 9057
spec 9445 9051 9446
subst 9435 9436 8995 9442 9447
refl 9431
law 9449
subst 9434 9430 8995 9448 9450
+ 122 9041
+ 9012 123
= 9452 9453
spec 9056 8989 9057
spec 9454 9406 9455
subst 9429 9431 8996 9451 9456
refl 9425
law 9458
subst 9428 9424 8996 9457 9459
+ 122 9034
+ 9011 123
= 9461 9462
spec 9056 8987 9057
spec 9463 9407 9464
subst 9423 9425 8997 9460 9465
refl 9419
law 9467
subst 9422 9418 8997 9466 9468
+ 122 9027
+ 9010 123
= 9470 9471
spec 9056 64 9057
spec 9472 9408 9473
subst 9417 9419 8998 9469 9474
= 8984 123
= 8983 1
+ 1 1428
+ 51 9478
* 9479 9051
* 5 137
+ 5 9481
+ 51 9482
* 9483 9411
= 9484 1
+ 8987 9176
+ 64 9486
+ 9051 9487
+ 9011 9178
+ 9010 9489
+ 9411 9490
= 9491 1
+ 8992 8988
+ 8989 9493
+ 8987 9494
+ 64 9495
+ 5 9496
+ 9015 4831
+ 9012 9498
+ 9011 9499
+ 9010 9500
+ 17 9501
= 9502 1
+ 5 9495
+ 64 9504
+ 17 9500
+ 9010 9506
= 9507 9027
= 9506 1
+ 5 9494
+ 8987 9510
+ 17 9499
+ 9011 9512
= 9513 9034
= 9512 1
+ 5 9493
+ 8989 9516
+ 17 9498
+ 9012 9518
= 9519 9041
+ 17 9048
+ 9015 25
= 9521 9522
spec 8612 8992 8613
spec 9523 8988 9524
refl 9517
law 9526
subst 9520 9516 9406 9525 9527
+ 17 9041
+ 9012 25
= 9529 9530
spec 8612 8989 8613
spec 9531 9493 9532
subst 9515 9517 9407 9528 9533
refl 9511
law 9535
subst 9514 9510 9407 9534 9536
+ 17 9034
+ 9011 25
= 9538 9539
spec 8612 8987 8613
spec 9540 9494 9541
subst 9509 9511 9408 9537 9542
refl 9505
law 9544
subst 9508 9504 9408 9543 9545
+ 17 9027
+ 9010 25
= 9547 9548
spec 8612 64 8613
spec 9549 9495 9550
subst 9503 9505 9409 9546 9551
+ 8988 9487
+ 5 9553
+ 4831 9490
+ 17 9555
= 9556 25
= 9555 1
+ 8988 9486
+ 64 9559
+ 4831 9489
+ 9010 9561
= 9562 9027
= 9561 1
+ 8988 9176
+ 8987 9565
+ 4831 9178
+ 9011 9567
= 9568 9034
= 9567 1
+ 8988 8992
+ 8989 9571
+ 4831 9015
+ 9012 9573
= 9574 9041
spec 9067 8992 9068
refl 9572
law 9577
subst 9575 9571 9493 9576 9578
+ 4831 9041
+ 9012 9065
= 9580 9581
+ 8199 8
+ 8199 1
+ 5 9584
= 9583 9585
all 9586
spec 34 8988 2427
spec 9587 8989 9588
spec 9582 8992 9589
subst 9570 9572 9494 9579 9590
refl 9566
law 9592
subst 9569 9565 9494 9591 9593
+ 4831 9034
+ 9011 9065
= 9595 9596
spec 9587 8987 9588
spec 9597 9176 9598
subst 9564 9566 9495 9594 9599
refl 9560
law 9601
subst 9563 9559 9495 9600 9602
+ 4831 9027
+ 9010 9065
= 9604 9605
spec 9587 64 9588
spec 9606 9486 9607
subst 9558 9560 9496 9603 9608
refl 9554
law 9610
subst 9557 9553 9496 9609 9611
+ 9411 1
+ 17 9065
= 9613 9614
spec 8275 8988 8276
spec 9615 9487 9616
subst 9492 9554 9497 9612 9617
subst 9492 9497 9409 9552 9618
* 51 9051
* 9478 9051
+ 9620 9621
* 51 9411
* 9482 9411
+ 9623 9624
= 9625 1
+ 9051 9621
+ 9411 9624
= 9628 9613
= 9624 1
+ 8987 8992
+ 9362 9631
+ 9011 9015
+ 9364 9633
= 9634 1
+ 8989 9631
+ 64 9636
+ 9012 9633
+ 9010 9638
= 9639 9027
+ 9012 9034
+ 9011 9041
= 9641 9642
+ 9108 1
+ 5 9644
= 9111 9645
all 9646
spec 34 8989 2427
spec 9647 8987 9648
spec 9643 8992 9649
refl 9637
law 9651
subst 9640 9636 9486 9650 9652
spec 9367 9631 9368
subst 9635 9637 9487 9653 9654
* 1428 9051
+ 9372 9656
* 5 9411
* 9481 9411
+ 9658 9659
= 9660 1
+ 9362 9656
+ 9364 9659
= 9663 9365
= 9659 1
* 1428 5
* 1428 8988
+ 9666 9667
* 9481 17
* 9481 4831
+ 9669 9670
= 9671 1
+ 8987 9667
+ 9011 9670
= 9674 9034
= 9670 1
* 122 8988
* 1 9677
* 137 4831
* 5 9679
= 9680 59
= 9679 1
* 393 122
* 359 137
= 9684 8854
refl 9683
law 9686
subst 9685 393 8988 9383 9687
= 1 9684
* 359 1
* 137 282
= 9690 9691
all 8874
spec 86 122 2427
spec 9693 17 9694
spec 9692 122 9695
subst 9689 9683 9677 9696 9687
subst 9682 9683 9230 9688 9697
subst 9682 9230 8991 9244 9698
refl 9678
law 9700
subst 9681 9677 8991 9699 9701
* 9481 1
* 5 527
= 9703 9704
spec 85 122 8859
spec 9705 8988 9706
subst 9676 9678 8992 9702 9707
refl 9673
law 9709
subst 9675 9667 8992 9708 9710
+ 1 9670
= 9671 9712
= 9669 1
* 1 158
* 5 156
= 9716 59
spec 9381 5 9382
refl 9715
law 9719
subst 9717 158 8986 9718 9720
spec 9705 5 9706
subst 9714 9715 8987 9721 9722
refl 9668
law 9724
subst 9713 9666 8987 9723 9725
subst 9672 9673 9631 9711 9726
* 9481 25
+ 9669 9703
= 9728 9729
* 17 333
* 9731 8
* 9731 5
* 9731 1
+ 9733 9734
= 9732 9735
all 9736
spec 74 1428 2427
spec 9737 5 9738
spec 9730 8988 9739
subst 9665 9668 9631 9727 9740
refl 9662
law 9742
subst 9664 9656 9631 9741 9743
+ 1 9659
= 9660 9745
refl 9657
law 9747
subst 9746 9372 9362 9377 9748
subst 9661 9662 9632 9744 9749
* 9482 1
+ 59 9703
= 9751 9752
spec 79 1428 8448
spec 9753 9051 9754
subst 9630 9657 9632 9750 9755
subst 9630 9632 9487 9655 9756
refl 9627
law 9758
subst 9629 9621 9487 9757 9759
+ 1 9624
= 9625 9761
= 9623 1
* 51 8988
+ 1244 9764
* 51 4831
+ 5558 9766
= 9767 1
+ 5 9764
+ 17 9766
= 9770 25
spec 56 8988 2427
refl 9769
law 9773
subst 9771 9764 8988 9772 9774
+ 1 9766
= 9767 9776
spec 56 5 2427
refl 9765
law 9779
subst 9777 1244 5 9778 9780
subst 9768 9769 9051 9775 9781
* 51 25
+ 5558 55
= 9783 9784
* 51 8
+ 1244 55
= 9786 9787
all 9788
spec 74 51 2427
spec 9789 5 9790
spec 9785 8988 9791
subst 9763 9765 9051 9782 9792
refl 9622
law 9794
subst 9762 9620 9051 9793 9795
subst 9626 9627 9488 9760 9796
* 9483 1
+ 55 9751
= 9798 9799
spec 4589 9478 4590
spec 9800 9051 9801
subst 9485 9622 9488 9797 9802
subst 9485 9488 9409 9619 9803
* 9479 1625
* 9483 360
= 9806 9798
refl 9805
law 9808
subst 9807 1625 9051 9387 9809
* 1 360
= 8983 9811
= 1748 1
+ 9478 51
+ 9482 51
= 9815 1
+ 51 1428
+ 1 9817
+ 5 226
+ 51 8
= 9819 9820
spec 34 1 2427
spec 33 51 9822
spec 9821 1428 9823
+ 1428 51
+ 1 9825
+ 9481 51
+ 5 9827
= 9828 8
+ 9481 1
+ 1 9481
= 9830 9831
spec 15 1428 2427
spec 9832 51 9833
refl 9826
law 9835
subst 9829 9825 9817 9834 9836
+ 9482 1
+ 5 9830
= 9838 9839
spec 22 1428 8318
spec 9840 51 9841
subst 9816 9826 9818 9837 9842
subst 9816 9818 9479 9824 9843
s 9478
= 1 9815
+ 9478 0
s 9847
+ 9482 0
s 9849
= 9850 203
add0 9478
law 9852
refl 9848
law 9854
subst 9851 9847 9478 9853 9855
addS 9478 0
law 9857
subst 9816 9848 9845 9856 9858
refl 9814
law 9860
subst 9846 9814 9845 9859 9861
= 1748 203
= 339 1
* 4023 1
* 3964 5
= 9866 1
+ 55 282
+ 1244 369
= 9869 1
+ 1 282
+ 5 369
= 9872 8
spec 9381 1 9382
refl 9871
law 9875
subst 9873 282 1428 9874 9876
+ 1 369
= 9869 9878
refl 9868
law 9880
subst 9879 55 1 4830 9881
subst 9870 9871 9478 9877 9882
* 3964 1
+ 55 527
= 9884 9885
spec 4589 122 4590
spec 9886 1 9887
subst 9867 9868 9478 9883 9888
= 339 64
refl 243
law 9891
subst 9890 238 4023 4046 9892
subst 9864 9865 9478 9889 9893
refl 1624
law 9895
subst 9863 243 9478 9894 9896
subst 9813 9845 9814 9862 9897
subst 9813 9814 9479 9844 9898
refl 1626
law 9900
subst 9812 1624 9479 9899 9901
subst 9477 9805 9480 9810 9902
subst 9477 9480 9409 9804 9903
refl 1627
law 9905
subst 9476 1626 9409 9904 9906
subst 8985 9410 8998 9475 9907
subst 8985 8998 1631 9405 9908
gen 9909
gen 9910
gen 9911
gen 9912
mp 1636 8982 9913
intro 9914
imp 260 7718
all 9916
imp 9917 89
all 9918
imp 9919 89
imp 214 9920
all 9921
spec 9921 1 2427
spec 102 1 2427
mp 102 9923 9924
intro 9925
imp 242 7718
all 9927
imp 9928 89
all 9929
imp 9930 89
imp 310 9931
imp 9921 9932
all 9933
= 7 0
imp 9935 89
all 9936
imp 9937 89
imp 9938 1614
all 9939
imp 9940 89
all 9941
imp 9942 89
imp 107 9943
ind 9921
* 6 122
s 9946
* 9947 1
* 1182 0
s 9949
= 9948 9950
imp 9951 89
all 9952
imp 9953 89
imp 9938 9954
all 9955
spec 9941 0 2427
spec 191 1 2427
imp 107 196
imp 1262 9959
= 354 17
imp 9961 89
all 9962
imp 9963 89
imp 118 5648
imp 9964 9965
all 9966
spec 135 203 2427
spec 9967 0 9968
spec 9960 1 9969
mp 9938 9970 2427
spec 107 1 2427
mp 107 9971 9972
mp 190 9958 9973
intro 9974
dne 9975
intro 9976
gen 9977
mp 9956 9957 9978
intro 9979
intro 9980
mp 9944 9945 9981
spec 7654 5 7655
mp 112 9983 7657
mp 310 9984 2427
mp 214 2427 9985
= 7 331
imp 9987 89
all 9988
imp 9989 89
* 7135 17
s 9991
= 7728 9992
imp 9993 89
all 9994
imp 9995 89
imp 9990 9996
all 9997
imp 9998 89
all 9999
imp 10000 89
* 1574 5
= 10002 7946
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
= 123 122
imp 10009 89
all 10010
imp 10011 89
* 1672 5
= 10013 7958
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 392 10020
imp 7884 10021
imp 7133 10022
imp 709 10023
imp 6673 1988
imp 230 10025
all 10026
* 1767 5
s 7984
= 10028 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 310 10036
imp 7260 10037
imp 10027 10038
imp 7179 10039
all 10040
= 226 1329
imp 10042 89
all 10043
imp 10044 89
imp 1558 2228
imp 230 10046
all 10047
* 1799 5
* 6371 1
s 10050
= 10049 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 310 10058
imp 1569 10059
imp 10048 10060
imp 10045 10061
all 10062
all 10063
spec 1590 122 2427
spec 10064 17 10065
spec 10041 17 10066
spec 10024 5 10067
mp 1554 10068 2427
mp 1565 10069 2427
spec 102 17 2427
mp 10012 10070 10071
mp 647 10072 2427
= 7 334
imp 10074 89
all 10075
imp 10076 89
* 8089 17
s 10078
= 8117 10079
imp 10080 89
all 10081
imp 10082 89
imp 10077 10083
all 10084
imp 10085 89
all 10086
imp 10087 89
= 7 1324
imp 10089 89
all 10090
imp 10091 89
* 7404 1
* 7435 17
s 10094
= 10093 10095
imp 10096 89
all 10097
imp 10098 89
imp 10092 10099
all 10100
imp 10101 89
all 10102
imp 10103 89
* 137 10079
+ 10105 17
* 8089 10106
s 10107
= 8117 10108
imp 10109 89
all 10110
imp 10111 89
imp 10077 10112
all 10113
* 17 7946
+ 10115 1
spec 10102 10116 2427
* 1799 1
= 10118 5
imp 10119 89
all 10120
imp 10121 89
s 8191
* 7782 10123
* 122 10123
+ 10125 5
* 7135 10126
s 10127
= 1 10108
* 8089 1
s 10130
* 137 10131
+ 10132 1
* 8089 10133
s 10134
* 8091 10131
= 10135 10136
* 7435 1
s 10138
* 5 10139
+ 10140 1
* 7435 10141
s 10142
* 7435 5
s 10144
* 10145 10139
= 10143 10146
all 10147
spec 1601 7135 2427
spec 10148 122 10149
spec 10137 5 10150
refl 10128
law 10152
subst 10129 10128 10124 10151 10153
imp 2499 89
* 8091 10079
= 8117 10156
imp 10157 89
all 10158
imp 10159 89
* 7435 333
s 10161
= 10118 10162
imp 10163 89
all 10164
imp 10165 89
* 10162 5
= 10118 10167
imp 10168 89
all 10169
imp 10170 89
imp 10166 10171
= 8041 17
imp 10173 89
all 10174
imp 10175 89
= 8041 69
imp 10177 89
all 10178
imp 10179 89
imp 10176 10180
all 10181
* 203 739
s 10183
spec 1516 10184 2427
spec 10182 7782 10185
spec 10172 10123 10186
= 10093 10162
imp 10188 89
all 10189
imp 10190 89
imp 4948 10191
spec 10192 1 2427
spec 220 1 2427
spec 219 137 10194
spec 435 1 2427
spec 434 137 10196
mp 10077 10197 2427
mp 6522 10195 10198
mp 10155 10199 2427
mp 368 10193 10200
mp 8121 10187 10201
mp 10160 2427 10202
intro 10203
* 7435 122
s 10205
* 10162 10206
= 10093 10207
imp 10208 89
all 10209
imp 10210 89
subst 439 1 137 2427 4219
* 1324 1381
s 10213
* 10214 1
= 10215 5
imp 10216 89
all 10217
imp 10218 89
* 10123 7782
= 1 10156
* 8091 1
* 1 8091
= 10222 10223
spec 66 7782 2427
spec 10224 10123 10225
refl 10124
law 10227
subst 10221 10124 10220 10226 10228
* 6341 1
= 10230 10079
imp 10231 89
all 10232
imp 10233 89
= 10215 10206
imp 10235 89
all 10236
imp 10237 89
* 10206 5
= 10215 10239
imp 10240 89
all 10241
imp 10242 89
imp 10238 10243
* 2279 1804
s 10245
* 10246 1
= 10247 17
imp 10248 89
all 10249
imp 10250 89
= 10247 69
imp 10252 89
all 10253
imp 10254 89
imp 10251 10255
all 10256
spec 1516 6312 2427
spec 10257 10123 10258
spec 10244 7782 10259
* 6312 17
= 10261 10123
spec 10232 17 2427
mp 10262 10263 2427
intro 10264
mp 10234 10260 10265
subst 10219 10220 10124 10229 10266
subst 10211 137 1 10212 10267
mp 10160 2427 10268
intro 10269
mp 10155 10204 10270
intro 10271
dne 10272
subst 10122 10124 10128 10154 10273
intro 10274
gen 10275
mp 10114 10117 10276
intro 10277
mp 10104 2427 10278
intro 10279
gen 10280
mp 10005 2427 10281
intro 10282
dne 10283
mp 10088 2427 10284
intro 10285
gen 10286
mp 10008 10073 10287
intro 10288
dne 10289
mp 10001 2427 10290
intro 10291
gen 10292
mp 9919 9986 10293
intro 10294
dne 10295
intro 10296
intro 10297
gen 10298
mp 9934 9982 10299
mp 9922 9926 10300
intro 10301
intro 10302
gen 10303
gen 10304
mp 1623 9915 10305
intro 10306
s 158
* 17 10308
+ 10309 5
* 122 10310
s 10311
= 10312 1
* 5 1058
* 1 10314
* 1 17
+ 10316 9010
+ 10315 10317
+ 51 10318
s 393
* 10320 10308
= 1 10321
= 10321 1
+ 51 9010
+ 51 10316
* 10324 10325
+ 51 8988
+ 51 8986
* 10327 10328
= 10329 1
+ 10315 9010
+ 10325 10331
* 5 8991
+ 10333 8988
+ 10328 10334
= 10335 1
+ 10316 10331
+ 51 10337
+ 8986 10334
+ 51 10339
= 10340 226
+ 10333 1
+ 8986 10342
+ 8986 1
+ 10333 10344
= 10343 10345
+ 5382 8
+ 5382 1
+ 5 10348
= 10347 10349
all 10350
spec 34 10316 2427
spec 10351 10315 10352
spec 10346 9010 10353
refl 10338
law 10355
subst 10341 10337 10318 10354 10356
+ 10328 1
+ 51 10344
= 10358 10359
+ 4585 1
= 10361 9820
all 10362
spec 23 51 2427
spec 10363 10316 10364
spec 10360 10331 10365
subst 10336 10338 10319 10357 10366
* 51 10325
* 9010 10325
+ 10368 10369
* 51 10328
* 8988 10328
+ 10371 10372
= 10373 1
+ 10325 10369
+ 10328 10372
= 10376 10358
= 10372 1
+ 9010 10315
+ 8988 1
+ 1 8988
= 10380 10381
spec 15 9010 2427
spec 10382 10315 10383
* 9010 10316
+ 9302 10385
* 8988 51
* 8988 8986
+ 10387 10388
= 10389 1
+ 9010 10385
+ 8988 10388
= 10392 10380
= 10388 1
* 1 1058
* 5 10395
* 5 8990
* 17 10397
= 10398 1
* 64 1058
spec 9311 1058 9312
* 59 1058
* 69 8990
* 1 8990
= 10403 10404
= 70 10316
spec 66 5 2427
spec 10406 1 10407
refl 10402
law 10409
subst 10405 59 64 10408 10410
= 1 10403
* 158 1
* 122 59
= 10413 10414
all 10415
spec 86 5 2427
spec 10416 1 10417
spec 84 1058 10418
subst 10412 10402 10396 10419 10410
subst 10399 10402 10400 10411 10420
subst 10399 10400 10315 10401 10421
* 17 10316
* 5 10423
* 122 8986
* 17 10425
= 10426 70
= 10425 1
* 10316 17
* 8986 1
* 5 282
= 10430 10431
spec 85 17 8859
spec 10432 17 10433
* 70 17
* 158 122
= 10436 1428
= 282 1428
spec 66 17 2427
spec 10438 1 10439
refl 10435
law 10441
subst 10437 70 10316 10440 10442
= 1 10436
spec 9241 1 9242
spec 10415 17 10445
subst 10444 10435 10423 10446 10442
subst 10428 10435 10429 10443 10447
subst 10428 10429 10395 10434 10448
refl 10424
law 10450
subst 10427 10423 10395 10449 10451
* 17 282
= 9329 10453
spec 10416 17 10417
spec 10454 10316 10455
subst 10394 10424 10396 10452 10456
subst 10394 10396 10315 10422 10457
refl 10391
law 10459
subst 10393 10385 10315 10458 10460
+ 1 10388
= 10389 10462
spec 53 9010 2427
refl 10386
law 10465
subst 10463 9302 9010 10464 10466
subst 10390 10391 10379 10461 10467
* 8988 226
+ 10387 9329
= 10469 10470
* 4831 8
* 4831 5
+ 10473 9235
= 10472 10474
all 10475
spec 74 9010 2427
spec 10476 51 10477
spec 10471 10316 10478
subst 10378 10386 10379 10468 10479
subst 10378 10379 10331 10384 10480
refl 10375
law 10482
subst 10377 10369 10331 10481 10483
+ 1 10372
= 10373 10485
= 10371 1
* 51 10316
+ 895 10488
* 51 8986
+ 895 10490
= 10491 1
+ 51 10488
+ 51 10490
= 10494 226
spec 56 10316 2427
refl 10493
law 10497
subst 10495 10488 10316 10496 10498
+ 1 10490
= 10491 10500
refl 10489
law 10502
subst 10501 895 51 4572 10503
subst 10492 10493 10325 10499 10504
* 51 226
+ 895 55
= 10506 10507
spec 9789 51 9790
spec 10508 10316 10509
subst 10487 10489 10325 10505 10510
refl 10370
law 10512
subst 10486 10368 10325 10511 10513
subst 10374 10375 10332 10484 10514
* 10327 1
+ 55 9329
= 10516 10517
spec 4589 9010 4590
spec 10518 10325 10519
subst 10330 10370 10332 10515 10520
subst 10330 10332 10319 10367 10521
* 10324 1592
* 10327 10308
= 10524 10516
= 10308 1
+ 10316 51
+ 1 8986
= 10344 10528
spec 15 10316 2427
spec 10529 51 10530
s 10316
+ 8986 51
= 1 10533
= 10533 1
+ 10316 0
s 10536
+ 8986 0
s 10538
= 10539 203
add0 10316
law 10541
refl 10537
law 10543
subst 10540 10536 10316 10542 10544
addS 10316 0
law 10546
subst 10535 10537 10532 10545 10547
refl 10527
law 10549
subst 10534 10527 10532 10548 10550
= 10308 203
refl 1592
law 10553
subst 10552 70 10316 10440 10554
subst 10526 10532 10527 10551 10555
subst 10526 10527 10325 10531 10556
refl 10523
law 10558
subst 10525 1592 10325 10557 10559
* 1 10308
= 10321 10561
= 10320 1
+ 9010 51
spec 10382 51 10383
s 9010
+ 8988 51
= 1 10567
= 10567 1
+ 9010 0
s 10570
+ 8988 0
s 10572
= 10573 203
add0 9010
law 10575
refl 10571
law 10577
subst 10574 10570 9010 10576 10578
addS 9010 0
law 10580
subst 10569 10571 10566 10579 10581
refl 10564
law 10583
subst 10568 10564 10566 10582 10584
= 10320 203
spec 10438 5 10439
refl 1597
law 10588
subst 10586 69 9010 10587 10589
subst 10563 10566 10564 10585 10590
subst 10563 10564 10324 10565 10591
refl 1598
law 10593
subst 10562 1597 10324 10592 10594
subst 10323 10523 10326 10560 10595
subst 10323 10326 10319 10522 10596
subst 10322 1598 10319 10597 10594
+ 10318 51
+ 8986 8988
+ 10333 10600
+ 10601 51
= 10602 1
+ 51 10317
+ 10315 10604
+ 10333 226
+ 51 10342
= 10606 10607
* 17 9014
+ 10609 8
+ 10609 1
+ 5 10611
= 10610 10612
all 10613
spec 34 10315 2427
spec 10614 51 10615
spec 10608 10317 10616
+ 10317 51
+ 10315 10618
+ 10600 51
+ 10333 10620
= 10621 10342
= 10620 1
+ 10316 10324
+ 8986 226
= 10625 10359
spec 10351 51 10352
spec 10626 9010 10627
+ 10316 10564
+ 8986 10567
= 10630 10344
refl 10629
law 10632
subst 10631 10564 10324 10565 10633
+ 10600 1
+ 8986 10380
= 10635 10636
+ 5382 5
+ 10638 1
= 10639 10347
all 10640
spec 23 10316 2427
spec 10641 9010 10642
spec 10637 51 10643
subst 10623 10629 10624 10634 10644
subst 10623 10624 10604 10628 10645
refl 10619
law 10647
subst 10622 10618 10604 10646 10648
+ 10601 1
+ 10333 10635
= 10650 10651
+ 10609 5
+ 10653 1
= 10654 10610
all 10655
spec 23 10315 2427
spec 10656 10317 10657
spec 10652 51 10658
subst 10603 10619 10605 10649 10659
subst 10603 10605 10319 10617 10660
s 10318
= 1 10602
+ 10318 0
s 10664
+ 10601 0
s 10666
= 10667 203
add0 10318
law 10669
refl 10665
law 10671
subst 10668 10664 10318 10670 10672
addS 10318 0
law 10674
subst 10603 10665 10662 10673 10675
refl 10599
law 10677
subst 10663 10599 10662 10676 10678
= 10312 203
= 10311 1
* 1 9010
+ 10682 5
+ 1 10683
* 17 10684
* 5 8988
+ 10686 17
+ 5 10687
* 122 10688
= 10689 1
* 17 10683
+ 70 10691
* 122 10687
+ 158 10693
= 10694 1
+ 10316 10691
+ 8986 10693
= 10697 10344
= 10693 1
* 17 10682
+ 10700 69
* 122 10686
+ 10702 393
= 10703 1
+ 10315 69
+ 10333 393
= 10706 10342
refl 10705
law 10708
subst 10707 69 9010 10587 10709
+ 1 393
= 10703 10711
= 10702 1
* 17 9010
* 1 10714
* 5 9677
= 10716 59
= 9677 1
* 9010 17
spec 10454 17 10455
* 69 17
= 9683 1428
refl 10721
law 10723
subst 10722 69 9010 10587 10724
= 1 9683
* 393 1
* 122 70
= 10727 10728
spec 9241 5 9242
spec 10729 17 10730
subst 10726 10721 10714 10731 10724
subst 10718 10721 10719 10725 10732
subst 10718 10719 10314 10720 10733
refl 10715
law 10735
subst 10717 10714 10314 10734 10736
* 10316 9010
spec 10432 9010 10433
* 70 9010
* 158 8988
= 10741 8989
refl 10740
law 10743
subst 10742 70 10316 10440 10744
= 1 10741
spec 10415 9010 10445
subst 10746 10740 10700 10747 10744
subst 10713 10740 10738 10745 10748
subst 10713 10738 10715 10739 10749
subst 10713 10715 10315 10737 10750
refl 10701
law 10752
subst 10712 10700 10315 10751 10753
subst 10704 10705 10331 10710 10754
+ 10686 1
* 122 10756
+ 10702 282
= 10757 10758
spec 9208 10682 9209
spec 10759 5 10760
subst 10699 10701 10331 10755 10761
refl 10696
law 10763
subst 10698 10691 10331 10762 10764
+ 1 10693
= 10694 10766
refl 10692
law 10768
subst 10767 70 10316 10440 10769
subst 10695 10696 10337 10765 10770
spec 9208 1 9209
spec 8384 10683 10772
subst 10690 10692 10337 10771 10773
subst 10690 10337 10318 10354 10774
= 10311 282
= 10310 1
+ 10683 1
+ 10687 5
= 10779 1
+ 10682 13
+ 10686 8
+ 5 10756
= 10782 10783
* 17 4831
+ 10785 8
+ 10785 1
+ 5 10787
= 10786 10788
all 10789
spec 34 10682 2427
spec 10790 1 10791
spec 10784 5 10792
+ 10682 8
+ 10686 18
= 10795 10756
refl 10794
law 10797
subst 10796 8 13 8570 10798
+ 10687 1
+ 10686 25
= 10800 10801
+ 10785 5
+ 10803 1
= 10804 10786
all 10805
spec 23 10682 2427
spec 10806 5 10807
spec 10802 1 10808
subst 10780 10794 10781 10799 10809
subst 10780 10781 10684 10793 10810
= 10310 13
= 10309 1
* 5 10325
* 17 10328
= 10815 1
+ 5 10682
spec 7691 10682 7692
* 5 10316
+ 1881 10819
* 17 8986
+ 8371 10821
= 10822 1
+ 5 10819
+ 17 10821
= 10825 25
= 10821 1
* 64 17
spec 9311 17 9312
* 59 17
* 69 122
= 10831 1428
refl 10830
law 10833
subst 10832 59 64 10408 10834
= 1 10831
spec 84 17 10418
subst 10836 10830 10819 10837 10834
subst 10827 10830 10828 10835 10838
subst 10827 10828 10682 10829 10839
refl 10824
law 10841
subst 10826 10819 10682 10840 10842
+ 1 10821
= 10822 10844
refl 10820
law 10846
subst 10845 1881 5 8394 10847
subst 10823 10824 10817 10843 10848
spec 8401 10316 8402
subst 10816 10820 10817 10849 10850
subst 10816 10817 10683 10818 10851
= 10309 70
refl 1593
law 10854
subst 10853 1592 10325 10557 10855
subst 10813 10814 10683 10852 10856
refl 1594
law 10858
subst 10812 1593 10683 10857 10859
subst 10777 10778 10684 10811 10860
refl 1595
law 10862
subst 10776 1594 10684 10861 10863
subst 10681 10685 10318 10775 10864
refl 1596
law 10866
subst 10680 1595 10318 10865 10867
subst 10313 10662 10599 10679 10868
subst 10313 10599 10319 10661 10869
subst 10313 10319 1598 10598 10870
gen 10871
gen 10872
gen 10873
mp 1602 10307 10874
intro 10875
* 5659 5
* 6312 1
s 10878
= 10877 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
= 58 333
imp 10887 89
all 10888
spec 7132 203 2427
spec 236 1 2427
mp 236 10890 10891
= 123 137
imp 10893 89
all 10894
imp 10895 89
imp 1718 196
imp 6975 10897
spec 9967 17 9968
spec 10898 122 10899
+ 203 5
= 10901 17
spec 258 5 2427
+ 6 17
= 10904 1
+ 51 13
+ 178 5
= 1 10907
= 10907 1
+ 2516 5
= 10910 1
+ 51 18
= 10912 226
refl 9820
law 10914
subst 10913 8 13 8570 10915
+ 2516 1
+ 51 25
= 10917 10918
spec 10363 5 10364
spec 10919 1 10920
subst 10911 9820 10906 10916 10921
= 10907 13
= 178 1
+ 5 51
spec 7691 51 7692
+ 17 51
= 1 10927
= 10927 1
+ 5 0
s 10930
+ 17 0
s 10932
= 10933 203
add0 5
law 10935
refl 10931
law 10937
subst 10934 10930 5 10936 10938
addS 5 0
law 10940
subst 10929 10931 6 10939 10941
refl 10925
law 10943
subst 10928 10925 6 10942 10944
subst 10924 10925 4585 10926 10945
refl 7
law 10947
subst 10923 6 4585 10946 10948
subst 10909 10361 10906 10922 10949
subst 10908 7 10906 10950 10948
+ 226 5
spec 10363 1 10364
spec 10362 5 10953
= 10904 42
= 6 1
+ 1 51
spec 15 1 2427
spec 14 51 10958
= 1 10925
= 10925 1
s 4563
= 10931 203
add0 1
law 10964
refl 10962
law 10966
subst 10963 4563 1 10965 10967
addS 1 0
law 10969
subst 10961 10962 203 10968 10970
refl 10957
law 10972
subst 10960 10957 203 10971 10973
subst 10956 10957 226 10959 10974
refl 10901
law 10976
subst 10955 203 226 10975 10977
subst 10905 10952 10906 10954 10978
subst 10905 10906 7 10951 10979
subst 10905 7 17 2427 10980
mp 10902 10903 10981
intro 10982
mp 260 10900 10983
mp 10896 10984 2427
mp 392 10892 10985
* 7282 5
s 10230
= 10987 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
* 5659 1
* 5658 5658
* 5658 10997
s 10998
= 10996 10999
imp 11000 89
all 11001
= 226 5658
imp 11003 89
all 11004
imp 11005 89
spec 1542 1570 2427
= 226 339
imp 11008 89
all 11009
imp 11010 89
imp 230 11011
imp 7892 11012
spec 1508 178 2427
spec 11013 333 11014
mp 7888 11015 7923
mp 7179 11016 2427
mp 11006 11007 11017
* 334 1381
s 11019
* 11020 5
s 10215
= 11021 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
* 331 17
* 331 7281
* 11030 11031
+ 11032 5
* 7282 11033
= 11034 10988
imp 11035 89
all 11036
imp 11037 89
* 238 5658
* 1900 11039
+ 11040 1
spec 11027 11041 2427
* 5659 11041
* 6312 11040
s 11044
= 11043 11045
spec 11036 11040 2427
= 11034 1
* 5659 11040
+ 11049 10996
* 7282 11032
+ 11051 10987
= 11052 1
+ 11049 10999
* 7281 7281
* 7281 11055
s 11056
+ 11051 11057
= 11058 1
* 1671 11040
s 11060
+ 11049 11061
* 6225 11032
s 11063
+ 11051 11064
= 11065 1
+ 5659 1671
* 11067 11040
s 11068
+ 7282 6225
* 11070 11032
s 11071
* 1 11032
s 11073
= 11072 11074
= 1 6341
= 6341 1
+ 238 178
* 11078 739
s 11079
+ 331 238
* 11081 1329
s 11082
= 11083 1
+ 5658 1671
s 11085
= 1 11070
+ 7282 1
+ 7281 1
s 11089
= 11088 11090
spec 11 5658 2427
spec 11091 1671 11092
refl 11067
law 11094
subst 11087 11067 11086 11093 11095
= 11083 203
* 11081 1
+ 342 243
= 11098 11099
+ 334 5
* 11101 1
* 334 1
+ 11103 59
= 11102 11104
all 11105
spec 80 238 2427
spec 11106 178 11107
spec 11100 739 11108
refl 11080
law 11110
subst 11097 11079 11085 11109 11111
subst 11084 11086 11067 11096 11112
* 1 1329
s 11114
= 6341 11115
+ 238 17
s 11117
= 1 11081
addS 238 17
law 11120
refl 11078
law 11122
subst 11119 11078 11118 11121 11123
= 334 203
+ 331 122
= 1 11126
refl 11117
law 11128
subst 11127 11117 137 2427 11129
refl 331
law 11131
subst 11125 137 11117 11130 11132
subst 8539 11118 11078 11124 11133
refl 6312
law 11135
subst 11116 331 11078 11134 11136
subst 11077 11080 11067 11113 11137
subst 11076 6312 11067 11138 11136
refl 11069
law 11140
subst 11075 11067 6312 11139 11141
+ 11049 11060
s 11143
+ 11051 11063
s 11145
= 11146 203
= 1 11071
* 11070 1
* 7282 1
* 6225 1
+ 11150 11151
= 11149 11152
+ 11020 5
* 11154 1
* 11020 1
+ 11156 59
= 11155 11157
all 11158
spec 80 5659 2427
spec 11159 1671 11160
spec 11153 11040 11161
refl 11068
law 11163
subst 11148 11068 11143 11162 11164
refl 11144
law 11166
subst 11147 11143 11068 11165 11167
addS 11049 11060
law 11169
subst 11066 11144 11069 11168 11170
subst 11066 11069 11045 11142 11171
+ 11051 203
= 11058 11173
= 1 11063
= 11063 1
* 178 1900
* 739 11039
* 11177 11178
* 1329 11031
* 1 11180
= 11181 11056
* 238 11030
= 1 11183
= 11183 1
* 178 5
* 238 11186
* 238 17
* 331 11188
= 11189 342
refl 11187
law 11191
subst 11190 11186 739 2427 11192
+ 10686 8986
+ 9010 11194
+ 5 11195
= 1 11189
= 11189 1
+ 5 9010
* 4023 11199
* 3964 8993
= 11201 1
+ 11199 11194
+ 8993 1
+ 17 10380
= 11204 11205
spec 8275 9010 8276
spec 11206 11194 11207
* 51 11199
* 122 11199
+ 11209 11210
* 51 8993
* 137 8993
+ 11212 11213
= 11214 1
+ 11199 11210
+ 8993 11213
= 11217 11204
= 11213 1
+ 8986 10686
+ 1 5382
= 10348 11221
spec 15 8986 2427
spec 11222 10686 11223
* 122 9010
+ 158 11225
* 137 8988
+ 156 11227
= 11228 1
+ 8986 11225
+ 5382 11227
= 11231 10348
= 11227 1
* 5 393
* 17 359
= 11235 70
refl 11234
law 11237
subst 11236 393 8988 9383 11238
* 8986 17
* 5382 1
* 17 527
= 11241 11242
spec 10416 122 10417
spec 11243 17 11244
* 158 17
* 156 122
= 11247 1428
refl 11246
law 11249
subst 11248 158 8986 9718 11250
= 1 11247
* 156 1
* 137 70
= 11253 11254
spec 9693 5 9694
spec 11255 17 11256
subst 11252 11246 11225 11257 11250
subst 11233 11246 11240 11251 11258
subst 11233 11240 11234 11245 11259
subst 11233 11234 10686 11239 11260
refl 11230
law 11262
subst 11232 11225 10686 11261 11263
+ 1 11227
= 11228 11265
refl 11226
law 11267
subst 11266 158 8986 9718 11268
subst 11229 11230 11220 11264 11269
* 137 25
+ 156 527
= 11271 11272
* 333 8
+ 573 576
= 11274 11275
all 11276
spec 74 122 2427
spec 11277 5 11278
spec 11273 9010 11279
subst 11219 11226 11220 11270 11280
subst 11219 11220 11194 11224 11281
refl 11216
law 11283
subst 11218 11210 11194 11282 11284
+ 1 11213
= 11214 11286
= 11212 1
* 51 9010
+ 1244 11289
+ 5558 9764
= 11291 1
+ 5 11289
+ 17 9764
= 11294 25
spec 56 9010 2427
refl 11293
law 11297
subst 11295 11289 9010 11296 11298
+ 1 9764
= 11291 11300
refl 11290
law 11302
subst 11301 1244 5 9778 11303
subst 11292 11293 11199 11299 11304
spec 9785 9010 9791
subst 11288 11290 11199 11305 11306
refl 11211
law 11308
subst 11287 11209 11199 11307 11309
subst 11215 11216 11203 11285 11310
spec 9886 11199 9887
subst 11202 11211 11203 11311 11312
subst 11202 11203 11196 11208 11313
* 4023 11186
* 3964 11188
= 11316 9884
= 11188 1
* 2516 5
* 4023 17
= 11320 1
+ 1244 69
+ 5558 393
= 11323 1
+ 5 69
+ 17 393
= 11326 25
refl 11325
law 11328
subst 11327 69 9010 10587 11329
= 11323 10711
refl 11322
law 11332
subst 11331 1244 5 9778 11333
subst 11324 11325 11199 11330 11334
= 9865 9868
spec 4589 17 4590
spec 11336 5 11337
subst 11321 11322 11199 11335 11338
= 11188 10316
= 238 1
spec 6790 51 6791
= 1 3940
= 3940 1
= 4031 203
add0 17
law 11346
refl 10933
law 11348
subst 11345 10932 17 11347 11349
addS 17 0
law 11351
subst 11344 10933 178 11350 11352
refl 10927
law 11354
subst 11343 10927 178 11353 11355
subst 11341 10927 2516 11342 11356
refl 11186
law 11358
subst 11340 178 2516 11357 11359
subst 11318 11319 11199 11339 11360
refl 11315
law 11362
subst 11317 11186 11199 11361 11363
* 1 11188
= 11189 11365
subst 11366 238 4023 4046 11192
subst 11198 11315 11200 11364 11367
subst 11198 11200 11196 11314 11368
subst 11197 11187 11196 11369 11192
+ 5 8986
* 2516 11371
+ 17 5382
* 4023 11373
= 11374 1
+ 9010 10686
+ 11371 11376
+ 8988 10785
+ 11373 11378
= 11379 1
+ 8986 11376
+ 5 11381
+ 5382 11378
+ 17 11383
= 11384 25
= 11383 1
+ 9010 11220
+ 5382 10785
+ 8988 11388
= 11389 10380
refl 11387
law 11391
subst 11390 11220 11194 11224 11392
+ 5382 10380
+ 8988 10348
= 11394 11395
+ 1850 8
+ 1850 1
+ 5 11398
= 11397 11399
all 11400
spec 34 8986 2427
spec 11401 9010 11402
spec 11396 10686 11403
subst 11386 11387 11195 11393 11404
refl 11382
law 11406
subst 11385 11381 11195 11405 11407
+ 11373 1
+ 17 10348
= 11409 11410
spec 8275 8986 8276
spec 11411 11376 11412
subst 11380 11382 11196 11408 11413
* 51 11371
* 17 11371
+ 11415 11416
* 51 11373
* 122 11373
+ 11418 11419
= 11420 1
+ 11371 11416
+ 11373 11419
= 11423 11409
= 11419 1
+ 69 10821
* 122 5382
+ 393 11427
= 11428 1
+ 9010 10821
+ 8988 11427
= 11431 10380
= 11427 1
* 9010 122
spec 10454 122 10455
* 393 137
= 11436 8854
refl 10831
law 11438
subst 11437 69 9010 10587 11439
= 1 11436
spec 10729 122 10730
subst 11441 10831 10821 11442 11439
subst 11433 10831 11434 11440 11443
subst 11433 11434 10686 11435 11444
refl 11430
law 11446
subst 11432 10821 10686 11445 11447
+ 1 11427
= 11428 11449
refl 11426
law 11451
subst 11450 69 9010 10587 11452
subst 11429 11430 11376 11448 11453
* 122 25
+ 393 282
= 11455 11456
spec 9208 5 9209
spec 11457 8986 11458
subst 11425 11426 11376 11454 11459
refl 11422
law 11461
subst 11424 11416 11376 11460 11462
+ 1 11419
= 11420 11464
= 11418 1
+ 1244 10490
* 51 5382
+ 5558 11468
= 11469 1
+ 5 10490
+ 17 11468
= 11472 25
spec 56 8986 2427
refl 11471
law 11475
subst 11473 10490 8986 11474 11476
+ 1 11468
= 11469 11478
refl 11467
law 11480
subst 11479 1244 5 9778 11481
subst 11470 11471 11371 11477 11482
spec 9785 8986 9791
subst 11466 11467 11371 11483 11484
refl 11417
law 11486
subst 11465 11415 11371 11485 11487
subst 11421 11422 11377 11463 11488
spec 11336 11371 11337
subst 11375 11417 11377 11489 11490
subst 11375 11377 11196 11414 11491
* 2516 1900
* 4023 11030
= 11494 9865
= 11030 1
* 4023 5
* 3964 17
= 11498 1
+ 1244 158
+ 5558 156
= 11501 1
+ 5 158
+ 17 156
= 11504 25
refl 11503
law 11506
subst 11505 158 8986 9718 11507
+ 1 156
= 11501 11509
refl 11500
law 11511
subst 11510 1244 5 9778 11512
subst 11502 11503 11371 11508 11513
spec 9886 5 9887
subst 11499 11500 11371 11514 11515
= 11030 10316
refl 1900
law 11518
subst 11517 238 4023 4046 11519
subst 11496 11497 11371 11516 11520
refl 11493
law 11522
subst 11495 1900 11371 11521 11523
* 1 11030
= 11183 11525
refl 11177
law 11527
subst 11526 178 2516 11357 11528
subst 11185 11493 11372 11524 11529
subst 11185 11372 11196 11492 11530
subst 11185 11196 11187 11370 11531
subst 11185 11187 5658 11193 11532
subst 11184 11177 5658 11533 11528
* 7281 1
= 11535 11056
= 1 11180
= 11180 1
* 739 238
* 11539 5658
* 1329 331
* 11541 7281
* 1 7281
= 11542 11543
= 2200 11114
spec 66 739 2427
spec 11545 238 11546
refl 11540
law 11548
subst 11544 11539 5658 11547 11549
= 1 11542
* 11541 1
* 1329 342
= 11552 11553
* 2394 1
* 1381 59
= 11555 11556
all 11557
spec 86 739 2427
spec 11558 238 11559
spec 11554 5658 11560
subst 11551 11540 11178 11561 11549
subst 11538 11540 10997 11550 11562
refl 11178
law 11564
subst 11537 11178 10997 11563 11565
refl 10998
law 11567
subst 11536 10997 11178 11566 11568
subst 11182 5658 11177 11534 11569
* 11030 1
* 6225 11571
* 11183 2200
= 11572 11573
* 6271 59
* 339 2396
= 11575 11576
all 11577
* 334 17
* 11579 59
* 1401 70
= 11580 11581
all 11582
all 11583
spec 1549 178 2427
spec 11584 739 11585
spec 11578 1900 11586
spec 11574 11039 11587
subst 11176 11179 10998 11570 11588
refl 11060
law 11590
subst 11175 11060 10998 11589 11591
refl 11054
law 11593
subst 11174 10998 11060 11592 11594
subst 11059 11062 11045 11172 11595
+ 11051 1
= 11052 11597
refl 11050
law 11599
subst 11598 10996 10999 2427 11600
subst 11053 11054 11045 11596 11601
+ 11032 1
* 7282 11603
+ 11051 11150
= 11604 11605
* 11020 8
+ 11021 11156
= 11607 11608
all 11609
spec 74 5659 2427
spec 11610 11040 11611
spec 11606 1 11612
subst 11048 11050 11045 11602 11613
mp 11046 11047 11614
intro 11615
mp 11038 11042 11616
intro 11617
mp 11029 2427 11618
intro 11619
gen 11620
mp 11002 11018 11621
intro 11622
dne 11623
mp 10995 2427 11624
intro 11625
gen 11626
mp 10889 10986 11627
intro 11628
dne 11629
mp 10886 2427 11630
intro 11631
gen 11632
mp 309 2427 11633
intro 11634
dne 11635
intro 11636
intro 11637
intro 11638
intro 11639
gen 11640
gen 11641
gen 11642
gen 11643
mp 1591 10876 11644
intro 11645
* 359 69
= 11647 1
* 122 83
* 122 69
* 137 11650
= 11651 1
* 122 9310
* 156 158
= 1 11654
spec 11255 70 11256
refl 1545
law 11657
subst 11655 1545 11653 11656 11658
= 11651 527
= 11650 1
* 17 158
= 1 11662
= 11662 1
= 11662 70
refl 9310
law 11666
subst 11665 70 10316 10440 11667
subst 11664 10819 10682 10840 11668
subst 11663 9310 10682 11669 11667
* 17 64
= 11225 1
* 1 69
= 11234 59
refl 11673
law 11675
subst 11674 69 9010 10587 11676
* 10316 5
spec 10432 5 10433
* 70 5
= 11246 10316
refl 11680
law 11682
subst 11681 70 10316 10440 11683
= 1 11246
spec 10415 5 10445
subst 11685 11680 11671 11686 11683
subst 11672 11680 11678 11684 11687
subst 11672 11678 11673 11679 11688
subst 11672 11673 10682 11677 11689
= 11650 282
refl 83
law 11692
subst 11691 59 64 10408 11693
subst 11661 11671 10682 11690 11694
subst 11661 10682 9310 11670 11695
refl 11649
law 11697
subst 11660 83 9310 11696 11698
subst 11652 11653 1545 11659 11699
spec 9692 59 9695
subst 11648 11649 1545 11700 11701
gen 11702
gen 11703
gen 11704
gen 11705
mp 1550 11646 11706
intro 11707
spec 231 1 2427
mp 230 11709 2427
* 178 1
* 17 1058
s 11712
= 11711 11713
imp 11714 89
all 11715
imp 11716 89
s 59
* 6 11718
= 11719 1537
spec 11715 11718 2427
s 64
* 203 11722
* 1 1
* 1 11724
s 11725
= 11723 11726
subst 301 5 203 2427 5918
* 6 5
s 11729
* 2107 11730
= 11731 1
+ 11724 11725
+ 11724 11733
+ 11724 11734
+ 1 11735
+ 1 11736
+ 1 11737
+ 51 11738
+ 51 11739
* 203 203
* 203 11741
s 11742
* 6 910
s 11744
= 1 11745
= 11745 1
+ 11739 51
+ 907 1536
+ 907 11749
+ 907 11750
+ 5 11751
+ 5 11752
+ 5 11753
+ 51 11754
+ 11755 51
= 11756 1
+ 11738 51
+ 51 11758
+ 11754 51
+ 51 11760
= 11761 226
= 11760 1
+ 51 11737
+ 1 11764
spec 9821 11737 9823
+ 11737 51
+ 1 11767
+ 11753 51
+ 5 11769
= 11770 8
= 11769 1
+ 51 11736
+ 1 11773
spec 9821 11736 9823
+ 11736 51
+ 1 11776
+ 11752 51
+ 5 11778
= 11779 8
= 11778 1
+ 51 11735
+ 1 11782
spec 9821 11735 9823
+ 11735 51
+ 1 11785
+ 11751 51
+ 5 11787
= 11788 8
= 11787 1
+ 51 11734
+ 11724 11791
+ 907 226
+ 51 916
= 11793 11794
+ 1058 8
+ 5 1059
= 11796 11797
all 11798
spec 34 11724 2427
spec 11799 51 11800
spec 11795 11734 11801
+ 11734 51
+ 11724 11803
+ 11750 51
+ 907 11805
= 11806 916
= 11805 1
+ 51 11733
+ 11724 11809
spec 11795 11733 11801
+ 11733 51
+ 11724 11812
+ 11749 51
+ 907 11814
= 11815 916
= 11814 1
+ 51 11725
+ 11724 11818
spec 11795 11725 11801
+ 11725 51
+ 11724 11821
+ 1536 51
+ 907 11823
= 11824 916
+ 1536 1
+ 1 1536
= 11826 11827
spec 15 11725 2427
spec 11828 51 11829
refl 11822
law 11831
subst 11825 11821 11818 11830 11832
+ 11749 1
+ 907 11826
= 11834 11835
+ 1058 5
+ 11837 1
= 11838 11796
all 11839
spec 23 11724 2427
spec 11840 11725 11841
spec 11836 51 11842
subst 11817 11822 11819 11833 11843
subst 11817 11819 11809 11820 11844
refl 11813
law 11846
subst 11816 11812 11809 11845 11847
+ 11750 1
+ 907 11834
= 11849 11850
spec 11840 11733 11841
spec 11851 51 11852
subst 11808 11813 11810 11848 11853
subst 11808 11810 11791 11811 11854
refl 11804
law 11856
subst 11807 11803 11791 11855 11857
+ 11751 1
+ 907 11849
= 11859 11860
spec 11840 11734 11841
spec 11861 51 11862
subst 11790 11804 11792 11858 11863
subst 11790 11792 11782 11802 11864
refl 11786
law 11866
subst 11789 11785 11782 11865 11867
+ 11752 1
+ 5 11859
= 11869 11870
spec 22 11735 8318
spec 11871 51 11872
subst 11781 11786 11783 11868 11873
subst 11781 11783 11773 11784 11874
refl 11777
law 11876
subst 11780 11776 11773 11875 11877
+ 11753 1
+ 5 11869
= 11879 11880
spec 22 11736 8318
spec 11881 51 11882
subst 11772 11777 11774 11878 11883
subst 11772 11774 11764 11775 11884
refl 11768
law 11886
subst 11771 11767 11764 11885 11887
+ 11754 1
+ 5 11879
= 11889 11890
spec 22 11737 8318
spec 11891 51 11892
subst 11763 11768 11765 11888 11893
subst 11763 11765 11739 11766 11894
refl 11759
law 11896
subst 11762 11758 11739 11895 11897
+ 11755 1
+ 51 11889
= 11899 11900
spec 10363 11738 10364
spec 11901 51 11902
subst 11757 11759 11740 11898 11903
s 11739
= 1 11756
+ 11739 0
s 11907
+ 11755 0
s 11909
= 11910 203
add0 11739
law 11912
refl 11908
law 11914
subst 11911 11907 11739 11913 11915
addS 11739 0
law 11917
subst 11757 11908 11905 11916 11918
refl 11748
law 11920
subst 11906 11748 11905 11919 11921
= 11745 203
= 11744 1
+ 1 11724
+ 1 11925
+ 51 11926
* 226 11927
+ 5 907
+ 5 11929
+ 51 11930
* 4585 11931
= 11932 1
+ 1 11734
+ 11927 11934
+ 5 11750
+ 11931 11936
= 11937 1
+ 11926 11934
+ 51 11939
+ 11930 11936
+ 51 11941
= 11942 226
= 11941 1
+ 11925 11934
+ 1 11945
+ 11929 11936
+ 5 11947
= 11948 8
= 11947 1
+ 11724 11934
+ 1 11951
+ 907 11936
+ 5 11953
= 11954 8
+ 907 8
+ 5 916
= 11956 11957
spec 11799 1 11800
spec 11958 11734 11959
refl 11952
law 11961
subst 11955 11951 11736 11960 11962
+ 11929 1
= 11964 11957
spec 22 11724 8318
spec 11965 11934 11966
subst 11950 11952 11737 11963 11967
refl 11946
law 11969
subst 11949 11945 11737 11968 11970
+ 11930 1
+ 5 11964
= 11972 11973
spec 22 11925 8318
spec 11974 11934 11975
subst 11944 11946 11738 11971 11976
refl 11940
law 11978
subst 11943 11939 11738 11977 11979
+ 11931 1
+ 51 11972
= 11981 11982
spec 10363 11926 10364
spec 11983 11934 11984
subst 11938 11940 11739 11980 11985
* 51 11927
* 1 11927
+ 11987 11988
* 51 11931
* 5 11931
+ 11990 11991
= 11992 1
+ 11927 11988
+ 11931 11991
= 11995 11981
= 11991 1
* 1 11926
+ 52 11998
* 5 11930
+ 1881 12000
= 12001 1
+ 1 11998
+ 5 12000
= 12004 8
= 12000 1
* 1 11925
+ 11724 12007
* 5 11929
+ 907 12009
= 12010 916
* 5 8
+ 907 59
= 12012 12013
spec 73 1 8422
spec 12014 11724 12015
refl 12008
law 12017
subst 12011 12007 11733 12016 12018
spec 12014 11925 12015
subst 12006 12008 11734 12019 12020
refl 12003
law 12022
subst 12005 11998 11734 12021 12023
+ 1 12000
= 12001 12025
refl 11999
law 12027
subst 12026 52 1 8430 12028
subst 12002 12003 11934 12024 12029
spec 8437 11926 8438
subst 11997 11999 11934 12030 12031
refl 11994
law 12033
subst 11996 11988 11934 12032 12034
+ 1 11991
= 11992 12036
= 11990 1
* 51 11926
+ 895 12039
* 51 11930
+ 895 12041
= 12042 1
+ 51 12039
+ 51 12041
= 12045 226
= 12041 1
* 51 11925
+ 55 12048
* 51 11929
+ 1244 12050
= 12051 1
+ 1 12048
+ 5 12050
= 12054 8
= 12050 1
* 51 11724
+ 55 12057
* 51 907
+ 1244 12059
= 12060 1
+ 1 12057
+ 5 12059
= 12063 8
spec 56 11724 2427
refl 12062
law 12066
subst 12064 12057 11724 12065 12067
+ 1 12059
= 12060 12069
refl 12058
law 12071
subst 12070 55 1 4830 12072
subst 12061 12062 11925 12068 12073
spec 9789 1 9790
spec 9788 11724 12075
subst 12056 12058 11925 12074 12076
refl 12053
law 12078
subst 12055 12048 11925 12077 12079
+ 1 12050
= 12051 12081
refl 12049
law 12083
subst 12082 55 1 4830 12084
subst 12052 12053 11926 12080 12085
spec 9788 11925 12075
subst 12047 12049 11926 12086 12087
refl 12044
law 12089
subst 12046 12039 11926 12088 12090
+ 1 12041
= 12042 12092
refl 12040
law 12094
subst 12093 895 51 4572 12095
subst 12043 12044 11927 12091 12096
spec 10508 11926 10509
subst 12038 12040 11927 12097 12098
refl 11989
law 12100
subst 12037 11987 11927 12099 12101
subst 11993 11994 11935 12035 12102
spec 4589 1 4590
spec 4588 11927 12104
subst 11933 11989 11935 12103 12105
subst 11933 11935 11739 11986 12106
* 226 11741
* 4585 910
= 12109 4586
= 910 1
* 226 226
* 4585 4585
= 12113 1
+ 226 11925
spec 10362 11925 10953
* 1 226
+ 10506 12117
* 51 4585
* 5 4585
+ 12119 12120
= 12121 1
+ 226 12117
+ 4585 12120
= 12124 10361
= 12120 1
+ 52 11724
+ 1881 907
+ 1 907
= 12128 12129
refl 12127
law 12131
subst 12130 52 1 8430 12132
spec 8437 1 8438
subst 12126 12127 11925 12133 12134
refl 12123
law 12136
subst 12125 12117 11925 12135 12137
+ 1 12120
= 12121 12139
= 12119 1
+ 895 1244
= 12142 1
+ 51 55
+ 51 1244
= 12145 226
refl 12144
law 12147
subst 12146 55 1 4830 12148
+ 1 1244
= 12142 12150
refl 10507
law 12152
subst 12151 895 51 4572 12153
subst 12143 12144 226 12149 12154
spec 10508 1 10509
subst 12141 10507 226 12155 12156
refl 12118
law 12158
subst 12140 10506 226 12157 12159
subst 12122 12123 12115 12138 12160
spec 4588 226 12104
subst 12114 12118 12115 12161 12162
subst 12114 12115 11927 12116 12163
* 226 203
* 4585 6
= 12166 4586
refl 12165
law 12168
subst 12167 203 226 10975 12169
* 1 6
= 910 12171
refl 11741
law 12173
subst 12172 203 226 10975 12174
subst 12111 12165 12112 12170 12175
subst 12111 12112 11927 12164 12176
refl 12108
law 12178
subst 12110 11741 11927 12177 12179
* 1 910
= 11744 12181
refl 11742
law 12183
subst 12182 203 226 10975 12184
subst 11924 12108 11928 12180 12185
subst 11924 11928 11739 12107 12186
refl 11743
law 12188
subst 11923 11742 11739 12187 12189
subst 11747 11905 11748 11922 12190
subst 11747 11748 11740 11904 12191
subst 11746 11743 11740 12192 12189
+ 51 226
+ 51 11925
* 12194 12195
+ 51 4585
+ 51 11929
* 12197 12198
= 12199 1
+ 1 11934
+ 51 12201
+ 12195 12202
+ 5 11936
+ 51 12204
+ 12198 12205
= 12206 1
+ 11925 12202
+ 51 12208
+ 11929 12205
+ 51 12210
= 12211 226
= 12210 1
+ 11724 12202
+ 1 12214
+ 907 12205
+ 5 12216
= 12217 8
= 12216 1
+ 11724 12201
+ 51 12220
+ 907 12204
+ 51 12222
= 12223 226
= 12222 1
spec 11958 11934 11959
subst 12225 11952 11737 11963 12226
refl 12221
law 12228
subst 12224 12220 11737 12227 12229
spec 11795 12201 11801
subst 12219 12221 11764 12230 12231
refl 12215
law 12233
subst 12218 12214 11764 12232 12234
spec 11965 12202 11966
subst 12213 12215 11765 12235 12236
subst 12213 11765 11739 11766 12237
refl 12209
law 12239
subst 12212 12208 11739 12238 12240
+ 12198 1
+ 51 11964
= 12242 12243
spec 10363 11925 10364
spec 12244 12202 12245
subst 12207 12209 11740 12241 12246
* 51 12195
* 226 12195
+ 12248 12249
* 51 12198
* 4585 12198
+ 12251 12252
= 12253 1
+ 12195 12249
+ 12198 12252
= 12256 12242
= 12252 1
+ 1 11733
+ 12195 12259
+ 5 11749
+ 12198 12261
= 12262 1
+ 11925 12259
+ 51 12264
+ 11929 12261
+ 51 12266
= 12267 226
= 12266 1
+ 11724 12259
+ 1 12270
+ 907 12261
+ 5 12272
= 12273 8
spec 11958 11733 11959
refl 12271
law 12276
subst 12274 12270 11934 12275 12277
spec 11965 12259 11966
subst 12269 12271 12201 12278 12279
refl 12265
law 12281
subst 12268 12264 12201 12280 12282
spec 12244 12259 12245
subst 12263 12265 12202 12283 12284
* 1 12195
+ 12248 12286
* 5 12198
+ 12251 12288
= 12289 1
+ 12195 12286
+ 12198 12288
= 12292 12242
= 12288 1
+ 52 12007
+ 1881 12009
= 12296 1
+ 1 12007
+ 5 12009
= 12299 8
refl 12298
law 12301
subst 12300 12007 11733 12016 12302
+ 1 12009
= 12296 12304
refl 12295
law 12306
subst 12305 52 1 8430 12307
subst 12297 12298 12259 12303 12308
spec 8437 11925 8438
subst 12294 12295 12259 12309 12310
refl 12291
law 12312
subst 12293 12286 12259 12311 12313
+ 1 12288
= 12289 12315
= 12251 1
+ 895 12048
+ 895 12050
= 12319 1
+ 51 12048
+ 51 12050
= 12322 226
refl 12321
law 12324
subst 12323 12048 11925 12077 12325
= 12319 12081
refl 12318
law 12328
subst 12327 895 51 4572 12329
subst 12320 12321 12195 12326 12330
spec 10508 11925 10509
subst 12317 12318 12195 12331 12332
refl 12287
law 12334
subst 12316 12248 12195 12333 12335
subst 12290 12291 12260 12314 12336
spec 4588 12195 12104
subst 12258 12287 12260 12337 12338
subst 12258 12260 12202 12285 12339
refl 12255
law 12341
subst 12257 12249 12202 12340 12342
+ 1 12252
= 12253 12344
refl 12250
law 12346
subst 12345 12248 12195 12333 12347
subst 12254 12255 12203 12343 12348
* 12197 1
+ 55 4586
= 12350 12351
spec 4589 226 4590
spec 12352 12195 12353
subst 12200 12250 12203 12349 12354
subst 12200 12203 11740 12247 12355
* 203 1
s 12357
* 12194 12358
* 12197 11730
= 12360 12350
= 11730 1
+ 11925 51
+ 11929 51
= 12364 1
+ 51 11724
+ 1 12366
spec 9821 11724 9823
+ 11724 51
+ 1 12369
+ 907 51
+ 5 12371
= 12372 8
= 916 12129
spec 15 11724 2427
spec 12374 51 12375
refl 12370
law 12377
subst 12373 12369 12366 12376 12378
spec 11965 51 11966
subst 12365 12370 12367 12379 12380
subst 12365 12367 12195 12368 12381
s 11925
= 1 12364
+ 11925 0
s 12385
+ 11929 0
s 12387
= 12388 203
add0 11925
law 12390
refl 12386
law 12392
subst 12389 12385 11925 12391 12393
addS 11925 0
law 12395
subst 12365 12386 12383 12394 12396
refl 12363
law 12398
subst 12384 12363 12383 12397 12399
= 11730 203
= 11729 1
* 226 1
* 4585 5
= 12404 1
+ 55 11724
+ 1244 907
= 12407 12129
refl 12406
law 12409
subst 12408 55 1 4830 12410
spec 4588 1 12104
subst 12405 12406 11925 12411 12412
= 11729 64
refl 12357
law 12415
subst 12414 203 226 10975 12416
subst 12402 12403 11925 12413 12417
refl 12358
law 12419
subst 12401 12357 11925 12418 12420
subst 12362 12383 12363 12400 12421
subst 12362 12363 12195 12382 12422
refl 12359
law 12424
subst 12361 12358 12195 12423 12425
* 1 11730
= 11731 12427
s 203
= 2107 1
+ 226 51
+ 4585 51
= 12432 1
+ 51 10957
+ 51 10925
= 12435 226
refl 12434
law 12437
subst 12436 10957 226 10959 12438
spec 10362 51 10953
subst 12433 12434 12194 12439 12440
s 226
= 1 12432
+ 226 0
s 12444
+ 4585 0
s 12446
= 12447 203
add0 226
law 12449
refl 12445
law 12451
subst 12448 12444 226 12450 12452
addS 226 0
law 12454
subst 12433 12445 12442 12453 12455
refl 12431
law 12457
subst 12443 12431 12442 12456 12458
= 2107 203
refl 12429
law 12461
subst 12460 203 226 10975 12462
subst 12430 12442 12431 12459 12463
subst 12430 12431 12194 12441 12464
* 12429 12358
refl 12466
law 12467
subst 12428 12429 12194 12465 12468
subst 11732 12359 12196 12426 12469
subst 11732 12196 11740 12356 12470
subst 11732 11740 11743 12193 12471
subst 11727 203 5 11728 12472
mp 11720 11721 12473
intro 12474
mp 11717 2427 12475
intro 12476
gen 12477
mp 206 11710 12478
intro 12479
dne 12480
intro 12481
gen 12482
mp 1543 11708 12483
intro 12484
= 8 238
imp 12486 89
all 12487
imp 12488 89
imp 12489 969
imp 230 12490
all 12491
imp 12492 1525
imp 12493 89
imp 12494 89
imp 230 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 1533 12500
all 12501
imp 485 969
imp 230 12503
all 12504
imp 12505 210
imp 12506 89
imp 12507 89
imp 230 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
ind 1533
= 59 178
imp 12515 89
all 12516
imp 12517 89
imp 485 12518
imp 230 12519
all 12520
imp 112 89
imp 12521 12522
imp 12523 89
imp 12524 89
imp 236 12525
imp 12526 89
spec 12511 203 2427
mp 236 2427 10891
= 226 0
imp 12530 89
all 12531
imp 12532 89
spec 191 0 2427
imp 118 230
imp 306 12535
all 12536
spec 135 51 2427
spec 12537 1 12538
spec 12536 0 12539
mp 230 12540 2427
mp 485 12541 2427
mp 12533 12534 12542
intro 12543
dne 12544
intro 12545
intro 12546
gen 12547
mp 12521 2427 12548
mp 112 12549 7657
intro 12550
mp 12524 12529 12551
intro 12552
mp 12527 12528 12553
intro 12554
mp 12513 12514 12555
= 8 331
imp 12557 89
all 12558
imp 12559 89
imp 12560 969
imp 230 12561
all 12562
imp 1718 89
imp 12563 12564
imp 12565 89
imp 12566 89
imp 230 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
* 5 178
= 226 12573
imp 12574 89
all 12575
imp 12576 89
* 17 238
= 59 12578
imp 12579 89
all 12580
imp 12581 89
imp 12489 12582
imp 230 12583
all 12584
= 123 12573
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12585 12590
imp 12591 89
imp 12592 89
imp 12577 12593
imp 12594 89
spec 12570 12171 2427
= 226 178
imp 12597 89
all 12598
imp 12599 89
spec 1508 1 2427
spec 1507 6 12601
mp 230 12602 2427
spec 236 5 2427
mp 12600 12603 12604
mp 12577 2427 12605
= 1 178
imp 12607 89
= 70 158
imp 12609 89
all 12610
imp 12611 89
imp 799 12612
spec 1516 1 2427
spec 1515 5 12614
spec 12613 178 12615
imp 1558 1097
imp 230 12617
spec 12618 1 2427
mp 230 12619 2427
spec 434 17 10196
spec 219 178 10194
mp 12489 12622 2427
mp 12608 12623 2427
mp 242 12621 12624
mp 1521 12620 12625
mp 969 12616 12626
mp 12582 2427 12627
intro 12628
= 64 12573
spec 12580 5 2427
= 10316 12578
subst 439 1 178 2427 4219
* 1 238
= 243 12634
spec 66 178 2427
spec 12635 5 12636
subst 12632 178 1 12633 12637
mp 12630 12631 12638
intro 12639
mp 12582 2427 12640
intro 12641
mp 12608 12629 12642
intro 12643
dne 12644
intro 12645
intro 12646
gen 12647
mp 12585 2427 12648
= 8 12573
imp 12650 89
all 12651
imp 12652 89
spec 6782 1 6783
spec 7833 12171 12654
mp 131 12655 2427
spec 566 1 2427
spec 565 6 12657
mp 12600 12658 12604
mp 12653 12656 12659
mp 12589 12649 12660
intro 12661
mp 12592 12606 12662
intro 12663
mp 12595 12596 12664
intro 12665
intro 12666
mp 131 2427 2427
intro 12668
intro 12669
mp 1526 2427 12670
intro 12671
dne 12672
mp 131 12667 12673
intro 12674
mp 1524 2427 2427
intro 12676
intro 12677
mp 1526 2427 12678
intro 12679
dne 12680
mp 1524 12675 12681
intro 12682
mp 1527 2427 2427
intro 12684
intro 12685
mp 1529 2427 12686
intro 12687
dne 12688
mp 1527 12683 12689
intro 12690
mp 1529 2427 6953
intro 12692
dne 12693
mp 230 12691 12694
intro 12695
mp 1530 12696 2427
mp 12572 2427 12697
intro 12698
gen 12699
mp 1532 2427 12700
intro 12701
dne 12702
intro 12703
gen 12704
mp 12502 12556 12705
gen 12706
mp 1535 12485 12707
intro 12708
= 527 393
imp 12710 89
all 12711
imp 12712 89
* 122 64
= 12714 69
spec 12711 64 2427
* 137 9010
= 12717 1
* 282 5
* 369 17
= 12720 10316
refl 12719
law 12722
subst 12721 282 17 2427 12723
= 1 12720
spec 9693 1 9694
spec 9240 5 12726
subst 12725 12719 12714 12727 12723
subst 12718 12719 69 12724 12728
mp 12715 12716 12729
intro 12730
mp 12713 2427 12731
intro 12732
gen 12733
mp 490 2427 12734
intro 12735
dne 12736
intro 12737
gen 12738
gen 12739
gen 12740
mp 1517 12709 12741
intro 12742
+ 895 1
= 12744 69
imp 12745 89
all 12746
imp 12747 89
= 12744 5
imp 12749 89
all 12750
imp 12751 89
imp 12752 230
imp 899 12753
spec 12537 895 12538
spec 12754 59 12755
= 51 895
= 51 1
imp 12758 230
spec 120 51 2427
spec 12759 895 12760
= 1 895
refl 895
law 12763
subst 12762 895 51 4572 12764
mp 12757 12761 12765
mp 899 12756 12766
= 12744 158
imp 12768 89
all 12769
imp 12770 89
imp 230 12771
imp 281 12772
= 7903 369
imp 12774 89
all 12775
imp 12776 89
imp 118 12777
imp 1554 12778
all 12779
spec 7918 5 7919
spec 12780 51 12781
spec 12773 1 12782
mp 306 12783 2427
mp 230 12784 2427
mp 12748 12767 12785
intro 12786
intro 12787
gen 12788
gen 12789
mp 1509 12743 12790
intro 12791
= 51 1251
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 1249 12797
imp 12798 89
= 51 1188
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 1186 12804
imp 12805 89
s 9481
+ 12807 1
= 12808 1268
imp 12809 89
all 12810
imp 12811 89
+ 1273 9481
= 51 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12812 12818
imp 12819 89
imp 12806 12820
imp 1262 12821
all 12822
all 12823
imp 12799 89
imp 12824 12825
imp 12826 89
imp 12827 89
imp 12799 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
spec 1498 51 2427
s 895
= 961 12835
imp 12836 89
all 12837
imp 12838 89
* 1 12835
+ 12840 51
= 51 12841
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 12839 12846
imp 12847 89
* 178 51
s 12849
= 7 12850
imp 12851 89
all 12852
imp 12853 89
* 1 12850
+ 12855 5
= 51 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 12854 12861
imp 12862 89
s 8986
+ 12864 1
* 1266 51
s 12866
= 12865 12867
imp 12868 89
all 12869
imp 12870 89
* 1 12867
+ 12872 8986
= 51 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12871 12878
imp 12879 89
imp 12863 12880
imp 1262 12881
all 12882
all 12883
imp 12848 89
imp 12884 12885
imp 12886 89
imp 12887 89
imp 12848 12888
imp 12889 89
spec 12831 51 2427
+ 437 0
= 12892 12835
spec 12837 0 2427
= 12892 1
= 1 12835
= 12835 1
= 12835 203
refl 12835
law 12899
subst 12898 895 51 4572 12900
subst 12897 437 4187 4209 12901
subst 12896 12835 4187 12902 12900
= 12892 4563
refl 12892
law 12905
subst 12904 437 4187 4209 12906
subst 12895 4560 4187 4562 12907
subst 12895 4187 12835 12903 12908
mp 12893 12894 12909
intro 12910
mp 12839 2427 12911
* 0 12835
+ 12913 51
= 51 12914
spec 12843 0 2427
= 1 12914
= 12914 1
+ 0 51
spec 3 51 2427
= 12914 10957
= 12913 1
* 0 4187
spec 49 4187 2427
= 12913 48
refl 12913
law 12926
subst 12925 12835 4187 12902 12927
subst 12922 12923 0 12924 12928
refl 12914
law 12930
subst 12921 12913 0 12929 12931
subst 12918 12919 51 12920 12932
subst 12917 12914 51 12933 12931
mp 12915 12916 12934
intro 12935
mp 12845 12912 12936
intro 12937
mp 12848 2427 12938
mp 12884 2427 7064
mp 12848 12940 12938
intro 12941
mp 12887 12939 12942
intro 12943
mp 12890 12891 12944
intro 12945
mp 12833 12834 12946
intro 12947
gen 12948
mp 1501 12792 12949
intro 12950
= 332 5260
imp 12952 89
all 12953
imp 12954 89
+ 5265 137
= 17 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 12955 12961
imp 12962 89
imp 12963 89
imp 5254 12964
imp 12965 89
imp 12966 89
imp 1258 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
= 354 5260
imp 12976 89
all 12977
imp 12978 89
+ 5265 122
= 17 12980
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 12979 12985
imp 12986 89
imp 12987 89
imp 5254 12988
imp 12989 89
imp 12990 89
imp 1258 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 114
imp 12975 13000
all 13001
all 13002
imp 1467 13003
all 13004
imp 1262 1345
all 13006
all 13007
= 332 1245
imp 13009 89
all 13010
imp 13011 89
+ 1250 137
= 17 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13012 13018
imp 13019 89
imp 13020 89
imp 13008 13021
imp 13022 89
imp 13023 89
imp 1258 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13008 1298
imp 13033 89
imp 13034 89
imp 1258 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 114
imp 13032 13044
all 13045
all 13046
ind 1467
imp 1262 1397
all 13049
all 13050
imp 13051 1298
imp 13052 89
imp 13053 89
imp 1258 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 462
spec 1311 17 2427
spec 13063 1 13064
mp 13043 13065 2427
subst 439 1 51 13066 4219
spec 13063 5 13064
mp 13032 13068 2427
subst 376 51 1 13067 13069
intro 13070
intro 13071
gen 13072
gen 13073
mp 13047 13048 13074
imp 2026 4166
imp 13076 89
imp 13077 89
imp 1258 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
= 17 8854
imp 13087 89
imp 13086 13088
imp 13089 89
imp 13090 89
all 13091
= 354 5298
imp 13093 89
all 13094
imp 13095 89
+ 5303 122
= 17 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
imp 13104 89
imp 5292 13105
imp 13106 89
imp 13107 89
imp 1258 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
= 354 2281
imp 13117 89
all 13118
imp 13119 89
+ 2286 122
= 17 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 89
imp 2278 13129
imp 13130 89
imp 13131 89
imp 1258 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
= 5 8201
imp 13141 89
imp 13140 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13116 13147
imp 1328 2275
all 13149
all 13150
imp 13151 1365
imp 13152 89
imp 13153 89
imp 1258 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 1380 2648
all 13163
all 13164
imp 13165 1416
imp 13166 89
imp 13167 89
imp 1258 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
= 5 8537
imp 13177 89
imp 13176 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13162 13183
all 13184
spec 1438 122 2427
spec 13185 17 13186
spec 13148 5 13187
mp 12975 13188 2427
= 17 8201
imp 13190 89
imp 13140 13191
imp 13192 89
imp 13193 89
all 13194
= 332 5298
imp 13196 89
all 13197
imp 13198 89
+ 5303 137
= 17 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 13199 13205
imp 13206 89
imp 13207 89
imp 5292 13208
imp 13209 89
imp 13210 89
imp 1258 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 5364 89
imp 5411 13220
imp 13221 89
imp 13222 89
imp 1258 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
= 354 2655
imp 13232 89
all 13233
imp 13234 89
+ 2660 122
= 17 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13235 13241
imp 13242 89
imp 13243 89
imp 2651 13244
imp 13245 89
imp 13246 89
imp 1258 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 13178
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13231 13260
imp 1328 2648
all 13262
all 13263
imp 13264 1365
imp 13265 89
imp 13266 89
imp 1258 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 1380 2842
all 13276
all 13277
imp 13278 1416
imp 13279 89
imp 13280 89
imp 1258 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
= 5 11114
imp 13290 89
imp 13289 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13275 13296
all 13297
spec 1438 137 2427
spec 13298 122 13299
spec 13261 5 13300
mp 13219 13301 2427
= 8220 1
mp 13190 2427 2427
intro 13304
intro 13305
mp 13192 2427 13306
intro 13307
dne 13308
subst 276 17 8201 13309 4613
= 8220 8537
imp 2278 2368
imp 13312 89
imp 13313 89
imp 1258 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 2651 2742
imp 13323 89
imp 13324 89
imp 1258 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13255 376
imp 13333 13334
imp 2845 2935
imp 13336 89
imp 13337 89
imp 1258 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
= 354 2848
imp 13347 89
all 13348
imp 13349 89
+ 2853 122
= 17 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 13350 13356
imp 13357 89
imp 13358 89
imp 2845 13359
imp 13360 89
imp 13361 89
imp 1258 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
imp 13370 114
imp 13346 13371
all 13372
spec 13373 5 2427
spec 13335 1 13374
= 122 1470
imp 13376 89
imp 13322 13377
mp 13322 2427 2427
intro 13379
intro 13380
mp 13378 2427 13381
intro 13382
dne 13383
mp 13322 13375 13384
mp 13140 2427 2427
intro 13386
intro 13387
mp 13192 2427 13388
intro 13389
dne 13390
mp 13140 13385 13391
refl 1470
law 13393
subst 13311 5 1 13392 13394
subst 13303 8201 17 13310 13395
mp 13376 2427 2427
intro 13397
intro 13398
mp 13378 2427 13399
intro 13400
dne 13401
subst 7488 1470 17 13396 13402
mp 4928 2427 13403
intro 13404
gen 13405
mp 13195 13302 13406
intro 13407
dne 13408
mp 37 2427 13409
intro 13410
gen 13411
mp 13092 13189 13412
intro 13413
dne 13414
intro 13415
intro 13416
gen 13417
gen 13418
intro 13419
gen 13420
mp 13005 13075 13421
gen 13422
mp 1469 12951 13423
intro 13424
imp 13092 89
= 122 8201
imp 13427 89
imp 13140 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
s 11579
= 7 13434
imp 13435 89
all 13436
imp 13437 89
* 1 13434
+ 13439 5
= 122 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13438 13445
imp 13446 89
imp 13447 89
all 13448
imp 5490 89
all 13450
imp 13451 89
all 13452
spec 1322 5 2427
spec 13453 1 13454
spec 1320 122 13455
= 137 8537
imp 13457 89
imp 13255 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
spec 13461 1 2427
= 137 1251
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 1249 13469
imp 13470 89
= 739 1188
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 1186 13476
imp 13477 89
= 739 2015
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 2014 13483
imp 13484 89
imp 13478 13485
imp 2007 13486
all 13487
all 13488
= 179 2029
imp 13490 89
all 13491
imp 13492 89
+ 2034 17
= 137 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
imp 13501 89
imp 13489 13502
imp 13503 89
imp 13504 89
imp 13471 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
spec 13138 17 2427
= 961 5559
imp 13512 89
all 13513
imp 13514 89
+ 5564 51
= 122 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13515 13521
imp 13522 89
* 1266 137
s 13524
= 1384 13525
imp 13526 89
all 13527
imp 13528 89
* 1 13525
+ 13530 1382
= 333 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13529 13536
imp 13537 89
imp 1824 13538
imp 1380 13539
all 13540
all 13541
imp 13542 13448
imp 13543 89
imp 13544 89
imp 13523 13545
imp 13546 89
spec 13508 5 2427
mp 13523 2427 2427
= 354 2653
imp 13550 89
all 13551
imp 13552 89
* 940 333
s 13554
= 2010 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 2008
= 739 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
imp 6310 13568
imp 13553 13569
* 1266 739
s 13571
= 2262 13572
imp 13573 89
all 13574
imp 13575 89
* 1 13572
+ 13577 2260
= 1329 13578
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 13576 13583
imp 13584 89
imp 1685 13585
imp 5368 13586
all 13587
spec 13588 5 2427
spec 13570 1 13589
= 6540 2279
imp 13591 89
all 13592
imp 13593 89
imp 6560 5648
imp 4988 13595
spec 7051 739 7052
spec 13596 1324 13597
mp 1380 13598 2427
spec 112 739 2427
mp 13594 13599 13600
mp 5251 13590 13601
mp 1824 13602 2427
intro 13603
intro 13604
gen 13605
gen 13606
mp 13542 2427 13607
mp 13447 13608 2427
intro 13609
mp 13544 13549 13610
intro 13611
mp 13547 13548 13612
intro 13613
mp 13510 13511 13614
intro 13615
mp 13140 2427 13616
* 5258 17
s 13618
= 1265 13619
imp 13620 89
all 13621
imp 13622 89
* 1 13619
+ 13624 1263
= 122 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13623 13630
imp 13631 89
= 332 13619
imp 13633 89
all 13634
imp 13635 89
+ 13624 137
= 122 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13636 13642
imp 13643 89
* 5296 122
s 13645
= 2027 13646
imp 13647 89
all 13648
imp 13649 89
* 1 13646
+ 13651 333
= 137 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13650 13657
imp 13658 89
= 7 13646
imp 13660 89
all 13661
imp 13662 89
+ 13651 5
= 137 13664
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 13663 13669
imp 13670 89
imp 13671 7488
imp 13659 13672
* 5349 137
s 13674
= 179 13675
imp 13676 89
all 13677
imp 13678 89
* 1 13675
+ 13680 17
= 333 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13679 13686
imp 13687 89
= 7 13675
imp 13689 89
all 13690
imp 13691 89
+ 13680 5
= 333 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13692 13698
imp 13699 89
imp 13700 114
imp 13688 13701
all 13702
imp 6310 114
imp 6298 13704
all 13705
all 13706
= 1329 1217
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 1215 13712
imp 13713 89
= 1329 1229
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 1228 13719
imp 13720 89
imp 13721 114
imp 13714 13722
all 13723
all 13724
all 13725
spec 1242 17 2427
spec 13726 5 13727
spec 13707 331 13728
spec 13703 122 13729
spec 13673 8201 13730
mp 13644 13731 2427
= 2027 334
imp 13733 89
all 13734
imp 13735 89
= 2652 1324
imp 13737 89
all 13738
imp 13739 89
* 1324 122
s 13741
= 7 13742
imp 13743 89
all 13744
imp 13745 89
* 1 13742
+ 13747 5
= 137 13748
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13746 13753
imp 13754 89
= 1332 13646
imp 13756 89
all 13757
imp 13758 89
+ 13651 1330
= 137 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
imp 13755 13767
imp 13740 13768
imp 5251 13539
all 13770
spec 13771 137 2427
spec 13769 1 13772
spec 102 331 2427
mp 13736 13773 13774
mp 13447 13775 2427
mp 13632 13732 13776
mp 13427 13617 13777
intro 13778
mp 13430 13464 13779
intro 13780
mp 13463 2427 13781
intro 13782
gen 13783
mp 13449 13456 13784
intro 13785
dne 13786
intro 13787
mp 1364 2427 2427
intro 13789
intro 13790
mp 1366 2427 13791
intro 13792
dne 13793
mp 1364 13788 13794
intro 13795
mp 1348 2427 2427
intro 13797
intro 13798
mp 1366 2427 13799
intro 13800
dne 13801
mp 1348 13796 13802
intro 13803
mp 1367 2427 2427
intro 13805
intro 13806
mp 1369 2427 13807
intro 13808
dne 13809
mp 1367 13804 13810
intro 13811
mp 1369 2427 6200
intro 13813
dne 13814
mp 1258 13812 13815
intro 13816
mp 1370 13817 2427
mp 13433 2427 13818
intro 13819
gen 13820
mp 1372 2427 13821
intro 13822
dne 13823
mp 13426 2427 13824
intro 13825
gen 13826
mp 1375 2427 13827
intro 13828
dne 13829
intro 13830
gen 13831
gen 13832
gen 13833
mp 1439 13425 13834
intro 13835
imp 1204 89
all 13837
+ 1637 5
= 13839 17
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 1228 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
* 203 5
spec 255 13850 2427
spec 13849 17 13851
imp 1236 89
all 13853
imp 13854 89
spec 13853 1 2427
= 13839 333
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 1228 13861
imp 13862 89
imp 13863 1236
* 1571 1
+ 13865 5
= 13866 739
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 5327 13871
imp 13872 89
imp 13873 5336
all 13874
= 1197 1329
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 1186 13880
imp 13881 89
= 1329 1188
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 1186 13887
imp 13888 89
imp 13882 13889
all 13890
all 13891
spec 1316 122 2427
spec 13892 17 13893
spec 13875 5 13894
spec 13864 1 13895
mp 1204 13896 2427
mp 1195 13856 13897
intro 13898
mp 13855 2427 13899
intro 13900
gen 13901
mp 13838 13852 13902
intro 13903
dne 13904
gen 13905
gen 13906
gen 13907
mp 1323 13836 13908
intro 13909
mp 1186 2427 2427
intro 13911
intro 13912
mp 1203 2427 13913
intro 13914
dne 13915
mp 1186 2427 13916
mp 1201 2427 2427
intro 13918
intro 13919
mp 1203 2427 13920
intro 13921
dne 13922
spec 1219 1 2427
+ 7768 17
= 13925 42
= 1637 1216
spec 66 1182 2427
spec 13927 1 13928
refl 1197
law 13930
subst 13926 1196 1187 13929 13931
= 1 13925
subst 13933 1197 137 2427 13931
subst 4472 1197 1188 13932 13934
mp 1189 13924 13935
intro 13936
mp 1221 2427 13937
intro 13938
gen 13939
mp 1200 13923 13940
intro 13941
dne 13942
mp 1192 13917 13943
intro 13944
intro 13945
gen 13946
gen 13947
gen 13948
gen 13949
mp 1317 13910 13950
intro 13951
= 17 51
= 332 5559
imp 13954 89
all 13955
imp 13956 89
+ 5564 137
= 122 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13957 13963
imp 13964 89
imp 5572 4320
imp 13965 13966
= 179 5521
imp 13968 89
all 13969
imp 13970 89
+ 5526 17
= 137 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
= 7 5521
imp 13980 89
all 13981
imp 13982 89
+ 5526 5
= 137 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13983 13989
imp 13990 89
imp 13991 114
imp 13979 13992
all 13993
= 739 1217
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 1215 13999
imp 14000 89
= 739 1229
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 1228 14006
imp 14007 89
imp 14008 114
imp 14001 14009
all 14010
all 14011
all 14012
spec 1242 5 2427
spec 14013 1 14014
spec 1240 0 14015
spec 13994 17 14016
spec 13967 51 14017
mp 1297 14018 2427
mp 1258 14019 2427
intro 14020
mp 1297 2427 2427
intro 14022
intro 14023
mp 1299 2427 14024
intro 14025
dne 14026
mp 1297 14021 14027
intro 14028
mp 1285 2427 2427
intro 14030
intro 14031
mp 1299 2427 14032
intro 14033
dne 14034
mp 1285 14029 14035
intro 14036
mp 1300 2427 2427
intro 14038
intro 14039
mp 1302 2427 14040
intro 14041
dne 14042
mp 1300 14037 14043
intro 14044
mp 1302 2427 6200
intro 14046
dne 14047
mp 1258 14045 14048
intro 14049
mp 1303 14050 2427
mp 13953 2427 14051
intro 14052
gen 14053
mp 1305 2427 14054
intro 14055
dne 14056
mp 959 2427 14057
intro 14058
gen 14059
mp 1308 2427 14060
intro 14061
dne 14062
intro 14063
gen 14064
gen 14065
mp 1312 13952 14066
intro 14067
+ 1637 17
= 14069 333
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 1215 14074
imp 14075 89
+ 7945 122
= 14077 739
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 7749 14082
imp 14083 89
= 7 7104
imp 14085 89
all 14086
imp 14087 89
+ 7945 5
= 14089 739
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
imp 14096 376
imp 14084 14097
+ 7957 17
= 14099 1329
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 7139 14104
imp 14105 89
= 7 7135
imp 14107 89
all 14108
imp 14109 89
+ 7957 5
= 14111 1329
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14110 14116
imp 14117 89
imp 14118 114
imp 14106 14119
all 14120
= 1160 1381
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 1159 14126
imp 14127 89
= 244 1381
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 242 14133
imp 14134 89
imp 14135 114
imp 14128 14136
all 14137
all 14138
spec 1179 137 2427
spec 14139 1181 14140
spec 14121 5 14141
spec 14098 1 14142
+ 7109 5
= 739 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14088 14149
imp 14150 89
imp 14151 14096
+ 7979 5
= 14153 1329
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 1676 14158
imp 14159 89
imp 1685 14160
all 14161
= 1381 1188
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 1186 14167
imp 14168 89
= 1197 1381
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 1186 14174
imp 14175 89
imp 14169 14176
all 14177
all 14178
spec 1208 137 2427
spec 14179 122 14180
spec 14162 17 14181
spec 14152 5 14182
mp 1224 14183 2427
mp 14076 14143 14184
spec 14152 1 14182
mp 1236 14186 2427
mp 13863 14185 14187
intro 14188
intro 14189
gen 14190
gen 14191
gen 14192
gen 14193
gen 14194
mp 1243 14068 14195
intro 14196
mp 1194 2427 13913
intro 14198
dne 14199
mp 1186 2427 14200
spec 14071 1 2427
= 13925 1
subst 14203 1188 137 7690 13932
mp 1198 14202 14204
intro 14205
mp 14073 2427 14206
intro 14207
gen 14208
mp 1191 7680 14209
intro 14210
dne 14211
mp 1201 14201 14212
intro 14213
intro 14214
gen 14215
gen 14216
gen 14217
gen 14218
mp 1209 14197 14219
intro 14220
imp 344 89
all 14222
+ 339 17
= 340 14224
= 4025 6789
imp 14226 4955
= 3981 13
imp 14228 3949
all 14229
spec 46 122 2427
spec 14230 17 14231
spec 14227 339 14232
+ 11579 137
= 14234 1
= 739 1
+ 11103 122
+ 11579 122
= 14237 14238
imp 1521 376
imp 131 14240
spec 224 5 2427
spec 14241 1 14242
= 354 334
imp 14244 89
all 14245
imp 14246 89
= 332 1324
imp 14248 89
all 14249
imp 14250 89
+ 1401 122
= 14252 739
+ 11103 137
= 14254 739
imp 14255 214
imp 14253 14256
imp 14251 14257
= 2027 2279
imp 14259 89
all 14260
imp 14261 89
+ 2028 137
= 14263 1329
* 1324 1
+ 14265 333
= 14266 1329
imp 14267 214
imp 14264 14268
imp 14262 14269
all 14270
= 2652 2653
imp 14272 89
all 14273
imp 14274 89
+ 2280 333
= 14276 1381
* 2279 1
+ 14278 17
= 14279 1381
imp 14280 214
imp 14277 14281
imp 14275 14282
all 14283
all 14284
= 332 2095
imp 14286 89
all 14287
imp 14288 89
+ 2654 122
= 14290 1804
* 2653 1
+ 14292 17
= 14293 1804
imp 14294 214
imp 14291 14295
imp 14289 14296
all 14297
all 14298
all 14299
= 340 2067
= 343 2067
imp 14302 214
imp 14301 14303
imp 338 14304
all 14305
all 14306
all 14307
all 14308
spec 352 333 2427
spec 14309 137 14310
spec 14300 17 14311
spec 14285 122 14312
spec 14271 1 14313
spec 14258 5 14314
mp 14247 14315 2427
mp 344 14316 2427
mp 341 14317 2427
mp 118 14243 14318
= 2027 1324
imp 14320 89
all 14321
imp 14322 89
= 14234 739
= 14237 739
imp 14325 1521
imp 14324 14326
imp 14323 14327
= 2652 2279
imp 14329 89
all 14330
imp 14331 89
+ 2028 333
= 14333 1329
+ 14265 137
= 14335 1329
imp 14336 214
imp 14334 14337
imp 14332 14338
all 14339
= 2846 2653
imp 14341 89
all 14342
imp 14343 89
+ 2280 739
= 14345 1381
imp 14346 14281
imp 14344 14347
all 14348
all 14349
spec 14300 122 14311
spec 14350 17 14351
spec 14340 5 14352
spec 14328 1 14353
mp 338 14354 2427
mp 341 14355 2427
mp 344 14356 2427
mp 214 14319 14357
subst 301 5 1 14358 5918
subst 439 1 5 14359 4219
refl 14224
law 14361
subst 14239 5 1 14360 14362
= 1 14252
refl 343
law 14365
subst 14364 343 333 2427 14366
subst 14236 343 14224 14363 14367
subst 14235 333 14224 14368 2427
mp 14225 14233 14369
mp 4928 2427 14370
intro 14371
gen 14372
mp 14223 2427 14373
intro 14374
dne 14375
mp 37 2427 14376
intro 14377
gen 14378
mp 1163 2427 14379
intro 14380
dne 14381
intro 14382
mp 1171 2427 2427
intro 14384
intro 14385
mp 1173 2427 14386
intro 14387
dne 14388
mp 1171 14383 14389
intro 14390
mp 242 2427 2427
intro 14392
intro 14393
mp 1173 2427 14394
intro 14395
dne 14396
mp 242 14391 14397
intro 14398
mp 1174 14399 2427
intro 14400
mp 1164 2427 2427
intro 14402
intro 14403
mp 1166 2427 14404
intro 14405
dne 14406
mp 1164 14401 14407
intro 14408
mp 1159 2427 2427
intro 14410
intro 14411
mp 1166 2427 14412
intro 14413
dne 14414
mp 1159 14409 14415
intro 14416
mp 1167 14417 2427
intro 14418
intro 14419
gen 14420
gen 14421
gen 14422
gen 14423
mp 1180 14221 14424
intro 14425
imp 438 301
= 450 122
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 448 14432
imp 14433 89
imp 444 14434
imp 14435 89
imp 14427 14436
imp 14437 89
imp 14438 89
all 14439
imp 829 89
all 14441
imp 14442 89
spec 326 5 2427
spec 14443 437 14444
+ 5 5
s 14446
= 17 14447
+ 17 17
s 14449
= 2450 14450
imp 438 276
= 450 137
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 448 14457
imp 14458 89
imp 444 14459
imp 14460 89
imp 14452 14461
imp 14462 89
imp 14463 462
= 17 437
imp 14465 89
all 14464
imp 14467 14466
imp 14466 14467
imp 14469 89
imp 14468 14470
spec 1134 17 2427
mp 2437 14472 2427
mp 14469 2427 2427
intro 14474
intro 14475
mp 14471 14473 14476
intro 14477
dne 14478
mp 14466 14479 2427
spec 14464 1 14480
mp 14438 14481 2427
subst 439 1 51 14482 4219
+ 2449 51
= 14484 1
+ 51 14446
= 1 14450
= 14450 1
+ 14446 51
+ 14449 51
= 14490 1
+ 5 4585
+ 17 226
= 14493 10918
spec 8612 51 8613
spec 14494 5 14495
+ 5 10925
+ 17 10927
= 14498 25
refl 14497
law 14500
subst 14499 10925 4585 10926 14501
+ 14449 1
+ 17 25
= 14503 14504
spec 8275 5 8276
spec 14505 51 14506
subst 14491 14497 14492 14502 14507
subst 14491 14492 14486 14496 14508
= 1 14490
+ 14446 0
s 14511
+ 14449 0
s 14513
= 14514 203
add0 14446
law 14516
refl 14512
law 14518
subst 14515 14511 14446 14517 14519
addS 14446 0
law 14521
subst 14491 14512 14447 14520 14522
refl 14489
law 14524
subst 14510 14489 14447 14523 14525
subst 14488 14489 14486 14509 14526
refl 14447
law 14528
subst 14487 14447 14486 14527 14529
= 14484 10957
= 2449 1
* 4187 5
* 4187 17
= 14534 1
+ 1244 1244
+ 5558 5558
= 14537 1
+ 5 1244
+ 17 5558
= 14540 25
refl 14539
law 14542
subst 14541 1244 5 9778 14543
+ 1 5558
= 14537 14545
refl 14536
law 14547
subst 14546 1244 5 9778 14548
subst 14538 14539 14446 14544 14549
spec 4584 5 4591
subst 14535 14536 14446 14550 14551
= 2449 10316
refl 854
law 14554
subst 14553 437 4187 4209 14555
subst 14532 14533 14446 14552 14556
refl 855
law 14558
subst 14531 854 14446 14557 14559
subst 14485 14489 14486 14509 14560
subst 14485 14486 14447 14530 14561
subst 14451 51 1 14483 14562
+ 2449 5
= 1 14564
imp 438 275
* 437 122
+ 14567 1
= 14568 137
imp 14569 89
imp 448 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 444 14575
imp 14576 89
imp 14566 14577
imp 14578 89
imp 14463 2451
imp 14579 14580
= 2450 333
imp 14582 89
imp 448 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 444 14588
imp 14589 89
imp 2448 14590
imp 14591 89
imp 438 2499
= 450 333
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 448 14598
imp 14599 89
imp 444 14600
imp 14601 89
imp 14593 14602
imp 14603 89
= 1137 137
imp 14604 14605
imp 14592 14606
all 14607
= 394 739
imp 14609 89
imp 392 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 281 14615
imp 14616 89
imp 388 14617
imp 14618 89
imp 275 7687
= 283 739
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 260 14625
imp 14626 89
imp 281 14627
imp 14628 89
imp 14620 14629
imp 14630 89
= 261 333
imp 14631 14632
imp 14619 14633
all 14634
all 14635
spec 417 17 2427
spec 14636 437 14637
spec 14608 5 14638
spec 14581 1 14639
mp 2461 14640 2427
mp 14438 14641 2427
refl 1137
law 14643
subst 14565 1137 17 14642 14644
subst 4320 1137 14447 14563 14645
mp 14448 2427 14646
intro 14647
gen 14648
mp 14440 14445 14649
intro 14650
dne 14651
intro 14652
intro 14653
intro 14654
gen 14655
gen 14656
mp 1155 14426 14657
intro 14658
spec 887 1 2427
spec 886 1 14660
mp 873 14661 2427
spec 92 1 2427
mp 92 14662 14663
intro 14664
spec 878 1 2427
mp 874 2427 2427
intro 14667
intro 14668
mp 877 14666 14669
intro 14670
dne 14671
spec 852 1 2427
mp 849 2427 2427
intro 14674
intro 14675
mp 851 14673 14676
intro 14677
dne 14678
mp 847 14679 2427
mp 845 14672 14680
mp 873 14665 14681
intro 14682
mp 1129 2427 14683
mp 848 2427 2427
intro 14685
intro 14686
mp 851 14673 14687
intro 14688
dne 14689
mp 875 2427 2427
intro 14691
intro 14692
mp 877 14666 14693
intro 14694
dne 14695
= 437 51
imp 14697 89
mp 973 2427 2427
intro 14699
intro 14700
mp 975 2427 14701
intro 14702
dne 14703
spec 972 437 14704
spec 480 1 2427
mp 476 2427 2427
intro 14707
intro 14708
mp 479 14706 14709
intro 14710
dne 14711
mp 471 14712 2427
mp 475 14705 14713
= 51 437
imp 12758 89
imp 965 14716
spec 199 51 2427
spec 14717 437 14718
mp 1116 2427 2427
intro 14720
intro 14721
mp 1126 2427 14722
intro 14723
dne 14724
mp 1116 14719 14725
subst 1121 437 51 2427 4554
mp 14715 14726 14727
intro 14728
mp 14698 14714 14729
subst 1121 437 1 14730 4554
mp 1121 2427 14731
intro 14732
mp 845 14672 14733
mp 873 14696 14734
mp 845 14690 14735
intro 14736
mp 1130 14684 14737
intro 14738
intro 14739
gen 14740
mp 1135 14659 14741
intro 14742
= 8 51
imp 14744 89
all 14745
imp 14746 89
imp 1120 89
imp 14747 14748
imp 965 14749
all 14750
s 437
+ 14752 1
* 437 437
= 14753 14754
imp 14755 89
all 14756
imp 14757 89
= 14753 910
imp 14759 89
all 14760
imp 14761 89
imp 214 14748
imp 965 14763
all 14764
imp 14765 1127
imp 14762 14766
imp 1116 14767
spec 1111 437 2427
spec 14768 51 14769
= 12892 437
spec 1114 0 2427
subst 12895 4187 437 4555 12908
mp 14771 14772 14773
intro 14774
mp 1116 14770 14775
+ 14752 51
= 14777 14754
spec 14756 51 2427
= 14777 1
+ 51 4187
+ 51 14781
= 1 14754
= 14754 1
* 4187 4187
= 14785 1
+ 4187 4187
+ 4187 1
= 14788 12194
spec 10363 51 10364
spec 14789 4187 14790
* 51 4187
+ 14792 14792
= 14793 1
+ 4187 14792
= 14795 14788
= 14792 1
spec 10508 51 10509
subst 14797 4568 4187 4581 14798
refl 14795
law 14800
subst 14796 14792 4187 14799 14801
+ 1 14792
= 14793 14803
refl 14793
law 14805
subst 14804 14792 4187 14799 14806
subst 14794 14795 14787 14802 14807
spec 4584 4187 4591
subst 14786 14793 14787 14808 14809
subst 14786 14787 14782 14791 14810
* 4187 437
= 14812 4582
refl 14812
law 14814
subst 14813 437 4187 4209 14815
* 1 437
= 14754 14817
refl 14754
law 14819
subst 14818 437 4187 4209 14820
subst 14784 14812 14785 14816 14821
subst 14784 14785 14782 14811 14822
subst 14783 14754 14782 14823 14820
+ 14781 51
= 14825 1
+ 4187 51
+ 51 14827
= 14828 226
spec 14789 51 14790
refl 14828
law 14831
subst 14829 14827 14781 14830 14832
+ 14781 1
+ 51 14788
= 14834 14835
spec 10363 4187 10364
spec 14836 51 14837
subst 14826 14828 14782 14833 14838
= 14777 10957
= 14752 1
s 4187
= 1 14827
= 14827 1
s 4560
= 14845 203
refl 14845
law 14847
subst 14846 4560 4187 4562 14848
addS 4187 0
law 14850
subst 14844 14845 14842 14849 14851
refl 14827
law 14853
subst 14843 14827 14842 14852 14854
= 14752 203
refl 14752
law 14857
subst 14856 437 4187 4209 14858
subst 14841 14842 14827 14855 14859
subst 14841 14827 14781 14830 14860
refl 14777
law 14862
subst 14840 14752 14781 14861 14863
subst 14780 14825 14782 14839 14864
subst 14780 14782 14754 14824 14865
mp 14778 14779 14866
intro 14867
mp 14758 14776 14868
= 961 51
imp 14870 89
all 14871
imp 14872 89
spec 191 51 2427
imp 118 965
imp 986 14875
all 14876
spec 135 437 2427
spec 14877 1 14878
spec 14876 51 14879
mp 965 14880 2427
mp 14747 14881 2427
mp 14873 14874 14882
intro 14883
intro 14884
intro 14885
gen 14886
mp 14751 14869 14887
mp 1127 14743 14888
intro 14889
= 916 137
imp 14891 89
all 14892
imp 14893 89
= 332 910
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14894 14899
imp 14900 89
imp 14901 118
all 14902
imp 14903 1098
imp 965 14904
all 14905
imp 14906 89
imp 986 14907
imp 14908 89
imp 1107 14909
imp 14909 1107
imp 14911 89
imp 14910 14912
spec 1092 5 2427
mp 14911 2427 2427
intro 14915
intro 14916
mp 14913 14914 14917
intro 14918
dne 14919
mp 986 2427 2427
imp 1660 89
imp 1521 14922
imp 965 14923
spec 14924 1 2427
mp 965 14925 2427
imp 5648 89
imp 14927 1521
spec 905 5 2427
spec 14928 1 14929
imp 14901 89
all 14931
spec 957 17 2427
= 332 137
imp 14934 89
all 14935
imp 14936 89
spec 191 122 2427
* 238 238
+ 14939 1
= 14940 137
imp 14941 89
all 14942
imp 14943 89
= 332 14939
imp 14945 89
all 14946
imp 14947 89
* 331 331
= 2027 14949
imp 14950 89
all 14951
imp 14952 89
+ 14949 1
= 14954 5
imp 14955 89
all 14956
imp 14957 89
= 2027 5
imp 14959 89
all 14960
imp 14961 89
imp 14958 14962
imp 14953 14963
= 2652 17
imp 14965 89
all 14966
imp 14967 89
= 2652 5
imp 14969 89
all 14970
imp 14971 89
imp 118 14972
imp 14968 14973
all 14974
* 178 178
spec 135 238 2427
spec 14975 14976 14977
spec 14964 122 14978
mp 14948 14979 2427
= 14940 907
imp 14981 89
all 14982
imp 14983 89
= 14954 1058
imp 14985 89
all 14986
imp 14987 89
= 1059 5
imp 14989 89
all 14990
imp 14991 89
imp 14992 14958
imp 14988 14993
* 334 334
+ 14995 1
= 14996 17
imp 14997 89
all 14998
imp 14999 89
= 14996 5
imp 15001 89
all 15002
imp 15003 89
imp 118 15004
imp 15000 15005
all 15006
spec 135 14976 2427
spec 15007 11724 15008
spec 14994 122 15009
= 14954 69
imp 15011 89
all 15012
imp 15013 89
imp 7048 15014
imp 7044 15015
= 2027 122
imp 15017 89
all 15018
imp 15019 89
+ 11579 1
= 15021 158
imp 15022 89
all 15023
imp 15024 89
imp 118 15025
imp 15020 15026
all 15027
= 2652 122
imp 15029 89
all 15030
imp 15031 89
* 1324 17
+ 15033 1
= 15034 158
imp 15035 89
all 15036
imp 15037 89
imp 118 15038
imp 15032 15039
all 15040
all 15041
spec 167 178 2427
spec 15042 1 15043
spec 15028 178 15044
spec 15016 1 15045
imp 131 7048
imp 995 15047
= 2027 17
imp 15049 89
all 15050
imp 15051 89
imp 118 14962
imp 15052 15053
all 15054
spec 135 178 2427
spec 15055 5 15056
spec 15048 1 15057
mp 9964 15058 2427
= 916 333
imp 15060 89
all 15061
imp 15062 89
= 2027 910
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15063 15068
imp 15069 89
imp 15070 131
spec 15071 1 2427
mp 14901 15072 2427
mp 118 15059 15073
mp 5648 15046 15074
mp 5648 15075 15074
mp 14984 15010 15076
mp 14894 2427 2427
intro 15078
intro 15079
mp 14900 2427 15080
intro 15081
dne 15082
mp 14894 15077 15083
mp 14944 14980 15084
mp 14937 14938 15085
mp 89 2427 15086
intro 15087
gen 15088
mp 14932 14933 15089
intro 15090
dne 15091
intro 15092
mp 903 14930 15093
mp 214 14926 15094
mp 1097 15095 2427
intro 15096
intro 15097
intro 15098
gen 15099
mp 14906 14921 15100
intro 15101
mp 14909 14920 15102
intro 15103
intro 15104
intro 15105
gen 15106
gen 15107
mp 1112 14890 15108
intro 15109
mp 965 2427 2427
intro 15111
intro 15112
mp 975 2427 15113
intro 15114
dne 15115
mp 965 2427 15116
imp 1074 89
all 15118
spec 957 5 2427
imp 5648 977
imp 2431 15121
imp 499 15122
spec 990 5 2427
spec 15123 17 15124
mp 799 15125 2427
mp 986 15126 2427
= 354 178
imp 15128 89
all 15129
imp 15130 89
imp 196 5648
imp 15131 15132
spec 7051 203 7052
spec 15133 17 15134
spec 7811 1 7812
imp 14901 131
spec 15137 1 2427
mp 1074 15138 2427
mp 118 15136 15139
mp 183 15135 15140
imp 14901 392
spec 1020 17 2427
mp 2431 2427 2427
intro 15144
intro 15145
mp 2436 2427 15146
intro 15147
dne 15148
mp 2431 15143 15149
spec 15142 1 15150
mp 1074 15151 2427
mp 260 15141 15152
mp 647 15127 15153
mp 2437 15154 2427
mp 89 2427 15155
intro 15156
gen 15157
mp 15119 15120 15158
intro 15159
dne 15160
intro 15161
intro 15162
intro 15163
gen 15164
mp 1084 15117 15165
intro 15166
intro 15167
mp 1088 2427 15168
spec 1056 1 2427
mp 965 15170 2427
mp 977 15171 2427
imp 15070 118
all 15173
imp 15174 14922
imp 965 15175
spec 15176 1 2427
imp 14716 965
imp 230 15178
spec 220 51 2427
spec 15179 1 15180
spec 4884 1 4885
mp 107 15182 9972
spec 1044 1 2427
spec 1043 17 15184
= 64 17
spec 1095 5 2427
= 9010 1
= 1 69
refl 59
law 15190
subst 15189 59 64 10408 15191
subst 15188 59 17 2427 15192
mp 15186 15187 15193
intro 15194
mp 1097 15185 15195
imp 230 4882
spec 199 0 2427
spec 15197 17 15198
imp 965 230
imp 444 15200
spec 12537 437 12538
spec 15201 17 15202
spec 112 51 2427
mp 444 15203 15204
mp 2431 15205 2427
mp 281 15199 15206
subst 276 17 0 2427 4613
mp 4875 15207 15208
intro 15209
mp 4868 15196 15210
subst 201 0 1 2427 4890
mp 201 15211 15212
intro 15213
mp 4882 15183 15214
mp 230 15181 15215
= 5 17
imp 5648 377
spec 199 5 2427
spec 15218 17 15219
mp 647 15220 2427
= 70 17
subst 439 1 51 2427 4219
subst 15222 51 1 15223 8394
subst 15189 59 5 15224 15191
subst 376 59 17 2427 15225
mp 15217 15221 15226
intro 15227
refl 51
law 15229
subst 462 51 1 2427 15230
mp 462 15228 15231
intro 15232
mp 14716 15216 15233
mp 965 15177 15234
= 1059 137
imp 15236 89
all 15237
imp 15238 89
+ 8990 1
= 15240 333
imp 15241 89
all 15242
imp 15243 89
imp 15244 15071
= 1059 739
imp 15246 89
all 15247
imp 15248 89
= 916 739
imp 15250 89
all 15251
imp 15252 89
= 2652 910
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15253 15258
imp 15259 89
imp 15260 118
imp 15249 15261
all 15262
spec 1078 122 2427
spec 15263 5 15264
spec 15245 1 15265
all 396
imp 15267 89
= 1059 393
imp 15269 89
all 15270
imp 15271 89
= 15240 359
imp 15273 89
all 15274
imp 15275 89
+ 359 1
= 15277 5
imp 15278 89
all 15279
imp 15280 89
= 15240 5
imp 15282 89
all 15283
imp 15284 89
imp 15281 15285
imp 15276 15286
+ 9013 1
= 15288 17
imp 15289 89
all 15290
imp 15291 89
= 15288 5
imp 15293 89
all 15294
imp 15295 89
imp 118 15296
imp 15292 15297
all 15298
spec 135 907 2427
spec 15299 69 15300
spec 15287 122 15301
= 15240 369
imp 15303 89
all 15304
imp 15305 89
imp 131 15306
imp 10896 15307
= 138 333
imp 15309 89
all 15310
imp 15311 89
= 157 573
imp 15313 89
all 15314
imp 15315 89
imp 118 15316
imp 15312 15317
all 15318
= 3947 122
imp 15320 89
all 15321
imp 15322 89
* 333 17
+ 15324 1
= 15325 158
imp 15326 89
all 15327
imp 15328 89
imp 118 15329
imp 15323 15330
all 15331
all 15332
spec 167 5 2427
spec 15333 17 15334
spec 15319 5 15335
spec 15308 5 15336
imp 127 89
imp 12564 1558
spec 216 17 2427
spec 15339 5 15340
mp 15338 15341 2427
mp 1569 15337 15342
mp 6988 15343 6990
mp 15272 15302 15344
= 69 122
= 393 1
imp 15347 15281
spec 120 69 2427
spec 15348 122 15349
mp 15346 15350 2427
mp 15268 15345 15351
mp 15239 15266 15352
mp 14901 15353 2427
intro 15354
gen 15355
mp 14903 15235 15356
mp 1097 15357 15195
mp 89 2427 15358
intro 15359
all 15137
spec 15176 5 2427
mp 986 15362 2427
= 15240 137
imp 15364 89
all 15365
imp 15366 89
= 15288 333
imp 15368 89
all 15369
imp 15370 89
imp 15070 1718
imp 15371 15372
spec 15263 17 15264
spec 15373 1 15374
= 15240 393
imp 15376 89
all 15377
imp 15378 89
= 15288 359
imp 15380 89
all 15381
imp 15382 89
imp 15281 15296
imp 15383 15384
+ 9090 1
= 15386 17
imp 15387 89
all 15388
imp 15389 89
= 15386 5
imp 15391 89
all 15392
imp 15393 89
imp 118 15394
imp 15390 15395
all 15396
spec 135 1058 2427
spec 15397 69 15398
spec 15385 122 15399
= 15288 369
imp 15401 89
all 15402
imp 15403 89
imp 1718 15404
imp 7884 15405
= 3947 333
imp 15407 89
all 15408
imp 15409 89
= 15325 573
imp 15411 89
all 15412
imp 15413 89
imp 118 15414
imp 15410 15415
all 15416
= 3970 122
imp 15418 89
all 15419
imp 15420 89
* 739 17
+ 15422 1
= 15423 158
imp 15424 89
all 15425
imp 15426 89
imp 118 15427
imp 15421 15428
all 15429
all 15430
spec 167 17 2427
spec 15431 17 15432
spec 15417 17 15433
spec 15406 5 15434
mp 10012 15435 10071
mp 127 15436 2427
mp 15379 15400 15437
mp 15268 15438 15351
mp 15367 15375 15439
mp 14901 15440 2427
intro 15441
gen 15442
mp 15361 15363 15443
mp 799 15444 2427
mp 89 2427 15445
intro 15446
mp 210 15360 15447
intro 15448
dne 15449
mp 89 2427 15450
intro 15451
gen 15452
mp 968 2427 15453
intro 15454
dne 15455
intro 15456
mp 310 2427 2427
intro 15458
intro 15459
mp 1047 2427 15460
intro 15461
dne 15462
mp 310 15457 15463
intro 15464
mp 1047 2427 15113
intro 15466
dne 15467
mp 965 15465 15468
intro 15469
mp 1048 2427 2427
intro 15471
intro 15472
mp 1050 2427 15473
intro 15474
dne 15475
mp 1048 15470 15476
intro 15477
mp 969 2427 2427
intro 15479
intro 15480
mp 1050 2427 15481
intro 15482
dne 15483
mp 969 15478 15484
intro 15485
mp 1051 15486 2427
mp 89 2427 15487
intro 15488
gen 15489
mp 1053 15172 15490
intro 15491
dne 15492
intro 15493
dne 15494
intro 15495
mp 1084 2427 2427
intro 15497
intro 15498
mp 1086 2427 15499
intro 15500
dne 15501
mp 1084 15496 15502
intro 15503
mp 1086 2427 15113
intro 15505
dne 15506
mp 965 15504 15507
intro 15508
mp 1087 15509 2427
intro 15510
mp 1089 15169 15511
intro 15512
gen 15513
mp 1093 15110 15514
intro 15515
spec 905 1 2427
spec 904 5 15517
= 354 122
imp 15519 89
all 15520
imp 15521 89
spec 191 17 2427
+ 910 1
= 15524 122
imp 15525 89
all 15526
imp 15527 89
= 332 14976
imp 15529 89
all 15530
imp 15531 89
+ 14976 1
= 15533 5
imp 15534 89
all 15535
imp 15536 89
imp 15537 7048
imp 15532 15538
spec 15055 11741 15056
spec 15539 17 15540
mp 1071 2427 2427
intro 15542
intro 15543
mp 1073 2427 15544
intro 15545
dne 15546
mp 1071 15541 15547
= 15524 1058
imp 15549 89
all 15550
imp 15551 89
= 15533 8990
imp 15553 89
all 15554
imp 15555 89
imp 15285 15537
imp 15556 15557
= 14940 17
imp 15559 89
all 15560
imp 15561 89
= 14940 5
imp 15563 89
all 15564
imp 15565 89
imp 118 15566
imp 15562 15567
all 15568
spec 135 11741 2427
spec 15569 907 15570
spec 15558 17 15571
= 15533 158
imp 15573 89
all 15574
imp 15575 89
imp 196 15576
imp 647 15577
+ 11188 1
= 15579 369
imp 15580 89
all 15581
imp 15582 89
imp 118 15583
imp 6428 15584
all 15585
+ 11030 1
= 15587 158
imp 15588 89
all 15589
imp 15590 89
imp 118 15591
imp 995 15592
all 15593
all 15594
spec 167 203 2427
spec 15595 5 15596
spec 15586 203 15597
spec 15578 5 15598
mp 310 15599 2427
mp 310 15600 2427
mp 15552 15572 15601
mp 1063 15602 2427
mp 15528 15548 15603
mp 15522 15523 15604
intro 15605
mp 1046 15518 15606
intro 15607
intro 15608
gen 15609
gen 15610
gen 15611
mp 1079 15516 15612
intro 15613
spec 1033 1 2427
mp 965 15615 2427
mp 977 15616 2427
imp 260 89
imp 965 15618
imp 15619 89
imp 15620 89
imp 1097 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
spec 15624 1 2427
spec 1043 5 15184
mp 969 15628 2427
= 0 5
spec 15197 5 15198
spec 15201 5 15202
mp 444 15632 15204
mp 986 15633 2427
mp 306 15631 15634
subst 301 5 0 2427 5918
mp 15630 15635 15636
intro 15637
mp 1041 15629 15638
mp 201 15639 15212
intro 15640
mp 4882 15183 15641
mp 230 15181 15642
mp 462 2427 15231
intro 15644
mp 14716 15643 15645
mp 965 2427 15646
spec 219 5 10194
spec 570 1 2427
spec 569 5 15649
mp 969 15650 2427
mp 1041 15651 15638
mp 214 15648 15652
mp 1022 15653 2427
mp 310 15647 15654
intro 15655
mp 1048 15479 15656
intro 15657
mp 1051 15627 15658
intro 15659
intro 15660
mp 1022 2427 2427
intro 15662
intro 15663
mp 1024 2427 15664
intro 15665
dne 15666
mp 1022 15661 15667
intro 15668
mp 970 2427 2427
intro 15670
intro 15671
mp 1024 2427 15672
intro 15673
dne 15674
mp 970 15669 15675
intro 15676
mp 1025 2427 2427
intro 15678
intro 15679
mp 1027 2427 15680
intro 15681
dne 15682
mp 1025 15677 15683
intro 15684
mp 1027 2427 15481
intro 15686
dne 15687
mp 969 15685 15688
intro 15689
mp 1028 15690 2427
mp 15626 2427 15691
intro 15692
gen 15693
mp 1030 15617 15694
intro 15695
dne 15696
intro 15697
intro 15698
gen 15699
mp 1057 15614 15700
intro 15701
spec 1039 1 2427
subst 969 5 0 2427 2427
mp 1038 15703 15704
mp 201 2427 15705
intro 15706
intro 15707
intro 15708
gen 15709
gen 15710
mp 1045 15702 15711
intro 15712
spec 49 1 2427
= 1 686
refl 48
law 15716
subst 15715 48 5 2427 15717
subst 376 48 0 15714 15718
mp 300 2427 15719
intro 15720
gen 15721
mp 1037 2427 15722
intro 15723
dne 15724
intro 15725
gen 15726
mp 1040 15713 15727
intro 15728
imp 301 89
imp 15730 89
imp 970 15731
imp 15732 89
imp 15733 89
imp 1097 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
spec 15737 1 2427
mp 1022 15670 2427
intro 15741
mp 1025 15479 15742
intro 15743
mp 1028 15740 15744
intro 15745
mp 15739 2427 15746
intro 15747
dne 15748
intro 15749
intro 15750
gen 15751
mp 973 15111 15752
intro 15753
mp 976 2427 15754
intro 15755
dne 15756
intro 15757
intro 15758
gen 15759
mp 1034 15729 15760
intro 15761
imp 1074 260
imp 2431 15763
spec 1017 5 2427
spec 15764 1 15765
mp 986 15766 2427
mp 935 15767 2427
intro 15768
gen 15769
intro 15770
gen 15771
mp 1021 15762 15772
intro 15773
imp 1525 260
spec 329 5 2427
spec 15775 1 15776
= 1059 17
imp 15778 89
all 15779
imp 15780 89
= 179 1058
imp 15782 89
all 15783
imp 15784 89
= 354 8990
imp 15786 89
all 15787
imp 15788 89
imp 15285 5648
imp 15789 15790
spec 7051 907 7052
spec 15791 5 15792
spec 1013 5 2427
mp 986 15794 2427
mp 15785 15793 15795
= 1059 907
imp 15797 89
all 15798
imp 15799 89
= 15240 1058
imp 15801 89
all 15802
imp 15803 89
imp 14992 15285
imp 15804 15805
spec 15299 11724 15300
spec 15806 5 15807
= 15240 69
imp 15809 89
all 15810
imp 15811 89
imp 131 15812
imp 127 15813
spec 15333 1 15334
spec 165 5 15815
spec 15814 1 15816
mp 118 15817 2427
mp 118 15818 2427
mp 15800 15808 15819
mp 928 2427 2427
intro 15821
intro 15822
mp 934 2427 15823
intro 15824
dne 15825
mp 928 15820 15826
mp 15781 15796 15827
mp 7033 7034 15828
intro 15829
mp 210 15777 15830
intro 15831
intro 15832
gen 15833
gen 15834
mp 1018 15774 15835
intro 15836
+ 1245 1
= 15838 907
imp 15839 89
all 15840
imp 15841 89
= 7 1245
imp 15843 89
all 15844
imp 15845 89
= 179 5559
imp 15847 89
all 15848
imp 15849 89
+ 5559 1
= 15851 5
imp 15852 89
all 15853
imp 15854 89
imp 15855 196
imp 15850 15856
s 55
spec 9967 15858 9968
spec 15857 11724 15859
= 203 15858
imp 10956 196
spec 120 203 2427
spec 15862 15858 15863
= 1 1245
= 1245 1
= 1245 203
refl 15858
law 15868
subst 15867 55 1 4830 15869
subst 15866 203 10957 10974 15870
subst 15866 10957 226 10959 15871
subst 15865 15858 226 15872 15869
subst 10956 226 15858 15873 10975
mp 15861 15864 15874
mp 15846 15860 15875
= 15851 1058
imp 15877 89
all 15878
imp 15879 89
imp 14992 15855
imp 15880 15881
+ 5521 1
= 15883 17
imp 15884 89
all 15885
imp 15886 89
= 15883 5
imp 15888 89
all 15889
imp 15890 89
imp 118 15891
imp 15887 15892
all 15893
spec 135 15858 2427
spec 15894 11724 15895
spec 15882 11724 15896
= 15851 69
imp 15898 89
all 15899
imp 15900 89
imp 118 15901
imp 306 15902
imp 986 15903
= 15851 158
imp 15905 89
all 15906
imp 15907 89
imp 118 15908
imp 306 15909
imp 2431 15910
all 15911
all 15912
spec 1007 51 2427
spec 15913 1 15914
spec 15912 1 15915
spec 15904 1 15916
mp 965 15917 2427
spec 15201 1 15202
mp 444 15919 15204
mp 965 15920 2427
mp 230 15918 15921
mp 102 15922 9924
mp 15842 15897 15923
= 11724 11724
= 907 1
imp 15926 14992
spec 120 11724 2427
spec 15927 11724 15928
refl 11724
law 15930
mp 15925 15929 15931
mp 920 15924 15932
mp 15842 15876 15933
intro 15934
gen 15935
mp 1014 15837 15936
intro 15937
= 997 11030
imp 15939 89
all 15940
imp 15941 89
s 4949
+ 15943 1
= 15944 6629
imp 15945 89
all 15946
imp 15947 89
+ 6629 1
= 15949 5
imp 15950 89
all 15951
imp 15952 89
= 15944 5
imp 15954 89
all 15955
imp 15956 89
imp 15953 15957
imp 15948 15958
* 739 137
s 15960
+ 15961 1
= 15962 17
imp 15963 89
all 15964
imp 15965 89
= 15962 5
imp 15967 89
all 15968
imp 15969 89
imp 118 15970
imp 15966 15971
all 15972
spec 135 10308 2427
spec 15973 1900 15974
spec 15959 70 15975
+ 156 51
+ 15977 1
= 15978 11030
imp 15979 89
all 15980
imp 15981 89
= 997 15977
imp 15983 89
all 15984
imp 15985 89
+ 4949 51
= 15944 15987
imp 15988 89
all 15989
imp 15990 89
+ 15987 1
= 15992 5
imp 15993 89
all 15994
imp 15995 89
imp 15996 15957
imp 15991 15997
+ 158 51
spec 15973 15999 15974
spec 15998 1900 16000
= 10308 15999
= 996 1
imp 16003 15957
spec 120 10308 2427
spec 16004 15999 16005
= 1 15977
= 15977 1
spec 11222 51 11223
= 15977 10957
refl 15999
law 16011
subst 16010 158 8986 9718 16012
subst 16008 10533 10328 16009 16013
subst 16007 15999 10328 16014 16012
+ 5382 51
= 1 16016
= 16016 1
+ 5382 0
s 16019
= 16020 203
add0 8986
law 16022
refl 10539
law 16024
subst 16021 10538 8986 16023 16025
addS 8986 0
law 16027
subst 16018 10539 12864 16026 16028
refl 10533
law 16030
subst 16017 10533 12864 16029 16031
= 996 203
refl 10308
law 16034
subst 16033 158 8986 9718 16035
subst 16003 12864 10533 16032 16036
subst 16003 10533 10328 16009 16037
subst 16003 10328 15999 16015 16038
mp 16002 16006 16039
mp 15986 16001 16040
+ 156 17
+ 16042 1
= 16043 11030
imp 16044 89
all 16045
imp 16046 89
= 15978 16042
imp 16048 89
all 16049
imp 16050 89
+ 4949 122
= 15992 16052
imp 16053 89
all 16054
imp 16055 89
+ 16052 1
= 16057 5
imp 16058 89
all 16059
imp 16060 89
imp 16061 15996
imp 16056 16062
+ 15960 51
+ 16064 1
= 16065 17
imp 16066 89
all 16067
imp 16068 89
= 16065 5
imp 16070 89
all 16071
imp 16072 89
imp 118 16073
imp 16069 16074
all 16075
+ 158 5
spec 135 15999 2427
spec 16076 16077 16078
spec 16063 1900 16079
= 157 156
imp 16081 89
all 16082
imp 16083 89
= 4950 4949
imp 16085 89
all 16086
imp 16087 89
+ 4949 5
= 15992 16089
imp 16090 89
all 16091
imp 16092 89
imp 230 16093
imp 16088 16094
+ 15960 1
= 16096 15960
imp 16097 89
all 16098
imp 16099 89
+ 15960 17
+ 16101 1
+ 15960 5
= 16102 16103
imp 16104 89
all 16105
imp 16106 89
imp 118 16107
imp 16100 16108
all 16109
* 1329 333
+ 16111 1
= 16112 122
imp 16113 89
all 16114
imp 16115 89
+ 16111 17
+ 16117 1
= 16118 145
imp 16119 89
all 16120
imp 16121 89
imp 118 16122
imp 16116 16123
all 16124
all 16125
spec 154 158 2427
spec 16126 158 16127
spec 16110 51 16128
spec 16095 5 16129
spec 102 158 2427
mp 16084 16130 16131
mp 306 16132 2427
mp 16051 16080 16133
= 16077 1900
= 16042 1
imp 16136 16061
spec 120 16077 2427
spec 16137 1900 16138
= 1 11030
subst 16140 1900 11371 11521 11519
+ 8986 5
spec 11222 5 11223
= 16042 42
refl 16077
law 16145
subst 16144 158 8986 9718 16146
subst 16136 16142 11371 16143 16147
subst 16136 11371 1900 16141 16148
mp 16135 16139 16149
mp 16047 16134 16150
mp 15982 16041 16151
mp 15942 15976 16152
= 2027 137
imp 16154 89
all 16155
imp 16156 89
= 15949 369
imp 16158 89
all 16159
imp 16160 89
imp 131 16161
imp 16157 16162
= 2652 333
imp 16164 89
all 16165
imp 16166 89
= 15034 573
imp 16168 89
all 16169
imp 16170 89
imp 118 16171
imp 16167 16172
all 16173
= 2846 122
imp 16175 89
all 16176
imp 16177 89
* 2279 17
+ 16179 1
= 16180 158
imp 16181 89
all 16182
imp 16183 89
imp 118 16184
imp 16178 16185
all 16186
all 16187
spec 167 238 2427
spec 16188 17 16189
spec 16174 5 16190
spec 16163 1 16191
mp 995 16192 2427
mp 118 16193 2427
mp 15591 16153 16194
intro 16195
intro 16196
intro 16197
gen 16198
gen 16199
gen 16200
gen 16201
mp 1008 15938 16202
intro 16203
imp 13953 89
imp 377 977
imp 16205 16206
imp 499 16207
spec 981 5 2427
spec 16208 1 16209
mp 522 16210 2427
= 51 5
spec 14717 5 14718
mp 986 16213 2427
subst 301 5 51 2427 5918
mp 16212 16214 16215
intro 16216
mp 960 16211 16217
spec 15218 1 15219
mp 196 16219 2427
mp 197 16218 16220
intro 16221
intro 16222
intro 16223
gen 16224
gen 16225
mp 991 16204 16226
intro 16227
spec 972 5 14704
mp 522 16229 2427
mp 960 16230 2427
mp 114 2427 16231
intro 16232
intro 16233
intro 16234
intro 16235
gen 16236
gen 16237
mp 982 16228 16238
intro 16239
= 916 178
imp 16241 89
all 16242
imp 16243 89
= 5598 910
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16244 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 957 16254
all 16255
= 916 0
imp 16257 89
all 16258
imp 16259 89
= 226 910
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16260 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
ind 957
spec 16268 0 2427
mp 902 16272 2427
intro 16273
mp 16270 16271 16274
= 916 331
imp 16276 89
all 16277
imp 16278 89
+ 1349 1
= 16280 910
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
imp 16279 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 1074 16290
spec 953 5 2427
spec 16291 1 16292
mp 935 16293 2427
mp 951 2427 16294
intro 16295
gen 16296
mp 956 2427 16297
intro 16298
dne 16299
intro 16300
gen 16301
mp 16256 16275 16302
mp 958 16240 16303
intro 16304
= 15524 178
imp 16306 89
all 16307
imp 16308 89
* 2107 2107
= 5598 16310
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 16309 16315
imp 16316 89
spec 949 203 2427
* 1266 1266
= 7 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 15537 16324
imp 16325 89
= 8 14976
imp 16327 89
all 16328
imp 16329 89
imp 16330 12111
imp 15537 16331
spec 224 11741 2427
spec 16332 6 16333
= 941 5
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16339 12489
spec 905 6 2427
spec 16340 11741 16341
mp 16249 16342 2427
mp 16309 16334 16343
mp 932 2427 2427
intro 16345
intro 16346
mp 934 2427 16347
intro 16348
dne 16349
mp 932 16344 16350
spec 923 203 2427
subst 16326 11741 6 16351 16352
mp 16317 16318 16353
intro 16354
mp 951 2427 16355
intro 16356
spec 949 1 2427
imp 131 14992
imp 1063 16359
= 15240 17
imp 16361 89
all 16362
imp 16363 89
imp 118 15285
imp 16364 16365
all 16366
spec 135 11724 2427
spec 16367 5 16368
spec 16360 6 16369
mp 928 16370 15826
spec 112 5 2427
mp 7652 16371 16372
mp 16244 2427 16373
mp 16248 16374 2427
intro 16375
mp 16251 16358 16376
intro 16377
mp 951 2427 16378
intro 16379
mp 16249 16357 16380
intro 16381
dne 16382
intro 16383
gen 16384
gen 16385
mp 954 16305 16386
intro 16387
spec 102 11724 2427
mp 920 2427 16389
spec 914 1 2427
mp 914 16390 16391
intro 16392
gen 16393
mp 924 16388 16394
intro 16395
s 11724
+ 16397 467
= 16398 11741
spec 912 467 2427
+ 908 14446
= 16401 1
= 1 910
subst 16403 11741 11927 12177 12174
+ 12366 467
+ 51 907
+ 16406 14446
= 16407 1
+ 11724 467
+ 51 16409
+ 907 14446
+ 51 16411
= 16412 226
= 16411 1
+ 11724 1
+ 1 16415
+ 907 5
+ 5 16417
= 16418 8
spec 12374 1 12375
refl 16416
law 16421
subst 16419 16415 11925 16420 16422
spec 11958 1 11959
subst 16414 16416 11926 16423 16424
refl 16410
law 16426
subst 16413 16409 11926 16425 16427
+ 16406 1
= 16429 11794
spec 10363 11724 10364
spec 16430 467 16431
subst 16408 16410 11927 16428 16432
+ 1 14446
= 16401 16434
= 908 1
= 1 12371
= 12371 1
+ 11724 0
s 16439
+ 907 0
s 16441
= 16442 203
add0 11724
law 16444
refl 16440
law 16446
subst 16443 16439 11724 16445 16447
addS 11724 0
law 16449
subst 16438 16440 16397 16448 16450
refl 12369
law 16452
subst 16437 12369 16397 16451 16453
subst 16436 12369 12366 12376 16454
refl 16398
law 16456
subst 16435 16397 12366 16455 16457
subst 16402 16405 11927 16433 16458
subst 16402 11927 11741 16404 16459
mp 16399 16400 16460
intro 16461
gen 16462
mp 915 16396 16463
intro 16464
imp 214 89
spec 329 1 2427
spec 328 5 16467
mp 16466 16468 2427
mp 196 2427 16469
intro 16470
dne 16471
intro 16472
gen 16473
gen 16474
mp 906 16465 16475
intro 16476
+ 889 0
= 16478 0
spec 892 0 2427
= 16478 1
+ 0 0
add0 0
law 16483
= 16478 4563
mul0 0
law 16486
refl 16478
law 16488
subst 16485 889 0 16487 16489
subst 16481 16482 0 16484 16490
mp 16479 16480 16491
intro 16492
mp 894 2427 16493
= 4196 895
spec 897 0 2427
= 4196 1
subst 16497 51 895 12765 4200
mp 16495 16496 16498
intro 16499
mp 899 16494 16500
intro 16501
mp 902 16477 16502
intro 16503
spec 881 1 2427
mp 873 16505 2427
subst 969 5 437 2427 2427
mp 475 16506 16507
intro 16508
intro 16509
intro 16510
gen 16511
gen 16512
mp 888 16504 16513
intro 16514
mp 873 14696 2427
mp 477 2427 2427
intro 16517
intro 16518
mp 479 14706 16519
intro 16520
dne 16521
mp 475 16522 2427
mp 471 16516 16523
intro 16524
intro 16525
gen 16526
mp 882 16515 16527
intro 16528
imp 1148 89
all 16530
spec 432 1 2427
spec 431 437 16532
= 17 869
imp 16534 89
all 16535
imp 16536 89
= 122 869
imp 16538 89
all 16539
imp 16540 89
= 17 855
spec 16539 5 2427
= 1 14484
= 14484 2450
= 122 467
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16550 14467
imp 14467 16550
imp 16552 89
imp 16551 16553
spec 852 17 2427
mp 16551 2427 2427
intro 16556
intro 16557
mp 16554 16555 16558
intro 16559
dne 16560
mp 16550 16561 2427
spec 14464 1 16562
mp 14438 16563 2427
subst 439 1 51 16564 4219
subst 16545 51 1 16565 14559
subst 14485 1137 17 14642 16566
subst 16544 855 17 16567 14559
mp 16542 16543 16568
intro 16569
mp 16541 2427 16570
intro 16571
gen 16572
mp 14440 14445 16573
intro 16574
dne 16575
mp 16537 2427 16576
intro 16577
gen 16578
mp 16531 16533 16579
intro 16580
dne 16581
intro 16582
mp 874 2427 16583
= 17 467
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
subst 301 5 869 2427 5918
spec 867 1 2427
subst 845 869 5 16590 16591
mp 16589 2427 16592
intro 16593
gen 16594
mp 872 2427 16595
intro 16596
dne 16597
intro 16598
mp 875 16584 16599
intro 16600
gen 16601
mp 879 16529 16602
intro 16603
spec 861 1 2427
imp 866 860
imp 860 866
imp 16607 89
imp 16606 16608
spec 480 869 2427
mp 16606 2427 2427
intro 16611
intro 16612
mp 16609 16610 16613
intro 16614
dne 16615
mp 866 16616 2427
mp 860 16605 16617
intro 16618
gen 16619
mp 868 16604 16620
intro 16621
= 449 14484
imp 16623 89
spec 858 5 2427
spec 16624 1 16625
mp 856 16626 2427
mp 89 2427 16627
intro 16628
gen 16629
mp 858 2427 16630
intro 16631
dne 16632
intro 16633
gen 16634
mp 862 16622 16635
intro 16636
s 14484
+ 16638 1
= 16639 14484
imp 16640 89
all 16641
imp 16642 89
spec 191 855 2427
+ 14484 1
= 16645 14484
imp 16646 89
all 16647
imp 16648 89
+ 14567 51
s 16650
+ 16651 1
= 16652 16650
imp 16653 89
all 16654
imp 16655 89
+ 16650 1
= 16657 5
imp 16658 89
all 16659
imp 16660 89
= 16652 5
imp 16662 89
all 16663
imp 16664 89
imp 16661 16665
imp 16656 16666
* 437 137
+ 16668 51
s 16669
+ 16670 1
= 16671 17
imp 16672 89
all 16673
imp 16674 89
= 16671 5
imp 16676 89
all 16677
imp 16678 89
imp 118 16679
imp 16675 16680
all 16681
s 855
spec 135 16683 2427
spec 16682 855 16684
spec 16667 855 16685
* 437 178
+ 16687 1
= 16688 14484
imp 16689 89
all 16690
imp 16691 89
= 16639 16687
imp 16693 89
all 16694
imp 16695 89
* 437 238
= 16652 16697
imp 16698 89
all 16699
imp 16700 89
+ 16697 1
= 16702 5
imp 16703 89
all 16704
imp 16705 89
imp 16706 16665
imp 16701 16707
* 437 6
spec 16682 16709 16684
spec 16708 855 16710
= 16683 16709
= 16638 1
imp 16713 16665
spec 120 16683 2427
spec 16714 16709 16715
+ 51 14486
= 1 16687
= 16687 1
* 4187 4585
* 4187 2516
= 16721 1
+ 4585 4585
+ 2516 2516
= 16724 1
+ 51 14492
+ 17 2516
+ 51 16727
= 16728 226
refl 16726
law 16730
subst 16729 14492 14486 14496 16731
spec 10919 4585 10920
subst 16725 16726 16717 16732 16733
+ 12119 12119
* 51 2516
+ 16736 16736
= 16737 1
+ 4585 12119
+ 2516 16736
= 16740 10917
= 16736 1
+ 895 5558
= 16743 1
+ 51 5558
= 16745 226
refl 12145
law 16747
subst 16746 1244 5 9778 16748
= 16743 14545
refl 12142
law 16751
subst 16750 895 51 4572 16752
subst 16744 12145 4585 16749 16753
spec 10508 5 10509
subst 16742 12142 4585 16754 16755
refl 16739
law 16757
subst 16741 12119 4585 16756 16758
+ 1 16736
= 16737 16760
refl 16735
law 16762
subst 16761 12119 4585 16756 16763
subst 16738 16739 16723 16759 16764
spec 4584 4585 4591
subst 16722 16735 16723 16765 16766
subst 16722 16723 16717 16734 16767
* 4187 6
* 4187 178
= 16770 4582
refl 16769
law 16772
subst 16771 6 4585 10946 16773
* 1 178
= 16687 16775
refl 16709
law 16777
subst 16776 437 4187 4209 16778
subst 16719 16769 16720 16774 16779
subst 16719 16720 16717 16768 16780
subst 16718 16709 16717 16781 16778
+ 14486 51
+ 51 14449
+ 16784 51
= 16785 1
+ 51 14489
+ 51 14490
= 16788 226
refl 16787
law 16790
subst 16789 14489 14486 14509 16791
+ 16784 1
+ 51 14503
= 16793 16794
spec 10363 14446 10364
spec 16795 51 16796
subst 16786 16787 16717 16792 16797
s 14486
= 1 16785
+ 14486 0
s 16801
+ 16784 0
s 16803
= 16804 203
add0 14486
law 16806
refl 16802
law 16808
subst 16805 16801 14486 16807 16809
addS 14486 0
law 16811
subst 16786 16802 16799 16810 16812
refl 16783
law 16814
subst 16800 16783 16799 16813 16815
= 16638 203
refl 16683
law 16818
subst 16817 855 14486 14561 16819
subst 16713 16799 16783 16816 16820
subst 16713 16783 16717 16798 16821
subst 16713 16717 16709 16782 16822
mp 16712 16716 16823
mp 16696 16711 16824
= 1137 14484
imp 16826 89
all 16827
imp 16828 89
= 16688 854
imp 16830 89
all 16831
imp 16832 89
= 16702 2449
imp 16834 89
all 16835
imp 16836 89
= 2450 5
imp 16838 89
all 16839
imp 16840 89
imp 16841 16706
imp 16837 16842
* 437 331
+ 16844 1
= 16845 17
imp 16846 89
all 16847
imp 16848 89
= 16845 5
imp 16850 89
all 16851
imp 16852 89
imp 118 16853
imp 16849 16854
all 16855
spec 135 16709 2427
spec 16856 449 16857
spec 16843 855 16858
= 16702 854
imp 16860 89
all 16861
imp 16862 89
imp 5648 16863
imp 1116 16864
= 2450 854
imp 16866 89
all 16867
imp 16868 89
imp 118 16869
imp 1116 16870
all 16871
= 2450 158
imp 16873 89
all 16874
imp 16875 89
imp 118 16876
imp 2431 16877
all 16878
all 16879
spec 167 437 2427
spec 16880 437 16881
spec 16872 6 16882
spec 16865 1 16883
spec 102 437 2427
mp 1116 16884 16885
mp 196 16886 16469
mp 16833 16859 16887
= 854 1
imp 16889 16841
spec 120 449 2427
spec 16890 855 16891
mp 856 16892 2427
mp 16829 16888 16893
mp 16692 16825 16894
mp 16643 16686 16895
spec 102 855 2427
mp 16649 16896 16897
mp 16643 16644 16898
mp 89 2427 16899
intro 16900
s 2449
+ 16902 1
= 16903 2449
imp 16904 89
all 16905
imp 16906 89
spec 191 854 2427
= 2450 2449
imp 16909 89
all 16910
imp 16911 89
s 14567
+ 16913 1
= 16914 14567
imp 16915 89
all 16916
imp 16917 89
= 14568 5
imp 16919 89
all 16920
imp 16921 89
= 16914 5
imp 16923 89
all 16924
imp 16925 89
imp 16922 16926
imp 16918 16927
s 16668
+ 16929 1
= 16930 17
imp 16931 89
all 16932
imp 16933 89
= 16930 5
imp 16935 89
all 16936
imp 16937 89
imp 118 16938
imp 16934 16939
all 16940
spec 135 1954 2427
spec 16941 854 16942
spec 16928 854 16943
= 1137 2449
imp 16945 89
all 16946
imp 16947 89
= 16903 854
imp 16949 89
all 16950
imp 16951 89
= 16914 2449
imp 16953 89
all 16954
imp 16955 89
imp 16841 16926
imp 16956 16957
spec 16941 449 16942
spec 16958 854 16959
= 1954 449
= 16902 1
imp 16962 16926
spec 120 1954 2427
spec 16963 449 16964
= 1 854
refl 449
law 16967
subst 16966 449 855 2427 16968
subst 16544 855 14486 14561 14559
= 16902 203
refl 1954
law 16972
subst 16971 854 14446 14557 16973
subst 16962 14447 14489 14526 16974
subst 16962 14489 14486 14509 16975
subst 16962 14486 855 16970 16976
subst 16962 855 449 16969 16977
mp 16961 16965 16978
mp 16952 16960 16979
spec 16872 1 16882
spec 16871 5 16981
mp 1116 16982 16885
mp 214 16983 2427
mp 16948 16980 16984
mp 16907 16944 16985
spec 102 854 2427
mp 16912 16986 16987
mp 16907 16908 16988
mp 89 2427 16989
intro 16990
mp 16466 16901 16991
intro 16992
dne 16993
intro 16994
gen 16995
gen 16996
mp 859 16637 16997
intro 16998
imp 14438 463
spec 465 5 2427
spec 17000 1 17001
mp 461 17002 2427
= 449 17
imp 17004 89
all 17005
imp 17006 89
imp 16588 17007
imp 17007 16588
imp 17009 89
imp 17008 17010
spec 480 5 2427
mp 17009 2427 2427
intro 17013
intro 17014
mp 17011 17012 17015
intro 17016
dne 17017
imp 201 17007
imp 17007 201
imp 17020 89
imp 17019 17021
= 449 122
imp 17023 89
all 17024
imp 17025 89
imp 201 17026
imp 17026 201
imp 17028 89
imp 17027 17029
imp 17030 89
imp 14438 17031
= 70 137
imp 17033 89
all 17034
imp 17035 89
imp 201 17036
imp 17036 201
imp 17038 89
imp 17037 17039
imp 17040 89
imp 829 17041
all 17042
spec 807 5 2427
spec 17043 437 17044
spec 17032 1 17045
mp 461 17046 2427
mp 17019 2427 2427
intro 17048
intro 17049
mp 17022 17047 17050
intro 17051
dne 17052
mp 201 17053 2427
mp 17007 17018 17054
mp 16588 2427 17055
intro 17056
mp 202 17003 17057
intro 17058
gen 17059
intro 17060
mp 848 2427 17061
imp 461 89
all 17063
spec 326 1 2427
spec 325 437 17065
= 0 51
= 226 51
imp 17068 89
all 17069
imp 17070 89
spec 15197 51 15198
spec 236 0 2427
mp 17071 17072 17073
imp 14438 462
spec 17075 1 2427
mp 461 17076 2427
imp 14438 201
all 17078
imp 16588 17079
imp 17079 16588
imp 17081 89
imp 17080 17082
spec 843 5 2427
mp 17080 2427 2427
intro 17085
intro 17086
mp 17083 17084 17087
intro 17088
dne 17089
mp 16588 17090 2427
spec 17078 1 17091
mp 461 17092 2427
subst 439 1 0 17093 4219
subst 4881 1 51 17077 17094
mp 17067 17074 17095
mp 89 2427 17096
intro 17097
gen 17098
mp 17064 17066 17099
intro 17100
dne 17101
intro 17102
intro 17103
mp 849 17062 17104
intro 17105
gen 17106
mp 853 16999 17107
intro 17108
+ 0 449
= 4221 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
+ 122 69
+ 0 70
= 17118 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 322 201
all 17127
imp 230 17128
imp 17126 17129
spec 835 1 2427
spec 834 0 17131
spec 17130 437 17132
imp 475 17117
spec 605 437 2427
spec 17134 1 17135
mp 475 17136 14713
mp 17117 17133 17137
mp 444 17138 4557
intro 17139
mp 839 2427 17140
imp 17117 475
spec 524 437 2427
spec 17142 1 17143
= 4727 17110
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
+ 137 854
= 17152 4067
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
spec 17078 1 2427
mp 461 17160 2427
spec 4743 5 4746
+ 137 449
= 4221 17163
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 14438 17170
+ 333 282
= 510 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 829 17179
all 17180
spec 559 5 2427
spec 17181 437 17182
spec 17171 1 17183
mp 461 17184 2427
mp 4742 17162 17185
subst 17159 1 0 17161 17186
mp 17151 2427 17187
intro 17188
gen 17189
mp 17064 17066 17190
intro 17191
dne 17192
mp 17117 17144 17193
mp 475 16522 17194
intro 17195
mp 840 17141 17196
intro 17197
gen 17198
mp 844 17109 17199
intro 17200
imp 392 114
imp 6975 17202
imp 662 17203
all 17204
spec 652 5 2427
spec 17205 1 17206
spec 650 17 17207
+ 333 158
= 17209 549
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
+ 739 527
= 526 17217
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
+ 739 369
= 17225 528
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 17232 535
imp 17224 17233
+ 137 740
+ 122 742
= 17235 17236
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
+ 122 740
+ 17 742
= 17244 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
= 17235 17245
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17252 17259
imp 17243 17260
all 17261
all 17262
spec 674 5 2427
spec 17263 1 17264
spec 672 122 17265
spec 17234 17 17266
imp 275 2499
= 283 333
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 260 17273
imp 17274 89
imp 281 17275
imp 17276 89
imp 17268 17277
imp 17278 89
= 536 17217
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 17279 17286
imp 300 7687
= 311 739
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 310 17293
imp 17294 89
imp 306 17295
imp 17296 89
imp 17288 17297
imp 17298 89
+ 1329 282
= 510 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17299 17307
all 17308
spec 559 122 2427
spec 17309 5 17310
spec 17287 1 17311
mp 829 17312 2427
mp 17179 17267 17313
mp 17216 17314 2427
mp 556 17208 17315
mp 826 2427 2427
intro 17317
intro 17318
mp 828 2427 17319
intro 17320
dne 17321
imp 7048 230
imp 7892 17323
spec 12537 178 12538
spec 17324 5 17325
imp 107 236
spec 185 0 2427
spec 17327 17 17328
mp 4880 17329 4887
mp 7888 17326 17330
mp 9964 17331 2427
mp 306 17322 17332
mp 824 17333 15460
intro 17334
dne 17335
mp 310 17316 17336
mp 9964 17337 2427
intro 17338
gen 17339
intro 17340
intro 17341
gen 17342
gen 17343
gen 17344
mp 836 17201 17345
intro 17346
+ 137 158
= 17348 511
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
= 536 2439
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 499
spec 524 5 2427
spec 17363 17 17364
= 2438 528
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
= 2552 586
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 662 17379
all 17380
spec 547 5 2427
spec 17381 1 17382
spec 545 17 17383
+ 333 527
= 536 17385
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 294 17392
imp 300 2499
= 311 333
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
imp 310 17399
imp 17400 89
imp 306 17401
imp 17402 89
imp 17394 17403
imp 17404 89
+ 739 282
= 510 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 17405 17413
all 17414
spec 559 17 2427
spec 17415 5 17416
spec 17393 1 17417
mp 322 17418 2427
mp 556 17384 17419
subst 17372 1 0 2427 17420
mp 17355 17365 17421
intro 17422
mp 800 2427 17423
= 283 0
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 260 17429
imp 17430 89
imp 281 17431
imp 17432 89
imp 1928 17433
imp 17434 89
imp 17435 89
all 17436
imp 792 89
all 17438
imp 17439 89
spec 326 0 2427
spec 17440 5 17441
imp 4902 201
+ 527 5
= 17444 0
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 392 17449
imp 17450 89
imp 1554 17451
imp 17452 89
imp 17443 17453
imp 17454 89
imp 17455 201
spec 794 17 2427
spec 17456 1 17457
mp 17435 17458 2427
imp 2446 114
imp 114 2446
imp 17461 89
imp 17460 17462
= 17 137
imp 4902 17464
+ 527 122
= 17466 333
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 6428 17471
imp 17472 89
imp 1554 17473
imp 17474 89
imp 17465 17475
imp 17476 89
imp 2514 376
imp 376 2514
imp 17479 89
imp 17478 17480
imp 17481 89
imp 17455 17482
imp 17477 17483
imp 703 7330
= 714 739
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 713 17490
imp 17491 89
imp 709 17492
imp 17493 89
imp 17485 17494
imp 17495 89
imp 703 201
= 727 0
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 368 17502
imp 17503 89
imp 709 17504
imp 17505 89
imp 17497 17506
imp 17507 89
+ 1329 740
+ 0 742
= 17509 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 114
imp 114 17517
imp 17519 89
imp 17518 17520
imp 17521 89
imp 17508 17522
imp 17496 17523
all 17524
= 5 739
imp 2608 17526
+ 742 17
= 17528 1329
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 1765 17533
imp 17534 89
imp 7179 17535
imp 17536 89
imp 17527 17537
imp 17538 89
imp 2608 301
+ 742 5
= 17541 122
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
imp 4948 17546
imp 17547 89
imp 7179 17548
imp 17549 89
imp 17540 17550
imp 17551 89
+ 1381 2198
+ 137 2200
= 17553 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
imp 17561 114
imp 114 17561
imp 17563 89
imp 17562 17564
imp 17565 89
imp 17552 17566
imp 17539 17567
all 17568
all 17569
imp 2802 704
+ 2200 17
= 17572 137
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 1380 17577
imp 17578 89
imp 10045 17579
imp 17580 89
imp 17571 17581
imp 17582 89
imp 2802 301
+ 2200 5
= 17585 122
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 4973 17590
imp 17591 89
imp 10045 17592
imp 17593 89
imp 17584 17594
imp 17595 89
+ 333 2394
+ 137 2396
= 17597 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 17605 114
imp 114 17605
imp 17607 89
imp 17606 17608
imp 17609 89
imp 17596 17610
imp 17583 17611
all 17612
all 17613
all 17614
spec 761 17 2427
spec 17615 122 17616
spec 17570 0 17617
spec 17525 5 17618
spec 17484 1 17619
mp 775 17620 2427
mp 17435 17621 2427
mp 17460 2427 2427
intro 17623
intro 17624
mp 17463 17622 17625
intro 17626
dne 17627
= 282 137
imp 17629 89
all 17630
imp 17631 89
= 527 5
imp 17633 89
all 17634
imp 17635 89
= 2552 2507
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17636 17643
spec 605 17 2427
spec 17644 122 17645
mp 17632 17646 2427
mp 2446 17628 17647
subst 376 1 0 17459 17648
mp 300 2427 17649
intro 17650
gen 17651
mp 17437 17442 17652
intro 17653
dne 17654
intro 17655
mp 801 17424 17656
intro 17657
intro 17658
gen 17659
gen 17660
gen 17661
mp 808 17347 17662
intro 17663
= 0 0
imp 300 17665
+ 70 0
= 17667 0
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
imp 306 17672
imp 17673 89
imp 306 17674
imp 17675 89
imp 17666 17676
imp 17677 89
= 764 0
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 647 17683
imp 17684 89
imp 281 17685
imp 17686 89
imp 388 17687
imp 17688 89
imp 17435 114
imp 17689 17690
+ 527 17
= 17692 0
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 6975 17697
imp 17698 89
imp 1554 17699
imp 17700 89
imp 4903 17701
imp 17702 89
imp 17455 114
imp 17703 17704
all 17705
all 17691
all 17707
spec 780 0 2427
spec 17708 5 17709
spec 17706 1 17710
spec 17691 0 17711
mp 792 17712 2427
intro 4890
mp 17666 2427 17714
mp 306 2427 2427
* 5 0
+ 17717 0
= 17718 0
spec 17669 0 2427
* 17 0
+ 17721 0
= 17722 1
= 17722 4563
mul0 5
law 17725
refl 17718
law 17727
subst 17724 17717 0 17726 17728
subst 17723 16482 0 16484 17729
mp 17719 17720 17730
intro 17731
mp 17671 17716 17732
intro 17733
intro 17734
mp 17675 17715 17735
intro 17736
mp 17678 17713 17737
intro 17738
gen 17739
gen 17740
mp 795 17664 17741
intro 17742
imp 6428 766
imp 17744 89
= 17692 333
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 6975 17750
imp 17751 89
imp 358 17747
imp 17753 89
imp 4928 89
imp 114 17755
+ 369 122
= 17757 333
imp 17758 89
imp 6432 17759
imp 17760 89
= 2027 739
imp 17762 89
all 17763
imp 17764 89
+ 15324 137
= 17766 739
imp 17767 89
imp 17765 17768
imp 17769 89
+ 573 1
= 17771 739
imp 17772 89
imp 4948 17773
imp 17774 89
imp 7488 89
imp 37 17776
imp 17777 89
imp 17775 17778
imp 17770 17779
= 2652 1329
imp 17781 89
all 17782
imp 17783 89
* 739 122
+ 17785 333
= 17786 1329
imp 17787 89
imp 17784 17788
imp 17789 89
imp 4472 89
imp 375 17791
imp 17792 89
imp 4978 17793
imp 17790 17794
all 17795
* 1329 137
+ 17797 17
= 17798 1381
imp 17799 89
imp 4988 17800
imp 17801 89
= 137 5
imp 17803 377
imp 17804 89
imp 5003 17805
imp 17802 17806
all 17807
all 17808
spec 5034 5 5050
spec 17809 122 17810
spec 17796 1 17811
spec 17780 17 17812
mp 17761 17813 2427
mp 17754 17814 2427
mp 17756 17815 5059
intro 17816
dne 17817
intro 17818
mp 358 2427 2427
mp 17746 17820 2427
intro 17821
mp 17754 17819 17822
mp 4928 2427 17823
intro 17824
gen 17825
mp 17748 2427 17826
intro 17827
dne 17828
intro 17829
mp 17749 2427 2427
intro 17831
intro 17832
mp 17751 2427 17833
intro 17834
dne 17835
mp 17749 17830 17836
intro 17837
mp 6975 2427 2427
intro 17839
intro 17840
mp 17751 2427 17841
intro 17842
dne 17843
mp 6975 17838 17844
intro 17845
= 5 137
imp 4902 17847
imp 1554 17752
imp 17849 89
imp 17848 17850
mp 17849 2427 2427
intro 17852
intro 17853
mp 17851 2427 17854
intro 17855
dne 17856
mp 1554 17857 4926
mp 17752 17846 17858
intro 17859
mp 6428 2427 2427
mp 765 17861 2427
intro 17862
mp 17745 17860 17863
mp 37 2427 17864
intro 17865
gen 17866
mp 767 2427 17867
intro 17868
dne 17869
intro 17870
mp 768 2427 2427
intro 17872
intro 17873
mp 770 2427 17874
intro 17875
dne 17876
mp 768 17871 17877
intro 17878
mp 647 2427 2427
intro 17880
intro 17881
mp 770 2427 17882
intro 17883
dne 17884
mp 647 17879 17885
intro 17886
mp 772 2427 2427
intro 17888
intro 17889
mp 774 2427 17890
intro 17891
dne 17892
mp 281 17893 4894
mp 771 17887 17894
mp 114 2427 17895
intro 17896
mp 277 2427 2427
intro 17898
intro 17899
mp 293 2427 17900
intro 17901
dne 17902
mp 275 17903 2427
subst 439 1 122 17904 4219
mp 763 2427 2427
intro 17906
intro 17907
mp 774 2427 17908
intro 17909
dne 17910
mp 275 17911 2427
subst 376 122 1 17905 17912
mp 114 2427 17913
intro 17914
mp 4868 17897 17915
intro 17916
dne 17917
intro 17918
intro 17919
gen 17920
gen 17921
gen 17922
gen 17923
mp 781 17743 17924
intro 17925
imp 703 89
imp 4948 376
imp 4938 17928
imp 2208 17929
+ 122 2394
= 17931 2397
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 4973 114
imp 1380 17939
imp 17938 17940
all 17941
spec 652 137 2427
spec 17942 5 17943
spec 17930 1 17944
= 741 17245
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
+ 333 742
= 17244 17953
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
+ 739 2200
= 2199 17961
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
+ 739 2198
= 17969 2201
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17976 2208
imp 17968 17977
+ 122 2396
= 17597 17979
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
= 17597 2397
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17938 17993
imp 17986 17994
all 17995
+ 137 2768
+ 122 2770
= 17997 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
+ 122 2768
= 18006 2771
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
= 17997 2771
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18013 18020
imp 18005 18021
all 18022
all 18023
spec 674 137 2427
spec 18024 5 18025
spec 17996 122 18026
spec 17978 1 18027
imp 2608 2499
= 17541 333
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 4948 18034
imp 18035 89
imp 7179 18036
imp 18037 89
imp 18029 18038
imp 18039 89
+ 17 2198
= 18041 17961
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18040 18048
spec 17309 137 17310
spec 18049 5 18050
mp 725 18051 2427
mp 17960 18028 18052
+ 333 2200
= 17969 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
+ 333 2198
= 18062 2201
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 17976
imp 18061 18070
+ 1329 2394
= 18072 17979
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
= 18072 2397
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 17938 18086
imp 18079 18087
all 18088
spec 18024 122 18025
spec 18089 17 18090
spec 18071 1 18091
mp 750 18092 2427
+ 17 740
= 18094 743
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
+ 122 2198
= 18102 2201
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
+ 122 2200
= 18041 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18109 18117
+ 17 2394
= 18119 17979
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 17938 18126
all 18127
spec 547 137 2427
spec 18128 1 18129
spec 18118 17 18130
imp 2608 276
= 17541 137
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 4948 18137
imp 18138 89
imp 7179 18139
imp 18140 89
imp 18132 18141
imp 18142 89
= 18041 18054
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18143 18150
spec 17415 137 17416
spec 18151 1 18152
mp 738 18153 2427
mp 18101 18131 18154
mp 17259 18093 18155
mp 17952 18053 18156
mp 17252 17945 18157
mp 722 2427 2427
intro 18159
intro 18160
mp 724 2427 18161
intro 18162
dne 18163
= 0 137
imp 18165 89
= 2 333
imp 18167 89
all 18168
imp 18169 89
spec 4884 137 4885
spec 107 137 2427
mp 18170 18171 18172
subst 201 0 137 2427 4890
mp 703 2427 18174
intro 18175
mp 18166 18173 18176
mp 709 18164 18177
mp 713 2427 2427
intro 18179
intro 18180
mp 720 18178 18181
intro 18182
dne 18183
mp 713 18158 18184
mp 735 2427 2427
intro 18186
intro 18187
mp 737 2427 18188
intro 18189
dne 18190
mp 709 18191 18177
mp 733 18192 5074
intro 18193
dne 18194
mp 368 18185 18195
mp 114 2427 18196
intro 18197
mp 726 2427 2427
intro 18199
intro 18200
mp 737 2427 18201
intro 18202
dne 18203
mp 703 18204 2427
subst 439 1 17 18205 4219
+ 333 686
+ 137 48
= 18207 18208
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 4928
imp 4928 18215
imp 18217 89
imp 18216 18218
+ 739 686
= 18220 688
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 7488
imp 7488 18227
imp 18229 89
imp 18228 18230
imp 18231 89
spec 701 122 2427
spec 18232 17 18233
mp 18216 2427 2427
intro 18235
intro 18236
mp 18219 18234 18237
intro 18238
dne 18239
+ 739 69
+ 333 70
= 18241 18242
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
subst 18249 137 0 2427 2427
mp 18215 18240 18250
subst 7488 17 1 18206 18251
mp 705 2427 2427
intro 18253
intro 18254
mp 724 2427 18255
intro 18256
dne 18257
mp 703 18258 2427
subst 376 122 1 18252 18259
mp 114 2427 18260
intro 18261
mp 17927 18198 18262
intro 18263
dne 18264
intro 18265
mp 751 2427 18266
= 17244 743
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
= 741 17236
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
= 17969 17554
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
imp 2208 17976
imp 18288 18289
spec 18089 5 18090
spec 18290 17 18291
= 18041 17554
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 2208 18299
spec 18128 5 18129
spec 18300 122 18301
mp 17960 18302 18052
mp 18281 18292 18303
subst 301 5 1 2427 5918
subst 18150 1 5 18305 18154
mp 18274 18304 18306
intro 18307
mp 752 18267 18308
intro 18309
intro 18310
intro 18311
gen 18312
gen 18313
gen 18314
gen 18315
gen 18316
mp 762 17926 18317
intro 18318
* 0 17
+ 137 18320
= 18321 1
= 687 1
= 687 123
refl 688
law 18325
subst 18324 48 0 15714 18326
subst 18323 10932 17 11347 18327
subst 18322 688 17 18328 2427
= 1 18321
= 18321 138
spec 49 5 2427
refl 687
law 18333
subst 18331 686 0 18332 18334
subst 18322 4030 122 4036 18335
subst 18330 687 122 18336 18334
subst 7488 687 17 18329 18337
mp 4928 2427 18338
intro 18339
gen 18340
mp 691 2427 18341
intro 18342
dne 18343
mp 37 2427 18344
intro 18345
gen 18346
mp 694 2427 18347
intro 18348
dne 18349
intro 18350
mp 696 2427 18351
+ 137 686
= 18353 688
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
+ 17 686
= 18361 688
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
spec 684 0 2427
spec 18368 5 18369
subst 18360 5 1 2427 18370
intro 18371
mp 697 18352 18372
intro 18373
gen 18374
gen 18375
mp 702 18319 18376
intro 18377
+ 5 17721
+ 5 70
= 18379 18380
imp 18381 89
all 18382
imp 18383 89
spec 681 0 2427
+ 1 17717
= 18386 18386
spec 18382 0 2427
refl 18386
law 18389
mp 18387 18388 18390
intro 18391
mp 18384 18385 18392
intro 18393
gen 18394
gen 18395
mp 685 18378 18396
intro 18397
= 18062 17554
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
all 18403
+ 333 2396
= 18072 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
+ 1381 2768
+ 739 2770
= 18413 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
* 1381 143
+ 1329 18422
= 18423 18405
imp 18424 89
all 18425
imp 18426 89
spec 18419 145 2427
* 1329 145
+ 739 18429
* 1329 25
+ 137 18431
= 18430 18432
spec 18425 25 2427
= 18423 1
* 1329 122
+ 739 18436
+ 18437 2198
* 1381 137
+ 1329 18439
* 1381 17
+ 18440 18441
= 18442 1
* 1329 17
+ 333 18444
+ 18445 2198
+ 739 5015
+ 18447 18441
= 18448 1
+ 18062 18444
+ 739 18441
+ 18451 5015
= 18452 1
+ 17554 18444
+ 17597 5015
= 18455 1
+ 8286 137
+ 11114 18457
* 1381 145
+ 333 18459
= 1 18460
= 18460 1
+ 11114 8286
+ 137 18463
* 122 1381
+ 1382 18465
+ 333 18466
= 18467 1
+ 137 8286
+ 11114 18469
+ 333 18465
+ 1382 18471
+ 1382 1
= 18472 18473
spec 3982 8286 3983
refl 18470
law 18476
subst 18474 18469 18457 18475 18477
+ 333 18473
+ 1382 3947
= 18479 18480
spec 3973 11114 3974
spec 18481 8286 18482
subst 18468 18470 18458 18478 18483
= 18460 3947
= 18459 1
* 1329 42
* 1381 634
= 18488 1
+ 2200 18444
+ 2394 5015
= 18491 1
+ 11114 18444
+ 1382 5015
= 18494 18473
= 2396 5639
spec 66 1329 2427
spec 18496 17 18497
refl 18493
law 18499
subst 18495 18444 8286 18498 18500
+ 1 5015
= 18491 18502
spec 18496 1 18497
refl 18490
law 18505
subst 18503 2200 11114 18504 18506
subst 18492 18493 18463 18501 18507
* 1381 8
+ 2394 2396
= 18509 18510
* 1804 8
+ 2768 2770
= 18512 18513
all 18514
spec 74 1329 2427
spec 18515 1 18516
spec 18511 17 18517
subst 18489 18490 18463 18508 18518
= 18459 2396
spec 6790 1 6791
refl 18431
law 18522
subst 18520 25 42 18521 18523
subst 18486 18487 18463 18519 18524
refl 18432
law 18526
subst 18485 18431 18463 18525 18527
subst 18462 18464 18458 18484 18528
subst 18461 18432 18458 18529 18527
+ 11114 137
+ 18531 8286
+ 1382 333
+ 18533 18465
= 18534 1
+ 18533 1
= 18536 18480
* 17 1804
+ 18538 5
+ 18539 1
+ 18538 8
= 18540 18541
all 18542
spec 23 11114 2427
spec 18543 137 18544
spec 18537 8286 18545
subst 18535 18470 18458 18478 18546
+ 18531 18444
+ 18533 5015
= 18549 18536
refl 18548
law 18551
subst 18550 18444 8286 18498 18552
= 18455 18502
= 17597 1
+ 137 11114
spec 3982 11114 3983
= 17597 3947
refl 17554
law 18559
subst 18558 2200 11114 18504 18560
subst 18555 18556 18531 18557 18561
refl 18454
law 18563
subst 18554 17554 18531 18562 18564
subst 18456 18548 18532 18553 18565
subst 18456 18532 18458 18547 18566
subst 18456 18458 18432 18530 18567
= 18452 18502
refl 18450
law 18570
subst 18569 18062 17554 2427 18571
subst 18453 18454 18432 18568 18572
+ 8286 333
+ 1330 18574
= 1 18452
+ 1330 333
+ 18577 8286
* 17 1381
+ 18579 739
+ 18580 18465
= 18581 1
+ 333 8286
+ 1330 18583
+ 739 18465
+ 18579 18585
+ 18579 1
= 18586 18587
spec 8478 8286 8479
refl 18584
law 18590
subst 18588 18583 18574 18589 18591
+ 18580 1
+ 18579 3970
= 18593 18594
* 122 1804
+ 18596 5
+ 18597 1
+ 18596 8
= 18598 18599
all 18600
spec 23 1330 2427
spec 18601 333 18602
spec 18595 8286 18603
subst 18582 18584 18575 18592 18604
+ 18577 18444
+ 18580 5015
= 18607 18593
refl 18606
law 18609
subst 18608 18444 8286 18498 18610
= 18451 1
+ 333 1330
spec 8478 1330 8479
= 18451 3970
spec 18496 5 18497
refl 18062
law 18617
subst 18615 2198 1330 18616 18618
subst 18612 18613 18577 18614 18619
subst 18569 18062 18577 18620 18571
subst 18453 18606 18578 18611 18621
subst 18453 18578 18575 18605 18622
subst 18576 18450 18575 18623 18571
+ 18574 1330
+ 18465 739
+ 18626 18579
= 18627 1
+ 8286 18577
+ 18465 18587
+ 18465 1
+ 18579 18631
= 18630 18632
* 137 1804
+ 18634 8
+ 18634 1
+ 5 18636
= 18635 18637
all 18638
spec 34 8286 2427
spec 18639 1330 18640
spec 18633 333 18641
+ 8286 18613
+ 739 18579
+ 18465 18644
= 18645 18631
refl 18643
law 18647
subst 18646 18613 18577 18614 18648
+ 18626 1
+ 18465 3970
= 18650 18651
+ 18634 5
+ 18653 1
= 18654 18635
all 18655
spec 23 8286 2427
spec 18656 333 18657
spec 18652 1330 18658
subst 18628 18643 18629 18649 18659
subst 18628 18629 18575 18642 18660
+ 18574 2198
+ 18626 18441
= 18663 18650
refl 18662
law 18665
subst 18664 2198 1330 18616 18666
+ 1 18441
= 18448 18668
= 18447 1
= 18447 3970
refl 18445
law 18672
subst 18671 18444 8286 18498 18673
subst 18670 18583 18574 18589 18674
refl 18446
law 18676
subst 18669 18445 18574 18675 18677
subst 18449 18662 18625 18667 18678
subst 18449 18625 18575 18661 18679
subst 18449 18575 18450 18624 18680
subst 18449 18450 18432 18573 18681
= 18442 18668
refl 18438
law 18684
subst 18683 18437 18445 2427 18685
subst 18443 18446 18432 18682 18686
+ 8715 739
+ 1330 18688
= 1 18442
+ 18688 1330
* 137 1381
+ 18692 1329
+ 18693 18579
= 18694 1
+ 1330 739
+ 8715 18696
+ 18692 18587
+ 18692 1
+ 18579 18699
= 18698 18700
* 333 1804
+ 18702 8
+ 18702 1
+ 5 18704
= 18703 18705
all 18706
spec 34 8715 2427
spec 18707 1330 18708
spec 18701 739 18709
+ 739 1330
+ 8715 18711
+ 1329 18579
+ 18692 18713
= 18714 18699
+ 1 1329
= 6540 18716
spec 15 739 2427
spec 18717 1330 18718
refl 18712
law 18720
subst 18715 18711 18696 18719 18721
+ 18693 1
+ 18692 6540
= 18723 18724
+ 18702 5
+ 18726 1
= 18727 18703
all 18728
spec 23 8715 2427
spec 18729 739 18730
spec 18725 1330 18731
subst 18695 18712 18697 18722 18732
subst 18695 18697 18689 18710 18733
+ 18688 2198
+ 18693 18441
= 18736 18723
refl 18735
law 18738
subst 18737 2198 1330 18616 18739
= 18440 1
+ 739 8715
spec 18717 8715 18718
= 18440 6540
spec 18496 122 18497
refl 18437
law 18746
subst 18744 18436 8715 18745 18747
subst 18741 18742 18688 18743 18748
subst 18683 18437 18688 18749 18685
subst 18443 18735 18691 18740 18750
subst 18443 18691 18689 18734 18751
subst 18690 18438 18689 18752 18685
+ 1330 8715
+ 739 18754
+ 18579 18692
+ 1329 18756
= 18757 1
+ 1330 18742
+ 1329 18692
+ 18579 18760
= 18761 18587
refl 18759
law 18763
subst 18762 18742 18688 18743 18764
+ 1329 18587
+ 18579 6540
= 18766 18767
+ 1381 8
+ 5 6556
= 18769 18770
all 18771
spec 34 739 2427
spec 18772 1330 18773
spec 18768 8715 18774
subst 18758 18759 18689 18765 18775
= 18423 6540
= 18422 1
* 1329 634
* 1381 572
= 18780 1
+ 2198 18436
+ 18441 18439
= 18783 1
+ 1330 18436
+ 18579 18439
= 18786 18587
refl 18785
law 18788
subst 18787 18436 8715 18745 18789
+ 1 18439
= 18783 18791
refl 18782
law 18793
subst 18792 2198 1330 18616 18794
subst 18784 18785 18754 18790 18795
* 1381 25
+ 18441 2396
= 18797 18798
spec 18515 5 18516
spec 18799 122 18800
subst 18781 18782 18754 18796 18801
= 18422 2396
spec 4026 5 4027
refl 18429
law 18805
subst 18803 145 634 18804 18806
subst 18778 18779 18754 18802 18807
refl 18430
law 18809
subst 18777 18429 18754 18808 18810
subst 18435 18755 18689 18776 18811
subst 18435 18689 18438 18753 18812
subst 18435 18438 18432 18687 18813
mp 18433 18434 18814
intro 18815
mp 18427 18428 18816
intro 18817
mp 18421 2427 18818
intro 18819
gen 18820
mp 18401 2427 18821
intro 18822
dne 18823
mp 18412 2427 18824
intro 18825
gen 18826
mp 18404 2427 18827
intro 18828
dne 18829
mp 18288 2427 18830
intro 18831
gen 18832
mp 589 2427 18833
intro 18834
dne 18835
mp 18281 2427 18836
intro 18837
gen 18838
mp 592 2427 18839
intro 18840
dne 18841
intro 18842
intro 18843
gen 18844
gen 18845
gen 18846
gen 18847
mp 675 18398 18848
intro 18849
+ 5 137
= 354 18851
imp 18852 89
all 18853
imp 18854 89
imp 18855 131
imp 669 18856
+ 5 333
= 179 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 118
imp 17252 18863
all 18864
spec 642 17 2427
spec 18865 5 18866
spec 18857 1 18867
mp 535 18868 2427
= 123 634
imp 18870 89
all 18871
imp 18872 89
imp 1718 5648
imp 6428 18874
spec 7051 17 7052
spec 18875 42 18876
mp 647 18877 2427
spec 18871 1 2427
mp 7691 18879 18521
intro 18880
mp 18873 18878 18881
mp 638 18869 18882
mp 118 14243 18883
= 7 575
imp 18885 89
all 18886
imp 18887 89
= 179 18851
imp 18889 89
all 18890
imp 18891 89
imp 18892 118
imp 662 18893
spec 18865 1 18866
spec 18894 5 18895
imp 669 2560
= 18094 17236
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 17252 18904
all 18905
spec 547 17 2427
spec 18906 5 18907
spec 18897 1 18908
mp 535 18909 2427
mp 544 18896 18910
= 123 575
imp 18912 89
all 18913
imp 18914 89
spec 10898 8327 10899
mp 260 18916 2427
= 18 8327
spec 18913 5 2427
spec 6790 5 6791
mp 18918 18919 18920
intro 18921
mp 18915 18917 18922
mp 18888 18911 18923
mp 214 18884 18924
intro 18925
intro 18926
intro 18927
gen 18928
gen 18929
gen 18930
mp 653 18850 18931
intro 18932
+ 634 1
= 18934 17
imp 18935 89
all 18936
imp 18937 89
= 354 572
imp 18939 89
all 18940
imp 18941 89
+ 572 1
= 18943 5
imp 18944 89
all 18945
imp 18946 89
imp 18947 5648
imp 18942 18948
spec 7051 42 7052
spec 18949 5 18950
mp 638 18951 2427
imp 196 18947
imp 662 18953
+ 6786 1
= 18955 5
imp 18956 89
all 18957
imp 18958 89
imp 196 18959
imp 17252 18960
all 18961
spec 632 17 2427
spec 18962 1 18963
spec 18954 5 18964
mp 544 18965 18910
mp 210 15777 2427
mp 310 18966 18967
mp 18938 18952 18968
mp 7033 7034 18969
intro 18970
dne 18971
intro 18972
intro 18973
gen 18974
gen 18975
gen 18976
mp 643 18933 18977
intro 18978
= 123 238
imp 18980 89
all 18981
imp 18982 89
imp 5648 131
imp 18983 18984
spec 7834 6 7835
spec 18985 1 18986
mp 7652 18987 16372
mp 196 18988 2427
+ 122 137
+ 18990 1
= 18991 17
imp 18992 89
all 18993
imp 18994 89
= 169 17
imp 18996 89
all 18997
imp 18998 89
= 18991 145
imp 19000 89
all 19001
imp 19002 89
+ 137 333
+ 19004 1
= 19005 143
imp 19006 89
all 19007
imp 19008 89
= 144 5
imp 19010 89
all 19011
imp 19012 89
= 19005 5
imp 19014 89
all 19015
imp 19016 89
imp 19013 19017
imp 19009 19018
+ 333 739
+ 19020 1
= 19021 17
imp 19022 89
all 19023
imp 19024 89
= 19021 5
imp 19026 89
all 19027
imp 19028 89
imp 118 19029
imp 19025 19030
all 19031
spec 135 575 2427
spec 19032 25 19033
spec 19019 5 19034
= 19005 6603
imp 19036 89
all 19037
imp 19038 89
imp 6518 19039
imp 7884 19040
= 6466 1642
imp 19042 89
all 19043
imp 19044 89
imp 118 19045
imp 15410 19046
all 19047
+ 8163 1
= 19049 145
imp 19050 89
all 19051
imp 19052 89
imp 118 19053
imp 15421 19054
all 19055
all 19056
spec 154 17 2427
spec 19057 17 19058
spec 19048 122 19059
spec 19041 1 19060
mp 10012 19061 10071
= 576 5
imp 19063 89
all 19064
imp 19065 89
imp 202 6518
imp 19066 19067
spec 570 122 2427
spec 19068 1 19069
+ 143 576
= 585 19071
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 17636
imp 17636 19078
imp 19080 89
imp 19079 19081
+ 6465 742
= 741 19083
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 19066
imp 19066 19090
imp 19092 89
imp 19091 19093
imp 19094 89
+ 607 2200
= 18102 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
= 742 5
imp 19104 89
all 19105
imp 19106 89
imp 19103 19107
imp 19107 19103
imp 19109 89
imp 19108 19110
imp 19111 89
all 19112
spec 622 122 2427
spec 19113 17 19114
spec 19095 1 19115
mp 19079 2427 2427
intro 19117
intro 19118
mp 19082 19116 19119
intro 19120
dne 19121
= 1 145
refl 25
law 19124
subst 19123 25 5 2427 19125
subst 17952 5 25 19126 2427
mp 19078 19122 19127
mp 17636 19070 19128
mp 202 19129 2427
mp 1718 19062 19130
mp 19003 19035 19131
= 145 1
imp 19133 19013
spec 120 25 2427
spec 19134 5 19135
mp 115 19136 2427
mp 18999 19132 19137
intro 19138
imp 7048 4979
spec 199 17 2427
spec 19140 5 19141
mp 9964 19142 2427
= 4030 1
= 4030 123
subst 439 1 0 2427 4219
refl 10932
law 19147
subst 19145 0 1 19146 19148
subst 19144 25 5 2427 19149
= 1 4030
subst 19151 10932 17 11347 19148
subst 4320 10932 5 19150 19152
mp 37 19143 19153
intro 19154
mp 202 19139 19155
mp 18995 2427 19156
intro 19157
gen 19158
mp 117 18989 19159
intro 19160
dne 19161
intro 19162
intro 19163
gen 19164
gen 19165
gen 19166
mp 633 18979 19167
intro 19168
imp 17643 17636
spec 524 17 2427
spec 19170 1 19171
+ 607 369
+ 4030 527
= 19173 19174
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
+ 575 573
+ 10932 576
= 19182 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
= 654 2507
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 19190 19197
+ 572 740
+ 575 742
= 19199 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 17243
all 19208
+ 572 2198
+ 575 2200
= 19210 19211
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
= 2199 18110
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19218 19225
all 19226
all 19227
spec 597 17 2427
spec 19228 1 19229
spec 19209 0 19230
spec 19198 5 19231
+ 137 122
+ 19233 573
= 19234 655
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
= 1 10932
refl 10930
law 19243
subst 19242 10930 5 10936 19244
refl 8
law 19246
spec 18897 8 18908
mp 615 19248 2427
subst 2560 8 8 19247 19249
subst 19241 5 10930 19245 19250
mp 19181 19232 19251
mp 17362 19172 19252
intro 19253
mp 616 2427 19254
= 19173 537
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
+ 19233 576
= 2552 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 19241 19270
spec 18906 8 18907
spec 19271 5 19272
+ 4032 576
= 2552 19274
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 19197 19190
imp 17243 19207
all 19283
imp 19225 19218
all 19285
all 19286
spec 602 17 2427
spec 19287 1 19288
spec 19284 0 19289
spec 19282 5 19290
spec 17644 1 17645
mp 499 19292 2427
mp 17362 19291 19293
subst 19281 8 8 19247 19294
subst 19241 10930 5 10936 19295
mp 19262 19273 19296
intro 19297
mp 617 19255 19298
intro 19299
gen 19300
gen 19301
gen 19302
mp 623 19169 19303
intro 19304
= 526 2439
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
* 122 0
+ 17 19313
= 19314 511
imp 19315 89
all 19316
imp 19317 89
spec 19310 0 2427
= 18379 17119
spec 19316 1 2427
= 19314 1
= 158 1
+ 0 158
= 1 19324
= 19324 1
+ 0 10316
spec 3 10316 2427
= 19324 2
refl 17119
law 19330
subst 19329 70 10316 10440 19331
subst 19326 19327 10316 19328 19332
subst 19325 17119 10316 19333 19331
subst 19323 10316 17119 19334 10440
= 1 158
refl 70
law 19337
subst 19336 70 5 2427 19338
subst 376 70 17119 19335 19339
= 19314 25
mul0 17
law 19342
refl 18379
law 19344
subst 19341 17721 0 19343 19345
subst 19322 10930 5 10936 19346
subst 19322 5 17119 19340 19347
mp 19320 19321 19348
intro 19349
mp 19318 19319 19350
intro 19351
mp 19312 2427 19352
intro 19353
gen 19354
mp 521 2427 19355
intro 19356
dne 19357
intro 19358
gen 19359
gen 19360
mp 606 19305 19361
intro 19362
+ 122 333
+ 19364 740
+ 18990 742
= 19365 19366
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
+ 137 739
+ 19374 2198
+ 19004 2200
= 19375 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
+ 19364 15422
= 19384 19366
imp 19385 89
all 19386
imp 19387 89
spec 19381 5 2427
spec 19386 1 2427
= 19384 1
+ 17 585
+ 333 15422
+ 122 19393
= 19394 1
+ 17 586
+ 122 17235
= 19397 1
+ 8201 575
+ 18990 740
= 1 19400
= 19400 1
+ 575 8201
+ 18990 1263
= 19404 1
+ 17 8692
+ 122 8245
+ 1263 123
= 19407 19408
spec 9056 8201 9057
spec 19409 122 19410
+ 17 8754
+ 122 8756
= 19413 123
refl 19412
law 19415
subst 19414 8754 8692 8759 19416
+ 122 138
= 18991 19418
spec 9078 122 9079
spec 19419 8201 19420
subst 19405 19412 19406 19417 19421
subst 19405 19406 19399 19411 19422
= 19400 18991
refl 577
law 19425
subst 19424 576 8201 8844 19426
subst 19402 19403 19399 19423 19427
subst 19401 577 19399 19428 19426
= 19397 123
= 17235 1
= 17235 138
refl 586
law 19433
subst 19432 576 8201 8844 19434
subst 19431 8754 8692 8759 19435
refl 19396
law 19437
subst 19430 586 8692 19436 19438
subst 19398 19406 19399 19411 19439
subst 19398 19399 577 19429 19440
= 19394 123
refl 19392
law 19443
subst 19442 585 586 2427 19444
subst 19395 19396 577 19441 19445
+ 1470 572
= 1 19394
+ 1470 137
+ 17 19449
+ 122 8254
+ 8220 123
= 19451 19452
spec 9056 1470 9057
spec 19453 137 19454
= 19393 1
+ 137 1470
spec 3982 1470 3983
= 19393 3947
spec 8842 5 8843
refl 585
law 19461
subst 19459 573 1470 19460 19462
subst 19456 19457 19449 19458 19463
subst 19442 585 19449 19464 19444
subst 19395 19450 19447 19455 19465
subst 19448 19392 19447 19466 19444
+ 572 1470
+ 19364 8220
= 19469 1
+ 17 19457
+ 333 8220
+ 122 19472
= 19473 123
refl 19471
law 19475
subst 19474 19457 19449 19458 19476
+ 19364 1
+ 122 3947
= 19478 19479
spec 9078 137 9079
spec 19480 1470 19481
subst 19470 19471 19450 19477 19482
subst 19470 19450 19447 19455 19483
= 19384 19478
refl 574
law 19486
subst 19485 573 1470 19460 19487
subst 19391 19468 19447 19484 19488
subst 19391 19447 19392 19467 19489
subst 19391 19392 577 19446 19490
mp 578 19390 19491
intro 19492
mp 19388 19389 19493
intro 19494
mp 19383 2427 19495
intro 19496
gen 19497
mp 589 2427 19498
intro 19499
dne 19500
mp 19373 2427 19501
intro 19502
gen 19503
mp 592 2427 19504
intro 19505
dne 19506
intro 19507
gen 19508
gen 19509
gen 19510
gen 19511
mp 603 19363 19512
intro 19513
= 19393 743
imp 19515 89
all 19516
imp 19517 89
spec 18059 5 2427
spec 19516 1 2427
= 19392 19396
+ 1 19393
+ 1 17235
= 19522 19523
= 19393 17235
imp 19524 19525
+ 1 18437
= 19527 13
= 18437 5
imp 19528 19529
all 19530
spec 46 585 2427
spec 19531 586 19532
spec 19526 17 19533
= 1 19397
subst 19535 19396 19399 19440 19438
subst 19402 19399 19396 19536 19428
subst 19391 577 19396 19537 2427
= 1 19384
subst 19539 574 19447 19489 19487
subst 19395 19447 574 19540 19466
subst 19395 574 19396 19538 19541
mp 19521 19534 19542
mp 587 19520 19543
intro 19544
mp 19518 19519 19545
intro 19546
mp 18061 2427 19547
intro 19548
gen 19549
mp 580 2427 19550
intro 19551
dne 19552
mp 750 2427 19553
intro 19554
gen 19555
mp 583 2427 19556
intro 19557
dne 19558
intro 19559
gen 19560
gen 19561
gen 19562
gen 19563
mp 598 19514 19564
intro 19565
= 1929 17
imp 19567 89
all 19568
imp 19569 89
= 123 158
imp 19571 89
all 19572
imp 19573 89
= 138 156
imp 19575 89
all 19576
imp 19577 89
= 157 5
imp 19579 89
all 19580
imp 19581 89
imp 19582 1718
imp 19578 19583
spec 6782 70 6783
spec 19584 5 19585
= 138 369
imp 19587 89
all 19588
imp 19589 89
imp 230 19590
spec 566 17 2427
spec 19591 1 19592
mp 201 2427 15212
intro 19594
mp 4882 15183 19595
mp 230 19593 19596
mp 19574 19586 19597
imp 19323 19582
spec 120 70 2427
spec 19599 5 19600
mp 519 19601 2427
mp 19570 19598 19602
intro 19603
= 158 282
subst 19605 1 0 2427 19338
subst 19323 17721 0 19343 19606
subst 376 70 0 19607 19339
mp 300 2427 19608
intro 19609
mp 202 19604 19610
mp 127 2427 19611
intro 19612
gen 19613
mp 521 2427 19614
intro 19615
dne 19616
intro 19617
intro 19618
gen 19619
gen 19620
mp 571 19566 19621
intro 19622
+ 8371 1
= 19624 69
imp 19625 89
all 19626
imp 19627 89
= 25 8371
imp 19629 89
all 19630
imp 19631 89
= 123 5209
imp 19633 89
all 19634
imp 19635 89
+ 5209 1
= 19637 5
imp 19638 89
all 19639
imp 19640 89
imp 19641 131
imp 19636 19642
spec 7834 1881 7835
spec 19643 59 19644
= 5 1881
imp 376 131
spec 120 5 2427
spec 19647 1881 19648
= 1 8371
refl 1881
law 19651
subst 19650 1881 5 8394 19652
mp 19646 19649 19653
mp 19632 19645 19654
= 19637 158
imp 19656 89
all 19657
imp 19658 89
imp 230 19659
imp 10012 19660
= 157 369
imp 19662 89
all 19663
imp 19664 89
imp 118 19665
imp 7884 19666
all 19667
spec 15333 5 15334
spec 19668 51 19669
spec 19661 1 19670
mp 6988 19671 6990
mp 230 19672 2427
mp 19628 19655 19673
intro 19674
gen 19675
gen 19676
mp 567 19623 19677
intro 19678
imp 1940 89
all 19680
imp 14632 89
imp 260 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 306 19687
imp 19688 89
imp 424 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
spec 432 17 2427
spec 19694 5 19695
= 526 17385
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
spec 19701 1 2427
+ 122 17721
= 18380 19705
spec 551 0 2427
= 510 1
+ 158 17
= 19709 1
+ 137 19313
= 1 19711
= 19711 1
= 19711 138
refl 19705
law 19715
subst 19714 17721 0 19343 19716
subst 19713 4030 122 4036 19717
subst 19712 19705 122 19718 19716
imp 4907 89
imp 4902 2499
= 17444 333
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 392 19726
imp 19727 89
imp 1554 19728
imp 19729 89
imp 19721 19730
imp 19731 89
imp 19732 1930
imp 19720 19733
imp 703 300
= 15325 739
imp 19736 89
imp 4948 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 709 19742
imp 19743 89
imp 19735 19744
imp 19745 89
imp 703 7687
= 727 739
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 368 19752
imp 19753 89
imp 709 19754
imp 19755 89
imp 19747 19756
imp 19757 89
imp 19758 371
imp 19746 19759
all 19760
= 394 1329
imp 19762 89
imp 392 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 281 19768
imp 19769 89
imp 388 19770
imp 19771 89
imp 275 1989
= 283 1329
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 260 19778
imp 19779 89
imp 281 19780
imp 19781 89
imp 19773 19782
imp 19783 89
= 261 739
imp 19784 19785
imp 19772 19786
all 19787
all 19788
spec 417 122 2427
spec 19789 17 19790
spec 19761 1 19791
spec 19734 5 19792
mp 1940 19793 2427
mp 775 19794 2427
subst 19710 122 19705 19719 19795
+ 10316 5
= 1 19709
= 19709 42
refl 311
law 19800
subst 19799 70 10316 10440 19801
subst 19798 311 19797 19802 19801
+ 5 10316
spec 7691 10316 7692
= 510 25
refl 18380
law 19807
subst 19806 70 10316 10440 19808
subst 19708 19804 19797 19805 19809
subst 19708 19797 311 19803 19810
subst 19708 311 19705 19796 19811
mp 19706 19707 19812
intro 19813
mp 553 19704 19814
intro 19815
mp 19703 2427 19816
intro 19817
gen 19818
mp 19681 19696 19819
intro 19820
dne 19821
intro 19822
gen 19823
gen 19824
gen 19825
mp 560 19679 19826
intro 19827
= 654 2553
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
= 17235 17953
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
spec 19840 1 2427
= 528 526
spec 19830 5 2427
+ 137 15324
= 1 19846
refl 526
law 19848
subst 19847 526 528 2427 19849
mp 19844 19845 19850
intro 19851
mp 19832 19843 19852
intro 19853
mp 19842 2427 19854
intro 19855
gen 19856
mp 531 2427 19857
intro 19858
dne 19859
mp 19835 2427 19860
intro 19861
gen 19862
mp 534 2427 19863
intro 19864
dne 19865
intro 19866
gen 19867
gen 19868
gen 19869
mp 548 19828 19870
intro 19871
= 527 122
imp 19873 89
all 19874
imp 19875 89
+ 122 156
= 527 19877
imp 19878 89
all 19879
imp 19880 89
= 527 156
imp 19882 89
all 19883
imp 19884 89
= 576 6603
imp 19886 89
all 19887
imp 19888 89
= 576 137
imp 19890 89
all 19891
imp 19892 89
imp 19889 19893
imp 19066 19894
= 742 18
imp 19896 89
all 19897
imp 19898 89
= 742 17
imp 19900 89
all 19901
imp 19902 89
imp 19899 19903
imp 19107 19904
all 19905
spec 508 122 2427
spec 19906 17 19907
spec 19895 158 19908
= 158 158
spec 19883 5 2427
refl 158
law 19912
mp 19910 19911 19913
intro 19914
mp 19885 19909 19915
= 282 510
spec 19879 1 2427
= 369 1
= 1 19877
refl 510
law 19921
subst 19920 510 511 2427 19922
+ 0 369
= 1 19924
= 19924 1
+ 0 1428
spec 3 1428 2427
= 19924 2
refl 511
law 19930
subst 19929 282 1428 9874 19931
subst 19926 19927 1428 19928 19932
subst 19925 511 1428 19933 19931
subst 19919 1428 511 19934 9874
subst 19919 511 510 19923 19935
mp 19917 19918 19936
intro 19937
mp 19881 19916 19938
mp 19876 2427 19939
intro 19940
gen 19941
mp 514 2427 19942
intro 19943
dne 19944
mp 491 2427 19945
intro 19946
gen 19947
mp 517 2427 19948
intro 19949
dne 19950
intro 19951
gen 19952
gen 19953
mp 525 19872 19954
intro 19955
= 282 8327
imp 19957 89
all 19958
imp 19959 89
= 527 17
imp 19961 89
all 19962
imp 19963 89
= 527 18
imp 19965 89
all 19966
imp 19967 89
imp 19968 17636
imp 19964 19969
= 576 17
imp 19971 89
all 19972
imp 19973 89
= 576 18
imp 19975 89
all 19976
imp 19977 89
imp 19978 19066
imp 19974 19979
all 19980
spec 503 17 2427
spec 19981 1 19982
spec 19970 5 19983
mp 499 19984 2427
subst 17636 8 13 8570 2427
mp 19960 19985 19986
intro 19987
intro 19988
gen 19989
gen 19990
gen 19991
mp 509 19956 19992
intro 19993
= 527 607
imp 19995 89
all 19996
= 576 122
imp 19998 89
all 19999
imp 20000 89
+ 19233 1
= 20002 137
imp 20003 89
all 20004
imp 20005 89
spec 97 137 2427
subst 19107 0 17 15208 20007
intro 20008
= 123 0
imp 20010 89
all 20011
imp 20012 89
spec 486 17 2427
+ 0 137
= 18991 20015
imp 20016 89
all 20017
imp 20018 89
+ 0 5
= 9076 20020
imp 20021 89
all 20022
imp 20023 89
= 138 0
imp 20025 89
all 20026
imp 20027 89
imp 20024 20028
+ 1642 1
= 20030 18
imp 20031 89
all 20032
imp 20033 89
imp 20034 6779
all 20035
spec 176 17 2427
spec 20036 0 20037
spec 20029 122 20038
= 20002 20015
imp 20040 89
all 20041
imp 20042 89
= 18991 19233
imp 20044 89
all 20045
imp 20046 89
+ 333 137
= 19005 20048
imp 20049 89
all 20050
imp 20051 89
+ 20048 1
= 20053 5
imp 20054 89
all 20055
imp 20056 89
imp 20057 19017
imp 20052 20058
+ 0 122
spec 19032 607 19033
spec 20059 20060 20061
= 575 607
= 18990 1
imp 20064 19017
spec 120 575 2427
spec 20065 607 20066
= 1 19233
spec 4026 17 4027
refl 607
law 20070
subst 20068 607 575 20069 20071
mp 20063 20067 20072
mp 20047 20062 20073
= 138 20015
imp 20075 89
all 20076
imp 20077 89
= 20053 333
imp 20079 89
all 20080
imp 20081 89
imp 6518 20057
imp 20082 20083
+ 739 333
+ 20085 1
= 20086 17
imp 20087 89
all 20088
imp 20089 89
= 20086 5
imp 20091 89
all 20092
imp 20093 89
imp 118 20094
imp 20090 20095
all 20096
spec 135 607 2427
spec 20097 122 20098
spec 20084 20060 20099
mp 20006 20100 2427
= 122 20060
spec 7871 20060 7872
= 1 20015
spec 3 122 2427
refl 20060
law 20106
subst 20104 20060 122 20105 20107
mp 20102 20103 20108
mp 20078 20101 20109
mp 20043 20074 20110
mp 20019 20039 20111
mp 20013 20014 20112
mp 275 20009 20113
intro 20114
= 17771 137
imp 20116 89
all 20117
imp 20118 89
= 20002 573
imp 20120 89
all 20121
imp 20122 89
= 20053 15422
imp 20124 89
all 20125
imp 20126 89
= 15423 5
imp 20128 89
all 20129
imp 20130 89
imp 20131 20057
imp 20127 20132
spec 20097 527 20098
spec 20133 122 20134
= 607 527
= 19233 1
imp 20137 20057
spec 120 607 2427
spec 20138 527 20139
= 1 573
refl 527
law 20142
subst 20141 527 607 2427 20143
mp 20136 20140 20144
mp 20123 20135 20145
= 15325 137
imp 20147 89
all 20148
imp 20149 89
= 17771 15324
imp 20151 89
all 20152
imp 20153 89
= 15423 17785
imp 20155 89
all 20156
imp 20157 89
+ 17785 1
= 20159 5
imp 20160 89
all 20161
imp 20162 89
imp 20163 20131
imp 20158 20164
+ 18436 1
= 20166 17
imp 20167 89
all 20168
imp 20169 89
= 20166 5
imp 20171 89
all 20172
imp 20173 89
imp 118 20174
imp 20170 20175
all 20176
spec 135 527 2427
spec 20177 369 20178
spec 20165 122 20179
= 3970 739
imp 20181 89
all 20182
imp 20183 89
= 15423 740
imp 20185 89
all 20186
imp 20187 89
imp 118 20188
imp 20184 20189
= 6540 1329
imp 20191 89
all 20192
imp 20193 89
+ 18444 1
= 20195 2198
imp 20196 89
all 20197
imp 20198 89
imp 118 20199
imp 20194 20200
all 20201
= 6556 122
imp 20203 89
all 20204
imp 20205 89
+ 18441 1
= 20207 158
imp 20208 89
all 20209
imp 20210 89
imp 118 20211
imp 20206 20212
all 20213
all 20214
spec 167 137 2427
spec 20215 137 20216
spec 20202 1 20217
spec 20190 5 20218
spec 102 137 2427
mp 15410 20219 20220
imp 1525 1521
spec 216 5 2427
spec 20222 1 20223
mp 210 20224 2427
mp 214 20221 20225
mp 20154 20180 20226
= 369 122
= 15324 1
imp 20229 20163
spec 120 369 2427
spec 20230 122 20231
mp 20228 20232 2427
mp 20150 20227 20233
mp 20119 20146 20234
mp 20006 20115 20235
mp 20001 2427 20236
intro 20237
= 742 137
imp 20239 89
all 20240
imp 20241 89
spec 20240 1 2427
= 2553 19233
= 8848 4025
= 740 137
imp 20245 20246
+ 1 18444
= 20248 13
= 18444 5
imp 20249 20250
all 20251
spec 46 576 2427
spec 20252 122 20253
spec 20247 137 20254
= 741 1
+ 15324 576
+ 17785 740
= 20258 1
* 333 25
* 739 145
= 20261 1
= 20261 742
refl 20260
law 20264
subst 20263 25 5 2427 20265
subst 20262 573 19233 2427 20266
= 1 20261
* 739 123
+ 17785 742
= 20269 20270
* 1329 8
+ 2198 2200
= 20272 20273
all 20274
spec 74 333 2427
spec 20275 17 20276
spec 20271 1 20277
subst 20268 20260 20257 20278 20265
subst 20259 20260 19233 20267 20279
= 741 8848
= 1 17785
refl 15324
law 20283
subst 20282 15324 137 2427 20284
refl 2553
law 20286
subst 20281 137 15324 20285 20287
subst 20256 20257 19233 20280 20288
mp 20244 20255 20289
mp 19998 20243 20290
intro 20291
mp 20242 2427 20292
intro 20293
gen 20294
mp 117 2427 20295
intro 20296
dne 20297
mp 20001 2427 20298
intro 20299
mp 210 20238 20300
intro 20301
dne 20302
mp 20001 2427 20303
intro 20304
gen 20305
mp 19997 2427 20306
intro 20307
dne 20308
mp 19964 2427 20309
intro 20310
gen 20311
mp 490 2427 20312
intro 20313
dne 20314
intro 20315
intro 20316
gen 20317
gen 20318
gen 20319
mp 504 19994 20320
intro 20321
spec 224 1 2427
spec 223 0 20323
mp 485 20324 2427
mp 107 20325 9972
intro 20326
gen 20327
mp 487 20322 20328
intro 20329
spec 17005 1 2427
subst 301 5 467 2427 5918
= 14533 1
= 14536 1
+ 1 55
= 14539 8
refl 20335
law 20337
subst 20336 55 1 4830 20338
= 14536 12150
refl 4583
law 20341
subst 20340 55 1 4830 20342
subst 20334 20335 467 20339 20343
spec 4584 1 4591
subst 20333 4583 467 20344 20345
= 854 64
subst 20347 437 4187 4209 16968
subst 16889 4582 467 20346 20348
subst 16889 467 5 20332 20349
mp 472 20331 20350
intro 20351
mp 17007 2427 20352
intro 20353
gen 20354
mp 470 2427 20355
intro 20356
dne 20357
intro 20358
mp 476 2427 20359
spec 16586 1 2427
subst 16966 449 5 2427 16968
subst 376 449 467 20349 20362
mp 468 20361 20363
intro 20364
mp 16588 2427 20365
intro 20366
gen 20367
mp 474 2427 20368
intro 20369
dne 20370
intro 20371
mp 477 20360 20372
intro 20373
gen 20374
mp 481 20330 20375
intro 20376
spec 223 51 20323
spec 434 51 10196
mp 458 2427 2427
intro 20380
intro 20381
mp 460 2427 20382
intro 20383
dne 20384
spec 236 51 2427
mp 444 20385 20386
mp 448 2427 2427
intro 20388
intro 20389
mp 456 20387 20390
intro 20391
dne 20392
mp 448 20379 20393
mp 14747 20378 20394
mp 230 20395 19596
intro 20396
intro 20397
gen 20398
gen 20399
mp 466 20377 20400
intro 20401
+ 10927 1
= 20403 10925
imp 20404 89
all 20405
imp 20406 89
= 9076 18
imp 20408 89
all 20409
imp 20410 89
imp 20411 7831
all 20412
spec 176 5 2427
spec 20413 1 20414
spec 174 51 20415
= 179 10925
imp 20417 89
all 20418
imp 20419 89
= 20403 178
imp 20421 89
all 20422
imp 20423 89
+ 3940 1
= 20425 238
imp 20426 89
all 20427
imp 20428 89
= 20425 5
imp 20430 89
all 20431
imp 20432 89
imp 5648 20433
imp 20429 20434
+ 3955 1
= 20436 17
imp 20437 89
all 20438
imp 20439 89
= 20436 5
imp 20441 89
all 20442
imp 20443 89
imp 118 20444
imp 20440 20445
all 20446
spec 135 10925 2427
spec 20447 6 20448
spec 20435 10957 20449
= 10925 6
imp 10929 20433
spec 120 10925 2427
spec 20452 6 20453
refl 6
law 20455
subst 12607 6 4585 10946 20456
subst 10929 4585 6 20457 10926
mp 20451 20454 20458
mp 20424 20450 20459
= 7 10925
imp 20461 89
all 20462
imp 20463 89
spec 15133 10957 15134
mp 183 20465 2427
= 203 10957
spec 15862 10957 15863
subst 10960 10957 226 10959 10973
subst 10956 226 10957 20469 10975
mp 20467 20468 20470
mp 20464 20466 20471
mp 20420 20460 20472
mp 20407 20416 20473
intro 20474
gen 20475
gen 20476
mp 436 20402 20477
intro 20478
= 261 137
imp 20480 89
imp 260 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 230 20489
spec 273 5 2427
spec 20490 1 20491
mp 230 20492 19596
imp 19681 89
imp 374 89
all 20495
imp 20496 89
imp 1554 20497
imp 20498 89
imp 17443 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
spec 20502 5 2427
imp 4902 275
= 15277 333
imp 20507 89
imp 368 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 1554 20513
imp 20514 89
imp 20506 20515
imp 20516 89
imp 398 20517
imp 374 19746
all 20519
imp 19785 89
imp 260 20521
imp 20522 89
imp 20523 19772
all 20524
all 20525
spec 422 122 2427
spec 20526 17 20527
spec 20520 5 20528
spec 20518 1 20529
mp 265 20530 2427
mp 405 20505 20531
intro 20532
mp 20504 2427 20533
intro 20534
gen 20535
mp 267 2427 20536
intro 20537
dne 20538
mp 20494 2427 20539
intro 20540
gen 20541
mp 270 20493 20542
intro 20543
dne 20544
mp 431 2427 20545
intro 20546
imp 201 17665
+ 17717 1
= 20549 17
imp 20550 89
imp 310 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 230 20556
imp 20557 89
imp 20548 20558
imp 20559 89
spec 429 0 2427
mp 20548 2427 17714
spec 15197 1 15198
mp 230 20563 2427
mp 4881 20564 19146
intro 20565
dne 20566
intro 20567
mp 20557 20562 20568
intro 20569
mp 20560 20561 20570
intro 20571
mp 431 2427 20572
intro 20573
mp 202 20547 20574
intro 20575
dne 20576
gen 20577
gen 20578
mp 433 20479 20579
intro 20580
imp 196 230
imp 12600 20582
spec 12537 203 12538
spec 20583 17 20584
spec 17327 1 17328
mp 107 20586 9972
mp 236 20585 20587
mp 260 2427 2427
intro 20589
intro 20590
mp 264 2427 20591
intro 20592
dne 20593
mp 260 20588 20594
mp 281 15199 20595
mp 4875 20596 15208
intro 20597
dne 20598
intro 20599
mp 388 2427 20600
spec 399 1 2427
mp 265 20602 2427
intro 20603
intro 20604
mp 402 20601 20605
intro 20606
intro 20607
gen 20608
gen 20609
gen 20610
gen 20611
mp 423 20581 20612
intro 20613
imp 19732 398
imp 20517 20615
imp 1554 20616
imp 19758 374
imp 19746 20618
imp 709 20619
all 20620
imp 19784 20523
imp 19772 20622
imp 281 20623
all 20624
all 20625
spec 411 122 2427
spec 20626 17 20627
spec 20621 5 20628
spec 20617 1 20629
mp 281 20630 4894
mp 405 20631 2427
mp 294 20632 2427
mp 262 2427 2427
intro 20634
intro 20635
mp 264 20633 20636
intro 20637
dne 20638
mp 262 2427 20639
intro 20640
= 1625 1
spec 3 1 2427
= 1625 13
= 393 10316
refl 69
law 20646
subst 20645 17 0 2427 20647
subst 15347 686 0 18332 20648
refl 261
law 20650
subst 20644 69 0 20649 20651
subst 20642 2 1 20643 20652
subst 20642 1 122 17904 20653
mp 262 2427 20654
intro 20655
mp 4868 20641 20656
intro 20657
dne 20658
intro 20659
intro 20660
gen 20661
gen 20662
gen 20663
gen 20664
mp 418 20614 20665
intro 20666
mp 281 4874 2427
= 1625 137
imp 20669 89
imp 6975 20670
imp 20671 89
+ 4939 1
= 20673 739
imp 20674 89
imp 4948 20675
imp 20676 89
imp 15217 89
imp 4320 20678
imp 17775 17805
imp 4944 20680
spec 4984 1 5052
spec 20681 17 20682
mp 4934 20683 2427
mp 17754 20684 2427
mp 15217 2427 2427
intro 20686
intro 20687
mp 20679 20685 20688
intro 20689
dne 20690
subst 20677 5 17 20691 2427
intro 20692
mp 17754 20693 17822
mp 364 2427 20694
intro 20695
gen 20696
mp 17748 2427 20697
intro 20698
dne 20699
intro 20700
mp 17749 20701 17836
intro 20702
mp 6975 20703 17844
intro 20704
mp 1554 17857 2427
mp 17752 20705 20706
intro 20707
mp 395 20708 5093
intro 20709
mp 392 20710 5101
intro 20711
mp 398 20712 2427
mp 20672 2427 20713
intro 20714
gen 20715
mp 400 20668 20716
intro 20717
dne 20718
intro 20719
intro 20720
intro 20721
gen 20722
gen 20723
gen 20724
gen 20725
mp 412 20667 20726
intro 20727
= 333 203
imp 20729 89
all 20730
spec 231 137 2427
spec 17324 137 17325
mp 7888 20733 17330
intro 17820
intro 20735
mp 363 2427 20736
intro 20737
dne 20738
mp 358 20734 20739
mp 709 20732 20740
= 137 17
imp 375 89
imp 20742 20743
imp 20744 89
= 332 6
imp 20746 89
all 20747
imp 20748 89
* 203 137
+ 20750 122
= 20751 739
imp 20752 89
imp 20749 20753
imp 20754 89
* 203 17
+ 20756 5
= 20757 739
imp 20758 89
imp 183 20759
imp 20760 89
imp 6673 4472
imp 6529 20762
spec 224 137 2427
spec 20763 17 20764
+ 9946 17
= 20766 1329
+ 58 137
= 20768 1329
imp 20769 1558
imp 20767 20770
imp 15131 20771
= 332 238
imp 20773 89
all 20774
imp 20775 89
+ 11186 122
= 20777 1381
+ 11711 333
= 20779 1381
imp 20780 214
imp 20778 20781
imp 20776 20782
all 20783
= 2027 331
imp 20785 89
all 20786
imp 20787 89
+ 1900 137
= 20789 1804
= 1160 1804
imp 20791 214
imp 20790 20792
imp 20788 20793
all 20794
all 20795
= 340 2072
= 343 2072
imp 20798 214
imp 20797 20799
imp 338 20800
all 20801
all 20802
all 20803
all 20804
spec 352 739 2427
spec 20805 1 20806
spec 14308 5 20807
spec 20796 122 20808
spec 20784 17 20809
spec 20772 137 20810
mp 183 20811 2427
mp 20758 20812 2427
mp 20752 20813 2427
mp 15323 20765 20814
= 2027 178
imp 20816 89
all 20817
imp 20818 89
+ 7710 137
= 20820 1329
+ 58 17
= 20822 1329
imp 20823 6673
imp 20821 20824
imp 20819 20825
= 2652 238
imp 20827 89
all 20828
imp 20829 89
+ 11186 333
= 20831 1381
+ 11711 122
= 20833 1381
imp 20834 214
imp 20832 20835
imp 20830 20836
all 20837
= 2846 331
imp 20839 89
all 20840
imp 20841 89
+ 1900 739
= 20843 1804
imp 20844 20792
imp 20842 20845
all 20846
all 20847
spec 14308 122 20807
spec 20848 5 20849
spec 20838 137 20850
spec 20826 17 20851
mp 20749 20852 2427
mp 20752 20853 2427
mp 20758 20854 2427
mp 7825 20815 20855
mp 20742 2427 20856
+ 20750 5
= 20751 20858
= 4025 42
imp 20860 20742
spec 14230 5 14231
spec 20861 20750 20862
= 20820 1
= 20766 20822
subst 7687 137 17 20856 7689
refl 20757
law 20867
subst 20865 17 137 20866 20868
= 1 20766
subst 20870 20757 739 2427 20868
subst 3958 20757 20858 20869 20871
subst 20864 739 20858 20872 2427
mp 20859 20863 20873
mp 375 20857 20874
intro 20875
intro 20876
mp 20758 2427 2427
intro 20878
intro 20879
mp 20760 2427 20880
intro 20881
dne 20882
mp 20758 20877 20883
intro 20884
mp 183 2427 2427
intro 20886
intro 20887
mp 20760 2427 20888
intro 20889
dne 20890
mp 183 20885 20891
intro 20892
+ 1428 17
= 20894 1329
imp 20895 89
imp 5648 20896
imp 20897 89
subst 20898 333 203 2427 2427
mp 20761 20893 20899
intro 20900
mp 20752 2427 2427
intro 20902
intro 20903
mp 20754 2427 20904
intro 20905
dne 20906
mp 20752 20901 20907
intro 20908
mp 20749 2427 2427
intro 20910
intro 20911
mp 20754 2427 20912
intro 20913
dne 20914
mp 20749 20909 20915
intro 20916
+ 8201 137
= 20918 1329
imp 20919 89
imp 14962 20920
imp 20921 89
subst 20922 333 203 2427 2427
mp 20755 20917 20923
mp 20745 2427 20924
intro 20925
gen 20926
mp 20731 20741 20927
intro 20928
dne 20929
intro 20930
intro 20931
gen 20932
gen 20933
gen 20934
gen 20935
gen 20936
gen 20937
mp 387 20728 20938
intro 20939
s 14234
+ 20941 1
= 20942 14234
imp 20943 89
all 20944
imp 20945 89
spec 191 340 2427
+ 14252 1
= 20948 14234
imp 20949 89
all 20950
imp 20951 89
= 20942 14252
imp 20953 89
all 20954
imp 20955 89
+ 13741 333
s 20957
+ 20958 1
+ 15033 137
= 20959 20960
imp 20961 89
all 20962
imp 20963 89
+ 20960 1
= 20965 5
imp 20966 89
all 20967
imp 20968 89
= 20959 5
imp 20970 89
all 20971
imp 20972 89
imp 20969 20973
imp 20964 20974
* 2279 137
+ 20976 739
s 20977
+ 20978 1
= 20979 17
imp 20980 89
all 20981
imp 20982 89
= 20979 5
imp 20984 89
all 20985
imp 20986 89
imp 118 20987
imp 20983 20988
all 20989
s 340
spec 135 20991 2427
spec 20990 343 20992
spec 20975 340 20993
+ 11579 334
+ 20995 1
= 20996 14252
imp 20997 89
all 20998
imp 20999 89
= 20942 20995
imp 21001 89
all 21002
imp 21003 89
+ 13741 1324
= 20959 21005
imp 21006 89
all 21007
imp 21008 89
+ 21005 1
= 21010 5
imp 21011 89
all 21012
imp 21013 89
imp 21014 20973
imp 21009 21015
+ 339 331
spec 20990 21017 20992
spec 21016 343 21018
+ 11579 331
+ 21020 1
= 21021 20995
imp 21022 89
all 21023
imp 21024 89
= 20942 21020
imp 21026 89
all 21027
imp 21028 89
+ 13741 334
= 20959 21030
imp 21031 89
all 21032
imp 21033 89
+ 21030 1
= 21035 5
imp 21036 89
all 21037
imp 21038 89
imp 21039 20973
imp 21034 21040
+ 339 238
spec 20990 21042 20992
spec 21041 21017 21043
= 20991 21042
= 20941 1
imp 21046 20973
spec 120 20991 2427
spec 21047 21042 21048
= 1 21020
addS 339 122
law 21051
refl 21042
law 21053
subst 21050 21042 20991 21052 21054
mp 21045 21049 21055
mp 21029 21044 21056
= 15021 11579
imp 21058 89
all 21059
imp 21060 89
+ 13741 1
= 21062 13741
imp 21063 89
all 21064
imp 21065 89
+ 13741 5
= 21035 21067
imp 21068 89
all 21069
imp 21070 89
imp 14962 21071
imp 21066 21072
+ 20976 1
= 21074 20976
imp 21075 89
all 21076
imp 21077 89
+ 20976 17
+ 21079 1
+ 20976 5
= 21080 21081
imp 21082 89
all 21083
imp 21084 89
imp 118 21085
imp 21078 21086
all 21087
+ 6062 1
= 21089 122
imp 21090 89
all 21091
imp 21092 89
+ 6062 17
+ 21094 1
= 21095 145
imp 21096 89
all 21097
imp 21098 89
imp 118 21099
imp 21093 21100
all 21101
all 21102
spec 154 339 2427
spec 21103 339 21104
spec 21088 238 21105
spec 21073 331 21106
spec 102 339 2427
mp 21061 21107 21108
mp 338 21109 2427
mp 21025 21057 21110
mp 21004 21019 21111
+ 1401 1
= 21113 14252
imp 21114 89
all 21115
imp 21116 89
= 20996 1401
imp 21118 89
all 21119
imp 21120 89
= 21010 15033
imp 21122 89
all 21123
imp 21124 89
= 15034 5
imp 21126 89
all 21127
imp 21128 89
imp 21129 21014
imp 21125 21130
+ 20976 2279
+ 21132 1
= 21133 17
imp 21134 89
all 21135
imp 21136 89
= 21133 5
imp 21138 89
all 21139
imp 21140 89
imp 118 21141
imp 21137 21142
all 21143
spec 135 21017 2427
spec 21144 342 21145
spec 21131 343 21146
* 334 178
+ 21148 1
= 21149 1401
imp 21150 89
all 21151
imp 21152 89
= 20996 21148
imp 21154 89
all 21155
imp 21156 89
* 1324 238
= 21010 21158
imp 21159 89
all 21160
imp 21161 89
+ 21158 1
= 21163 5
imp 21164 89
all 21165
imp 21166 89
imp 21167 21014
imp 21162 21168
* 331 6
spec 21144 21170 21145
spec 21169 342 21171
= 21017 21170
= 20995 1
imp 21174 21014
spec 120 21017 2427
spec 21175 21170 21176
= 1 21148
mulS 331 5
law 21179
refl 21170
law 21181
subst 21178 21170 21017 21180 21182
mp 21173 21177 21183
mp 21157 21172 21184
= 21163 2028
imp 21186 89
all 21187
imp 21188 89
imp 5648 21189
imp 13740 21190
= 2846 2279
imp 21192 89
all 21193
imp 21194 89
= 16180 2280
imp 21196 89
all 21197
imp 21198 89
imp 118 21199
imp 21195 21200
all 21201
= 4233 122
imp 21203 89
all 21204
imp 21205 89
* 2653 17
+ 21207 1
= 21208 158
imp 21209 89
all 21210
imp 21211 89
imp 118 21212
imp 21206 21213
all 21214
all 21215
spec 167 331 2427
spec 21216 331 21217
spec 21202 6 21218
spec 21191 1 21219
mp 13736 21220 13774
mp 196 21221 2427
mp 21153 21185 21222
mp 21121 21147 21223
= 343 343
spec 21115 17 2427
mp 21225 21226 14366
intro 21227
mp 21117 21224 21228
mp 21000 21112 21229
mp 20956 20994 21230
= 343 340
= 14252 1
imp 21233 20969
spec 120 343 2427
spec 21234 340 21235
= 1 14234
refl 340
law 21238
subst 21237 340 333 2427 21239
subst 21233 333 340 21240 2427
mp 21232 21236 21241
mp 20952 21231 21242
mp 20946 20947 21243
intro 21244
mp 196 21245 16469
intro 21246
dne 21247
intro 21248
intro 21249
intro 21250
gen 21251
gen 21252
gen 21253
gen 21254
gen 21255
gen 21256
mp 353 20940 21257
intro 21258
mp 214 15648 20225
spec 19647 1 19648
subst 439 1 5 2427 4219
mp 114 21261 21262
mp 118 2427 21263
intro 21264
mp 1022 21260 21265
intro 21266
gen 21267
gen 21268
mp 330 21259 21269
intro 21270
imp 294 89
all 21272
imp 21273 89
imp 19732 89
all 21275
imp 21276 89
spec 21275 1 2427
imp 398 19732
imp 374 19758
all 21280
imp 20523 19784
all 21282
all 21283
spec 298 122 2427
spec 21284 17 21285
spec 21281 5 21286
spec 21279 1 21287
mp 265 21288 2427
mp 294 21278 21289
intro 21290
mp 21277 2427 21291
intro 21292
gen 21293
mp 267 2427 21294
intro 21295
dne 21296
mp 21274 2427 21297
intro 21298
gen 21299
mp 270 20493 21300
intro 21301
dne 21302
mp 325 2427 21303
intro 21304
= 5 5
imp 201 21306
+ 59 17
= 21308 17
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 196 21313
imp 21314 89
imp 230 21315
imp 21316 89
imp 21307 21317
imp 21318 89
spec 323 5 2427
intro 5918
mp 21307 2427 21321
mp 21316 21322 20568
intro 21323
mp 21319 21320 21324
intro 21325
mp 325 2427 21326
intro 21327
mp 202 21305 21328
intro 21329
dne 21330
gen 21331
gen 21332
mp 327 21271 21333
intro 21334
mp 277 2427 20600
mp 260 2427 20594
spec 285 5 2427
mp 264 2427 20636
intro 21339
dne 21340
mp 262 21338 21341
intro 21342
mp 287 21337 21343
intro 21344
intro 21345
mp 291 21336 21346
intro 21347
intro 21348
gen 21349
gen 21350
gen 21351
gen 21352
mp 299 21335 21353
intro 21354
imp 1936 89
all 21356
imp 21357 89
imp 19687 89
all 21359
imp 21360 89
= 7 178
imp 21362 89
all 21363
imp 21364 89
+ 11711 5
= 21366 137
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 21365 21371
imp 21372 89
imp 21373 89
all 21374
spec 255 1 2427
spec 254 17 21376
+ 1900 1
= 21378 333
imp 21379 89
imp 9990 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
all 21386
imp 21387 89
+ 339 1
= 21389 739
imp 21390 89
imp 10077 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
spec 21397 1 2427
imp 1159 21368
imp 21401 89
spec 21383 5 2427
mp 21367 14410 2427
intro 21404
mp 21402 21403 21405
intro 21406
mp 21385 21400 21407
intro 21408
mp 21399 2427 21409
intro 21410
gen 21411
mp 21369 2427 21412
intro 21413
dne 21414
intro 21415
mp 21370 2427 2427
intro 21417
intro 21418
mp 21372 2427 21419
intro 21420
dne 21421
mp 21370 21416 21422
intro 21423
mp 21365 2427 2427
intro 21425
intro 21426
mp 21372 2427 21427
intro 21428
dne 21429
mp 21365 21424 21430
intro 21431
mp 21373 21432 2427
mp 21388 2427 21433
intro 21434
gen 21435
mp 21375 21377 21436
intro 21437
dne 21438
subst 21361 203 5 11728 21439
mp 21358 2427 21440
intro 21441
gen 21442
mp 206 11710 21443
intro 21444
dne 21445
intro 21446
gen 21447
gen 21448
mp 274 21355 21449
intro 21450
= 244 178
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 242 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 254 21461
all 21462
= 21366 0
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21365 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
ind 254
+ 58 0
= 21475 0
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 236 21480
imp 21481 89
spec 21471 0 2427
* 203 0
+ 21484 0
= 21485 0
spec 21477 0 2427
* 6 0
+ 21488 0
= 21489 1
mul0 203
law 21491
add0 21484
law 21493
subst 21490 21484 0 21492 21494
mp 21486 21487 21495
intro 21496
mp 21479 12529 21497
intro 21498
mp 21482 21483 21499
intro 21500
mp 21473 21474 21501
+ 342 5
= 21503 238
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 9990 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
mp 248 2427 2427
intro 21514
intro 21515
mp 250 2427 21516
intro 21517
dne 21518
+ 11103 5
= 21520 331
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 10077 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
= 6 238
imp 21531 89
= 5598 331
imp 21533 89
all 21534
imp 21535 89
+ 342 178
= 21537 238
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 21536 21542
imp 21543 89
spec 21528 6 2427
imp 10924 89
imp 21546 16338
imp 5648 21547
spec 220 6 2427
spec 21548 238 21549
mp 6996 21550 2427
mp 21532 21551 2427
mp 21536 2427 21552
+ 243 6
= 21554 178
spec 21539 1 2427
+ 339 178
= 21557 1
s 244
s 14224
= 21560 203
refl 21559
law 21562
subst 21561 244 17 2427 21563
addS 243 5
law 21565
subst 21558 21559 178 21564 21566
mp 21555 21556 21567
intro 21568
mp 21541 21553 21569
intro 21570
mp 21544 21545 21571
intro 21572
mp 21530 2427 21573
intro 21574
+ 342 0
= 21576 238
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
imp 7892 21581
imp 21582 89
spec 21528 0 2427
spec 236 122 2427
mp 7892 2427 21585
* 238 203
+ 21587 0
= 21588 178
spec 21578 203 2427
+ 21170 0
= 21591 1
+ 243 238
= 21017 1
+ 64 1
+ 64 178
= 21595 21596
subst 12607 6 238 2427 20456
subst 4024 238 6 21598 4048
+ 58 6
refl 21600
law 21601
subst 21597 6 238 21599 21602
subst 21594 21554 178 21567 21603
mulS 238 1
law 21605
add0 21587
law 21607
subst 21592 21587 21593 21606 21608
subst 21592 21593 178 21604 21609
mp 21589 21590 21610
intro 21611
mp 21580 21586 21612
intro 21613
mp 21583 21584 21614
intro 21615
mp 21530 2427 21616
intro 21617
mp 21532 21575 21618
intro 21619
dne 21620
mp 21530 2427 21621
intro 21622
gen 21623
mp 247 21519 21624
intro 21625
dne 21626
intro 21627
mp 250 2427 14394
intro 21629
dne 21630
mp 242 21628 21631
mp 21513 2427 21632
intro 21633
gen 21634
mp 253 2427 21635
intro 21636
dne 21637
intro 21638
gen 21639
mp 21463 21502 21640
gen 21641
mp 256 21451 21642
intro 21643
gen 20587
mp 237 21644 21645
intro 21646
spec 208 1 2427
mp 202 21648 20566
intro 21649
gen 21650
mp 232 21647 21651
intro 21652
spec 7051 1 7052
spec 9966 5 21654
spec 5883 1 5884
mp 118 21656 2427
mp 197 21657 2427
mp 196 21655 21658
mp 214 21659 2427
mp 7033 7034 21660
intro 21661
dne 21662
intro 21663
intro 21664
gen 21665
gen 21666
mp 225 21653 21667
intro 21668
mp 202 21648 2427
spec 993 1 2427
+ 331 5
= 21672 1
= 1 143
refl 145
law 21675
subst 21674 145 17 2427 21676
subst 276 17 145 21677 4613
= 21672 138
+ 51 6789
+ 122 203
+ 137 6
= 1 21682
= 21682 1
+ 122 226
+ 137 4585
= 21686 1
+ 51 123
+ 51 6603
= 21689 226
spec 4026 1 4027
refl 21688
law 21692
subst 21690 123 6789 21691 21693
+ 137 226
+ 51 138
= 21695 21696
spec 8769 51 8770
spec 21697 1 21698
subst 21687 21688 21680 21694 21699
= 21682 138
refl 21681
law 21702
subst 21701 203 226 10975 21703
subst 21684 21685 21680 21700 21704
subst 21683 21681 21680 21705 21703
+ 4023 1
+ 3964 5
= 21708 1
+ 3964 1
= 21710 21696
spec 10363 122 10364
spec 21711 1 21712
subst 21709 21688 21680 21694 21713
= 21672 13
refl 354
law 21716
subst 21715 238 4023 4046 21717
subst 21673 21707 21680 21714 21718
subst 21673 21680 21681 21706 21719
subst 21679 203 5 11728 21720
subst 21673 145 17 21678 21721
mp 9961 21671 21722
intro 21723
mp 995 2427 21724
intro 21725
gen 21726
mp 206 21670 21727
intro 21728
dne 21729
mp 9964 2427 21730
intro 21731
= 122 123
subst 21733 0 1 19146 19152
subst 4320 25 5 2427 21734
mp 37 2427 21735
intro 21736
dne 21737
mp 9964 2427 21738
intro 21739
mp 202 21732 21740
intro 21741
dne 21742
mp 9964 2427 21743
intro 21744
gen 21745
mp 117 2427 21746
intro 21747
dne 21748
intro 21749
intro 21750
gen 21751
gen 21752
mp 221 21669 21753
intro 21754
= 8 178
imp 21756 89
all 21757
imp 21758 89
imp 903 21759
all 21760
imp 216 21761
all 21762
imp 107 89
imp 21764 485
all 21765
ind 216
mp 107 2427 9972
intro 21768
dne 21769
intro 21770
gen 21771
mp 21766 21767 21772
= 25 238
imp 21774 89
all 21775
imp 21776 89
spec 185 1 2427
spec 184 17 21778
spec 15339 1 2427
imp 1718 20749
spec 185 17 2427
spec 21781 1 21782
mp 131 21783 2427
subst 7048 203 5 11728 21784
mp 9964 2427 21785
intro 21786
mp 1525 21780 21787
mp 1521 21779 21788
subst 12560 203 5 11728 21789
mp 21777 2427 21790
intro 21791
gen 21792
mp 206 21670 21793
intro 21794
dne 21795
mp 21759 2427 21796
intro 21797
spec 107 6 2427
subst 12489 0 1 19146 21799
mp 21759 2427 21800
intro 21801
mp 202 21798 21802
intro 21803
dne 21804
intro 21805
gen 21806
intro 21807
gen 21808
mp 21763 21773 21809
mp 217 21755 21810
intro 21811
= 203 0
imp 21813 89
= 6 203
imp 21815 89
all 21816
imp 21817 89
imp 21814 21818
imp 208 21819
all 21820
imp 17665 89
= 0 203
imp 21823 89
all 21824
imp 21825 89
imp 21822 21826
ind 208
mp 17665 2427 4890
intro 21829
dne 21830
intro 21831
mp 21827 21828 21832
= 203 203
spec 21816 1 2427
refl 203
law 21836
mp 21834 21835 21837
intro 21838
intro 21839
intro 21840
gen 21841
mp 21821 21833 21842
mp 209 21812 21843
intro 21844
mp 196 21655 2427
spec 120 1 2427
spec 119 5 21847
mp 439 21848 18305
mp 214 21846 21849
mp 7033 7034 21850
intro 21851
intro 21852
gen 21853
gen 21854
mp 200 21845 21855
intro 21856
nz 1
law 21858
+ 5 203
= 21860 10930
+ 1 6
= 21862 4563
= 6 0
imp 21863 21864
+ 1 178
= 21866 13
= 178 5
imp 21867 21868
all 21869
spec 46 203 2427
spec 21870 0 21871
spec 21865 5 21872
+ 17 6
= 21874 1
subst 10909 5 10930 19245 2427
+ 17 4585
= 21877 1
spec 14494 1 14495
subst 21878 9820 10906 10916 21879
= 21874 25
refl 21860
law 21882
subst 21881 203 226 10975 21883
subst 21875 9819 10906 21880 21884
subst 21875 10906 7 10951 21885
subst 21875 7 10930 21876 21886
mp 21861 21873 21887
mp 21813 21859 21888
mp 89 2427 21889
intro 21890
gen 21891
mp 189 2427 21892
intro 21893
dne 21894
intro 21895
gen 21896
mp 192 21857 21897
intro 21898
spec 15129 1 2427
+ 238 5
= 21901 203
subst 301 5 25 19126 5918
= 21901 1
+ 51 42
s 25
s 145
= 1 21907
= 21907 1
+ 42 51
+ 634 51
= 21911 1
+ 1 2516
spec 9821 17 9823
+ 1 10927
+ 5 3940
= 21916 8
refl 21915
law 21918
subst 21917 10927 2516 11342 21919
= 18934 8610
spec 22 17 8318
spec 21921 51 21922
subst 21912 21915 21913 21920 21923
subst 21912 21913 21905 21914 21924
s 42
= 1 21911
+ 42 0
s 21928
+ 634 0
s 21930
= 21931 203
add0 42
law 21933
refl 21929
law 21935
subst 21932 21928 42 21934 21936
addS 42 0
law 21938
subst 21912 21929 21926 21937 21939
refl 21910
law 21941
subst 21927 21910 21926 21940 21942
= 21907 203
refl 21906
law 21945
subst 21944 25 42 18521 21946
subst 21909 21926 21910 21943 21947
subst 21909 21910 21905 21925 21948
subst 21908 21906 21905 21949 21946
+ 4023 5
= 21951 1
+ 51 145
= 21953 226
refl 10918
law 21955
subst 21954 25 42 18521 21956
= 21707 21688
spec 10363 17 10364
spec 21958 1 21959
subst 21952 10918 21905 21957 21960
= 21901 13
refl 179
law 21963
subst 21962 178 2516 11357 21964
subst 21904 10917 21905 21961 21965
subst 21904 21905 21906 21950 21966
subst 21902 25 5 21903 21967
mp 180 21900 21968
intro 21969
mp 15131 2427 21970
intro 21971
gen 21972
mp 117 2427 21973
intro 21974
dne 21975
intro 21976
gen 21977
gen 21978
mp 186 21899 21979
intro 21980
spec 140 1 2427
+ 123 5
= 21983 18
= 9076 123
= 6603 122
imp 21985 21986
= 6466 8
= 6465 5
imp 21988 21989
all 21990
spec 40 123 2427
spec 21991 17 21992
spec 21987 5 21993
+ 6603 17
= 21995 1
+ 1 634
+ 143 5
= 1 21998
= 21998 1
+ 572 5
= 22001 1
+ 5 6789
spec 32 122 8628
+ 17 6603
= 22005 25
refl 8610
law 22007
subst 22006 123 6789 21691 22008
+ 17 138
= 18943 22010
spec 8275 122 8276
spec 22011 1 22012
subst 22002 8610 22003 22009 22013
subst 22002 22003 21997 22004 22014
= 21998 13
refl 169
law 22017
subst 22016 145 634 18804 22018
subst 22000 18934 21997 22015 22019
subst 21999 169 21997 22020 22018
+ 6789 5
+ 18851 17
= 22023 1
+ 1 145
+ 5 143
= 22026 8
refl 22025
law 22028
subst 22027 145 634 18804 22029
+ 18851 1
= 22031 8778
spec 22 122 8318
spec 22032 5 22033
subst 22024 22025 21997 22030 22034
= 21995 42
refl 21983
law 22037
subst 22036 123 6789 21691 22038
subst 21996 22022 21997 22035 22039
subst 21996 21997 169 22021 22040
subst 21996 169 18 2427 22041
mp 21984 21994 22042
mp 124 21982 22043
intro 22044
mp 142 2427 22045
intro 22046
gen 22047
mp 172 2427 22048
intro 22049
dne 22050
intro 22051
gen 22052
gen 22053
gen 22054
mp 177 21981 22055
intro 22056
= 4950 156
imp 22058 89
all 22059
imp 22060 89
= 16096 4949
imp 22062 89
all 22063
imp 22064 89
+ 8986 527
+ 4949 22066
= 22067 156
spec 22063 22066 2427
+ 5382 64
+ 15960 22070
= 22071 1428
= 1 8163
refl 1642
law 22074
subst 22073 1642 137 2427 22075
subst 7687 137 1642 22076 7689
* 8163 5
+ 5382 22078
+ 15960 22079
* 8163 1
= 22080 22081
= 1 6603
refl 123
law 22084
subst 22083 123 17 2427 22085
subst 276 17 123 22086 4613
= 22080 1
+ 8986 1850
+ 8201 22089
+ 64 22090
* 1642 123
* 8163 6603
= 1 22093
= 22093 1
* 18858 6789
+ 17 739
* 22097 18851
= 22098 1
+ 64 8986
+ 8201 1850
+ 22100 22101
+ 9010 5382
+ 1263 5255
+ 22103 22104
= 22105 1
+ 8986 22101
+ 64 22107
+ 5382 22104
+ 9010 22109
= 22110 9027
+ 5382 8245
+ 1263 10348
= 22112 22113
spec 11401 8201 11402
spec 22114 1850 22115
refl 22108
law 22117
subst 22111 22107 22090 22116 22118
+ 22103 1
+ 9010 10348
= 22120 22121
spec 9143 8986 9144
spec 22122 22101 22123
subst 22106 22108 22091 22119 22124
* 5 6789
* 333 6789
+ 22126 22127
* 17 18851
* 739 18851
+ 22129 22130
= 22131 1
+ 22100 22127
+ 22103 22130
= 22134 22120
= 22130 1
+ 576 4949
+ 740 15960
= 22138 1
+ 8201 4949
+ 1263 15960
= 22141 8245
spec 8842 122 8843
refl 22140
law 22144
subst 22142 4949 1850 22143 22145
+ 1 15960
= 22138 22147
refl 22137
law 22149
subst 22148 576 8201 8844 22150
subst 22139 22140 22101 22146 22151
* 739 8
+ 740 742
= 22153 22154
spec 20275 1 20276
spec 22155 122 22156
subst 22136 22137 22101 22152 22157
refl 22133
law 22159
subst 22135 22127 22101 22158 22160
+ 1 22130
= 22131 22162
= 22129 1
+ 59 8986
+ 69 5382
= 22166 11221
refl 22165
law 22168
subst 22167 59 64 10408 22169
spec 8385 1 8386
spec 72 122 22171
subst 22164 22165 22100 22170 22172
refl 22128
law 22174
subst 22163 22126 22100 22173 22175
subst 22132 22133 22102 22161 22176
* 22097 1
+ 70 742
= 22178 22179
* 145 1
+ 282 59
= 22181 22182
all 22183
spec 80 5 2427
spec 22184 333 22185
spec 22180 6789 22186
subst 22099 22128 22102 22177 22187
subst 22099 22102 22091 22125 22188
* 18858 123
* 22097 6603
= 22191 22178
refl 22190
law 22193
subst 22192 123 6789 21691 22194
* 1 6603
= 22093 22196
spec 8478 5 8479
refl 22092
law 22199
subst 22197 1642 18858 22198 22200
subst 22095 22190 22096 22195 22201
subst 22095 22096 22091 22189 22202
subst 22094 22092 22091 22203 22200
+ 8201 8986
+ 64 22205
+ 1850 22206
+ 1263 5382
+ 9010 22208
+ 5255 22209
= 22210 1
+ 1850 22205
+ 64 22212
+ 5255 22208
+ 9010 22214
= 22215 9027
= 22214 1
+ 1850 8986
+ 8201 22218
+ 5255 5382
+ 1263 22220
= 22221 8245
+ 5255 1
+ 1 5255
= 22223 22224
spec 15 1850 2427
spec 22225 8986 22226
refl 22219
law 22228
subst 22222 22218 22089 22227 22229
+ 5255 8245
+ 1263 22223
= 22231 22232
+ 5293 8
+ 5293 1
+ 5 22235
= 22234 22236
all 22237
spec 34 1850 2427
spec 22238 8201 22239
spec 22233 8986 22240
subst 22217 22219 22090 22230 22241
refl 22213
law 22243
subst 22216 22212 22090 22242 22244
+ 5255 9027
+ 9010 22223
= 22246 22247
spec 22238 64 22239
spec 22248 22205 22249
subst 22211 22213 22091 22245 22250
* 1642 1
+ 8986 22252
+ 1850 22253
+ 5255 22079
= 22255 22223
= 22079 1
+ 64 8201
+ 8986 22258
+ 9010 1263
+ 5382 22260
= 22261 1
+ 8986 8201
+ 64 22263
+ 5382 1263
+ 9010 22265
= 22266 9027
spec 11222 8201 11223
refl 22264
law 22269
subst 22267 22263 22205 22268 22270
+ 5382 9027
= 22272 22121
spec 11401 64 11402
spec 22273 8201 22274
subst 22262 22264 22206 22271 22275
= 22079 10348
= 22078 1
* 18858 1
* 22097 5
= 22280 1
+ 59 576
+ 69 740
= 22283 1
+ 64 576
+ 9010 740
= 22286 9027
refl 22285
law 22288
subst 22287 576 8201 8844 22289
= 22283 8848
refl 22282
law 22292
subst 22291 59 64 10408 22293
subst 22284 22285 22258 22290 22294
spec 22180 1 22186
subst 22281 22282 22258 22295 22296
= 22078 64
refl 22252
law 22299
subst 22298 1642 18858 22198 22300
subst 22278 22279 22258 22297 22301
refl 22253
law 22303
subst 22277 22252 22258 22302 22304
subst 22257 22259 22206 22276 22305
refl 22254
law 22307
subst 22256 22253 22206 22306 22308
+ 1 22079
= 22080 22310
+ 4949 22253
refl 22312
law 22313
subst 22311 4949 1850 22143 22314
subst 22088 22254 22207 22309 22315
subst 22088 22207 22091 22251 22316
subst 22088 22091 22092 22204 22317
subst 22082 123 17 22087 22318
subst 22072 1642 137 22077 22319
mp 22068 22069 22320
intro 22321
mp 22065 2427 22322
intro 22323
gen 22324
mp 126 2427 22325
intro 22326
dne 22327
mp 22061 2427 22328
intro 22329
gen 22330
mp 141 2427 22331
intro 22332
dne 22333
intro 22334
intro 22335
gen 22336
gen 22337
gen 22338
gen 22339
mp 168 22057 22340
intro 22341
+ 333 122
+ 22343 1
= 22344 143
imp 22345 89
all 22346
imp 22347 89
+ 739 137
+ 22349 1
= 22350 22343
imp 22351 89
all 22352
imp 22353 89
+ 22343 8
= 22355 143
spec 22352 8 2427
+ 22349 18
= 22358 6789
= 22358 19049
= 22358 1
+ 5 19364
+ 1 22362
+ 1642 123
+ 8163 6603
= 1 22365
= 22365 1
+ 18858 6789
+ 22097 18851
= 22369 1
+ 1 19364
+ 5 22371
spec 32 19364 8628
+ 333 6789
+ 5 22374
+ 739 18851
+ 17 22376
= 22377 25
= 22376 1
+ 1 22343
+ 5 22349
= 22381 8
spec 8478 122 8479
refl 22380
law 22384
subst 22382 22343 19364 22383 22385
+ 1329 8
+ 5 6540
= 22387 22388
all 22389
spec 34 333 2427
spec 22390 1 22391
spec 3972 122 22392
subst 22379 22380 22371 22386 22393
refl 22375
law 22395
subst 22378 22374 22371 22394 22396
+ 22097 1
+ 17 3970
= 22398 22399
spec 8275 333 8276
spec 22400 6789 22401
subst 22370 22375 22372 22397 22402
subst 22370 22372 22363 22373 22403
+ 18858 123
+ 22097 6603
= 22406 22398
refl 22405
law 22408
subst 22407 123 6789 21691 22409
+ 1 6603
= 22365 22411
refl 22364
law 22413
subst 22412 1642 18858 22198 22414
subst 22367 22405 22368 22410 22415
subst 22367 22368 22363 22404 22416
subst 22366 22364 22363 22417 22414
+ 19364 13
+ 19374 8327
= 22420 1
+ 1 18858
+ 122 22422
+ 5 22097
+ 137 22424
= 22425 1
+ 122 18858
+ 1 22427
+ 137 22097
+ 5 22429
= 22430 8
+ 137 25
= 22432 22010
spec 8769 5 8770
spec 22433 333 22434
refl 22428
law 22436
subst 22431 22427 22362 22435 22437
spec 8779 18858 8780
subst 22426 22428 22363 22438 22439
+ 333 13
+ 122 22441
+ 739 8327
+ 137 22443
= 22444 138
= 22443 1
+ 1 1642
+ 5 8163
= 22448 8
refl 22447
law 22450
subst 22449 1642 18858 22198 22451
spec 3972 5 22392
subst 22446 22447 22422 22452 22453
refl 22442
law 22455
subst 22445 22441 22422 22454 22456
+ 19374 1
+ 137 3970
= 22458 22459
= 20030 8766
all 22461
spec 23 122 2427
spec 22462 333 22463
spec 22460 13 22464
subst 22421 22442 22423 22457 22465
subst 22421 22423 22363 22440 22466
+ 19364 8
+ 19374 18
= 22469 22458
refl 22468
law 22471
subst 22470 8 13 8570 22472
+ 1 18
= 22358 22474
refl 22355
law 22476
subst 22475 22343 19364 22383 22477
subst 22361 22468 22419 22473 22478
subst 22361 22419 22363 22467 22479
subst 22361 22363 22364 22418 22480
subst 22360 123 17 22087 22481
subst 22359 1642 137 22077 22482
mp 22356 22357 22483
intro 22484
mp 22354 2427 22485
intro 22486
gen 22487
mp 126 2427 22488
intro 22489
dne 22490
mp 22348 2427 22491
intro 22492
gen 22493
mp 141 2427 22494
intro 22495
dne 22496
intro 22497
intro 22498
gen 22499
gen 22500
gen 22501
gen 22502
mp 155 22342 22503
intro 22504
= 8777 17
spec 15321 8 2427
+ 333 18
= 22508 1
= 22508 13
= 1 6465
subst 22511 6603 122 2427 6610
refl 122
law 22513
subst 2499 122 6603 22512 22514
+ 1 18851
+ 6465 5
= 1 22517
= 22517 1
+ 6786 5
= 22520 1
+ 5 4025
spec 32 137 8628
+ 17 1642
= 22524 25
spec 3982 1 3983
refl 8778
law 22527
subst 22525 138 4025 22526 22528
+ 17 3947
= 18955 22530
spec 8275 137 8276
spec 22531 1 22532
subst 22521 8778 22522 22529 22533
subst 22521 22522 22516 22523 22534
= 22517 13
spec 3982 5 3983
refl 9076
law 22538
subst 22536 6603 18851 22537 22539
subst 22519 22031 22516 22535 22540
subst 22518 9076 22516 22541 22539
+ 137 13
+ 333 8327
= 22544 1
+ 5 6465
= 22546 8
refl 22411
law 22548
subst 22547 6603 18851 22537 22549
spec 3973 1 3974
spec 8768 5 22551
subst 22545 22411 22516 22550 22552
= 22508 3947
refl 8777
law 22555
subst 22554 8 13 8570 22556
subst 22509 22543 22516 22553 22557
subst 22509 22516 9076 22542 22558
subst 22510 6603 122 22515 22559
subst 22509 123 17 22087 22560
mp 22506 22507 22561
intro 22562
mp 15323 2427 22563
intro 22564
gen 22565
mp 126 2427 22566
intro 22567
dne 22568
mp 7831 2427 22569
intro 22570
gen 22571
mp 126 2427 22572
intro 22573
dne 22574
intro 22575
intro 22576
gen 22577
gen 22578
gen 22579
mp 136 22505 22580
intro 22581
= 10930 1
spec 116 0 2427
= 10932 1
subst 22585 5 1 2427 10936
mp 22583 22584 22586
intro 22587
intro 22588
gen 22589
gen 22590
mp 121 22582 22591
intro 22592
= 10957 203
spec 110 51 2427
= 1 6
subst 22596 203 226 10975 21837
subst 10961 226 203 22597 10959
mp 22594 22595 22598
intro 22599
gen 22600
mp 113 22593 22601
intro 22602
spec 105 1 2427
mp 3 22604 20643
intro 22605
gen 22606
mp 108 22603 22607
intro 22608
= 4563 1
spec 100 0 2427
mp 22610 22611 10965
intro 22612
gen 22613
mp 103 22609 22614
intro 22615
* 1 0
= 22617 0
spec 95 0 2427
mul0 1
law 22620
mp 22618 22619 22621
intro 22622
gen 22623
mp 98 22616 22624
intro 22625
spec 90 51 2427
mp 53 22627 8430
intro 22628
gen 22629
mp 93 22626 22630
intro 22631
* 69 203
* 5 203
* 17 22634
= 22633 22635
imp 84 22636
all 22637
* 59 0
* 5 22617
= 22639 22640
ind 84
* 69 0
= 22643 1
= 17721 70
= 1 17717
refl 22617
law 22647
subst 22646 22617 0 22621 22648
refl 17717
law 22650
subst 22645 0 22617 22649 22651
= 1 17721
subst 22653 17717 0 17726 22651
subst 4881 17717 22640 22652 22654
mul0 59
law 22656
subst 22644 0 22640 22655 22657
mp 22641 22642 22658
* 393 6
= 22660 1
+ 82 69
* 393 5
+ 22663 393
= 22664 1
+ 83 69
+ 11650 393
= 22667 1
+ 59 5
* 17 22669
+ 69 17
* 122 22671
= 22672 282
* 17 6
= 1 22674
mulS 5 1
law 22676
refl 22634
law 22678
subst 22675 22634 22669 22677 22679
refl 22670
law 22681
subst 22673 22669 22634 22680 22682
= 1 22672
* 122 261
+ 11650 282
= 22685 22686
spec 9208 59 9209
spec 22687 5 22688
subst 22684 22670 22666 22689 22682
subst 22668 22670 22635 22683 22690
= 22664 10711
refl 22662
law 22693
subst 22692 82 83 2427 22694
subst 22665 22666 22635 22691 22695
mulS 69 1
law 22697
subst 22661 22662 22635 22696 22698
intro 22699
gen 22700
mp 22638 22659 22701
gen 22702
gen 22703
mp 87 22632 22704
intro 22705
* 607 5
= 22707 1
* 1 18
* 5 607
= 22710 1
+ 10316 64
+ 8986 9010
= 22713 1
+ 70 64
+ 158 9010
= 22716 1929
spec 66 1 2427
spec 65 5 22718
refl 22715
law 22720
subst 22717 64 59 22719 22721
+ 1 9010
= 22713 22723
spec 65 17 22718
refl 22712
law 22726
subst 22724 10316 70 22725 22727
subst 22714 22715 77 22722 22728
* 5 123
+ 8986 59
= 22730 22731
spec 73 17 8422
spec 22732 5 22733
subst 22711 22712 77 22729 22734
* 607 1
* 1 607
= 22736 22737
spec 66 18 2427
spec 22738 1 22739
subst 22708 22709 77 22735 22740
gen 22741
gen 22742
gen 22743
mp 81 22706 22744
intro 22745
* 17 21860
* 17 203
+ 69 22748
= 22747 22749
imp 72 22750
all 22751
* 5 4563
+ 59 17717
= 22753 22754
ind 72
* 17 10930
= 22757 1
= 69 1
+ 59 0
+ 69 0
= 22761 261
refl 22760
law 22763
subst 22762 0 17717 22654 22764
= 1 22761
add0 59
law 22767
subst 22766 22760 59 22768 22764
subst 22759 22760 22754 22765 22769
= 22757 70
refl 22753
law 22772
subst 22771 4563 1 10965 22773
subst 22758 59 22754 22770 22774
mp 22755 22756 22775
* 122 21874
= 22777 1
* 17 9
s 18
* 122 22780
= 22781 1
+ 68 17
* 122 18
+ 22784 122
= 22785 1
+ 71 17
+ 393 158
+ 22788 122
= 22789 1
+ 70 17
+ 69 22791
+ 158 122
+ 393 22793
= 22794 394
* 122 6
= 1 22796
mulS 17 1
law 22798
refl 22748
law 22800
subst 22797 22748 22791 22799 22801
refl 22792
law 22803
subst 22795 22791 22748 22802 22804
+ 22788 1
+ 393 1929
= 22806 22807
+ 4930 1
+ 359 8
= 22809 22810
all 22811
spec 23 69 2427
spec 22812 70 22813
spec 22808 17 22814
subst 22790 22792 22749 22805 22815
= 22785 6789
refl 22783
law 22818
subst 22817 68 71 2427 22819
subst 22786 22787 22749 22816 22820
mulS 17 8
law 22822
subst 22782 22783 22749 22821 22823
= 22777 282
addS 5 1
law 22826
refl 22747
law 22828
subst 22825 21860 9 22827 22829
subst 22778 22779 22749 22824 22830
intro 22831
gen 22832
mp 22752 22776 22833
gen 22834
gen 22835
mp 75 22746 22836
intro 22837
= 22634 13850
imp 65 22839
all 22840
= 22617 48
ind 65
= 17717 1
subst 15715 48 0 15714 15717
subst 22844 0 48 22845 22621
mp 22842 22843 22846
= 22674 1
= 22671 1
+ 64 5
* 6 17
= 1 22851
spec 62 1 2427
spec 61 5 22853
refl 13850
law 22855
subst 22852 13850 22850 22854 22856
= 22671 42
refl 22669
law 22859
subst 22858 59 64 2427 22860
subst 22849 22850 13850 22857 22861
subst 22848 22669 13850 22862 22677
intro 22863
gen 22864
mp 22841 22847 22865
gen 22866
mp 67 22838 22867
intro 22868
* 6 203
+ 22634 203
= 22870 22871
imp 61 22872
all 22873
+ 22617 0
= 21484 22875
ind 61
= 21488 1
= 1 17718
add0 22617
law 22880
refl 22875
law 22882
subst 22879 22875 22617 22881 22883
subst 4881 22617 22875 22884 22649
subst 22878 0 22875 22885 21492
mp 22876 22877 22886
* 178 6
= 22888 1
+ 11186 178
= 22890 1
+ 60 6
+ 69 5
+ 22893 178
= 22894 1
+ 60 5
s 22896
+ 22893 17
s 22898
= 22899 1
+ 22669 1
s 22901
+ 22671 5
s 22903
= 22904 1
+ 22669 203
+ 22671 6
= 22907 21862
refl 22906
law 22909
subst 22908 22669 22634 22680 22910
= 1 22907
addS 22669 1
law 22913
subst 22912 22906 22902 22914 22910
subst 22905 22906 22871 22911 22915
= 22899 203
+ 22893 1
+ 261 5
= 22918 22919
+ 1625 1
+ 394 5
= 22921 22922
all 22923
spec 29 59 2427
spec 22924 1 22925
spec 22920 5 22926
refl 22897
law 22928
subst 22917 22896 22901 22927 22929
subst 22900 22902 22871 22916 22930
addS 60 5
law 22932
subst 22895 22897 22871 22931 22933
= 22890 21866
subst 22935 58 60 2427 21602
subst 22891 22892 22871 22934 22936
mulS 6 1
law 22938
subst 22889 21600 22871 22937 22939
intro 22940
gen 22941
mp 22874 22887 22942
gen 22943
mp 63 22869 22944
intro 22945
* 51 203
= 22947 203
imp 56 22948
all 22949
* 51 0
= 22951 0
ind 56
mul0 51
law 22954
mp 22952 22953 22955
* 51 6
= 22957 1
+ 55 51
+ 1244 51
= 22960 1
+ 55 0
s 22962
+ 1244 0
s 22964
= 22965 1
subst 15867 55 1 2427 15869
= 22965 203
add0 55
law 22969
refl 22963
law 22971
subst 22968 22962 55 22970 22972
subst 22966 15858 203 22967 22973
addS 55 0
law 22975
subst 22961 22963 203 22974 22976
mulS 51 1
law 22978
subst 22958 22959 203 22977 22979
intro 22980
gen 22981
mp 22950 22956 22982
mp 57 22946 22983
intro 22984
= 1881 1
+ 22617 1
+ 17717 5
= 22988 1
= 22988 13
refl 22987
law 22991
subst 22990 22617 0 22621 22992
subst 22989 2 1 20643 22993
mulS 1 0
law 22995
subst 22986 22987 1 22994 22996
gen 22997
mp 54 22985 22998
intro 22999
* 0 203
= 23001 0
imp 49 23002
all 23003
= 889 0
ind 49
mp 23005 23006 16487
* 0 6
= 23008 1
+ 48 0
+ 686 0
= 23011 1
add0 48
law 23013
subst 23012 48 0 2427 23014
mulS 0 1
law 23016
subst 23009 23010 0 23015 23017
intro 23018
gen 23019
mp 23004 23007 23020
mp 50 23000 23021
intro 23022
= 123 25
imp 23024 4928
= 138 8
imp 23026 17803
all 23027
spec 40 17 2427
spec 23028 5 23029
spec 23025 1 23030
= 634 1
spec 14 5 10958
subst 23032 13 8 23033 2427
subst 19133 42 8 23034 18521
mp 36 23031 23035
intro 23036
gen 23037
gen 23038
gen 23039
mp 47 23023 23040
intro 23041
+ 17 203
= 23043 21860
imp 23044 37
imp 38 23045
all 23046
= 10930 4563
imp 23048 114
ind 38
subst 22585 4563 1 10965 2427
subst 376 10930 1 23051 19245
intro 23052
mp 23049 23050 23053
= 21906 9
inj 25 8
law 23056
+ 122 6
= 23058 1
subst 23059 21860 9 22827 2427
= 1 23058
addS 17 1
law 23062
refl 23043
law 23064
subst 23061 23043 21906 23063 23065
subst 21909 23043 9 23060 23066
mp 23055 23057 23067
mp 36 2427 23068
intro 23069
intro 23070
gen 23071
mp 23047 23054 23072
gen 23073
gen 23074
mp 41 23042 23075
intro 23076
+ 122 18
= 23078 1
+ 607 5
= 23080 1
+ 8327 1
= 624 9054
spec 8275 17 8276
spec 23083 1 23084
= 23080 13
refl 19
law 23087
subst 23086 18 8327 18920 23088
subst 23081 23082 31 23085 23089
= 1 23080
+ 607 1
= 23092 9053
spec 9078 5 9079
spec 23093 1 23094
subst 23091 19 20 23095 23088
subst 23079 19 31 23090 23096
gen 23097
gen 23098
gen 23099
mp 35 23077 23100
intro 23101
+ 17 13
+ 145 17
= 1 23104
spec 9078 1 9079
spec 8274 5 23106
refl 26
law 23108
subst 23105 26 23103 23107 23109
= 23078 123
refl 20
law 23112
subst 23111 8 13 8570 23113
subst 23079 23103 26 23110 23114
subst 23081 20 26 23115 23095
gen 23116
gen 23117
gen 23118
mp 30 23102 23119
intro 23120
+ 18 203
+ 17 21860
= 23122 23123
imp 21 23124
all 23125
+ 8 0
+ 5 4563
= 23127 23128
ind 21
+ 18 0
= 23131 1
= 18 25
= 1 10930
refl 4563
law 23135
subst 23134 4563 1 10965 23136
subst 23133 1 4563 23137 19247
add0 8
law 23139
subst 23132 8 23128 23138 23140
mp 23129 23130 23141
+ 607 6
= 23143 1
s 19
s 23080
= 23146 1
s 20
s 23078
= 23149 1
+ 17 9
+ 122 22780
= 23152 123
= 1 21874
subst 23154 21860 9 22827 21883
refl 23151
law 23156
subst 23153 9 21860 23155 23157
= 1 23152
addS 17 8
law 23160
subst 23159 23151 23148 23161 23157
subst 23150 23151 23123 23158 23162
= 23146 203
refl 23145
law 23165
subst 23164 19 20 2427 23166
subst 23147 23148 23123 23163 23167
addS 18 1
law 23169
subst 23144 23145 23123 23168 23170
intro 23171
gen 23172
mp 23126 23142 23173
gen 23174
gen 23175
mp 24 23121 23176
intro 23177
= 21860 10901
imp 14 23179
all 23180
= 4563 2
ind 14
= 1 20020
refl 2
law 23185
subst 23184 2 1 20643 23186
subst 22583 1 2 23187 10965
mp 23182 23183 23188
= 22780 1
s 13
= 1 10904
spec 11 1 2427
spec 10 5 23193
subst 23192 10901 23191 23194 10977
= 22780 203
refl 9
law 23197
subst 23196 8 13 2427 23198
subst 23190 23191 10901 23195 23199
subst 21875 9 10901 23200 22827
intro 23201
gen 23202
mp 23181 23189 23203
gen 23204
mp 16 23178 23205
intro 23206
+ 6 203
s 21860
= 23208 23209
imp 10 23210
all 23211
+ 203 0
= 23213 10962
ind 10
+ 6 0
= 23216 1
subst 21815 1 4563 23137 21837
add0 203
law 23219
subst 23217 203 10962 23218 23220
mp 23214 23215 23221
+ 178 6
= 23223 1
s 7
s 10907
= 23226 1
s 9
s 22780
= 23229 203
refl 23228
law 23231
subst 23230 9 21860 23155 23232
= 23226 203
refl 23225
law 23235
subst 23234 7 9 2427 23236
subst 23227 23228 23209 23233 23237
addS 6 1
law 23239
subst 23224 23225 23209 23238 23240
intro 23241
gen 23242
mp 23212 23222 23243
gen 23244
mp 12 23207 23245
intro 23246
+ 0 203
= 23248 203
imp 3 23249
all 23250
= 16482 0
ind 3
mp 23252 23253 16484
+ 0 6
= 23255 1
s 2
s 20020
= 23258 203
refl 23257
law 23260
subst 23259 2 1 2427 23261
addS 0 1
law 23263
subst 23256 23257 203 23262 23264
intro 23265
gen 23266
mp 23251 23254 23267
mp 4 23247 23268"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n0 = (Nat.succ n3)) → ((((∀ n7 : Nat, (((n0 * n7) = n1) → False)) → False) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((((n0 = 0) → (n11 = (n1 * (Nat.succ n9)))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((n0 * n12) + n11) = (n1 * (Nat.succ n9))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n11) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((∀ n11 : Nat, (((((((n0 = 0) → (n11 = (n1 * (Nat.succ n9)))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((n0 * n12) + n11) = (n1 * (Nat.succ n9))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n11) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False))))))))))))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ (Nat.succ 0)))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n7) = n0))))) → ((n0 = (Nat.succ n3)) → (((∃ n7 : Nat, ((n0 * n7) = n1)) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n11 : Nat, ((((n0 = 0) → (n11 = (n1 * (Nat.succ n9)))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n0)) ∧ (∃ n12 : Nat, (((n0 * n12) + n11) = (n1 * (Nat.succ n9))))))) ∧ (∃ n12 : Nat, (((Nat.succ n2) + n12) = n11)))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∃ n11 : Nat, ((((n0 = 0) → (n11 = (n1 * (Nat.succ n9)))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n0)) ∧ (∃ n12 : Nat, (((n0 * n12) + n11) = (n1 * (Nat.succ n9))))))) ∧ (∃ n12 : Nat, (((Nat.succ n2) + n12) = n11)))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = (n6 + (n0 * n8)))))))))))))))))))))) :=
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
