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
all 322"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
= 542 0
* 394 183
= 1 789
imp 788 790
= 246 549
imp 792 89
all 793
imp 794 89
= 7 549
imp 796 89
all 797
imp 798 89
* 549 1
+ 800 5
* 542 313
= 801 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 795 809
imp 810 89
imp 791 811
imp 812 89
= 8 394
imp 814 89
all 815
imp 816 89
= 1 6
imp 817 818
+ 593 1
= 820 5
imp 821 89
all 822
imp 823 89
+ 1 6
= 825 542
imp 824 826
imp 827 89
imp 819 828
imp 829 89
imp 830 89
imp 813 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 409 839
all 840
= 720 0
* 549 183
= 1 843
imp 842 844
= 246 753
imp 846 89
all 847
imp 848 89
= 7 753
imp 850 89
all 851
imp 852 89
* 753 1
+ 854 5
* 720 313
= 855 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 853 861
imp 862 89
imp 849 863
imp 864 89
imp 845 865
imp 866 89
= 8 549
imp 868 89
all 869
imp 870 89
imp 871 818
s 549
+ 873 1
= 874 5
imp 875 89
all 876
imp 877 89
= 825 720
imp 878 879
imp 880 89
imp 872 881
imp 882 89
imp 883 89
imp 867 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 355 889
imp 541 890
all 891
all 892
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 841 899
all 900
all 901
all 902
all 903
+ 69 1
= 905 127
imp 906 89
imp 453 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 259 915
all 916
all 917
= 17 0
= 1 127
imp 919 920
+ 268 5
= 922 142
imp 923 89
all 924
imp 925 89
imp 926 89
imp 453 927
imp 928 89
imp 523 929
imp 930 89
imp 921 931
imp 932 89
imp 909 933
all 934
all 935
all 936
all 937
= 5 0
= 1 17
imp 939 940
+ 70 5
= 942 127
imp 943 89
all 944
imp 945 89
imp 946 89
imp 409 947
imp 948 89
imp 255 949
imp 950 89
imp 941 951
imp 952 89
imp 953 89
all 954
imp 955 89
all 956
all 957
s 51
+ 959 1
= 960 5
imp 961 89
all 962
imp 963 89
= 1 51
imp 965 89
= 1 5
imp 966 967
imp 298 968
all 969
imp 970 89
imp 964 971
imp 972 89
imp 973 259
all 974
= 70 5
imp 976 89
all 977
imp 978 89
imp 207 123
imp 979 980
all 981
all 982
imp 231 89
all 984
imp 985 89
imp 986 206
all 987
imp 298 298
imp 102 989
all 990
imp 991 89
imp 92 992
imp 993 89
imp 994 89
imp 102 995
imp 996 89
all 997
imp 446 298
imp 527 999
all 1000
imp 1001 89
imp 298 1002
imp 1003 89
imp 1004 89
imp 446 1005
imp 1006 89
imp 527 298
imp 446 1008
all 1009
imp 1010 89
imp 446 1011
imp 1012 89
imp 1013 89
imp 298 1014
imp 1015 89
imp 1007 1016
all 1017
all 1018
all 1019
= 268 18
imp 1021 89
all 1022
imp 1023 89
= 268 5
imp 1025 89
all 1026
imp 1027 89
imp 1024 1028
imp 272 1029
all 1030
all 1031
all 1032
imp 1024 272
imp 1028 1034
all 1035
all 1036
all 1037
+ 17 163
+ 0 268
= 1039 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 979
all 1048
all 1049
* 394 5
+ 142 1051
* 394 1
+ 127 1053
= 1052 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
+ 127 1051
+ 17 1053
= 1062 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 1052 1063
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1070 1077
imp 1061 1078
all 1079
all 1080
all 1081
all 1082
* 142 5
+ 127 1084
* 142 1
+ 17 1086
= 1085 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 17 1084
+ 127 1086
= 1095 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1094 1103
all 1104
all 1105
all 1106
= 1086 127
imp 1108 89
all 1109
imp 1110 89
imp 1094 1070
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
imp 979 1047
all 1118
all 1119
imp 398 298
imp 527 1121
all 1122
imp 1123 89
imp 527 1124
imp 1125 89
imp 1126 89
imp 446 1127
imp 1128 89
imp 446 1121
all 1130
imp 1131 89
imp 527 1132
imp 1133 89
imp 1134 89
imp 298 1135
imp 1136 89
imp 1129 1137
imp 1061 1138
all 1139
all 1140
all 1141
all 1142
imp 919 939
= 7 142
imp 1145 89
all 1146
imp 1147 89
+ 378 1
= 1149 142
imp 1150 89
imp 1148 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 523 1156
imp 1157 89
imp 1144 1158
imp 1159 89
imp 909 1160
all 1161
all 1162
all 1163
all 1164
imp 939 206
imp 255 912
imp 1167 89
imp 1166 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
all 1173
all 1174
= 695 394
imp 1176 89
all 1177
imp 1178 89
* 142 127
+ 1180 17
= 1181 394
imp 1182 89
imp 1179 1183
imp 1184 89
= 7 394
imp 1186 89
all 1187
imp 1188 89
+ 1084 1
= 1190 394
imp 1191 89
imp 1189 1192
imp 1193 89
= 127 5
= 17 1
imp 1196 89
imp 1195 1197
imp 1198 89
imp 1194 1199
imp 1185 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
imp 933 909
imp 1160 1208
imp 523 1209
all 1210
all 1211
all 1212
all 1213
imp 933 906
imp 1160 1215
all 1216
all 1217
all 1218
all 1219
+ 142 268
= 1039 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 953 1228
all 1229
all 1230
all 1231
= 127 0
= 5 17
imp 1233 1234
= 184 142
imp 1236 89
all 1237
imp 1238 89
+ 1086 17
= 1240 127
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 389 1247
imp 1248 89
imp 1235 1249
imp 1250 89
imp 398 1008
all 1252
imp 1253 89
imp 446 1254
imp 1255 89
imp 1256 89
imp 527 1257
imp 1258 89
imp 1137 1259
imp 1251 1260
all 1261
all 1262
all 1263
all 1264
imp 1007 89
all 1266
imp 1267 89
imp 405 1268
all 1269
all 1270
all 1271
all 1268
all 1273
imp 979 1028
imp 272 1275
all 1276
all 1277
all 1278
* 378 1
= 1280 163
imp 1281 89
all 1282
imp 1283 89
imp 979 1284
all 1285
all 1286
all 1287
imp 919 89
imp 1284 979
imp 1289 1290
all 1291
all 1292
all 1293
= 268 394
imp 1295 89
all 1296
imp 1297 89
= 268 142
imp 1299 89
all 1300
imp 1301 89
= 59 542
imp 1303 89
all 1304
imp 1305 89
imp 398 527
imp 1306 1307
all 1308
imp 1309 89
imp 1302 1310
imp 1311 89
imp 1312 89
imp 1298 1313
imp 1314 89
* 17 394
= 59 1316
imp 1317 89
all 1318
imp 1319 89
* 17 142
= 59 1321
imp 1322 89
all 1323
imp 1324 89
* 17 127
= 59 1326
imp 1327 89
all 1328
imp 1329 89
imp 1325 1330
imp 1320 1331
imp 1315 1332
all 1333
all 1334
all 1335
all 1336
all 1337
imp 119 979
all 1339
all 1340
imp 298 965
imp 446 1342
all 1343
= 55 17
imp 1345 89
all 1346
imp 1347 89
= 59 51
imp 1349 89
all 1350
imp 1351 89
imp 298 1352
imp 446 1353
all 1354
imp 1355 89
imp 97 1356
imp 1357 89
imp 1358 89
imp 1348 1359
imp 1360 89
imp 1344 1361
all 1362
all 1363
imp 446 965
imp 298 1365
all 1366
= 59 378
imp 1368 89
all 1369
imp 1370 89
imp 1371 446
imp 446 1371
imp 1373 89
imp 1372 1374
imp 1375 89
imp 1367 1376
all 1377
all 1378
all 1379
imp 527 965
imp 298 1381
all 1382
imp 1371 298
imp 298 1371
imp 1385 89
imp 1384 1386
imp 1387 89
imp 1383 1388
all 1389
all 1390
all 1391
= 960 394
imp 1393 89
all 1394
imp 1395 89
= 1 394
imp 966 1397
imp 1306 1398
all 1399
imp 1400 89
imp 1396 1401
imp 1402 89
+ 17 17
s 1404
= 142 1405
= 1053 142
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
= 142 0
* 127 6
= 1 1413
imp 1412 1414
= 246 394
imp 1416 89
all 1417
imp 1418 89
+ 1053 5
* 142 183
= 1420 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1189 1426
imp 1427 89
imp 1419 1428
imp 1429 89
imp 1415 1430
imp 1431 89
imp 1432 207
imp 770 1433
imp 1411 1434
imp 1406 1435
imp 1403 1436
all 1437
all 1438
all 1439
all 1440
all 1441
= 960 142
imp 1443 89
all 1444
imp 1445 89
= 1 142
imp 966 1447
imp 398 1448
all 1449
imp 1450 89
imp 1446 1451
imp 1452 89
+ 5 5
s 1454
= 127 1455
imp 1111 89
= 394 0
= 1 1421
imp 1458 1459
= 246 542
imp 1461 89
all 1462
imp 1463 89
= 7 542
imp 1465 89
all 1466
imp 1467 89
* 542 1
+ 1469 5
* 394 313
= 1470 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1468 1476
imp 1477 89
imp 1464 1478
imp 1479 89
imp 1460 1480
imp 1481 89
imp 393 818
= 592 5
imp 1484 89
all 1485
imp 1486 89
= 825 394
imp 1487 1488
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1482 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 409 1501
imp 1457 1502
imp 1456 1503
imp 1453 1504
all 1505
all 1506
all 1507
all 1508
imp 1498 453
imp 770 1510
imp 1411 1511
imp 1406 1512
imp 1403 1513
all 1514
all 1515
all 1516
all 1517
all 1518
+ 17 142
+ 1520 1051
+ 17 127
+ 1522 1053
= 1521 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 1061
all 1531
all 1532
all 1533
all 1534
imp 1061 1530
all 1536
all 1537
all 1538
all 1539
+ 127 17
+ 1541 1086
= 1085 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 1028
imp 1028 1549
imp 1551 89
imp 1550 1552
imp 1553 89
all 1554
all 1555
all 1556
+ 1522 1
= 1558 5
imp 1559 89
all 1560
imp 1561 89
imp 201 1562
imp 1094 1563
all 1564
all 1565
all 1566
+ 5 127
= 184 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 123
imp 1094 1573
all 1574
all 1575
all 1576
imp 453 119
imp 770 1578
imp 1094 1579
all 1580
all 1581
all 1582
= 1086 5
imp 1584 89
all 1585
imp 1586 89
imp 1061 1587
imp 1587 1061
imp 1589 89
imp 1588 1590
imp 1591 89
imp 120 1592
all 1593
all 1594
all 1595
all 1596
* 127 394
* 542 5
+ 1598 1599
* 127 142
+ 1601 1469
= 1600 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
= 1469 163
imp 1610 89
all 1611
imp 1612 89
imp 1613 979
all 1614
+ 394 69
+ 142 70
= 1616 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1615 1624
imp 1609 1625
all 1626
all 1627
all 1628
all 1629
all 1630
imp 398 1342
all 1632
+ 1321 1051
+ 1326 1053
= 1634 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 1061
imp 1633 1643
all 1644
all 1645
all 1646
all 1647
+ 17 268
= 1039 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
all 1656
all 1657
* 0 5
+ 127 1659
+ 17 48
= 1660 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 119
imp 119 1668
imp 1670 89
imp 1669 1671
imp 1672 89
all 1673
all 1674
= 5 127
imp 1412 1676
+ 1053 17
= 1678 142
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 541 1683
imp 1684 89
imp 1419 1685
imp 1686 89
imp 1677 1687
imp 1688 89
imp 1412 940
= 1420 127
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1189 1695
imp 1696 89
imp 1419 1697
imp 1698 89
imp 1690 1699
imp 1700 89
+ 394 1599
+ 142 1469
= 1702 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 119
imp 119 1710
imp 1712 89
imp 1711 1713
imp 1714 89
imp 1701 1715
imp 1689 1716
all 1717
all 1718
all 1719
all 1720
all 1721
+ 148 1051
+ 1541 1053
= 1723 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1061 1731
all 1732
all 1733
all 1734
all 1735
+ 127 1599
+ 17 1469
= 1737 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
+ 394 127
+ 1746 1599
+ 148 1469
= 1747 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1745 1755
imp 1710 1756
all 1757
all 1758
all 1759
all 1760
all 1761
+ 17 69
+ 0 70
= 1763 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
all 1771
= 960 542
imp 1773 89
all 1774
imp 1775 89
= 59 549
imp 1777 89
all 1778
imp 1779 89
= 1 542
imp 966 1781
imp 1780 1782
all 1783
imp 1784 89
imp 1776 1785
imp 1786 89
+ 127 127
s 1788
= 394 1789
= 1469 394
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
= 695 142
imp 1796 89
all 1797
imp 1798 89
= 1 1471
imp 788 1800
* 542 591
= 801 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 799 1807
imp 1808 89
imp 795 1809
imp 1810 89
imp 1801 1811
imp 1812 89
imp 1813 831
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 836 37
imp 1818 1819
imp 1239 1820
imp 1799 1821
imp 1795 1822
imp 1790 1823
imp 1787 1824
all 1825
all 1826
all 1827
all 1828
all 1829
all 1830
= 960 127
imp 1832 89
all 1833
imp 1834 89
imp 966 920
imp 527 1836
all 1837
imp 1838 89
imp 1835 1839
imp 1840 89
+ 1 1
s 1842
= 17 1843
imp 272 89
= 549 0
* 542 183
= 1 1847
imp 1846 1848
= 246 720
imp 1850 89
all 1851
imp 1852 89
= 7 720
imp 1854 89
all 1855
imp 1856 89
* 720 1
+ 1858 5
* 549 313
= 1859 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1857 1865
imp 1866 89
imp 1853 1867
imp 1868 89
imp 1849 1869
imp 1870 89
= 8 542
imp 1872 89
all 1873
imp 1874 89
imp 1875 818
s 542
+ 1877 1
= 1878 5
imp 1879 89
all 1880
imp 1881 89
= 825 549
imp 1882 1883
imp 1884 89
imp 1876 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 355 1893
imp 541 1894
all 1895
all 1896
imp 355 1189
imp 541 1898
all 1899
all 1900
= 695 542
imp 1902 89
all 1903
imp 1904 89
imp 777 37
imp 654 1906
imp 713 1907
imp 1905 1908
all 1909
all 1910
all 1911
imp 1912 89
imp 1901 1913
imp 1914 89
imp 1915 89
imp 1897 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1845 1924
imp 1844 1925
imp 1841 1926
all 1927
all 1928
all 1929
= 7 414
imp 1931 89
all 1932
imp 1933 89
* 1 414
+ 1935 5
= 542 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 210
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 409 1951
all 1952
* 313 549
s 1954
= 7 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 5
= 720 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
imp 1968 210
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 355 1973
imp 541 1974
all 1975
all 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1953 1983
all 1984
all 1985
all 1986
all 1983
all 1988
all 1989
* 51 5
s 1991
= 960 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 51
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
= 184 0
imp 2006 89
all 2007
imp 2008 89
* 183 5
s 2010
+ 2011 1
s 183
* 2013 127
s 2014
= 2012 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 2010
= 142 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 355 2028
imp 2009 2029
all 2030
all 2031
imp 2005 89
imp 2032 2033
imp 2034 89
imp 2035 89
imp 2005 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 713 2029
all 2045
all 2046
imp 709 89
imp 2047 2048
imp 2049 89
imp 2050 89
imp 2005 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 184 1877
imp 2060 89
all 2061
imp 2062 89
imp 2063 2029
all 2064
all 2065
* 591 127
s 2067
+ 2068 1
s 591
* 2070 5
s 2071
= 2069 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 2067
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2066 2086
imp 2087 89
imp 2088 89
imp 2005 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2059 2097
all 2098
all 2099
imp 2059 89
all 2101
imp 2102 89
all 2103
= 7 0
imp 2105 89
all 2106
imp 2107 89
* 313 542
s 2109
= 7 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 5
= 549 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
+ 437 1
s 313
* 2125 142
s 2126
= 2124 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 69
= 394 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
imp 2140 89
imp 2123 2141
imp 2142 89
imp 2143 89
imp 499 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2108 2152
all 2153
imp 2154 89
imp 2005 2155
imp 2156 89
imp 2157 89
imp 2005 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
all 2166
all 2167
* 593 5
s 2169
= 592 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 142
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
* 313 753
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
v n10
* 1 2185
+ 2191 5
= 2190 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2189 2197
imp 2198 89
imp 2199 2141
imp 2200 89
imp 2201 89
imp 499 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 1468 2210
all 2211
imp 2212 89
imp 2183 2213
imp 2214 89
imp 2215 89
imp 2005 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
s 1180
+ 2225 1
s 593
* 2227 5
s 2228
= 2226 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 1180
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 1877
imp 2243 89
all 2244
imp 2245 89
imp 2246 2210
all 2247
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2005 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 654 2260
imp 2224 2261
all 2262
all 2263
all 2264
all 2265
all 2266
* 313 720
s 2268
= 7 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 5
= 753 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2282 2141
imp 2283 89
imp 2284 89
imp 499 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 1189 2293
all 2294
imp 2295 89
imp 709 2296
imp 2297 89
imp 2298 89
imp 2005 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
all 2310
all 2311
all 2312
= 48 5
imp 2314 89
all 2315
imp 2316 89
imp 2317 206
all 2318
imp 298 119
imp 979 2320
all 2321
all 2322
imp 1352 965
all 2324
imp 1352 89
imp 973 2326
all 2327
= 695 1992
imp 2329 89
all 2330
imp 2331 89
+ 1997 127
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 2340 89
imp 2032 2341
imp 2342 89
imp 2343 89
imp 2005 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 965
all 2353
= 695 2072
imp 2355 89
all 2356
imp 2357 89
+ 2077 127
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 89
imp 2066 2367
imp 2368 89
imp 2369 89
imp 2005 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
= 184 549
imp 2379 89
all 2380
imp 2381 89
imp 2382 2029
all 2383
all 2384
= 695 2170
imp 2386 89
all 2387
imp 2388 89
+ 2175 127
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 2397 89
imp 2385 2398
imp 2399 89
imp 2400 89
imp 2005 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
* 183 1
= 5 2410
imp 2411 89
imp 2409 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2378 2417
all 2418
all 2419
imp 1028 132
imp 2059 2421
all 2422
all 2423
imp 973 2424
all 2425
= 960 17
imp 2427 89
all 2428
imp 2429 89
imp 966 940
imp 446 2431
all 2432
imp 2433 89
imp 2430 2434
imp 2435 89
imp 527 1342
all 2437
imp 2059 2438
all 2439
imp 409 2440
imp 2436 2441
all 2442
all 2443
imp 2183 89
imp 2385 2445
imp 2446 89
imp 2447 89
imp 2005 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2409 119
imp 2456 2457
all 2458
all 2459
all 2460
imp 818 89
all 2462
imp 2463 89
imp 409 2464
all 2465
imp 355 818
imp 541 2467
all 2468
all 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2466 2476
all 2477
all 2476
imp 1968 2141
imp 2480 89
imp 2481 89
imp 499 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2108 2490
all 2491
imp 2492 89
imp 2340 2493
imp 2494 89
imp 2495 89
imp 2005 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 965
all 2505
all 2506
all 2507
= 7 593
imp 2509 89
all 2510
imp 2511 89
imp 2512 2293
all 2513
imp 2514 89
imp 2366 2515
imp 2516 89
imp 2517 89
imp 2005 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
* 1877 5
s 2527
= 592 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 142
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
* 313 2190
s 2542
= 7 2543
imp 2544 89
all 2545
imp 2546 89
v n11
* 1 2543
+ 2549 5
= 2548 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2547 2555
imp 2556 89
imp 2557 2141
imp 2558 89
imp 2559 89
imp 499 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 799 2568
all 2569
imp 2570 89
imp 2541 2571
imp 2572 89
imp 2573 89
imp 2005 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
* 591 394
s 2583
= 7 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 5
= 542 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
= 17 59
imp 2598 89
imp 2597 2599
imp 2600 89
imp 2601 89
imp 2582 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2526 2610
all 2611
all 2612
all 2613
all 2614
imp 1179 940
+ 394 1
= 2617 127
imp 2618 89
all 2619
imp 2620 89
= 1 183
imp 2621 2622
imp 2623 89
imp 2616 2624
imp 2625 89
* 6 542
s 2627
= 184 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 17
= 549 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 89
imp 2626 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 409 2650
all 2651
= 695 549
imp 2653 89
all 2654
imp 2655 89
imp 2656 940
+ 549 1
= 2658 127
imp 2659 89
all 2660
imp 2661 89
imp 2662 2622
imp 2663 89
imp 2657 2664
imp 2665 89
* 6 720
s 2667
= 184 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 17
= 753 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
imp 2681 89
imp 2666 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 355 2687
imp 541 2688
all 2689
all 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2652 2697
all 2698
all 2699
all 2700
all 2701
imp 201 89
imp 2703 219
all 2704
all 2705
imp 770 967
imp 132 818
imp 2708 89
imp 2707 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
all 2714
all 2715
imp 1799 1234
= 5 183
imp 147 2718
imp 2719 89
imp 2717 2720
imp 2721 89
imp 1799 940
imp 147 2622
imp 2724 89
imp 2723 2725
imp 2726 89
imp 2727 119
imp 2722 2728
all 2729
all 2730
all 2731
all 2732
imp 2656 1234
imp 2662 2718
imp 2735 89
imp 2734 2736
imp 2737 89
imp 654 762
imp 2738 2739
imp 1905 2740
all 2741
all 2742
all 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
all 2750
all 2751
all 2752
all 2753
= 592 549
imp 2755 89
all 2756
imp 2757 89
imp 2758 1676
= 2658 142
imp 2760 89
all 2761
imp 2762 89
= 5 313
imp 2763 2764
imp 2765 89
imp 2759 2766
imp 2767 89
imp 1905 940
+ 542 1
= 2770 127
imp 2771 89
all 2772
imp 2773 89
imp 2774 2622
imp 2775 89
imp 2769 2776
imp 2777 89
imp 2778 89
imp 762 2779
imp 2780 89
imp 2781 89
imp 2768 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 409 2793
all 2794
= 592 753
imp 2796 89
all 2797
imp 2798 89
imp 2799 1676
+ 753 1
= 2801 142
imp 2802 89
all 2803
imp 2804 89
imp 2805 2764
imp 2806 89
imp 2800 2807
imp 2808 89
* 183 2190
s 2810
= 7 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 5
= 2548 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
= 695 720
imp 2825 89
all 2826
imp 2827 89
imp 2828 940
+ 720 1
= 2830 127
imp 2831 89
all 2832
imp 2833 89
imp 2834 2622
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
imp 2824 2839
imp 2840 89
imp 2841 89
imp 2809 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 355 2850
imp 541 2851
all 2852
all 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2795 2860
all 2861
all 2862
all 2863
all 2864
all 2865
imp 967 89
imp 136 209
imp 2868 89
imp 1578 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2867 2874
all 2875
all 2876
imp 940 89
imp 2711 2878
all 2879
all 2880
all 2881
= 695 5
imp 2883 89
all 2884
imp 2885 89
imp 2886 188
imp 188 2886
imp 2888 89
imp 2887 2889
imp 2890 89
imp 2722 2891
imp 665 2892
all 2893
all 2894
all 2895
all 2896
imp 1799 2718
= 17 127
imp 2899 939
= 592 127
imp 2901 89
all 2902
imp 2903 89
imp 2904 1234
imp 2905 89
imp 2900 2906
imp 2907 89
imp 2908 89
imp 2898 2909
imp 2910 89
imp 1799 2622
imp 2899 206
imp 2904 940
imp 2914 89
imp 2913 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 2920 119
imp 2911 2921
all 2922
all 2923
all 2924
all 2925
= 6 208
imp 453 2927
= 6 0
imp 940 2929
= 6 1
imp 2886 2931
imp 2932 89
imp 2930 2933
imp 2934 89
imp 2935 89
imp 2928 2936
imp 2937 89
imp 2711 2938
all 2939
all 2940
all 2941
imp 1239 967
= 143 17
imp 2944 89
all 2945
imp 2946 89
imp 2947 818
imp 2948 89
imp 2943 2949
imp 2950 89
imp 2951 37
imp 2727 2952
all 2953
all 2954
all 2955
all 2956
* 591 720
s 2958
= 695 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 127
= 753 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
= 592 542
imp 2973 89
all 2974
imp 2975 89
imp 2976 1676
= 2770 142
imp 2978 89
all 2979
imp 2980 89
imp 2981 2764
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2824 2626
imp 2985 2986
imp 2972 2987
imp 2758 2988
all 2989
all 2990
all 2991
all 2992
= 184 593
imp 2994 89
all 2995
imp 2996 89
imp 762 2512
imp 2997 2998
all 2999
all 3000
= 695 1877
imp 3002 89
all 3003
imp 3004 89
* 183 753
s 3006
= 7 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 5
= 2190 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 3020 37
imp 2199 3021
imp 2063 3022
imp 3005 3023
all 3024
all 3025
all 3026
imp 3027 89
imp 3001 3028
imp 3029 89
imp 558 1189
imp 541 3031
all 3032
all 3033
imp 729 37
imp 1968 3035
imp 713 3036
imp 1905 3037
all 3038
all 3039
all 3040
imp 3041 89
imp 3034 3042
imp 3043 89
imp 3030 3044
imp 2993 3045
imp 294 3046
imp 405 3047
all 3048
all 3049
all 3050
all 3051
all 3052
all 3053
all 3054
imp 558 2512
imp 2997 3056
all 3057
all 3058
imp 2063 3036
imp 3005 3060
all 3061
all 3062
all 3063
imp 3064 89
imp 3059 3065
imp 3066 89
imp 355 799
imp 2382 3068
all 3069
all 3070
= 184 720
imp 3072 89
all 3073
imp 3074 89
imp 3075 1907
imp 2828 3076
all 3077
all 3078
all 3079
imp 3080 89
imp 3071 3081
imp 3082 89
* 591 542
s 3084
= 695 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 127
= 549 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
= 695 2584
imp 3099 89
all 3100
imp 3101 89
+ 2589 127
= 542 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
= 592 720
imp 3111 89
all 3112
imp 3113 89
imp 3114 1676
= 2830 142
imp 3116 89
all 3117
imp 3118 89
imp 3119 2764
imp 3120 89
imp 3115 3121
imp 3122 89
imp 2824 2666
imp 3123 3124
imp 3110 3125
imp 2799 3126
all 3127
all 3128
all 3129
all 3130
imp 3131 89
imp 3098 3132
imp 3133 89
imp 3134 89
imp 3083 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3067 3143
imp 777 3144
imp 294 3145
imp 405 3146
all 3147
all 3148
all 3149
all 3150
all 3151
= 184 753
imp 3153 89
all 3154
imp 3155 89
= 7 411
imp 3157 89
all 3158
imp 3159 89
* 1 411
+ 3161 5
= 542 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 729
imp 3156 3170
all 3171
all 3172
s 753
* 3174 5
s 3175
= 592 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 142
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
= 7 2190
imp 3190 89
all 3191
imp 3192 89
imp 3193 2568
all 3194
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 2005 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 695 3176
imp 3208 89
all 3209
imp 3210 89
+ 3181 127
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3193 2293
all 3220
imp 3221 89
imp 3219 3222
imp 3223 89
imp 3224 89
imp 2005 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 119
imp 3207 3234
imp 3173 3235
all 3236
all 3237
all 3238
all 3239
all 3240
all 3241
all 3242
= 143 753
imp 3244 89
all 3245
imp 3246 89
* 591 549
s 3248
= 695 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 127
= 720 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
v n12
= 695 3263
imp 3264 89
all 3265
imp 3266 89
imp 2282 2824
imp 2738 3268
imp 3267 3269
all 3270
all 3271
all 3272
s 2548
s 3274
* 3275 5
s 3276
= 592 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 142
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
s 3263
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 313 3263
s 3296
= 7 3297
imp 3298 89
all 3299
imp 3300 89
v n13
* 1 3297
+ 3303 5
= 3302 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3301 3309
imp 3310 89
imp 3311 2141
imp 3312 89
imp 3313 89
imp 499 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3295 3322
all 3323
imp 3324 89
imp 3290 3325
imp 3326 89
imp 3327 89
imp 2005 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 3274 5
s 3337
= 695 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 127
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
= 7 3263
imp 3352 89
all 3353
imp 3354 89
imp 3355 2568
all 3356
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 2005 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
= 5 70
imp 3369 3370
imp 3336 3371
imp 3273 3372
imp 3262 3373
imp 3247 3374
all 3375
all 3376
all 3377
all 3378
all 3379
all 3380
all 3381
all 3382
all 3383
v n14
* 183 3385
s 3386
= 7 3387
imp 3388 89
all 3389
imp 3390 89
v n15
* 1 3387
+ 3393 5
= 3392 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3391 3399
imp 3400 89
imp 2282 3401
imp 2722 3402
imp 1179 3403
all 3404
all 3405
all 3406
* 183 2548
s 3408
= 7 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 5
= 3263 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
imp 3422 2626
imp 2985 3423
imp 3262 3424
imp 2976 3425
all 3426
all 3427
all 3428
all 3429
imp 3169 1148
imp 1239 3431
all 3432
all 3433
imp 558 37
imp 2123 3435
imp 541 3436
imp 1179 3437
all 3438
all 3439
all 3440
imp 3441 89
imp 3434 3442
imp 3443 89
= 695 593
imp 3445 89
all 3446
imp 3447 89
= 184 2543
imp 3449 89
all 3450
imp 3451 89
+ 2549 17
= 2548 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3311 3401
imp 3460 3461
imp 3448 3462
all 3463
all 3464
all 3465
= 184 2110
imp 3467 89
all 3468
imp 3469 89
+ 2115 17
= 549 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3311 762
imp 3478 3479
imp 1179 3480
all 3481
all 3482
all 3483
imp 3466 3484
imp 3444 3485
imp 3430 3486
imp 3407 3487
all 3488
all 3489
all 3490
all 3491
all 3492
all 3493
all 3494
all 3495
all 3496
all 3497
all 3498
all 3499
= 184 2548
imp 3501 89
all 3502
imp 3503 89
= 7 2548
imp 3505 89
all 3506
imp 3507 89
imp 3169 3508
imp 3504 3509
all 3510
all 3511
= 184 3263
imp 3513 89
all 3514
imp 3515 89
imp 3516 3436
imp 3267 3517
all 3518
all 3519
all 3520
imp 3521 89
imp 3512 3522
imp 3523 89
imp 3478 3268
imp 3267 3525
all 3526
all 3527
all 3528
= 592 3338
imp 3530 89
all 3531
imp 3532 89
+ 3343 142
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3355 3322
all 3542
imp 3543 89
imp 3541 3544
imp 3545 89
imp 3546 89
imp 2005 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3369 119
imp 3555 3556
imp 3529 3557
imp 3524 3558
all 3559
all 3560
all 3561
all 3562
all 3563
all 3564
all 3565
all 3566
all 3567
imp 762 453
imp 770 3569
all 3570
all 3571
imp 1239 3022
imp 1799 3573
all 3574
all 3575
all 3576
imp 3577 89
imp 3572 3578
imp 3579 89
imp 2199 210
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 558 3585
imp 770 3586
all 3587
all 3588
imp 777 818
imp 770 3590
all 3591
all 3592
= 184 2185
imp 3594 89
all 3595
imp 3596 89
+ 2191 17
= 2190 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 1968 3169
imp 3605 3606
imp 1799 3607
all 3608
all 3609
all 3610
imp 3593 3611
imp 3589 3612
imp 3580 3613
all 3614
all 3615
all 3616
all 3617
all 3618
all 3619
all 3620
imp 1189 2210
all 3622
imp 3623 89
imp 709 3624
imp 3625 89
imp 3626 89
imp 2005 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 2059
imp 405 3636
all 3637
all 3638
imp 3593 3639
all 3640
all 3641
all 3642
imp 729 1148
imp 1239 3644
all 3645
all 3646
imp 762 37
imp 2282 3648
imp 541 3649
imp 1179 3650
all 3651
all 3652
all 3653
imp 3654 89
imp 3647 3655
imp 3656 89
imp 2282 210
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3169 3662
imp 1239 3663
all 3664
all 3665
imp 2307 2059
imp 3666 3667
imp 3657 3668
all 3669
all 3670
all 3671
all 3672
all 3673
all 3674
* 5 542
s 3676
+ 3677 1
= 3678 2015
imp 3679 89
all 3680
imp 3681 89
+ 2020 3676
= 142 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 355 3690
imp 2009 3691
all 3692
all 3693
imp 3694 2341
imp 3695 89
imp 3696 89
imp 2005 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 965
all 3706
all 3707
= 246 1992
imp 3709 89
all 3710
imp 3711 89
+ 1997 0
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 878 89
imp 867 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
s 6
+ 3727 1
= 3728 2015
imp 3729 89
all 3730
imp 3731 89
+ 2020 6
= 142 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3726 3740
imp 3726 89
= 7 2015
imp 3743 89
all 3744
imp 3745 89
+ 2020 5
= 142 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3742 3754
imp 3755 89
imp 3741 3756
imp 3757 89
imp 355 3758
imp 2009 3759
all 3760
all 3761
imp 3762 2341
imp 3763 89
imp 3764 89
imp 3720 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 206
all 3774
all 3775
all 3776
all 3777
* 5 394
s 3779
+ 3780 1
= 3781 2015
imp 3782 89
all 3783
imp 3784 89
+ 2020 3779
= 142 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
imp 355 3793
imp 2009 3794
all 3795
all 3796
imp 3797 2033
imp 3798 89
imp 3799 89
imp 2005 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
all 3808
* 5 549
s 3810
+ 3811 1
= 3812 2015
imp 3813 89
all 3814
imp 3815 89
+ 2020 3810
= 142 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 355 3824
imp 713 3825
all 3826
all 3827
imp 3828 2048
imp 3829 89
imp 3830 89
imp 2005 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 2063 3825
all 3840
all 3841
s 1598
+ 3843 1
= 3844 2072
imp 3845 89
all 3846
imp 3847 89
+ 2077 1598
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 3842 3857
imp 3858 89
imp 3859 89
imp 2005 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3839 3868
all 3869
all 3870
all 3871
imp 3839 89
all 3873
imp 3874 89
all 3875
all 3876
imp 1882 89
imp 1871 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 3740
imp 3883 89
imp 3885 3754
imp 3886 89
imp 3884 3887
imp 3888 89
imp 355 3889
imp 2009 3890
all 3891
all 3892
imp 3720 89
imp 3893 3894
imp 3895 89
imp 3896 89
imp 3720 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
all 3905
all 3906
all 3907
= 753 0
* 720 183
= 1 3910
imp 3909 3911
= 246 2190
imp 3913 89
all 3914
imp 3915 89
* 2190 1
+ 3917 5
* 753 313
= 3918 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3193 3924
imp 3925 89
imp 3916 3926
imp 3927 89
imp 3912 3928
imp 3929 89
s 720
+ 3931 1
= 3932 5
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 3740
imp 3942 89
imp 3944 3754
imp 3945 89
imp 3943 3946
imp 3947 89
imp 355 3948
imp 713 3949
all 3950
all 3951
imp 3952 2048
imp 3953 89
imp 3954 89
imp 3720 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 1487 89
imp 1482 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 2063 3949
all 3971
all 3972
imp 3973 2367
imp 3974 89
imp 3975 89
imp 3720 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3970 3984
imp 3963 3985
all 3986
all 3987
all 3988
all 3989
all 3990
+ 2125 1
= 3992 2072
imp 3993 89
all 3994
imp 3995 89
+ 2077 313
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 3973 4005
imp 4006 89
imp 4007 89
imp 3720 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 3969 4016
imp 3963 4017
all 4018
all 4019
all 4020
all 4021
all 4022
imp 3963 89
all 4024
imp 4025 89
all 4026
all 4027
all 4028
all 4029
imp 3842 2367
imp 4031 89
imp 4032 89
imp 2005 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
* 5 720
s 4042
+ 4043 1
= 4044 2015
imp 4045 89
all 4046
imp 4047 89
+ 2020 4042
= 142 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4048 4054
imp 4055 89
imp 355 4056
imp 2382 4057
all 4058
all 4059
imp 4060 2398
imp 4061 89
imp 4062 89
imp 2005 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
* 1 127
= 5 4072
imp 4073 89
imp 4071 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4041 4079
all 4080
all 4081
all 4082
imp 4060 2445
imp 4084 89
imp 4085 89
imp 2005 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4071 119
imp 4094 4095
all 4096
all 4097
all 4098
all 4099
= 184 873
imp 4101 89
all 4102
imp 4103 89
imp 4104 4057
all 4105
all 4106
= 695 2229
imp 4108 89
all 4109
imp 4110 89
+ 2234 127
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 89
imp 4107 4120
imp 4121 89
imp 4122 89
imp 2005 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
* 5 127
= 1 4132
imp 4131 4133
imp 4094 4134
all 4135
all 4136
all 4137
all 4138
imp 4104 2029
all 4140
all 4141
imp 4142 4120
imp 4143 89
imp 4144 89
imp 2005 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
= 1 2010
imp 4153 4154
imp 2456 4155
all 4156
all 4157
all 4158
= 2190 0
* 753 183
= 1 4161
imp 4160 4162
= 246 2548
imp 4164 89
all 4165
imp 4166 89
* 2548 1
+ 4168 5
* 2190 313
= 4169 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 3508 4175
imp 4176 89
imp 4167 4177
imp 4178 89
imp 4163 4179
imp 4180 89
+ 3174 1
= 4182 5
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 3740
imp 4192 89
imp 4194 3754
imp 4195 89
imp 4193 4196
imp 4197 89
imp 355 4198
imp 2382 4199
all 4200
all 4201
imp 4202 2398
imp 4203 89
imp 4204 89
imp 3720 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 824 89
imp 1813 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 209
imp 4219 89
imp 4221 119
imp 4222 89
imp 4220 4223
imp 4224 89
imp 4225 89
imp 4213 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 3984 4231
all 4232
all 4233
all 4234
all 4235
all 4236
imp 4202 2445
imp 4238 89
imp 4239 89
imp 3720 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4213 119
imp 4248 4249
all 4250
all 4251
all 4252
all 4253
all 4254
all 4255
imp 4104 4199
all 4257
all 4258
imp 4259 4120
imp 4260 89
imp 4261 89
imp 3720 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4219 818
imp 4221 967
imp 4272 89
imp 4271 4273
imp 4274 89
imp 4270 4275
imp 4248 4276
all 4277
all 4278
all 4279
all 4280
all 4281
all 4282
+ 161 1051
+ 378 1053
= 4284 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 1061 4292
all 4293
all 4294
all 4295
all 4296
imp 1061 1642
all 4298
all 4299
all 4300
all 4301
* 394 127
+ 4303 1599
+ 161 1469
= 4304 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 1745 4312
imp 1710 4313
all 4314
all 4315
all 4316
all 4317
all 4318
imp 919 1676
+ 268 17
= 4321 142
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 770 4326
imp 4327 89
imp 523 4328
imp 4329 89
imp 4320 4330
imp 4331 89
imp 933 119
imp 4332 4333
all 4334
all 4335
all 4336
all 4337
+ 1471 1599
+ 142 142
* 4340 183
+ 4341 1469
= 4339 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 3969 4349
+ 183 1469
= 4339 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 3970 4358
imp 4359 89
imp 4350 4360
imp 4361 89
imp 1498 4362
imp 770 4363
imp 1411 4364
imp 1406 4365
imp 1403 4366
all 4367
all 4368
all 4369
all 4370
all 4371
= 960 549
imp 4373 89
all 4374
imp 4375 89
= 59 720
imp 4377 89
all 4378
imp 4379 89
= 1 549
imp 966 4381
imp 4380 4382
all 4383
imp 4384 89
imp 4376 4385
imp 4386 89
s 4340
= 542 4388
= 800 542
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
= 8 720
imp 4395 89
all 4396
imp 4397 89
imp 4398 818
= 825 753
imp 3936 4400
imp 4401 89
imp 4399 4402
imp 4403 89
imp 4404 89
imp 3930 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 3169 4410
imp 2382 4411
all 4412
all 4413
imp 2123 210
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 355 4419
imp 2382 4420
all 4421
all 4422
= 2770 2548
imp 4424 89
all 4425
imp 4426 89
= 184 2190
imp 4428 89
all 4429
imp 4430 89
v n16
* 5 4432
s 4433
+ 4434 1
= 4435 2015
imp 4436 89
all 4437
imp 4438 89
+ 2020 4433
= 142 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 355 4447
imp 4431 4448
all 4449
all 4450
* 3931 5
s 4452
= 874 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 549
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
imp 4466 89
imp 4451 4467
imp 4468 89
imp 4469 89
imp 2005 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
v n17
= 4479 0
* 4432 183
= 1 4481
imp 4480 4482
v n18
= 246 4484
imp 4485 89
all 4486
imp 4487 89
= 7 4484
imp 4489 89
all 4490
imp 4491 89
* 4484 1
+ 4493 5
* 4479 313
= 4494 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4492 4500
imp 4501 89
imp 4488 4502
imp 4503 89
imp 4483 4504
imp 4505 89
s 4432
+ 4507 1
= 4508 5
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 3740
imp 4518 89
imp 4520 3754
imp 4521 89
imp 4519 4522
imp 4523 89
imp 355 4524
imp 4431 4525
all 4526
all 4527
= 1878 4453
imp 4529 89
all 4530
imp 4531 89
+ 4458 542
= 17 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 89
imp 4528 4541
imp 4542 89
imp 4543 89
imp 3720 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
+ 3392 3392
* 5 4553
s 4554
+ 4555 1
= 4556 2015
imp 4557 89
all 4558
imp 4559 89
+ 2020 4554
= 142 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 355 4568
imp 3075 4569
all 4570
all 4571
= 820 2528
imp 4573 89
all 4574
imp 4575 89
+ 2533 394
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4572 4585
imp 4586 89
imp 4587 89
imp 2005 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4431 2029
all 4597
all 4598
= 592 4453
imp 4600 89
all 4601
imp 4602 89
+ 4458 142
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 4599 4612
imp 4613 89
imp 4614 89
imp 2005 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 695 4453
imp 4624 89
all 4625
imp 4626 89
+ 4458 127
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 853 3322
all 4636
imp 4637 89
imp 4635 4638
imp 4639 89
imp 4640 89
imp 2005 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
* 542 127
* 3385 5
+ 4650 4651
* 3385 1
+ 161 4653
= 4652 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4649 4661
imp 4623 4662
imp 4596 4663
imp 4552 4664
imp 4478 4665
imp 4427 4666
all 4667
all 4668
all 4669
all 4670
all 4671
all 4672
imp 4423 4673
imp 4414 4674
imp 4394 4675
imp 4389 4676
imp 4387 4677
all 4678
all 4679
all 4680
all 4681
all 4682
all 4683
all 4684
= 8 753
imp 4686 89
all 4687
imp 4688 89
imp 4689 818
= 825 2190
imp 4186 4691
imp 4692 89
imp 4690 4693
imp 4694 89
imp 4695 89
imp 4181 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 355 4701
imp 3075 4702
all 4703
all 4704
imp 355 1857
imp 3075 4706
all 4707
all 4708
= 695 753
imp 4710 89
all 4711
imp 4712 89
imp 3156 1907
imp 4713 4714
all 4715
all 4716
all 4717
imp 4718 89
imp 4709 4719
imp 4720 89
imp 4721 89
imp 4705 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
= 542 1843
= 2548 0
* 2190 183
= 1 4732
imp 4731 4733
= 246 3263
imp 4735 89
all 4736
imp 4737 89
* 3263 1
+ 4739 5
* 2548 313
= 4740 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 3355 4746
imp 4747 89
imp 4738 4748
imp 4749 89
imp 4734 4750
imp 4751 89
= 825 2548
imp 1882 4753
imp 4754 89
imp 1876 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 355 4763
imp 541 4764
all 4765
all 4766
imp 4767 1916
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4394 4775
imp 4730 4776
imp 4387 4777
= 960 720
imp 4779 89
all 4780
imp 4781 89
= 59 753
imp 4783 89
all 4784
imp 4785 89
= 1 720
imp 966 4787
imp 4786 4788
all 4789
imp 4790 89
imp 4782 4791
imp 4792 89
= 549 1843
= 1858 17
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
= 3263 0
imp 4800 1848
= 246 3302
imp 4802 89
all 4803
imp 4804 89
= 7 3302
imp 4806 89
all 4807
imp 4808 89
* 3302 1
+ 4810 5
= 4811 1860
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
imp 4805 4818
imp 4819 89
imp 4801 4820
imp 4821 89
= 825 3263
imp 1882 4823
imp 4824 89
imp 1876 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 355 4833
imp 541 4834
all 4835
all 4836
imp 4837 1916
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4799 4845
imp 4794 4846
imp 4793 4847
all 4848
hyp
spec 1929 394 4850
spec 4849 142 4851
spec 4778 127 4852
mp 1787 4853 4850
mp 1790 4854 4850
mp 1795 4855 4850
* 720 5
+ 394 4857
+ 127 1858
= 4858 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
* 753 5
+ 542 4867
+ 142 854
= 4868 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4431 4420
all 4877
all 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
= 753 1961
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 1959 4889
imp 4890 89
imp 4891 210
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 355 4896
imp 541 4897
all 4898
all 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
all 4906
spec 1989 5 4850
spec 4907 1 4908
spec 1983 394 4909
* 2190 5
+ 549 4911
+ 394 3917
= 4912 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
* 2548 5
+ 720 4921
+ 542 4168
= 4922 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
= 184 3302
imp 4931 89
all 4932
imp 4933 89
imp 4934 2029
all 4935
all 4936
imp 3351 89
imp 4937 4938
imp 4939 89
imp 4940 89
imp 2005 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
spec 2103 549 4850
* 3263 5
+ 753 4953
+ 549 4739
= 4954 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
* 3291 5
s 4963
= 695 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 127
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4809 2293
all 4978
imp 4979 89
imp 4977 4980
imp 4981 89
imp 4982 89
imp 2005 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 3635 89
all 4994
imp 4995 89
= 2548 2275
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 2273 5001
imp 5002 89
imp 5003 2141
imp 5004 89
imp 5005 89
imp 499 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 1189 5014
all 5015
imp 5016 89
imp 709 5017
imp 5018 89
imp 5019 89
imp 2005 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
all 5031
spec 2312 17 4850
spec 5032 5 5033
spec 4996 720 5034
* 3302 5
+ 2190 5036
+ 720 4810
= 5037 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
* 127 2190
+ 5046 5036
* 127 720
+ 5048 4810
= 5047 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
= 59 3302
imp 5057 89
all 5058
imp 5059 89
imp 5060 1365
all 5061
= 59 3385
imp 5063 89
all 5064
imp 5065 89
imp 5066 1342
all 5067
* 17 2548
+ 5069 4651
* 17 753
+ 5071 4653
= 5070 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
+ 2548 4651
+ 753 4653
= 5080 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5079 5088
imp 5068 5089
= 59 3392
imp 5091 89
all 5092
imp 5093 89
imp 5094 1342
all 5095
* 17 3263
* 3392 5
+ 5097 5098
* 3392 1
+ 1326 5100
= 5099 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
+ 3263 5098
+ 127 5100
= 5109 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5108 5117
imp 5096 5118
all 5119
= 59 4432
imp 5121 89
all 5122
imp 5123 89
imp 5124 1342
all 5125
* 4432 5
+ 1321 5127
* 4432 1
+ 1326 5129
= 5128 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
+ 142 5127
+ 127 5129
= 5138 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5137 5146
imp 5126 5147
all 5148
all 5149
spec 1647 2548 4850
spec 5150 720 5151
spec 5120 542 5152
spec 5090 5 5153
= 184 3385
imp 5155 89
all 5156
imp 5157 89
imp 5158 2029
all 5159
all 5160
= 592 4964
imp 5162 89
all 5163
imp 5164 89
+ 4969 142
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 89
imp 5161 5174
imp 5175 89
imp 5176 89
imp 2005 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 184 3392
imp 5186 89
all 5187
imp 5188 89
imp 5189 2029
all 5190
all 5191
s 3302
* 5193 5
s 5194
= 695 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 127
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
imp 5192 5209
imp 5210 89
imp 5211 89
imp 2005 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 5068
s 2190
+ 5222 1
= 5223 3263
imp 5224 89
all 5225
imp 5226 89
= 960 3263
imp 5228 89
all 5229
imp 5230 89
= 1 3263
imp 966 5232
imp 5060 5233
all 5234
imp 5235 89
imp 5231 5236
imp 5237 89
= 960 3302
imp 5239 89
all 5240
imp 5241 89
= 1 3302
imp 966 5243
imp 5066 5244
all 5245
imp 5246 89
imp 5242 5247
imp 5248 89
imp 2059 5096
all 5250
imp 4809 5251
imp 5249 5252
spec 2443 2548 4850
spec 5253 753 5254
mp 5238 5255 4850
+ 3274 1
= 5257 5
imp 5258 89
all 5259
imp 5260 89
+ 753 753
s 5262
refl 2548
law 5264
subst 5232 2548 5263 4850 5265
+ 3174 753
= 5267 5263
+ 2190 2190
s 5269
= 5223 5270
imp 5271 89
spec 5272 753 4850
+ 5222 2190
= 5274 1
+ 51 5262
= 1 5270
= 5270 1
+ 5262 51
+ 5269 51
= 5280 1
+ 51 753
+ 753 5282
+ 2190 246
+ 2190 1
+ 51 5285
= 5284 5286
+ 2548 8
+ 2548 1
+ 5 5289
= 5288 5290
all 5291
spec 34 753 4850
spec 5292 51 5293
spec 5287 753 5294
+ 753 51
+ 753 5296
+ 2190 51
+ 2190 5298
= 5299 5285
+ 1 2190
= 5285 5301
spec 15 753 4850
spec 5302 51 5303
refl 5297
law 5305
subst 5300 5296 5282 5304 5306
+ 5269 1
+ 2190 5285
= 5308 5309
+ 2548 5
+ 5311 1
= 5312 5288
all 5313
spec 23 753 4850
spec 5314 753 5315
spec 5310 51 5316
subst 5281 5297 5283 5307 5317
subst 5281 5283 5276 5295 5318
= 1 5280
+ 5262 0
s 5321
+ 5269 0
s 5323
= 5324 208
add0 5262
law 5326
refl 5322
law 5328
subst 5325 5321 5262 5327 5329
addS 5262 0
law 5331
subst 5281 5322 5263 5330 5332
refl 5279
law 5334
subst 5320 5279 5263 5333 5335
subst 5278 5279 5276 5319 5336
refl 5263
law 5338
subst 5277 5263 5276 5337 5339
+ 5282 753
+ 51 2190
+ 5342 1
= 5343 5286
+ 51 5
+ 5345 1
+ 51 8
= 5346 5347
all 5348
spec 23 51 4850
spec 5349 753 5350
spec 5344 753 5351
= 5274 5301
= 5222 1
= 1 5298
= 5298 1
+ 753 0
s 5357
+ 2190 0
s 5359
= 5360 208
add0 753
law 5362
refl 5358
law 5364
subst 5361 5357 753 5363 5365
addS 753 0
law 5367
subst 5356 5358 3174 5366 5368
refl 5296
law 5370
subst 5355 5296 3174 5369 5371
subst 5354 5296 5282 5304 5372
refl 5267
law 5374
subst 5353 3174 5282 5373 5375
subst 5275 5341 5276 5352 5376
subst 5275 5276 5263 5340 5377
mp 5268 5273 5378
intro 5379
subst 5261 5263 2548 5266 5380
mp 5227 5256 5381
spec 5221 5 5382
mp 5185 5383 4850
mp 5062 5154 5384
* 142 2548
+ 5386 4651
+ 17 4653
= 5387 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
* 17 549
= 800 5396
imp 4977 89
imp 5161 5398
imp 5399 89
imp 5400 89
imp 2005 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
= 592 5195
imp 5410 89
all 5411
imp 5412 89
+ 5200 142
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 5192 5422
imp 5423 89
imp 5424 89
imp 2005 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5220 119
imp 5433 5434
= 184 4432
imp 5436 89
all 5437
imp 5438 89
imp 5439 2029
all 5440
all 5441
s 3385
* 5443 5
s 5444
= 592 5445
imp 5446 89
all 5447
imp 5448 89
* 1 5445
+ 5450 142
= 17 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
imp 5458 89
imp 5442 5459
imp 5460 89
imp 5461 89
imp 2005 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
= 695 5445
imp 5471 89
all 5472
imp 5473 89
+ 5450 127
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
imp 5442 5483
imp 5484 89
imp 5485 89
imp 2005 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 119
imp 5470 5495
all 5496
spec 2460 753 4850
spec 5497 1 5498
spec 5435 5 5499
imp 3516 3663
all 5501
all 5502
imp 729 3355
imp 3516 5504
all 5505
all 5506
= 695 3302
imp 5508 89
all 5509
imp 5510 89
imp 4934 3649
imp 5511 5512
all 5513
all 5514
all 5515
imp 5516 89
imp 5507 5517
imp 5518 89
imp 762 4809
imp 4934 5520
all 5521
all 5522
= 695 3385
imp 5524 89
all 5525
imp 5526 89
imp 5158 3022
imp 5527 5528
all 5529
all 5530
all 5531
imp 5532 89
imp 5523 5533
imp 5534 89
imp 4934 3586
all 5536
all 5537
= 7 3385
imp 5539 89
all 5540
imp 5541 89
imp 5542 2210
all 5543
imp 5544 89
imp 5208 5545
imp 5546 89
imp 5547 89
imp 2005 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 5220
imp 5538 5557
imp 5535 5558
imp 3020 1148
imp 1239 5560
all 5561
all 5562
imp 2824 37
imp 2557 5564
imp 541 5565
imp 1179 5566
all 5567
all 5568
all 5569
imp 5570 89
imp 5563 5571
imp 5572 89
imp 2557 210
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 729 5578
imp 1239 5579
all 5580
all 5581
imp 1189 2568
all 5583
imp 5584 89
imp 709 5585
imp 5586 89
imp 5587 89
imp 2005 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 2059
imp 5582 5597
imp 5573 5598
all 5599
imp 2824 1148
imp 1239 5601
all 5602
all 5603
* 313 2548
s 5605
= 7 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 5
= 3263 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 3422 37
imp 5619 5620
imp 541 5621
imp 1179 5622
all 5623
all 5624
all 5625
imp 5626 89
imp 5604 5627
imp 5628 89
= 753 3162
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 3160 5634
imp 5635 89
imp 5619 210
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5636 5641
imp 1239 5642
all 5643
all 5644
= 3263 2275
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 2273 5650
imp 5651 89
imp 5652 2141
imp 5653 89
imp 5654 89
imp 499 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 1189 5663
all 5664
imp 5665 89
imp 709 5666
imp 5667 89
imp 5668 89
imp 2005 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 2059
imp 5645 5678
imp 5629 5679
all 5680
all 5681
imp 3422 1148
imp 1239 5683
all 5684
all 5685
* 183 3263
s 5687
= 7 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 5
= 3302 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 5701 37
imp 3311 5702
imp 541 5703
imp 1179 5704
all 5705
all 5706
all 5707
imp 5708 89
imp 5686 5709
imp 5710 89
imp 3311 210
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 3169 5716
imp 1239 5717
all 5718
all 5719
imp 5720 3667
imp 5711 5721
all 5722
all 5723
all 5724
= 3302 722
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 719 5730
imp 5731 89
imp 5732 1148
imp 1239 5733
all 5734
all 5735
= 3385 2275
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 2273 5741
imp 5742 89
= 3385 755
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 752 5748
imp 5749 89
imp 5750 37
imp 5743 5751
imp 541 5752
imp 1179 5753
all 5754
all 5755
all 5756
imp 5757 89
imp 5736 5758
imp 5759 89
imp 5743 210
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 3169 5765
imp 1239 5766
all 5767
all 5768
imp 5769 3667
imp 5760 5770
all 5771
all 5772
all 5773
all 5774
spec 3674 394 4850
spec 5775 142 5776
spec 5725 127 5777
spec 5682 17 5778
spec 5600 753 5779
spec 5559 1 5780
mp 5519 5781 4850
mp 5503 5782 4850
mp 4991 5783 4850
mp 5409 5500 5784
mp 5185 5785 4850
refl 1
law 5787
subst 967 1 5 5786 5788
* 1 549
= 800 5790
spec 66 542 4850
spec 5791 5 5792
subst 5397 5 1 5789 5793
+ 17 4651
* 753 127
+ 5796 4653
= 5795 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
* 1 753
= 854 5805
spec 66 720 4850
spec 5806 5 5807
+ 3385 3385
* 5 5809
s 5810
+ 5811 1
= 5812 2015
imp 5813 89
all 5814
imp 5815 89
+ 2020 5810
= 142 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 355 5824
imp 3516 5825
all 5826
all 5827
* 5222 5
s 5829
= 4182 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 753
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 5843 89
imp 5828 5844
imp 5845 89
imp 5846 89
imp 2005 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
= 4432 0
* 3392 183
= 1 5857
imp 5856 5858
= 246 4479
imp 5860 89
all 5861
imp 5862 89
= 7 4479
imp 5864 89
all 5865
imp 5866 89
* 4479 1
+ 5868 5
* 4432 313
= 5869 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5867 5875
imp 5876 89
imp 5863 5877
imp 5878 89
imp 5859 5879
imp 5880 89
s 3392
+ 5882 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 3740
imp 5893 89
imp 5895 3754
imp 5896 89
imp 5894 5897
imp 5898 89
imp 355 5899
imp 5158 5900
all 5901
all 5902
= 5223 4964
imp 5904 89
all 5905
imp 5906 89
+ 4969 2190
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 5903 5916
imp 5917 89
imp 5918 89
imp 3720 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
* 5 3392
s 5928
+ 5929 1
= 5930 2015
imp 5931 89
all 5932
imp 5933 89
+ 2020 5928
= 142 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 355 5942
imp 5158 5943
all 5944
all 5945
= 5257 4964
imp 5947 89
all 5948
imp 5949 89
+ 4969 2548
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 5946 5959
imp 5960 89
imp 5961 89
imp 2005 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
= 5285 2190
imp 5971 89
all 5972
imp 5973 89
= 5289 2548
imp 5975 89
all 5976
imp 5977 89
imp 5189 4448
all 5979
all 5980
+ 3291 1
= 5982 5195
imp 5983 89
all 5984
imp 5985 89
+ 5200 3263
= 17 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
imp 5994 89
imp 5981 5995
imp 5996 89
imp 5997 89
imp 2005 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 5189 4525
all 6007
all 6008
= 5257 5195
imp 6010 89
all 6011
imp 6012 89
+ 5200 2548
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 89
imp 6009 6022
imp 6023 89
imp 6024 89
imp 3720 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 4934 4569
all 6034
all 6035
= 5223 3338
imp 6037 89
all 6038
imp 6039 89
+ 3343 2190
= 17 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 6048 89
imp 6036 6049
imp 6050 89
imp 6051 89
imp 2005 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
= 820 5195
imp 6061 89
all 6062
imp 6063 89
+ 5200 394
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
imp 6072 89
imp 5192 6073
imp 6074 89
imp 6075 89
imp 2005 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
* 2548 142
+ 6085 4651
* 753 17
+ 6087 4653
= 6086 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 5556 6095
imp 6084 6096
imp 6060 6097
imp 6033 6098
imp 6006 6099
imp 5978 6100
+ 3263 1
= 6102 3263
imp 6103 89
all 6104
imp 6105 89
* 5 4479
s 6107
+ 6108 1
= 6109 2015
imp 6110 89
all 6111
imp 6112 89
+ 2020 6107
= 142 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 355 6121
imp 5439 6122
all 6123
all 6124
+ 5193 1
= 6126 5445
imp 6127 89
all 6128
imp 6129 89
+ 5450 3302
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 6138 89
imp 6125 6139
imp 6140 89
imp 6141 89
imp 2005 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
= 4484 0
* 4479 183
= 1 6152
imp 6151 6153
v n19
= 246 6155
imp 6156 89
all 6157
imp 6158 89
= 7 6155
imp 6160 89
all 6161
imp 6162 89
* 6155 1
+ 6164 5
* 4484 313
= 6165 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6163 6171
imp 6172 89
imp 6159 6173
imp 6174 89
imp 6154 6175
imp 6176 89
s 4479
+ 6178 1
= 6179 5
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 3740
imp 6189 89
imp 6191 3754
imp 6192 89
imp 6190 6193
imp 6194 89
imp 355 6195
imp 5439 6196
all 6197
all 6198
= 5982 5445
imp 6200 89
all 6201
imp 6202 89
+ 5450 3263
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 6211 89
imp 6199 6212
imp 6213 89
imp 6214 89
imp 3720 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
+ 4432 4432
* 5 6224
s 6225
+ 6226 1
= 6227 2015
imp 6228 89
all 6229
imp 6230 89
+ 2020 6225
= 142 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 355 6239
imp 5158 6240
all 6241
all 6242
imp 6243 5959
imp 6244 89
imp 6245 89
imp 2005 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 7 3392
imp 6255 89
all 6256
imp 6257 89
imp 6258 2568
all 6259
imp 6260 89
imp 5482 6261
imp 6262 89
imp 6263 89
imp 2005 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
* 3263 127
+ 6273 5098
* 2190 17
+ 6275 5100
= 6274 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6272 6283
imp 5470 6284
imp 6254 6285
imp 6223 6286
imp 6150 6287
imp 6106 6288
all 6289
+ 3302 1
= 6291 3302
imp 6292 89
all 6293
imp 6294 89
= 184 4479
imp 6296 89
all 6297
imp 6298 89
* 5 4484
s 6300
+ 6301 1
= 6302 2015
imp 6303 89
all 6304
imp 6305 89
+ 2020 6300
= 142 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
imp 355 6314
imp 6299 6315
all 6316
all 6317
+ 5443 1
* 5882 5
s 6320
= 6319 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 3385
= 17 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
imp 6334 89
imp 6318 6335
imp 6336 89
imp 6337 89
imp 2005 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
= 6155 0
* 4484 183
= 1 6348
imp 6347 6349
v n20
= 246 6351
imp 6352 89
all 6353
imp 6354 89
= 7 6351
imp 6356 89
all 6357
imp 6358 89
* 6351 1
+ 6360 5
* 6155 313
= 6361 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6359 6367
imp 6368 89
imp 6355 6369
imp 6370 89
imp 6350 6371
imp 6372 89
s 4484
+ 6374 1
= 6375 5
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 3740
imp 6385 89
imp 6387 3754
imp 6388 89
imp 6386 6389
imp 6390 89
imp 355 6391
imp 6299 6392
all 6393
all 6394
= 6126 6321
imp 6396 89
all 6397
imp 6398 89
+ 6326 3302
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 89
imp 6395 6408
imp 6409 89
imp 6410 89
imp 3720 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
+ 4479 4479
* 5 6420
s 6421
+ 6422 1
= 6423 2015
imp 6424 89
all 6425
imp 6426 89
+ 2020 6421
= 142 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 355 6435
imp 5189 6436
all 6437
all 6438
imp 6439 6073
imp 6440 89
imp 6441 89
imp 2005 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6299 2029
all 6451
all 6452
= 592 6321
imp 6454 89
all 6455
imp 6456 89
+ 6326 142
= 17 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
imp 6465 89
imp 6453 6466
imp 6467 89
imp 6468 89
imp 2005 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
= 695 6321
imp 6478 89
all 6479
imp 6480 89
+ 6326 127
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
= 7 4432
imp 6490 89
all 6491
imp 6492 89
imp 5619 2141
imp 6494 89
imp 6495 89
imp 499 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6493 6504
all 6505
imp 6506 89
imp 6489 6507
imp 6508 89
imp 6509 89
imp 2005 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
* 3302 127
+ 6519 5127
+ 161 5129
= 6520 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6518 6528
imp 6477 6529
imp 6450 6530
imp 6419 6531
imp 6346 6532
imp 6295 6533
all 6534
all 6535
+ 3385 1
= 6537 3385
imp 6538 89
all 6539
imp 6540 89
= 184 4484
imp 6542 89
all 6543
imp 6544 89
* 5 6155
s 6546
+ 6547 1
= 6548 2015
imp 6549 89
all 6550
imp 6551 89
+ 2020 6546
= 142 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 355 6560
imp 6545 6561
all 6562
all 6563
* 4507 5
s 6565
= 5883 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 3392
= 17 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
imp 6579 89
imp 6564 6580
imp 6581 89
imp 6582 89
imp 2005 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
= 6351 0
* 6155 183
= 1 6593
imp 6592 6594
v n21
= 246 6596
imp 6597 89
all 6598
imp 6599 89
= 7 6596
imp 6601 89
all 6602
imp 6603 89
* 6596 1
+ 6605 5
* 6351 313
= 6606 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6604 6612
imp 6613 89
imp 6600 6614
imp 6615 89
imp 6595 6616
imp 6617 89
s 6155
+ 6619 1
= 6620 5
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 3740
imp 6630 89
imp 6632 3754
imp 6633 89
imp 6631 6634
imp 6635 89
imp 355 6636
imp 6545 6637
all 6638
all 6639
= 1878 6566
imp 6641 89
all 6642
imp 6643 89
+ 6571 542
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 89
imp 6640 6653
imp 6654 89
imp 6655 89
imp 3720 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
+ 4484 4484
* 5 6665
s 6666
+ 6667 1
= 6668 2015
imp 6669 89
all 6670
imp 6671 89
+ 2020 6666
= 142 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6672 6678
imp 6679 89
imp 355 6680
imp 3075 6681
all 6682
all 6683
imp 6684 4585
imp 6685 89
imp 6686 89
imp 2005 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6545 2029
all 6696
all 6697
= 592 6566
imp 6699 89
all 6700
imp 6701 89
+ 6571 142
= 17 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6702 6708
imp 6709 89
imp 6710 89
imp 6698 6711
imp 6712 89
imp 6713 89
imp 2005 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
= 695 6566
imp 6723 89
all 6724
imp 6725 89
+ 6571 127
= 17 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6726 6732
imp 6733 89
imp 5867 3322
all 6735
imp 6736 89
imp 6734 6737
imp 6738 89
imp 6739 89
imp 2005 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
* 3385 127
* 4479 5
+ 6749 6750
+ 161 5868
= 6751 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6748 6759
imp 6722 6760
imp 6695 6761
imp 6664 6762
imp 6591 6763
imp 6541 6764
all 6765
all 6766
all 6767
+ 3392 1
= 6769 3392
imp 6770 89
all 6771
imp 6772 89
= 184 6155
imp 6774 89
all 6775
imp 6776 89
* 5 6351
s 6778
+ 6779 1
= 6780 2015
imp 6781 89
all 6782
imp 6783 89
+ 2020 6778
= 142 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 355 6792
imp 6777 6793
all 6794
all 6795
* 6178 5
s 6797
= 874 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 549
= 17 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
imp 6811 89
imp 6796 6812
imp 6813 89
imp 6814 89
imp 2005 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
= 6596 0
* 6351 183
= 1 6825
imp 6824 6826
v n22
= 246 6828
imp 6829 89
all 6830
imp 6831 89
= 7 6828
imp 6833 89
all 6834
imp 6835 89
* 6828 1
+ 6837 5
* 6596 313
= 6838 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6836 6844
imp 6845 89
imp 6832 6846
imp 6847 89
imp 6827 6848
imp 6849 89
s 6351
+ 6851 1
= 6852 5
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 3740
imp 6862 89
imp 6864 3754
imp 6865 89
imp 6863 6866
imp 6867 89
imp 355 6868
imp 6777 6869
all 6870
all 6871
= 1878 6798
imp 6873 89
all 6874
imp 6875 89
+ 6803 542
= 17 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6876 6882
imp 6883 89
imp 6884 89
imp 6872 6885
imp 6886 89
imp 6887 89
imp 3720 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
+ 6155 6155
* 5 6897
s 6898
+ 6899 1
= 6900 2015
imp 6901 89
all 6902
imp 6903 89
+ 2020 6898
= 142 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 355 6912
imp 3075 6913
all 6914
all 6915
imp 6916 4585
imp 6917 89
imp 6918 89
imp 2005 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6777 2029
all 6928
all 6929
= 592 6798
imp 6931 89
all 6932
imp 6933 89
+ 6803 142
= 17 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 6942 89
imp 6930 6943
imp 6944 89
imp 6945 89
imp 2005 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 695 6798
imp 6955 89
all 6956
imp 6957 89
+ 6803 127
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
* 313 3302
s 6967
= 7 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 5
= 3385 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
imp 6981 2141
imp 6982 89
imp 6983 89
imp 499 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 4492 6992
all 6993
imp 6994 89
imp 6966 6995
imp 6996 89
imp 6997 89
imp 2005 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
* 4484 5
+ 4650 7007
+ 161 4493
= 7008 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7006 7016
imp 6954 7017
imp 6927 7018
imp 6896 7019
imp 6823 7020
imp 6773 7021
all 7022
all 7023
all 7024
all 7025
= 2770 4432
imp 7027 89
all 7028
imp 7029 89
* 5 6596
s 7031
+ 7032 1
= 7033 2015
imp 7034 89
all 7035
imp 7036 89
+ 2020 7031
= 142 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 355 7045
imp 4431 7046
all 7047
all 7048
imp 7049 4467
imp 7050 89
imp 7051 89
imp 2005 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
= 6828 0
* 6596 183
= 1 7062
imp 7061 7063
v n23
= 246 7065
imp 7066 89
all 7067
imp 7068 89
= 7 7065
imp 7070 89
all 7071
imp 7072 89
* 7065 1
+ 7074 5
* 6828 313
= 7075 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7073 7081
imp 7082 89
imp 7069 7083
imp 7084 89
imp 7064 7085
imp 7086 89
s 6596
+ 7088 1
= 7089 5
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 3740
imp 7099 89
imp 7101 3754
imp 7102 89
imp 7100 7103
imp 7104 89
imp 355 7105
imp 4431 7106
all 7107
all 7108
imp 7109 4541
imp 7110 89
imp 7111 89
imp 3720 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
+ 6351 6351
* 5 7121
s 7122
+ 7123 1
= 7124 2015
imp 7125 89
all 7126
imp 7127 89
+ 2020 7122
= 142 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
imp 355 7136
imp 3075 7137
all 7138
all 7139
imp 7140 4585
imp 7141 89
imp 7142 89
imp 2005 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
* 313 3385
s 7152
= 7 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 5
= 3392 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
imp 7166 2141
imp 7167 89
imp 7168 89
imp 499 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 853 7177
all 7178
imp 7179 89
imp 4635 7180
imp 7181 89
imp 7182 89
imp 2005 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
* 6155 5
+ 4650 7192
+ 161 6164
= 7193 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7191 7201
imp 4623 7202
imp 7151 7203
imp 7120 7204
imp 7060 7205
imp 7030 7206
all 7207
all 7208
all 7209
all 7210
all 7211
= 3385 0
* 3302 183
= 1 7214
imp 7213 7215
= 246 3392
imp 7217 89
all 7218
imp 7219 89
+ 5100 5
* 3385 313
= 7221 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 6258 7227
imp 7228 89
imp 7220 7229
imp 7230 89
imp 7216 7231
imp 7232 89
= 8 3302
imp 7234 89
all 7235
imp 7236 89
imp 7237 818
= 6126 5
imp 7239 89
all 7240
imp 7241 89
= 825 3385
imp 7242 7243
imp 7244 89
imp 7238 7245
imp 7246 89
imp 7247 89
imp 7233 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 729 7253
imp 3516 7254
all 7255
all 7256
= 4739 2548
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
= 2548 5263
= 3263 5270
= 4810 3263
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
= 3392 0
* 3385 183
= 1 7271
imp 7270 7272
= 246 4432
imp 7274 89
all 7275
imp 7276 89
+ 5129 5
* 3392 313
= 7278 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 6493 7284
imp 7285 89
imp 7277 7286
imp 7287 89
imp 7273 7288
imp 7289 89
= 8 3385
imp 7291 89
all 7292
imp 7293 89
imp 7294 818
= 6319 5
imp 7296 89
all 7297
imp 7298 89
= 825 3392
imp 7299 7300
imp 7301 89
imp 7295 7302
imp 7303 89
imp 7304 89
imp 7290 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 762 7310
imp 4934 7311
all 7312
all 7313
= 549 348
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 337 7319
imp 7320 89
imp 7321 3585
imp 4934 7322
all 7323
all 7324
= 2770 4479
imp 7326 89
all 7327
imp 7328 89
* 5 6828
s 7330
+ 7331 1
= 7332 2015
imp 7333 89
all 7334
imp 7335 89
+ 2020 7330
= 142 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
imp 355 7344
imp 4431 7345
all 7346
all 7347
imp 7348 4467
imp 7349 89
imp 7350 89
imp 2005 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
= 7065 0
* 6828 183
= 1 7361
imp 7360 7362
v n24
= 246 7364
imp 7365 89
all 7366
imp 7367 89
= 7 7364
imp 7369 89
all 7370
imp 7371 89
* 7364 1
+ 7373 5
* 7065 313
= 7374 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7372 7380
imp 7381 89
imp 7368 7382
imp 7383 89
imp 7363 7384
imp 7385 89
s 6828
+ 7387 1
= 7388 5
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 3740
imp 7398 89
imp 7400 3754
imp 7401 89
imp 7399 7402
imp 7403 89
imp 355 7404
imp 4431 7405
all 7406
all 7407
imp 7408 4541
imp 7409 89
imp 7410 89
imp 3720 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
+ 6596 6596
* 5 7420
s 7421
+ 7422 1
= 7423 2015
imp 7424 89
all 7425
imp 7426 89
+ 2020 7421
= 142 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
imp 355 7435
imp 3075 7436
all 7437
all 7438
imp 7439 4585
imp 7440 89
imp 7441 89
imp 2005 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
= 4432 3304
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 3301 7455
imp 7456 89
imp 7457 2141
imp 7458 89
imp 7459 89
imp 499 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 853 7468
all 7469
imp 7470 89
imp 4635 7471
imp 7472 89
imp 7473 89
imp 2005 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
* 6351 5
+ 4650 7483
+ 161 6360
= 7484 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7482 7492
imp 4623 7493
imp 7450 7494
imp 7419 7495
imp 7359 7496
imp 7329 7497
all 7498
all 7499
all 7500
all 7501
all 7502
all 7503
imp 7325 7504
imp 7314 7505
imp 7269 7506
imp 7264 7507
imp 5249 7508
= 960 3385
imp 7510 89
all 7511
imp 7512 89
= 1 3385
imp 966 7514
imp 5094 7515
all 7516
imp 7517 89
imp 7513 7518
imp 7519 89
+ 2548 2548
s 7521
= 3302 7522
= 4653 3302
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
= 8 3392
imp 7529 89
all 7530
imp 7531 89
imp 7532 818
= 825 4432
imp 5887 7534
imp 7535 89
imp 7533 7536
imp 7537 89
imp 7538 89
imp 5881 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 3020 7544
imp 5158 7545
all 7546
all 7547
imp 355 5578
imp 5158 7549
all 7550
all 7551
= 2770 4484
imp 7553 89
all 7554
imp 7555 89
* 5 7065
s 7557
+ 7558 1
= 7559 2015
imp 7560 89
all 7561
imp 7562 89
+ 2020 7557
= 142 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 355 7571
imp 4431 7572
all 7573
all 7574
imp 7575 4467
imp 7576 89
imp 7577 89
imp 2005 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
= 7364 0
* 7065 183
= 1 7588
imp 7587 7589
v n25
= 246 7591
imp 7592 89
all 7593
imp 7594 89
= 7 7591
imp 7596 89
all 7597
imp 7598 89
* 7591 1
+ 7600 5
* 7364 313
= 7601 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7599 7607
imp 7608 89
imp 7595 7609
imp 7610 89
imp 7590 7611
imp 7612 89
s 7065
+ 7614 1
= 7615 5
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 3740
imp 7625 89
imp 7627 3754
imp 7628 89
imp 7626 7629
imp 7630 89
imp 355 7631
imp 4431 7632
all 7633
all 7634
imp 7635 4541
imp 7636 89
imp 7637 89
imp 3720 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
+ 6828 6828
* 5 7647
s 7648
+ 7649 1
= 7650 2015
imp 7651 89
all 7652
imp 7653 89
+ 2020 7648
= 142 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 355 7662
imp 3075 7663
all 7664
all 7665
imp 7666 4585
imp 7667 89
imp 7668 89
imp 2005 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
* 6596 5
+ 4650 7678
+ 161 6605
= 7679 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 4649 7687
imp 4623 7688
imp 7677 7689
imp 7646 7690
imp 7586 7691
imp 7556 7692
all 7693
all 7694
all 7695
all 7696
all 7697
all 7698
imp 7552 7699
imp 7548 7700
imp 7528 7701
imp 7523 7702
imp 7520 7703
all 7704
= 960 3392
imp 7706 89
all 7707
imp 7708 89
= 1 3392
imp 966 7710
imp 5124 7711
all 7712
imp 7713 89
imp 7709 7714
imp 7715 89
+ 3263 3263
s 7717
= 3385 7718
= 5100 3385
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
= 2548 3162
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 3160 7729
imp 7730 89
= 8 4432
imp 7732 89
all 7733
imp 7734 89
imp 7735 818
= 825 4479
imp 4512 7737
imp 7738 89
imp 7736 7739
imp 7740 89
imp 7741 89
imp 4506 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7731 7747
imp 5189 7748
all 7749
all 7750
= 3263 2116
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 2114 7756
imp 7757 89
imp 7758 210
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 355 7763
imp 5189 7764
all 7765
all 7766
= 2770 6155
imp 7768 89
all 7769
imp 7770 89
* 5 7364
s 7772
+ 7773 1
= 7774 2015
imp 7775 89
all 7776
imp 7777 89
+ 2020 7772
= 142 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
imp 355 7786
imp 4431 7787
all 7788
all 7789
imp 7790 4467
imp 7791 89
imp 7792 89
imp 2005 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
= 7591 0
* 7364 183
= 1 7803
imp 7802 7804
v n26
= 246 7806
imp 7807 89
all 7808
imp 7809 89
= 7 7806
imp 7811 89
all 7812
imp 7813 89
* 7806 1
+ 7815 5
* 7591 313
= 7816 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7814 7822
imp 7823 89
imp 7810 7824
imp 7825 89
imp 7805 7826
imp 7827 89
s 7364
+ 7829 1
= 7830 5
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7828 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 3740
imp 7840 89
imp 7842 3754
imp 7843 89
imp 7841 7844
imp 7845 89
imp 355 7846
imp 4431 7847
all 7848
all 7849
imp 7850 4541
imp 7851 89
imp 7852 89
imp 3720 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
+ 7065 7065
* 5 7862
s 7863
+ 7864 1
= 7865 2015
imp 7866 89
all 7867
imp 7868 89
+ 2020 7863
= 142 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7869 7875
imp 7876 89
imp 355 7877
imp 3075 7878
all 7879
all 7880
imp 7881 4585
imp 7882 89
imp 7883 89
imp 2005 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
* 6828 5
+ 4650 7893
+ 161 6837
= 7894 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 4649 7902
imp 4623 7903
imp 7892 7904
imp 7861 7905
imp 7801 7906
imp 7771 7907
all 7908
all 7909
all 7910
all 7911
all 7912
all 7913
imp 7767 7914
imp 7751 7915
imp 7724 7916
imp 7719 7917
imp 7716 7918
all 7919
all 7920
= 960 4432
imp 7922 89
all 7923
imp 7924 89
= 59 4479
imp 7926 89
all 7927
imp 7928 89
= 1 4432
imp 966 7930
imp 7929 7931
all 7932
imp 7933 89
imp 7925 7934
imp 7935 89
+ 3302 3302
s 7937
= 3392 7938
= 5129 3392
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
= 8 4479
imp 7945 89
all 7946
imp 7947 89
imp 7948 818
= 825 4484
imp 6183 7950
imp 7951 89
imp 7949 7952
imp 7953 89
imp 7954 89
imp 6177 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 3169 7960
imp 5439 7961
all 7962
all 7963
imp 5439 4420
all 7965
all 7966
= 2770 6351
imp 7968 89
all 7969
imp 7970 89
* 5 7591
s 7972
+ 7973 1
= 7974 2015
imp 7975 89
all 7976
imp 7977 89
+ 2020 7972
= 142 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7978 7984
imp 7985 89
imp 355 7986
imp 4431 7987
all 7988
all 7989
imp 7990 4467
imp 7991 89
imp 7992 89
imp 2005 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
= 7806 0
* 7591 183
= 1 8003
imp 8002 8004
v n27
= 246 8006
imp 8007 89
all 8008
imp 8009 89
= 7 8006
imp 8011 89
all 8012
imp 8013 89
* 8006 1
+ 8015 5
* 7806 313
= 8016 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8014 8022
imp 8023 89
imp 8010 8024
imp 8025 89
imp 8005 8026
imp 8027 89
s 7591
+ 8029 1
= 8030 5
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 3740
imp 8040 89
imp 8042 3754
imp 8043 89
imp 8041 8044
imp 8045 89
imp 355 8046
imp 4431 8047
all 8048
all 8049
imp 8050 4541
imp 8051 89
imp 8052 89
imp 3720 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
+ 7364 7364
* 5 8062
s 8063
+ 8064 1
= 8065 2015
imp 8066 89
all 8067
imp 8068 89
+ 2020 8063
= 142 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
imp 355 8077
imp 3075 8078
all 8079
all 8080
imp 8081 4585
imp 8082 89
imp 8083 89
imp 2005 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
* 7065 5
+ 4650 8093
+ 161 7074
= 8094 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 4649 8102
imp 4623 8103
imp 8092 8104
imp 8061 8105
imp 8001 8106
imp 7971 8107
all 8108
all 8109
all 8110
all 8111
all 8112
all 8113
imp 7967 8114
imp 7964 8115
imp 7944 8116
imp 7939 8117
imp 7936 8118
all 8119
all 8120
all 8121
= 960 4479
imp 8123 89
all 8124
imp 8125 89
= 59 4484
imp 8127 89
all 8128
imp 8129 89
= 1 4479
imp 966 8131
imp 8130 8132
all 8133
imp 8134 89
imp 8126 8135
imp 8136 89
= 4432 4388
= 5868 4432
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
= 825 6155
imp 3936 8144
imp 8145 89
imp 4399 8146
imp 8147 89
imp 8148 89
imp 6373 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 3169 8154
imp 2382 8155
all 8156
all 8157
* 5 7806
s 8159
+ 8160 1
= 8161 2015
imp 8162 89
all 8163
imp 8164 89
+ 2020 8159
= 142 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 355 8173
imp 4431 8174
all 8175
all 8176
imp 8177 4467
imp 8178 89
imp 8179 89
imp 2005 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
= 8006 0
* 7806 183
= 1 8190
imp 8189 8191
v n28
= 246 8193
imp 8194 89
all 8195
imp 8196 89
= 7 8193
imp 8198 89
all 8199
imp 8200 89
* 8193 1
+ 8202 5
* 8006 313
= 8203 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8201 8209
imp 8210 89
imp 8197 8211
imp 8212 89
imp 8192 8213
imp 8214 89
imp 8215 4513
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 3740
imp 8220 89
imp 8222 3754
imp 8223 89
imp 8221 8224
imp 8225 89
imp 355 8226
imp 4431 8227
all 8228
all 8229
imp 8230 4541
imp 8231 89
imp 8232 89
imp 3720 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
* 7364 5
+ 4650 8242
+ 161 7373
= 8243 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 4649 8251
imp 4623 8252
imp 4596 8253
imp 8241 8254
imp 8188 8255
imp 4427 8256
all 8257
all 8258
all 8259
all 8260
all 8261
all 8262
imp 4423 8263
imp 8158 8264
imp 8143 8265
imp 8138 8266
imp 8137 8267
all 8268
all 8269
all 8270
all 8271
= 960 4484
imp 8273 89
all 8274
imp 8275 89
= 59 6155
imp 8277 89
all 8278
imp 8279 89
= 1 4484
imp 966 8281
imp 8280 8282
all 8283
imp 8284 89
imp 8276 8285
imp 8286 89
= 4479 4388
= 4493 542
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 6592 3911
= 6606 3919
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 6604 8299
imp 8300 89
imp 6600 8301
imp 8302 89
imp 8294 8303
imp 8304 89
= 825 6351
imp 3936 8306
imp 8307 89
imp 4399 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 3169 8316
imp 2382 8317
all 8318
all 8319
= 8193 0
imp 8321 4482
v n29
= 246 8323
imp 8324 89
all 8325
imp 8326 89
= 7 8323
imp 8328 89
all 8329
imp 8330 89
* 8323 1
+ 8332 5
= 8333 4495
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
imp 8327 8340
imp 8341 89
imp 8322 8342
imp 8343 89
imp 8344 4513
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 3740
imp 8349 89
imp 8351 3754
imp 8352 89
imp 8350 8353
imp 8354 89
imp 355 8355
imp 4431 8356
all 8357
all 8358
imp 8359 4541
imp 8360 89
imp 8361 89
imp 3720 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
* 7591 5
+ 4650 8371
+ 161 7600
= 8372 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 4649 8380
imp 4623 8381
imp 4596 8382
imp 8370 8383
imp 4478 8384
imp 4427 8385
all 8386
all 8387
all 8388
all 8389
all 8390
all 8391
imp 4423 8392
imp 8320 8393
imp 8293 8394
imp 8288 8395
imp 8287 8396
all 8397
all 8398
all 8399
all 8400
all 8401
spec 4684 2548 4850
spec 8402 2190 8403
spec 8272 753 8404
spec 8122 394 8405
spec 7921 142 8406
spec 7705 127 8407
spec 7509 17 8408
mp 5238 8409 4850
mp 7263 8410 4850
mp 7262 8411 4850
mp 7257 8412 4850
mp 5503 8413 4850
spec 7212 753 8414
spec 7026 720 8415
spec 6768 549 8416
spec 6536 542 8417
spec 6290 5 8418
spec 6101 1 8419
spec 107 753 4850
mp 5974 8420 8421
mp 5970 8422 4850
mp 5927 8423 4850
mp 5855 8424 4850
mp 5185 8425 4850
mp 4991 8426 4850
subst 5804 4857 4042 5808 8427
subst 5395 1469 3676 5794 8428
mp 5056 5385 8429
mp 5045 4850 8430
intro 8431
gen 8432
mp 4993 5035 8433
intro 8434
dne 8435
mp 4962 4850 8436
intro 8437
gen 8438
mp 4951 4952 8439
intro 8440
dne 8441
mp 4930 4850 8442
intro 8443
gen 8444
mp 4881 4850 8445
intro 8446
dne 8447
mp 4920 4850 8448
intro 8449
gen 8450
mp 4884 4910 8451
intro 8452
dne 8453
intro 8454
mp 4721 4850 4850
intro 8456
intro 8457
mp 4723 4850 8458
intro 8459
dne 8460
mp 4721 8455 8461
intro 8462
mp 4705 4850 4850
intro 8464
intro 8465
mp 4723 4850 8466
intro 8467
dne 8468
mp 4705 8463 8469
intro 8470
mp 4724 8471 4850
mp 4876 4850 8472
intro 8473
gen 8474
mp 4726 4850 8475
intro 8476
dne 8477
mp 4866 4850 8478
intro 8479
gen 8480
mp 4729 4856 8481
intro 8482
dne 8483
intro 8484
intro 8485
intro 8486
intro 8487
intro 8488
intro 8489
gen 8490
gen 8491
gen 8492
gen 8493
gen 8494
gen 8495
intro 8496
= 1878 2548
imp 8498 89
all 8499
imp 8500 89
= 184 5222
imp 8502 89
all 8503
imp 8504 89
imp 8505 4448
all 8506
all 8507
s 3931
* 8509 5
s 8510
= 874 8511
imp 8512 89
all 8513
imp 8514 89
* 1 8511
+ 8516 549
= 17 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
imp 8524 89
imp 8508 8525
imp 8526 89
imp 8527 89
imp 2005 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8505 4525
all 8537
all 8538
= 1878 8511
imp 8540 89
all 8541
imp 8542 89
+ 8516 542
= 17 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 8551 89
imp 8539 8552
imp 8553 89
imp 8554 89
imp 3720 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8505 2029
all 8564
all 8565
= 592 8511
imp 8567 89
all 8568
imp 8569 89
+ 8516 142
= 17 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8570 8576
imp 8577 89
imp 8578 89
imp 8566 8579
imp 8580 89
imp 8581 89
imp 2005 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
= 695 8511
imp 8591 89
all 8592
imp 8593 89
+ 8516 127
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
= 7 3174
imp 8603 89
all 8604
imp 8605 89
imp 8606 3322
all 8607
imp 8608 89
imp 8602 8609
imp 8610 89
imp 8611 89
imp 2005 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 4661
imp 8590 8621
imp 4596 8622
imp 8563 8623
imp 8536 8624
imp 8501 8625
all 8626
all 8627
all 8628
all 8629
all 8630
imp 4672 8631
all 8632
= 2 2190
imp 8634 89
all 8635
imp 8636 89
imp 2009 5943
all 8638
all 8639
= 874 1992
imp 8641 89
all 8642
imp 8643 89
+ 1997 549
= 17 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8644 8650
imp 8651 89
imp 8652 89
imp 8640 8653
imp 8654 89
imp 8655 89
imp 2005 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 2009 5900
all 8665
all 8666
= 1878 1992
imp 8668 89
all 8669
imp 8670 89
+ 1997 542
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
imp 8679 89
imp 8667 8680
imp 8681 89
imp 8682 89
imp 3720 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 3075 5825
all 8692
all 8693
imp 8694 4585
imp 8695 89
imp 8696 89
imp 2005 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
= 592 1992
imp 8706 89
all 8707
imp 8708 89
+ 1997 142
= 17 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 89
imp 2032 8718
imp 8719 89
imp 8720 89
imp 2005 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 2108 6504
all 8730
imp 8731 89
imp 2340 8732
imp 8733 89
imp 8734 89
imp 2005 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
+ 4650 5036
+ 161 4810
= 8744 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8743 8752
imp 8729 8753
imp 8705 8754
imp 8691 8755
imp 8664 8756
imp 8637 8757
all 8758
all 8759
all 8760
all 8761
all 8762
ind 4672
+ 1321 4651
+ 4303 4653
= 8765 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 2009 4448
all 8774
all 8775
imp 8776 2341
imp 8777 89
imp 8778 89
imp 2005 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 965
spec 3707 2190 4850
spec 8788 142 8789
mp 8664 8790 4850
refl 142
law 8792
subst 1397 142 51 8791 8793
* 51 17
+ 8795 4651
= 8796 8766
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
spec 2353 5 4850
mp 8729 8804 4850
refl 5
law 8806
subst 940 5 51 8805 8807
* 51 51
+ 8809 4651
* 394 17
+ 8811 4653
= 8810 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 2108 3322
all 8820
imp 8821 89
imp 2340 8822
imp 8823 89
imp 8824 89
imp 2005 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 965
= 3385 1961
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 1959 8839
imp 8840 89
imp 8841 2141
imp 8842 89
imp 8843 89
imp 499 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 2108 8852
all 8853
imp 8854 89
imp 2340 8855
imp 8856 89
imp 8857 89
imp 2005 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 965
all 8867
spec 2507 542 4850
spec 8868 394 8869
spec 8834 1 8870
mp 8743 8871 4850
subst 967 1 51 8872 5788
* 17 51
+ 8874 4653
= 8810 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 2009 5825
all 8883
all 8884
= 820 1992
imp 8886 89
all 8887
imp 8888 89
+ 1997 394
= 17 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 89
imp 8885 8898
imp 8899 89
imp 8900 89
imp 2005 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 2009 4569
all 8910
all 8911
imp 8912 2341
imp 8913 89
imp 8914 89
imp 2005 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 965
spec 3707 5262 4850
spec 8924 17 8925
imp 541 4569
all 8927
all 8928
* 313 5
s 8930
= 1878 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 542
= 17 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
imp 8944 89
imp 8929 8945
imp 8946 89
imp 8947 89
imp 2005 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 2009 4525
all 8957
all 8958
imp 8959 2341
imp 8960 89
imp 8961 89
imp 3720 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 206
imp 6177 3721
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 3740
imp 8976 89
imp 8978 3754
imp 8979 89
imp 8977 8980
imp 8981 89
imp 355 8982
imp 2009 8983
all 8984
all 8985
imp 8986 2341
imp 8987 89
imp 8988 89
imp 3720 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 206
all 8998
imp 6347 844
= 6361 856
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 6359 9005
imp 9006 89
imp 6355 9007
imp 9008 89
imp 9000 9009
imp 9010 89
imp 9011 3721
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 3740
imp 9016 89
imp 9018 3754
imp 9019 89
imp 9017 9020
imp 9021 89
imp 355 9022
imp 2009 9023
all 9024
all 9025
imp 9026 2341
imp 9027 89
imp 9028 89
imp 3720 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 206
all 9038
all 9039
spec 3777 2548 4850
spec 9040 2190 9041
spec 8999 753 9042
spec 8971 127 9043
mp 8691 9044 4850
subst 8956 127 0 9045 4850
mp 8909 8926 9046
refl 17
law 9048
subst 920 17 51 9047 9049
= 8810 5388
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
refl 8809
law 9058
= 5795 5388
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
spec 1657 2548 4850
spec 9066 8809 9067
subst 9057 8809 8809 9059 9068
subst 8882 51 17 9050 9069
subst 8819 51 1 8873 9070
subst 8803 51 5 8808 9071
subst 8773 51 142 8794 9072
intro 9073
intro 9074
intro 9075
intro 9076
intro 9077
intro 9078
gen 9079
gen 9080
gen 9081
gen 9082
gen 9083
mp 8763 8764 9084
imp 3504 6122
all 9086
all 9087
imp 3219 89
imp 9088 9089
imp 9090 89
imp 9091 89
imp 2005 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 713 6315
all 9103
all 9104
imp 9105 2048
imp 9106 89
imp 9107 89
imp 2005 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
spec 3876 2548 4850
spec 9119 394 9120
* 549 142
+ 9122 5098
+ 4303 5100
= 9123 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 3516 6392
all 9132
all 9133
= 695 5830
imp 9135 89
all 9136
imp 9137 89
+ 5835 127
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
imp 9146 89
imp 9134 9147
imp 9148 89
imp 9149 89
imp 3720 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 713 6637
all 9161
all 9162
imp 9163 2048
imp 9164 89
imp 9165 89
imp 3720 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 6850 3937
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 3740
imp 9182 89
imp 9184 3754
imp 9185 89
imp 9183 9186
imp 9187 89
imp 355 9188
imp 713 9189
all 9190
all 9191
imp 9192 2048
imp 9193 89
imp 9194 89
imp 3720 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
all 9206
imp 7061 3911
= 7075 3919
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 7073 9213
imp 9214 89
imp 7069 9215
imp 9216 89
imp 9208 9217
imp 9218 89
imp 9219 3937
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 3740
imp 9224 89
imp 9226 3754
imp 9227 89
imp 9225 9228
imp 9229 89
imp 355 9230
imp 713 9231
all 9232
all 9233
imp 9234 2048
imp 9235 89
imp 9236 89
imp 3720 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
all 9248
all 9249
spec 4029 3302 4850
spec 9250 3263 9251
spec 9207 2548 9252
spec 9177 542 9253
* 720 394
+ 9255 5127
* 542 142
+ 9257 5129
= 9256 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 713 6681
all 9266
all 9267
imp 9268 2048
imp 9269 89
imp 9270 89
imp 2005 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 713 6913
all 9282
all 9283
imp 9284 2048
imp 9285 89
imp 9286 89
imp 2005 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
spec 3876 7717 4850
spec 9298 1 9299
* 753 542
+ 9301 6750
* 549 394
+ 9303 5868
= 9302 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 5409 89
all 9312
spec 2103 720 4850
* 2190 549
+ 9315 7007
* 720 542
+ 9317 4493
= 9316 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
* 313 4484
s 9326
= 7 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 5
= 6155 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
imp 9340 2141
imp 9341 89
imp 9342 89
imp 499 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 6258 9351
all 9352
imp 9353 89
imp 5458 9354
imp 9355 89
imp 9356 89
imp 2005 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
* 3291 3302
s 9366
= 7 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 5
= 3385 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
= 542 59
imp 9381 89
imp 9380 9382
imp 9383 89
imp 9384 89
imp 9365 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
s 3291
* 9393 5
s 9394
= 874 9395
imp 9396 89
all 9397
imp 9398 89
* 1 9395
+ 9400 549
= 17 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9399 9406
imp 9407 89
= 7 5193
imp 9409 89
all 9410
imp 9411 89
* 313 4432
s 9413
= 7 9414
imp 9415 89
all 9416
imp 9417 89
* 1 9414
+ 9419 5
= 4479 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9418 9425
imp 9426 89
imp 9427 2141
imp 9428 89
imp 9429 89
imp 499 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9412 9438
all 9439
imp 9440 89
imp 9408 9441
imp 9442 89
imp 9443 89
imp 2005 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
s 5193
* 9453 5
s 9454
= 695 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 127
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
= 7 5443
imp 9469 89
all 9470
imp 9471 89
* 313 4479
s 9473
= 7 9474
imp 9475 89
all 9476
imp 9477 89
* 1 9474
+ 9479 5
= 4484 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9478 9485
imp 9486 89
imp 9487 2141
imp 9488 89
imp 9489 89
imp 499 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9472 9498
all 9499
imp 9500 89
imp 9468 9501
imp 9502 89
imp 9503 89
imp 2005 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
* 313 6155
s 9513
= 7 9514
imp 9515 89
all 9516
imp 9517 89
* 1 9514
+ 9519 5
= 6351 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9518 9525
imp 9526 89
imp 9527 2141
imp 9528 89
imp 9529 89
imp 499 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 6493 9538
all 9539
imp 9540 89
imp 6465 9541
imp 9542 89
imp 9543 89
imp 2005 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
* 5193 3385
s 9553
= 7 9554
imp 9555 89
all 9556
imp 9557 89
* 1 9554
+ 9559 5
= 3392 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9558 9565
imp 9566 89
imp 9567 2599
imp 9568 89
imp 9569 89
imp 9552 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9512 9578
imp 2512 9351
all 9580
imp 9581 89
imp 2366 9582
imp 9583 89
imp 9584 89
imp 2005 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
* 313 6351
s 9594
= 7 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 5
= 6596 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 9608 2141
imp 9609 89
imp 9610 89
imp 499 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 799 9619
all 9620
imp 9621 89
imp 2541 9622
imp 9623 89
imp 9624 89
imp 2005 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
* 591 3392
s 9634
= 7 9635
imp 9636 89
all 9637
imp 9638 89
* 1 9635
+ 9640 5
= 4432 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9639 9646
imp 9647 89
imp 9648 2599
imp 9649 89
imp 9650 89
imp 9633 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9593 9659
all 9660
= 6351 2275
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 2273 9666
imp 9667 89
imp 9668 2141
imp 9669 89
imp 9670 89
imp 499 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 2512 9679
all 9680
imp 9681 89
imp 2366 9682
imp 9683 89
imp 9684 89
imp 2005 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
= 6828 2550
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 2547 9698
imp 9699 89
imp 9700 2141
imp 9701 89
imp 9702 89
imp 499 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 799 9711
all 9712
imp 9713 89
imp 2541 9714
imp 9715 89
imp 9716 89
imp 2005 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
= 4479 2590
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 2588 9730
imp 9731 89
imp 9732 2599
imp 9733 89
imp 9734 89
imp 9725 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9693 9743
all 9744
all 9745
spec 2614 2548 4850
spec 9746 2190 9747
spec 9661 753 9748
spec 9579 142 9749
mp 9452 9750 4850
* 2548 720
+ 9752 7192
* 753 549
+ 9754 6164
= 9753 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
* 3263 753
+ 9763 7483
* 2190 720
+ 9765 6360
= 9764 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
* 5193 4432
s 9774
= 7 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 5
= 4479 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
imp 9788 210
imp 9789 89
imp 9790 89
all 9791
= 5982 4479
imp 9793 89
all 9794
imp 9795 89
= 6126 4484
imp 9797 89
all 9798
imp 9799 89
* 5443 4479
s 9801
= 7 9802
imp 9803 89
all 9804
imp 9805 89
* 1 9802
+ 9807 5
= 4484 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9806 9813
imp 9814 89
imp 9815 210
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9567 9820
imp 9800 9821
* 183 3392
s 9823
= 7 9824
imp 9825 89
all 9826
imp 9827 89
* 1 9824
+ 9829 5
= 4432 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9828 9835
imp 9836 89
imp 9340 210
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9837 9842
imp 6777 9843
all 9844
spec 9845 2548 4850
spec 9822 1 9846
mp 9796 9847 4850
mp 9380 9848 4850
* 3302 2190
+ 9850 7678
* 2548 753
+ 9852 6605
= 9851 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
* 6155 5193
= 1 9861
imp 6592 9862
* 6351 5443
= 6606 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 6604 9869
imp 9870 89
imp 6600 9871
imp 9872 89
imp 9863 9873
imp 9874 89
imp 9875 6625
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
+ 5069 7893
* 3263 2190
+ 9883 6837
= 9882 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
* 542 4484
= 184 6178
imp 9893 89
all 9894
imp 9895 89
imp 9896 7572
all 9897
all 9898
s 5882
* 9900 5
s 9901
= 6319 9902
imp 9903 89
all 9904
imp 9905 89
* 1 9902
+ 9907 3385
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9906 9913
imp 9914 89
imp 9915 89
imp 9899 9916
imp 9917 89
imp 9918 89
imp 2005 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 6299 7572
all 9928
all 9929
= 4182 6321
imp 9931 89
all 9932
imp 9933 89
+ 6326 753
= 17 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
imp 9942 89
imp 9930 9943
imp 9944 89
imp 9945 89
imp 2005 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 6545 7787
all 9955
all 9956
= 5223 6566
imp 9958 89
all 9959
imp 9960 89
+ 6571 2190
= 17 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9961 9967
imp 9968 89
imp 9969 89
imp 9957 9970
imp 9971 89
imp 9972 89
imp 2005 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
= 184 6374
imp 9982 89
all 9983
imp 9984 89
imp 9985 7787
all 9986
all 9987
s 4507
* 9989 5
s 9990
= 695 9991
imp 9992 89
all 9993
imp 9994 89
* 1 9991
+ 9996 127
= 17 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9995 10002
imp 10003 89
imp 10004 89
imp 9988 10005
imp 10006 89
imp 10007 89
imp 2005 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
* 549 6155
= 1 10017
imp 10016 10018
imp 9981 10019
imp 6777 7987
all 10021
all 10022
imp 10023 6943
imp 10024 89
imp 10025 89
imp 2005 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
= 184 6619
imp 10035 89
all 10036
imp 10037 89
imp 10038 7987
all 10039
all 10040
s 6178
* 10042 5
s 10043
= 695 10044
imp 10045 89
all 10046
imp 10047 89
* 1 10044
+ 10049 127
= 17 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10048 10055
imp 10056 89
imp 10057 89
imp 10041 10058
imp 10059 89
imp 10060 89
imp 2005 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
= 1 6778
imp 10069 10070
imp 10034 10071
all 10072
imp 2382 8174
all 10074
all 10075
imp 10076 2445
imp 10077 89
imp 10078 89
imp 2005 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 4104 8174
all 10088
all 10089
imp 10090 4120
imp 10091 89
imp 10092 89
imp 2005 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 1 7031
imp 10101 10102
imp 10087 10103
all 10104
all 10105
spec 4138 4484 4850
spec 10106 3263 10107
spec 10073 542 10108
spec 10020 2548 10109
mp 9954 10110 4850
mp 9927 10111 4850
subst 5232 2548 9892 10112 5265
* 753 6596
* 10114 17
+ 10115 7893
= 10116 9884
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
* 3291 127
= 1 753
imp 9896 2029
all 10126
all 10127
= 5257 9902
imp 10129 89
all 10130
imp 10131 89
+ 9907 2548
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
imp 10140 89
imp 10128 10141
imp 10142 89
imp 10143 89
imp 2005 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 1878 6321
imp 10153 89
all 10154
imp 10155 89
+ 6326 542
= 17 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
imp 10156 10162
imp 10163 89
imp 10164 89
imp 6453 10165
imp 10166 89
imp 10167 89
imp 2005 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
= 874 6566
imp 10177 89
all 10178
imp 10179 89
+ 6571 549
= 17 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10180 10186
imp 10187 89
imp 10188 89
imp 6698 10189
imp 10190 89
imp 10191 89
imp 2005 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 9985 2029
all 10201
all 10202
imp 10203 10005
imp 10204 89
imp 10205 89
imp 2005 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
* 5193 142
= 1 10215
imp 10214 10216
imp 10200 10217
imp 10038 2029
all 10219
all 10220
imp 10221 10058
imp 10222 89
imp 10223 89
imp 2005 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
= 1 5444
imp 10232 10233
imp 6954 10234
all 10235
spec 4158 3263 4850
spec 10236 127 10237
spec 10218 720 10238
mp 10176 10239 4850
mp 10152 10240 4850
refl 720
law 10242
subst 10125 720 10124 10241 10243
* 5882 542
* 10114 10245
+ 10246 7893
* 3263 17
+ 10248 6837
= 10247 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
refl 549
law 10257
subst 4787 549 69 4850 10258
* 3263 8811
+ 10260 6837
= 10247 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
subst 940 5 208 4850 8807
* 17 1471
+ 10270 6837
= 10247 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
= 1 2190
imp 4431 7663
all 10280
all 10281
imp 10282 4467
imp 10283 89
imp 10284 89
imp 2005 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
= 5982 4453
imp 10294 89
all 10295
imp 10296 89
+ 4458 3263
= 17 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10297 10303
imp 10304 89
imp 10305 89
imp 10282 10306
imp 10307 89
imp 10308 89
imp 2005 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 3504 7878
all 10318
all 10319
= 6126 3176
imp 10321 89
all 10322
imp 10323 89
+ 3181 3302
= 17 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10324 10330
imp 10331 89
imp 10332 89
imp 10320 10333
imp 10334 89
imp 10335 89
imp 2005 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10320 9089
imp 10345 89
imp 10346 89
imp 2005 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
= 2190 1
imp 10355 10356
imp 10344 10357
imp 3516 8078
all 10359
all 10360
= 592 5830
imp 10362 89
all 10363
imp 10364 89
+ 5835 142
= 17 10366
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10365 10371
imp 10372 89
imp 10373 89
imp 10361 10374
imp 10375 89
imp 10376 89
imp 2005 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10361 9147
imp 10386 89
imp 10387 89
imp 2005 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 119
imp 10385 10397
all 10398
+ 7591 7591
* 5 10400
s 10401
+ 10402 1
= 10403 2015
imp 10404 89
all 10405
imp 10406 89
+ 2020 10401
= 142 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10407 10413
imp 10414 89
imp 355 10415
imp 2382 10416
all 10417
all 10418
imp 10419 2445
imp 10420 89
imp 10421 89
imp 2005 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10419 2398
imp 10431 89
imp 10432 89
imp 2005 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 119
imp 10430 10442
all 10443
all 10444
spec 4099 6420 4850
spec 10445 394 10446
spec 10399 753 10447
spec 10358 142 10448
imp 541 7878
all 10450
all 10451
= 6126 8931
imp 10453 89
all 10454
imp 10455 89
+ 8936 3302
= 17 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10456 10462
imp 10463 89
imp 10464 89
imp 10452 10465
imp 10466 89
imp 10467 89
imp 2005 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
= 2190 593
imp 9880 10477
= 2190 394
imp 9881 10479
imp 10480 89
imp 10478 10481
imp 9896 7632
all 10483
all 10484
= 6126 9902
imp 10486 89
all 10487
imp 10488 89
+ 9907 3302
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 89
imp 10485 10498
imp 10499 89
imp 10500 89
imp 3720 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 6299 7632
all 10510
all 10511
= 3932 6321
imp 10513 89
all 10514
imp 10515 89
+ 6326 720
= 17 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 10516 10522
imp 10523 89
imp 10524 89
imp 10512 10525
imp 10526 89
imp 10527 89
imp 3720 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 6545 7847
all 10537
all 10538
= 4182 6566
imp 10540 89
all 10541
imp 10542 89
+ 6571 753
= 17 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
imp 10551 89
imp 10539 10552
imp 10553 89
imp 10554 89
imp 3720 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 9985 7847
all 10564
all 10565
imp 10566 10005
imp 10567 89
imp 10568 89
imp 3720 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
= 1 9864
imp 6824 10578
* 6596 5882
= 6838 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 6836 10585
imp 10586 89
imp 6832 10587
imp 10588 89
imp 10579 10589
imp 10590 89
imp 10591 6857
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 1 1877
imp 10596 10597
imp 10596 89
imp 10599 1781
imp 10600 89
imp 10598 10601
imp 10602 89
imp 10577 10603
imp 10563 10604
imp 6777 8047
all 10606
all 10607
imp 10608 6943
imp 10609 89
imp 10610 89
imp 3720 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10038 8047
all 10620
all 10621
imp 10622 10058
imp 10623 89
imp 10624 89
imp 3720 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
= 1 10580
imp 7061 10634
* 6828 4507
= 7075 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 7073 10641
imp 10642 89
imp 7069 10643
imp 10644 89
imp 10635 10645
imp 10646 89
imp 10647 7094
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 818
imp 10652 89
imp 10654 967
imp 10655 89
imp 10653 10656
imp 10657 89
imp 10633 10658
imp 10619 10659
all 10660
s 7806
+ 10662 1
= 10663 5
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 8215 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 3740
imp 10673 89
imp 10675 3754
imp 10676 89
imp 10674 10677
imp 10678 89
imp 355 10679
imp 2382 10680
all 10681
all 10682
imp 10683 2445
imp 10684 89
imp 10685 89
imp 3720 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 4104 10680
all 10695
all 10696
imp 10697 4120
imp 10698 89
imp 10699 89
imp 3720 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 1 7076
imp 7360 10709
* 7065 591
= 7374 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 7372 10716
imp 10717 89
imp 7368 10718
imp 10719 89
imp 10710 10720
imp 10721 89
imp 10722 7393
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 818
imp 10727 89
imp 10729 967
imp 10730 89
imp 10728 10731
imp 10732 89
imp 10708 10733
imp 10694 10734
all 10735
all 10736
* 8006 183
= 1 10738
imp 8321 10739
* 8193 313
= 8333 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 8331 10746
imp 10747 89
imp 8327 10748
imp 10749 89
imp 10740 10750
imp 10751 89
imp 10752 4187
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 3740
imp 10757 89
imp 10759 3754
imp 10760 89
imp 10758 10761
imp 10762 89
imp 355 10763
imp 2382 10764
all 10765
all 10766
imp 10767 2445
imp 10768 89
imp 10769 89
imp 3720 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 4104 10764
all 10779
all 10780
imp 10781 4120
imp 10782 89
imp 10783 89
imp 3720 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 1 7375
imp 7587 10793
* 7364 591
= 7601 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 7599 10800
imp 10801 89
imp 7595 10802
imp 10803 89
imp 10794 10804
imp 10805 89
imp 10806 4214
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 818
imp 10811 89
imp 10813 967
imp 10814 89
imp 10812 10815
imp 10816 89
imp 10792 10817
imp 10778 10818
all 10819
all 10820
all 10821
= 8323 0
imp 10823 4162
v n30
= 246 10825
imp 10826 89
all 10827
imp 10828 89
= 7 10825
imp 10830 89
all 10831
imp 10832 89
* 10825 1
+ 10834 5
= 10835 4170
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10833 10840
imp 10841 89
imp 10829 10842
imp 10843 89
imp 10824 10844
imp 10845 89
imp 10846 4187
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 3740
imp 10851 89
imp 10853 3754
imp 10854 89
imp 10852 10855
imp 10856 89
imp 355 10857
imp 2382 10858
all 10859
all 10860
imp 10861 2445
imp 10862 89
imp 10863 89
imp 3720 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 4104 10858
all 10873
all 10874
imp 10875 4120
imp 10876 89
imp 10877 89
imp 3720 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 7802 1800
= 7816 1802
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 7814 10892
imp 10893 89
imp 7810 10894
imp 10895 89
imp 10887 10896
imp 10897 89
imp 10898 4214
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10903 818
imp 10903 89
imp 10905 967
imp 10906 89
imp 10904 10907
imp 10908 89
imp 10886 10909
imp 10872 10910
all 10911
all 10912
all 10913
all 10914
spec 4282 6155 4850
spec 10915 4484 10916
spec 10822 4479 10917
spec 10737 3263 10918
spec 10661 394 10919
spec 10605 2190 10920
mp 10536 10921 4850
mp 10509 10922 4850
mp 10480 4850 4850
intro 10924
intro 10925
mp 10482 10923 10926
intro 10927
dne 10928
mp 9881 10929 4850
subst 10476 2190 394 10930 4850
mp 10317 10449 10931
mp 10293 10932 4850
refl 753
law 10934
subst 10279 753 142 10933 10935
+ 17 6837
= 10247 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
* 161 208
* 142 235
* 4303 6
= 10947 1
* 1 1321
+ 10949 1321
* 394 1413
= 1 10951
= 10951 1
* 1 17
+ 10954 17
* 142 10955
+ 4132 127
* 394 10957
= 10958 1
* 142 10954
+ 10960 161
* 394 4132
+ 10962 4303
= 10963 1
+ 10949 161
* 5 1598
+ 10966 4303
+ 10966 1
= 10967 10968
* 1 394
= 1053 10970
spec 66 142 4850
spec 10971 17 10972
refl 10965
law 10974
subst 10969 161 1321 10973 10975
+ 1 4303
= 10963 10977
= 10962 1
* 1 161
* 5 4303
= 10981 59
refl 10980
law 10983
subst 10982 161 1321 10973 10984
* 1 142
* 10986 17
* 3779 1
* 5 1053
= 10988 10989
spec 86 1 4850
spec 85 142 10991
spec 10990 17 10992
* 1086 17
* 1051 127
= 10995 4072
spec 10971 1 10972
refl 10994
law 10998
subst 10996 1086 10986 10997 10999
= 1 10995
* 1051 1
* 394 59
= 11002 11003
* 1599 1
* 542 59
= 11005 11006
all 11007
spec 86 142 4850
spec 11008 1 11009
spec 11004 17 11010
subst 11001 10994 10960 11011 10999
subst 10979 10994 10987 11000 11012
subst 10979 10987 10980 10993 11013
subst 10979 10980 10949 10985 11014
refl 10961
law 11016
subst 10978 10960 10949 11015 11017
subst 10964 10965 10950 10976 11018
+ 4132 1
* 394 11020
+ 10962 1053
= 11021 11022
* 542 8
+ 1599 1469
= 11024 11025
all 11026
spec 74 142 4850
spec 11027 10954 11028
spec 11023 17 11029
subst 10959 10961 10950 11019 11030
= 10951 1053
= 1413 1
* 17 246
* 127 5345
= 11035 1
+ 17 10954
+ 1 127
= 128 11038
spec 15 17 4850
spec 11039 10954 11040
+ 8874 70
* 127 51
+ 11043 163
= 11044 1
+ 17 70
+ 127 163
= 11047 128
= 268 4072
spec 66 17 4850
spec 11049 1 11050
refl 11046
law 11052
subst 11048 70 10954 11051 11053
+ 1 163
= 11044 11055
spec 53 17 4850
refl 11042
law 11058
subst 11056 8874 17 11057 11059
subst 11045 11046 11037 11054 11060
* 127 246
+ 11043 268
= 11062 11063
* 142 8
+ 1084 1086
= 11065 11066
all 11067
spec 74 17 4850
spec 11068 51 11069
spec 11064 1 11070
subst 11036 11042 11037 11061 11071
subst 11036 11037 10955 11041 11072
= 1413 268
+ 1 51
spec 15 1 4850
spec 14 51 11076
+ 5 51
= 1 11078
= 11078 1
+ 1 0
s 11081
+ 5 0
s 11083
= 11084 208
add0 1
law 11086
refl 11082
law 11088
subst 11085 11081 1 11087 11089
addS 1 0
law 11091
subst 11080 11082 208 11090 11092
refl 11075
law 11094
subst 11079 11075 208 11093 11095
subst 2931 11075 246 11077 11096
refl 235
law 11098
subst 11074 208 246 11097 11099
subst 11033 11034 10955 11073 11100
refl 10946
law 11102
subst 11032 235 10955 11101 11103
subst 10953 10956 10950 11031 11104
subst 10952 10946 10950 11105 11103
* 1321 246
* 1598 5345
= 11108 1
+ 1321 10949
+ 1598 1
+ 1 1598
= 11111 11112
spec 15 1321 4850
spec 11113 10949 11114
* 1321 51
* 1321 1
+ 11116 11117
* 1598 51
* 1598 5
+ 11119 11120
= 11121 1
+ 1321 11117
+ 1598 11120
= 11124 11111
= 11120 1
* 17 10986
* 127 3779
= 11128 1
* 10954 142
* 4132 1
* 5 268
= 11131 11132
spec 85 17 10991
spec 11133 142 11134
* 70 142
* 163 394
= 11137 10970
refl 11136
law 11139
subst 11138 70 10954 11051 11140
= 1 11137
* 163 1
* 127 59
= 11143 11144
* 1084 1
* 142 59
= 11146 11147
all 11148
spec 86 17 4850
spec 11149 1 11150
spec 11145 142 11151
subst 11142 11136 11127 11152 11140
subst 11129 11136 11130 11141 11153
subst 11129 11130 10949 11135 11154
* 17 1086
* 127 1051
= 11157 268
refl 11156
law 11159
subst 11158 1086 10986 10997 11160
* 1598 1
* 127 1053
= 11162 11163
spec 11149 142 11150
spec 11164 1 11165
subst 11126 11156 11127 11161 11166
subst 11126 11127 10949 11155 11167
refl 11123
law 11169
subst 11125 11117 10949 11168 11170
+ 1 11120
= 11121 11172
spec 53 1321 4850
refl 11118
law 11175
subst 11173 11116 1321 11174 11176
subst 11122 11123 11110 11171 11177
* 1598 246
+ 11119 11162
= 11179 11180
* 142 542
* 11182 8
* 11182 5
* 11182 1
+ 11184 11185
= 11183 11186
all 11187
spec 74 1321 4850
spec 11188 51 11189
spec 11181 1 11190
subst 11109 11118 11110 11178 11191
subst 11109 11110 10950 11115 11192
* 1321 208
* 1598 6
= 11195 11162
refl 11194
law 11197
subst 11196 208 246 11097 11198
* 1 6
= 10947 11200
refl 10945
law 11202
subst 11201 161 1321 10973 11203
subst 10948 11194 11107 11199 11204
subst 10948 11107 10950 11193 11205
subst 10948 10950 10946 11106 11206
+ 17 7893
* 9303 313
+ 11209 6837
= 11208 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
* 4484 3291
* 4650 11218
* 9892 10124
* 9122 9861
= 11221 1
* 3263 4484
* 542 11223
* 127 11224
* 127 9892
+ 11225 11226
* 10017 10215
= 1 11228
= 11228 1
* 127 3263
+ 127 11231
* 9892 11232
* 142 3302
+ 142 11234
* 10017 11235
= 11236 1
+ 11226 11225
* 142 10017
+ 11239 1
+ 1 11239
= 11240 11241
spec 15 11226 4850
spec 11242 11225 11243
* 9892 127
* 9892 11231
+ 11245 11246
* 10017 142
* 10017 11234
+ 11248 11249
= 11250 1
+ 11226 11246
+ 11239 11249
= 11253 11240
= 11249 1
* 127 11223
* 542 11256
* 3302 6155
* 142 11258
* 549 11259
= 11260 1
* 127 542
* 11262 11223
* 142 549
* 11264 1
* 142 800
= 11265 11266
all 11004
spec 86 127 4850
spec 11268 542 11269
spec 11267 11223 11270
* 4650 11223
* 9122 11258
* 1 11258
= 11273 11274
spec 5791 127 5792
refl 11272
law 11277
subst 11275 4650 11262 11276 11278
= 1 11273
* 9122 1
* 549 1086
= 11281 11282
* 4857 1
* 720 59
= 11284 11285
all 11286
spec 86 542 4850
spec 11287 127 11288
spec 11283 11223 11289
subst 11280 11272 11257 11290 11278
subst 11261 11272 11263 11279 11291
subst 11261 11263 11225 11271 11292
* 4484 11231
* 542 11294
* 6155 11234
* 549 11296
= 11297 800
= 11296 1
* 4484 3263
* 127 11300
* 6155 3302
* 142 11302
= 11303 1086
* 1 6155
= 6164 11305
spec 66 4484 4850
spec 11306 3263 11307
refl 11301
law 11309
subst 11304 11300 11223 11308 11310
* 127 4484
* 11312 3263
* 142 6155
* 11314 1
* 142 6164
= 11315 11316
spec 11268 4484 11269
spec 11317 3263 11318
* 4484 127
* 11320 3263
* 6155 142
* 11322 3302
* 1 3302
= 11323 11324
spec 11306 127 11307
refl 11321
law 11327
subst 11325 11320 11312 11326 11328
= 1 11323
* 11322 1
* 6155 1086
= 11331 11332
* 7483 1
* 6351 59
= 11334 11335
all 11336
spec 86 4484 4850
spec 11337 127 11338
spec 11333 3263 11339
subst 11330 11321 11294 11340 11328
subst 11299 11321 11313 11329 11341
subst 11299 11313 11301 11319 11342
subst 11299 11301 11256 11311 11343
refl 11295
law 11345
subst 11298 11294 11256 11344 11346
* 10017 1
* 549 6164
= 11348 11349
spec 11287 4484 11288
spec 11350 11231 11351
subst 11255 11295 11257 11347 11352
subst 11255 11257 11225 11293 11353
refl 11252
law 11355
subst 11254 11246 11225 11354 11356
+ 1 11249
= 11250 11358
= 11248 1
* 542 11312
* 549 11314
= 11362 1
* 11262 4484
spec 11267 4484 11270
* 4650 4484
* 9122 6155
= 11367 11305
refl 11366
law 11369
subst 11368 4650 11262 11276 11370
= 1 11367
spec 11283 4484 11289
subst 11372 11366 11361 11373 11370
subst 11363 11366 11364 11371 11374
subst 11363 11364 11226 11365 11375
* 542 11320
* 549 11322
= 11378 800
refl 11377
law 11380
subst 11379 11320 11312 11326 11381
spec 11350 127 11351
subst 11360 11377 11361 11382 11383
subst 11360 11361 11226 11376 11384
refl 11247
law 11386
subst 11359 11245 11226 11385 11387
subst 11251 11252 11238 11357 11388
* 10017 143
+ 11248 11348
= 11390 11391
* 720 6351
* 11393 8
* 11393 5
* 11393 1
+ 11395 11396
= 11394 11397
all 11398
spec 74 9892 4850
spec 11399 127 11400
spec 11392 11231 11401
subst 11237 11247 11238 11389 11402
subst 11237 11238 11227 11244 11403
= 11228 11348
= 10215 1
+ 51 3263
* 11407 127
+ 51 3302
* 11409 142
= 11410 1
* 51 127
+ 11412 6273
* 51 142
* 3302 142
+ 11414 11415
= 11416 1
+ 127 6273
+ 142 11415
= 11419 143
= 4810 11324
spec 66 3263 4850
spec 11421 127 11422
refl 11418
law 11424
subst 11420 6273 11231 11423 11425
+ 1 11415
= 11416 11427
spec 56 127 4850
refl 11413
law 11430
subst 11428 11412 127 11429 11431
subst 11417 11418 11232 11426 11432
* 11409 1
+ 55 4810
= 11434 11435
* 5345 1
+ 55 59
= 11437 11438
all 11439
spec 80 51 4850
spec 11440 3263 11441
spec 11436 127 11442
subst 11411 11413 11232 11433 11443
= 10215 10986
= 5193 1
+ 3263 51
+ 1 3302
= 6291 11448
spec 15 3263 4850
spec 11449 51 11450
+ 3302 51
= 1 11452
= 11452 1
+ 3263 0
s 11455
+ 3302 0
s 11457
= 11458 208
add0 3263
law 11460
refl 11456
law 11462
subst 11459 11455 3263 11461 11463
addS 3263 0
law 11465
subst 11454 11456 3291 11464 11466
refl 11447
law 11468
subst 11453 11447 3291 11467 11469
subst 11446 11447 11407 11451 11470
refl 10124
law 11472
subst 11445 3291 11407 11471 11473
subst 11406 11408 11232 11444 11474
refl 11220
law 11476
subst 11405 10124 11232 11475 11477
subst 11230 11233 11227 11404 11478
subst 11229 11220 11227 11479 11477
+ 11223 4484
* 11262 11481
+ 11258 6155
* 11264 11483
= 11484 1
+ 11263 11364
* 11264 11258
* 11264 6155
+ 11487 11488
= 11489 1
+ 11225 11364
* 549 11258
* 142 11492
+ 11493 11488
+ 11493 1
= 11494 11495
refl 11491
law 11497
subst 11496 11364 11226 11365 11498
+ 1 11488
= 11489 11500
refl 11486
law 11502
subst 11501 11263 11225 11271 11503
subst 11490 11491 11227 11499 11504
+ 11258 1
* 11264 11506
+ 11487 11265
= 11507 11508
* 394 720
* 11510 8
* 11510 5
* 11510 1
+ 11512 11513
= 11511 11514
all 11515
spec 74 11262 4850
spec 11516 11223 11517
spec 11509 4484 11518
subst 11485 11486 11227 11505 11519
* 11262 11218
* 11264 9861
= 11522 11265
= 9861 1
* 4484 11407
* 6155 11409
= 11526 1
+ 4484 11223
+ 6155 1
+ 1 6155
= 11529 11530
spec 15 4484 4850
spec 11531 11223 11532
* 4484 51
+ 11534 11300
* 6155 51
+ 11536 11302
= 11537 1
+ 4484 11300
+ 6155 11302
= 11540 11529
refl 11539
law 11542
subst 11541 11300 11223 11308 11543
+ 1 11302
= 11537 11545
spec 53 4484 4850
refl 11535
law 11548
subst 11546 11534 4484 11547 11549
subst 11538 11539 11528 11544 11550
* 6155 246
+ 11536 6164
= 11552 11553
* 6351 8
+ 7483 6360
= 11555 11556
all 11557
spec 74 4484 4850
spec 11558 51 11559
spec 11554 3263 11560
subst 11527 11535 11528 11551 11561
subst 11527 11528 11481 11533 11562
= 9861 6164
refl 11218
law 11565
subst 11564 3291 11407 11471 11566
subst 11524 11525 11481 11563 11567
refl 11521
law 11569
subst 11523 11218 11481 11568 11570
* 1 9861
= 11221 11572
refl 11219
law 11574
subst 11573 4650 11262 11276 11575
subst 11222 11521 11482 11571 11576
subst 11222 11482 11227 11520 11577
subst 11222 11227 11220 11480 11578
+ 9864 7678
+ 183 6605
= 11580 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
+ 9255 7678
+ 9257 6605
= 11589 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
+ 9301 7893
+ 9303 6837
= 11598 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
+ 10580 7893
= 11607 10937
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
* 9301 10580
+ 11615 7893
* 9303 17
+ 11617 6837
= 11616 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11614 11625
imp 11606 11626
+ 9315 8093
+ 9317 7074
= 11628 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
+ 127 8093
+ 17 7074
= 11637 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
* 9315 127
+ 11646 8093
* 9317 17
+ 11648 7074
= 11647 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11645 11656
imp 11636 11657
all 11658
+ 9752 8242
+ 142 7373
= 11660 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
+ 127 8242
+ 17 7373
= 11669 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
* 9752 127
+ 11678 8242
= 11679 8244
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11677 11686
imp 11668 11687
all 11688
all 11689
+ 394 8371
+ 142 7600
= 11691 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
+ 127 8371
+ 17 7600
= 11700 11701
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
+ 4303 8371
= 11709 8373
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11708 11716
imp 11699 11717
all 11718
all 11719
all 11720
spec 4318 6155 4850
spec 11721 4650 11722
spec 11690 161 11723
spec 11659 11218 11724
spec 11627 208 11725
= 820 6321
imp 11727 89
all 11728
imp 11729 89
+ 6326 394
= 17 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11730 11736
imp 11737 89
imp 11738 9541
imp 11739 89
imp 11740 89
imp 2005 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 6291 4484
imp 11750 89
all 11751
imp 11752 89
= 6537 6155
imp 11754 89
all 11755
imp 11756 89
= 3932 3176
imp 11758 89
all 11759
imp 11760 89
+ 3181 720
= 17 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11761 11767
imp 11768 89
imp 11769 89
imp 10320 11770
imp 11771 89
imp 11772 89
imp 2005 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 5867 9619
all 11782
imp 11783 89
imp 6734 11784
imp 11785 89
imp 11786 89
imp 2005 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
* 549 17
+ 11796 6837
= 11598 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11795 11804
imp 10200 11805
imp 11781 11806
imp 10563 11807
imp 9981 11808
imp 11757 11809
= 6769 6351
imp 11811 89
all 11812
imp 11813 89
= 5257 6798
imp 11815 89
all 11816
imp 11817 89
+ 6803 2548
= 17 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 11826 89
imp 10023 11827
imp 11828 89
imp 11829 89
imp 2005 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
= 5223 6798
imp 11839 89
all 11840
imp 11841 89
+ 6803 2190
= 17 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
imp 11850 89
imp 10608 11851
imp 11852 89
imp 11853 89
imp 3720 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 10361 5844
imp 11863 89
imp 11864 89
imp 2005 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
* 313 6596
s 11874
= 7 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 5
= 6828 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
imp 11888 2141
imp 11889 89
imp 11890 89
imp 499 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 4492 11899
all 11900
imp 11901 89
imp 6966 11902
imp 11903 89
imp 11904 89
imp 2005 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
* 2190 127
+ 11914 8093
* 720 17
+ 11916 7074
= 11915 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11913 11924
imp 6954 11925
imp 11873 11926
imp 11862 11927
imp 11838 11928
imp 11814 11929
all 11930
+ 4432 1
= 11932 6596
imp 11933 89
all 11934
imp 11935 89
= 184 6351
imp 11937 89
all 11938
imp 11939 89
imp 11940 8174
all 11941
all 11942
* 6374 5
s 11944
= 5982 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 3263
= 17 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
imp 11958 89
imp 11943 11959
imp 11960 89
imp 11961 89
imp 2005 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11940 10680
all 11971
all 11972
= 5257 11945
imp 11974 89
all 11975
imp 11976 89
+ 11950 2548
= 17 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11977 11983
imp 11984 89
imp 11985 89
imp 11973 11986
imp 11987 89
imp 11988 89
imp 3720 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 4934 10416
all 11998
all 11999
= 820 3338
imp 12001 89
all 12002
imp 12003 89
+ 3343 394
= 17 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 12004 12010
imp 12011 89
imp 12012 89
imp 12000 12013
imp 12014 89
imp 12015 89
imp 2005 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 11940 2029
all 12025
all 12026
= 592 11945
imp 12028 89
all 12029
imp 12030 89
+ 11950 142
= 17 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 89
imp 12027 12040
imp 12041 89
imp 12042 89
imp 2005 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
= 695 11945
imp 12052 89
all 12053
imp 12054 89
+ 11950 127
= 17 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12055 12061
imp 12062 89
* 313 6828
s 12064
= 7 12065
imp 12066 89
all 12067
imp 12068 89
* 1 12065
+ 12070 5
= 7065 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
imp 12078 2141
imp 12079 89
imp 12080 89
imp 499 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 6163 12089
all 12090
imp 12091 89
imp 12063 12092
imp 12093 89
imp 12094 89
imp 2005 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
* 2548 127
+ 12104 8242
= 12105 8244
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12103 12112
imp 12051 12113
imp 12024 12114
imp 11997 12115
imp 11970 12116
imp 11936 12117
all 12118
all 12119
+ 4479 1
= 12121 6828
imp 12122 89
all 12123
imp 12124 89
= 184 6596
imp 12126 89
all 12127
imp 12128 89
* 5 8006
s 12130
+ 12131 1
= 12132 2015
imp 12133 89
all 12134
imp 12135 89
+ 2020 12130
= 142 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12136 12142
imp 12143 89
imp 355 12144
imp 12129 12145
all 12146
all 12147
* 6619 5
s 12149
= 6126 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 3302
= 17 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
imp 12163 89
imp 12148 12164
imp 12165 89
imp 12166 89
imp 2005 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
s 8006
+ 12176 1
= 12177 5
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 10752 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 3740
imp 12187 89
imp 12189 3754
imp 12190 89
imp 12188 12191
imp 12192 89
imp 355 12193
imp 12129 12194
all 12195
all 12196
= 1878 12150
imp 12198 89
all 12199
imp 12200 89
+ 12155 542
= 17 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12201 12207
imp 12208 89
imp 12209 89
imp 12197 12210
imp 12211 89
imp 12212 89
imp 3720 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
+ 7806 7806
* 5 12222
s 12223
+ 12224 1
= 12225 2015
imp 12226 89
all 12227
imp 12228 89
+ 2020 12223
= 142 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 355 12237
imp 3075 12238
all 12239
all 12240
imp 12241 4585
imp 12242 89
imp 12243 89
imp 2005 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12129 2029
all 12253
all 12254
= 592 12150
imp 12256 89
all 12257
imp 12258 89
+ 12155 142
= 17 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12259 12265
imp 12266 89
imp 12267 89
imp 12255 12268
imp 12269 89
imp 12270 89
imp 2005 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
= 695 12150
imp 12280 89
all 12281
imp 12282 89
+ 12155 127
= 17 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12283 12289
imp 12290 89
* 313 7065
s 12292
= 7 12293
imp 12294 89
all 12295
imp 12296 89
* 1 12293
+ 12298 5
= 7364 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12297 12304
imp 12305 89
imp 12306 2141
imp 12307 89
imp 12308 89
imp 499 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 6359 12317
all 12318
imp 12319 89
imp 12291 12320
imp 12321 89
imp 12322 89
imp 2005 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
+ 6273 8371
= 12332 8373
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12331 12339
imp 12279 12340
imp 12252 12341
imp 12221 12342
imp 12175 12343
imp 12125 12344
all 12345
all 12346
all 12347
+ 4484 1
= 12349 7065
imp 12350 89
all 12351
imp 12352 89
= 184 6828
imp 12354 89
all 12355
imp 12356 89
* 5 8193
s 12358
+ 12359 1
= 12360 2015
imp 12361 89
all 12362
imp 12363 89
+ 2020 12358
= 142 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12364 12370
imp 12371 89
imp 355 12372
imp 12357 12373
all 12374
all 12375
* 6851 5
s 12377
= 874 12378
imp 12379 89
all 12380
imp 12381 89
* 1 12378
+ 12383 549
= 17 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12382 12389
imp 12390 89
imp 12391 89
imp 12376 12392
imp 12393 89
imp 12394 89
imp 2005 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
* 8193 183
= 1 12404
imp 10823 12405
* 8323 313
= 10835 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 10833 12412
imp 12413 89
imp 10829 12414
imp 12415 89
imp 12406 12416
imp 12417 89
s 8193
+ 12419 1
= 12420 5
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12418 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 3740
imp 12430 89
imp 12432 3754
imp 12433 89
imp 12431 12434
imp 12435 89
imp 355 12436
imp 12357 12437
all 12438
all 12439
= 1878 12378
imp 12441 89
all 12442
imp 12443 89
+ 12383 542
= 17 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12444 12450
imp 12451 89
imp 12452 89
imp 12440 12453
imp 12454 89
imp 12455 89
imp 3720 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
+ 8006 8006
* 5 12465
s 12466
+ 12467 1
= 12468 2015
imp 12469 89
all 12470
imp 12471 89
+ 2020 12466
= 142 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12472 12478
imp 12479 89
imp 355 12480
imp 3075 12481
all 12482
all 12483
imp 12484 4585
imp 12485 89
imp 12486 89
imp 2005 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12357 2029
all 12496
all 12497
= 592 12378
imp 12499 89
all 12500
imp 12501 89
+ 12383 142
= 17 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12502 12508
imp 12509 89
imp 12510 89
imp 12498 12511
imp 12512 89
imp 12513 89
imp 2005 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
= 695 12378
imp 12523 89
all 12524
imp 12525 89
+ 12383 127
= 17 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
* 313 7364
s 12535
= 7 12536
imp 12537 89
all 12538
imp 12539 89
* 1 12536
+ 12541 5
= 7591 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12540 12547
imp 12548 89
imp 12549 2141
imp 12550 89
imp 12551 89
imp 499 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 6604 12560
all 12561
imp 12562 89
imp 12534 12563
imp 12564 89
imp 12565 89
imp 2005 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
* 7806 5
+ 4650 12575
+ 161 7815
= 12576 12577
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12574 12584
imp 12522 12585
imp 12495 12586
imp 12464 12587
imp 12403 12588
imp 12353 12589
all 12590
all 12591
all 12592
all 12593
spec 12594 542 4850
spec 12348 394 12595
spec 12120 142 12596
spec 11931 127 12597
spec 11810 17 12598
= 6291 5193
imp 12600 89
all 12601
imp 12602 89
= 6537 5443
imp 12604 89
all 12605
imp 12606 89
= 6537 5
imp 12608 89
all 12609
imp 12610 89
imp 7299 12611
imp 12607 12612
= 6769 17
imp 12614 89
all 12615
imp 12616 89
= 6769 5
imp 12618 89
all 12619
imp 12620 89
imp 123 12621
imp 12617 12622
all 12623
spec 140 3263 4850
spec 12624 3291 12625
spec 12613 4479 12626
spec 117 3263 4850
mp 12603 12627 12628
mp 9800 12629 4850
mp 11753 12599 12630
mp 9954 12631 4850
mp 10536 12632 4850
mp 10293 12633 4850
mp 10176 12634 4850
mp 11749 12635 4850
mp 11597 11726 12636
* 6897 183
+ 12638 6605
= 11580 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 9880 12646
imp 9881 11588
imp 12648 89
imp 12647 12649
= 8 6155
imp 12651 89
all 12652
imp 12653 89
imp 12654 818
imp 6624 8306
imp 12656 89
imp 12655 12657
imp 12658 89
imp 12659 89
imp 9875 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
= 6360 6155
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
s 6420
= 6155 12671
= 960 6351
imp 12673 89
all 12674
imp 12675 89
= 59 6596
imp 12677 89
all 12678
imp 12679 89
= 1 6351
imp 966 12681
imp 12680 12682
all 12683
imp 12684 89
imp 12676 12685
imp 12686 89
= 960 6596
imp 12688 89
all 12689
imp 12690 89
= 59 6828
imp 12692 89
all 12693
imp 12694 89
= 1 6596
imp 966 12696
imp 12695 12697
all 12698
imp 12699 89
imp 12691 12700
imp 12701 89
s 6665
= 6351 12703
= 6605 6351
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
= 6319 6155
imp 12710 89
all 12711
imp 12712 89
= 8 6351
imp 12714 89
all 12715
imp 12716 89
imp 12717 818
= 825 6596
imp 6856 12719
imp 12720 89
imp 12718 12721
imp 12722 89
imp 12723 89
imp 10591 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
* 7121 183
+ 12730 6837
= 11607 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 10596 12738
+ 183 6837
= 11607 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 10599 12747
imp 12748 89
imp 12739 12749
imp 12750 89
imp 12729 12751
imp 12713 12752
imp 12709 12753
imp 12704 12754
imp 12702 12755
= 960 6828
imp 12757 89
all 12758
imp 12759 89
= 59 7065
imp 12761 89
all 12762
imp 12763 89
= 1 6828
imp 966 12765
imp 12764 12766
all 12767
imp 12768 89
imp 12760 12769
imp 12770 89
s 6897
= 6596 12772
= 6837 6596
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
= 8 6596
imp 12779 89
all 12780
imp 12781 89
imp 12782 818
= 825 6828
imp 7093 12784
imp 12785 89
imp 12783 12786
imp 12787 89
imp 12788 89
imp 7087 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
+ 7076 8093
* 7420 183
+ 12796 7074
= 12795 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 7099 12804
+ 183 7074
= 12795 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 7101 12813
imp 12814 89
imp 12805 12815
imp 12816 89
imp 12794 12817
imp 11940 12818
imp 12778 12819
imp 12773 12820
imp 12771 12821
all 12822
= 960 7065
imp 12824 89
all 12825
imp 12826 89
= 59 7364
imp 12828 89
all 12829
imp 12830 89
= 1 7065
imp 966 12832
imp 12831 12833
all 12834
imp 12835 89
imp 12827 12836
imp 12837 89
= 6828 1405
= 7074 6828
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
= 825 7065
imp 1487 12845
imp 12846 89
imp 1483 12847
imp 12848 89
imp 12849 89
imp 7386 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 7386 3964
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
+ 7375 8242
+ 4341 7373
= 12861 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12860 12869
imp 12860 89
+ 183 7373
= 12861 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12871 12879
imp 12880 89
imp 12870 12881
imp 12882 89
imp 12855 12883
imp 770 12884
imp 12844 12885
imp 12839 12886
imp 12838 12887
all 12888
all 12889
= 960 7364
imp 12891 89
all 12892
imp 12893 89
= 59 7591
imp 12895 89
all 12896
imp 12897 89
= 1 7364
imp 966 12899
imp 12898 12900
all 12901
imp 12902 89
imp 12894 12903
imp 12904 89
= 7065 1405
= 7373 142
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 7587 1459
= 7601 1471
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 7599 12917
imp 12918 89
imp 7595 12919
imp 12920 89
imp 12912 12921
imp 12922 89
= 825 7364
imp 1487 12924
imp 12925 89
imp 1483 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12923 3964
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
+ 1471 8371
+ 4341 7600
= 12940 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12939 12948
imp 12939 89
+ 183 7600
= 12940 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12950 12958
imp 12959 89
imp 12949 12960
imp 12961 89
imp 12934 12962
imp 770 12963
imp 12911 12964
imp 12906 12965
imp 12905 12966
all 12967
all 12968
all 12969
spec 4371 6155 4850
spec 12970 4484 12971
spec 12890 4479 12972
spec 12823 3263 12973
spec 12756 1 12974
mp 12687 12975 4850
mp 12672 12976 4850
mp 12670 12977 4850
mp 9800 12978 4850
imp 9815 12729
imp 12713 12980
* 183 4484
s 12982
= 7 12983
imp 12984 89
all 12985
imp 12986 89
* 1 12983
+ 12988 5
= 6155 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12987 12994
imp 12995 89
imp 12996 12794
imp 11940 12997
all 12998
spec 12999 3263 4850
spec 12981 1 13000
mp 9800 13001 4850
mp 9788 13002 4850
mp 12665 12979 13003
mp 12648 4850 4850
intro 13005
intro 13006
mp 12650 13004 13007
intro 13008
dne 13009
mp 9881 13010 4850
mp 11588 12637 13011
subst 11217 11219 11220 11579 13012
subst 10944 10945 10946 11207 13013
subst 10278 142 753 10936 13014
subst 10268 208 5 10269 13015
subst 10256 69 549 10259 13016
subst 10123 10124 720 10244 13017
subst 9891 9892 2548 10113 13018
mp 9860 4850 13019
intro 13020
* 142 6420
imp 8505 7663
all 13023
all 13024
= 5982 8511
imp 13026 89
all 13027
imp 13028 89
+ 8516 3263
= 17 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13029 13035
imp 13036 89
imp 13037 89
imp 13025 13038
imp 13039 89
imp 13040 89
imp 2005 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
= 184 3274
imp 13050 89
all 13051
imp 13052 89
imp 13053 7878
all 13054
all 13055
s 3174
* 13057 5
s 13058
= 695 13059
imp 13060 89
all 13061
imp 13062 89
* 1 13059
+ 13064 127
= 17 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 13063 13070
imp 13071 89
imp 13072 89
imp 13056 13073
imp 13074 89
imp 13075 89
imp 2005 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
* 394 6665
= 1 13085
imp 13084 13086
imp 11781 13087
= 184 3291
imp 13089 89
all 13090
imp 13091 89
imp 13092 8078
all 13093
all 13094
s 5222
* 13096 5
s 13097
= 695 13098
imp 13099 89
all 13100
imp 13101 89
* 1 13098
+ 13103 127
= 17 13104
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 13102 13109
imp 13110 89
imp 13111 89
imp 13095 13112
imp 13113 89
imp 13114 89
imp 2005 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
= 1 6898
imp 13123 13124
imp 10385 13125
all 13126
imp 4104 10416
all 13128
all 13129
imp 13130 4120
imp 13131 89
imp 13132 89
imp 2005 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
= 1 7122
imp 13141 13142
imp 10430 13143
all 13144
all 13145
spec 4138 6420 4850
spec 13146 394 13147
spec 13127 142 13148
spec 13088 753 13149
mp 10293 13150 4850
mp 10478 4850 4850
intro 13152
intro 13153
mp 10482 10923 13154
intro 13155
dne 13156
mp 9880 13157 4850
subst 10476 2190 593 13158 4850
mp 13049 13151 13159
subst 10279 753 13022 13160 10935
* 6420 208
* 161 13162
* 13022 235
* 6665 6
* 4303 13165
= 13166 1
* 142 4479
* 17 13168
* 1 13169
+ 13169 13169
+ 13170 13171
+ 13170 13172
* 13085 1413
= 1 13174
= 13174 1
+ 13168 13168
* 13177 10955
* 394 4484
+ 13179 13179
* 13180 10957
= 13181 1
+ 13170 13169
+ 13183 13183
* 127 13179
* 5 13185
+ 13186 13185
+ 13187 13187
= 13188 1
+ 13169 13183
+ 13170 13190
+ 13185 13187
+ 13186 13192
+ 13186 1
= 13193 13194
+ 13185 13194
+ 13185 1
+ 13186 13197
= 13196 13198
* 542 6155
* 142 13200
+ 13201 8
+ 13201 1
+ 5 13203
= 13202 13204
all 13205
spec 34 13169 4850
spec 13206 13170 13207
spec 13199 13169 13208
refl 13191
law 13210
subst 13195 13190 13172 13209 13211
+ 13187 1
= 13213 13198
* 17 13201
+ 13215 5
+ 13216 1
+ 13215 8
= 13217 13218
all 13219
spec 23 13170 4850
spec 13220 13169 13221
spec 13214 13183 13222
subst 13189 13191 13173 13212 13223
* 13168 10955
+ 13225 13225
* 13179 10957
+ 13227 13227
= 13228 1
+ 13183 13225
+ 13187 13227
= 13231 13213
= 13227 1
* 13168 10954
* 13168 17
+ 13234 13235
* 13179 4132
* 13179 127
+ 13237 13238
= 13239 1
+ 13170 13235
+ 13186 13238
= 13242 13194
= 13238 1
* 17 4479
* 142 13245
* 394 11312
= 13247 1
* 1321 4479
spec 11164 4479 11165
* 161 4479
* 4303 4484
* 1 4484
= 13252 13253
refl 13251
law 13255
subst 13254 161 1321 10973 13256
= 1 13252
* 4303 1
* 394 268
= 13259 13260
spec 11008 17 11009
spec 13261 4479 13262
subst 13258 13251 13246 13263 13256
subst 13248 13251 13249 13257 13264
subst 13248 13249 13169 13250 13265
* 4479 17
* 142 13267
* 394 11320
= 13269 1053
= 4493 13253
spec 66 4479 4850
spec 13271 17 13272
refl 13268
law 13274
subst 13270 13267 13245 13273 13275
* 13179 1
* 394 4493
= 13277 13278
spec 11008 4479 11009
spec 13279 17 13280
subst 13244 13268 13246 13276 13281
subst 13244 13246 13169 13266 13282
refl 13241
law 13284
subst 13243 13235 13169 13283 13285
+ 1 13238
= 13239 13287
= 13237 1
* 1 13245
* 142 13290
* 5 11312
* 394 13292
= 13293 1
* 1 13246
* 5 13247
= 13296 59
refl 13295
law 13298
subst 13297 13246 13169 13266 13299
* 10986 13245
spec 10990 13245 10992
* 1086 13245
* 1051 11312
* 1 11312
= 13304 13305
refl 13303
law 13307
subst 13306 1086 10986 10997 13308
= 1 13304
spec 11004 13245 11010
subst 13310 13303 13291 13311 13308
subst 13294 13303 13301 13309 13312
subst 13294 13301 13295 13302 13313
subst 13294 13295 13170 13300 13314
* 4479 10954
* 142 13316
* 4484 4132
* 394 13318
= 13319 1053
= 13318 1
* 1 13267
* 5 11320
= 13323 59
refl 13322
law 13325
subst 13324 13267 13245 13273 13326
* 1 4479
* 13328 17
* 6300 1
* 5 4493
= 13330 13331
spec 85 4479 10991
spec 13332 17 13333
* 5868 17
* 7007 127
= 13336 4072
spec 13271 1 13272
refl 13335
law 13339
subst 13337 5868 13328 13338 13340
= 1 13336
* 7007 1
* 4484 59
= 13343 13344
* 7192 1
* 6155 59
= 13346 13347
all 13348
spec 86 4479 4850
spec 13349 1 13350
spec 13345 17 13351
subst 13342 13335 13316 13352 13340
subst 13321 13335 13329 13341 13353
subst 13321 13329 13322 13334 13354
subst 13321 13322 13290 13327 13355
refl 13317
law 13357
subst 13320 13316 13290 13356 13358
spec 13279 10954 13280
subst 13289 13317 13291 13359 13360
subst 13289 13291 13170 13315 13361
refl 13236
law 13363
subst 13288 13234 13170 13362 13364
subst 13240 13241 13183 13286 13365
* 13179 11020
+ 13237 13277
= 13367 13368
* 13200 8
* 13200 5
* 13200 1
+ 13371 13372
= 13370 13373
all 13374
spec 74 13168 4850
spec 13375 10954 13376
spec 13369 17 13377
subst 13233 13236 13183 13366 13378
refl 13230
law 13380
subst 13232 13225 13183 13379 13381
+ 1 13227
= 13228 13383
refl 13226
law 13385
subst 13384 13225 13183 13379 13386
subst 13229 13230 13184 13382 13387
* 13180 1
+ 13277 13277
= 13389 13390
+ 13200 5
* 13392 1
+ 13372 59
= 13393 13394
all 13395
spec 80 13168 4850
spec 13396 13168 13397
spec 13391 10955 13398
subst 13182 13226 13184 13388 13399
subst 13182 13184 13173 13224 13400
* 13177 235
* 13180 1413
= 13403 13389
refl 13402
law 13405
subst 13404 235 10955 11101 13406
* 1 1413
= 13174 13408
* 394 12349
+ 13179 1053
= 13410 13411
spec 11027 4479 11028
spec 13412 4479 13413
refl 13164
law 13415
subst 13409 13022 13177 13414 13416
subst 13176 13402 13178 13407 13417
subst 13176 13178 13173 13401 13418
subst 13175 13164 13173 13419 13416
+ 13328 6420
+ 13328 13421
* 1321 13422
+ 6300 6665
+ 6300 13424
* 1598 13425
= 13426 1
* 1321 13328
* 1321 13421
+ 13428 13429
* 1598 6300
* 1598 13424
+ 13431 13432
= 13433 1
+ 13170 13429
+ 13186 13432
= 13436 13194
= 13432 1
* 1321 6420
+ 13428 13439
* 1598 6665
+ 13431 13441
= 13442 1
+ 13170 13439
+ 13186 13441
= 13445 13194
= 13441 1
+ 13249 13249
* 1598 4484
+ 13449 13449
= 13450 1
+ 13169 13249
+ 13185 13449
= 13453 13197
refl 13452
law 13455
subst 13454 13249 13169 13250 13456
+ 1 13449
= 13450 13458
refl 13448
law 13460
subst 13459 13249 13169 13250 13461
subst 13451 13452 13171 13457 13462
* 1598 12349
+ 13449 11162
= 13464 13465
spec 11188 4479 11189
spec 13466 4479 13467
subst 13447 13448 13171 13463 13468
refl 13444
law 13470
subst 13446 13439 13171 13469 13471
+ 1 13441
= 13442 13473
= 13431 1
* 1 13168
* 17 13476
* 5 13179
* 127 13478
= 13479 1
* 10954 13168
spec 11133 13168 11134
* 70 13168
* 163 13179
* 1 13179
= 13484 13485
refl 13483
law 13487
subst 13486 70 10954 11051 13488
= 1 13484
spec 11145 13168 11151
subst 13490 13483 13477 13491 13488
subst 13480 13483 13481 13489 13492
subst 13480 13481 13170 13482 13493
* 142 13328
* 17 13495
* 394 6300
* 127 13497
= 13498 268
= 13497 1
* 10986 4479
spec 10990 4479 10992
* 1086 4479
* 1051 4484
= 13504 13253
refl 13503
law 13506
subst 13505 1086 10986 10997 13507
= 1 13504
spec 11004 4479 11010
subst 13509 13503 13495 13510 13507
subst 13500 13503 13501 13508 13511
subst 13500 13501 13476 13502 13512
refl 13496
law 13514
subst 13499 13495 13476 13513 13515
spec 11164 13328 11165
subst 13475 13496 13477 13516 13517
subst 13475 13477 13170 13494 13518
refl 13440
law 13520
subst 13474 13428 13170 13519 13521
subst 13443 13444 13172 13472 13522
+ 6300 1
* 1598 13524
+ 13431 11162
= 13525 13526
spec 11188 13328 11189
spec 13527 6420 13528
subst 13438 13440 13172 13523 13529
refl 13435
law 13531
subst 13437 13429 13172 13530 13532
+ 1 13432
= 13433 13534
refl 13430
law 13536
subst 13535 13428 13170 13519 13537
subst 13434 13435 13173 13533 13538
spec 13527 13421 13528
subst 13427 13430 13173 13539 13540
* 1321 13162
* 1598 13165
= 13543 11162
= 13165 1
* 6420 246
* 6665 5345
= 13547 1
+ 13328 4479
+ 13549 13549
+ 6300 4484
+ 13551 13551
= 13552 1
+ 4479 13549
+ 13328 13554
+ 4484 13551
+ 6300 13556
= 13557 13524
+ 4484 13524
+ 6300 12349
= 13559 13560
+ 6155 8
+ 5 11529
= 13562 13563
all 13564
spec 34 4479 4850
spec 13565 13328 13566
spec 13561 4479 13567
refl 13555
law 13569
subst 13558 13554 13421 13568 13570
+ 13551 1
= 13572 13560
* 17 6155
+ 13574 5
+ 13575 1
+ 13574 8
= 13576 13577
all 13578
spec 23 13328 4850
spec 13579 4479 13580
spec 13573 13549 13581
subst 13553 13555 13422 13571 13582
* 4479 246
+ 13584 13584
* 4484 5345
+ 13586 13586
= 13587 1
+ 13549 13584
+ 13551 13586
= 13590 13572
= 13586 1
+ 4479 13328
+ 1 4484
= 12349 13594
spec 15 4479 4850
spec 13595 13328 13596
* 4479 51
+ 13598 5868
+ 11534 7007
= 13600 1
+ 4479 5868
+ 4484 7007
= 13603 12349
refl 13602
law 13605
subst 13604 5868 13328 13338 13606
+ 1 7007
= 13600 13608
spec 53 4479 4850
refl 13599
law 13611
subst 13609 13598 4479 13610 13612
subst 13601 13602 13593 13607 13613
* 4484 246
+ 11534 4493
= 13615 13616
* 6155 8
+ 7192 6164
= 13618 13619
all 13620
spec 74 4479 4850
spec 13621 51 13622
spec 13617 1 13623
subst 13592 13599 13593 13614 13624
subst 13592 13593 13549 13597 13625
refl 13589
law 13627
subst 13591 13584 13549 13626 13628
+ 1 13586
= 13587 13630
refl 13585
law 13632
subst 13631 13584 13549 13626 13633
subst 13588 13589 13550 13629 13634
* 6665 1
+ 4493 4493
= 13636 13637
+ 6155 5
* 13639 1
+ 6164 59
= 13640 13641
all 13642
spec 80 4479 4850
spec 13643 4479 13644
spec 13638 246 13645
subst 13548 13585 13550 13635 13646
subst 13548 13550 13422 13583 13647
= 13165 13636
refl 13162
law 13650
subst 13649 208 246 11097 13651
subst 13545 13546 13422 13648 13652
refl 13542
law 13654
subst 13544 13162 13422 13653 13655
* 1 13165
= 13166 13657
refl 13163
law 13659
subst 13658 161 1321 10973 13660
subst 13167 13542 13423 13656 13661
subst 13167 13423 13173 13541 13662
subst 13167 13173 13164 13420 13663
* 7121 313
* 9303 13665
+ 13666 6837
= 11208 13667
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
spec 11627 13162 11725
mp 11597 13675 12636
mp 12647 4850 4850
intro 13677
intro 13678
mp 12650 13004 13679
intro 13680
dne 13681
mp 9880 13682 4850
mp 12646 13676 13683
subst 13674 11219 11220 11579 13684
subst 10944 13163 13164 13664 13685
subst 10278 13022 753 13161 13686
subst 10268 208 5 10269 13687
subst 10256 69 549 10259 13688
subst 10123 10124 720 10244 13689
subst 9891 9892 2548 10113 13690
mp 9860 4850 13691
intro 13692
mp 9881 13021 13693
intro 13694
dne 13695
intro 13696
mp 209 4850 4850
intro 13698
intro 13699
mp 9789 4850 13700
intro 13701
dne 13702
mp 209 13697 13703
intro 13704
mp 9788 4850 4850
intro 13706
intro 13707
mp 9789 4850 13708
intro 13709
dne 13710
mp 9788 13705 13711
intro 13712
mp 9790 13713 4850
mp 9860 4850 13714
intro 13715
gen 13716
mp 9792 9849 13717
intro 13718
dne 13719
intro 13720
mp 9381 4850 4850
intro 13722
intro 13723
mp 9383 4850 13724
intro 13725
dne 13726
mp 9381 13721 13727
intro 13728
mp 9380 4850 4850
intro 13730
intro 13731
mp 9383 4850 13732
intro 13733
dne 13734
mp 9380 13729 13735
intro 13736
mp 9384 4850 4850
intro 13738
intro 13739
mp 9386 4850 13740
intro 13741
dne 13742
mp 9384 13737 13743
intro 13744
mp 9365 4850 4850
intro 13746
intro 13747
mp 9386 4850 13748
intro 13749
dne 13750
mp 9365 13745 13751
intro 13752
mp 9387 13753 4850
mp 9773 4850 13754
intro 13755
gen 13756
mp 9389 4850 13757
intro 13758
dne 13759
mp 9762 4850 13760
intro 13761
gen 13762
mp 9392 9751 13763
intro 13764
dne 13765
mp 9325 4850 13766
intro 13767
gen 13768
mp 9313 9314 13769
intro 13770
dne 13771
mp 9311 4850 13772
intro 13773
gen 13774
mp 9281 9300 13775
intro 13776
dne 13777
mp 9265 4850 13778
intro 13779
gen 13780
mp 9160 9254 13781
intro 13782
dne 13783
mp 9131 4850 13784
intro 13785
gen 13786
mp 9102 9121 13787
intro 13788
dne 13789
intro 13790
intro 13791
intro 13792
intro 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
gen 13799
gen 13800
intro 13801
gen 13802
mp 8633 9085 13803
intro 13804
intro 13805
intro 13806
intro 13807
intro 13808
gen 13809
gen 13810
gen 13811
gen 13812
gen 13813
gen 13814
gen 13815
mp 4685 8497 13816
intro 13817
* 549 5
+ 1802 13819
+ 394 394
* 13821 313
+ 13822 800
= 13820 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 4219 13830
+ 313 800
= 13820 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 4221 13839
imp 13840 89
imp 13831 13841
imp 13842 89
imp 393 89
+ 17 13819
= 13845 13823
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
+ 17 800
= 13820 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
* 549 593
+ 13861 4857
= 13862 4859
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
+ 127 4857
+ 17 1858
= 13870 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
= 13862 13871
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13878 13885
imp 13869 13886
* 1788 6
* 720 1877
+ 13889 4867
+ 127 854
= 13890 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
+ 127 4867
+ 17 854
= 13899 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
= 13890 13900
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13907 13914
imp 13898 13915
all 13916
+ 142 4911
+ 127 3917
= 13918 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
+ 127 4911
+ 17 3917
= 13927 13928
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
= 13918 13928
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13935 13942
imp 13926 13943
all 13944
all 13945
spec 1082 394 4850
spec 13946 1421 13947
spec 13917 1 13948
spec 13887 13888 13949
+ 1802 800
= 13845 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
+ 17 4857
= 13959 4859
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13878 13966
+ 17 4867
= 13968 13891
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13907 13975
all 13976
spec 1106 394 4850
spec 13977 1 13978
spec 13967 1421 13979
+ 13861 1858
= 13959 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 1813 13988
= 1 1802
imp 939 13990
= 942 13861
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 409 13996
imp 13997 89
imp 255 13998
imp 13999 89
imp 13991 14000
imp 14001 89
+ 13889 268
= 1039 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14002 14010
all 14011
spec 1231 1421 4850
spec 14012 394 14013
spec 13989 1 14014
mp 1482 14015 4850
mp 13958 13980 14016
mp 13860 13950 14017
* 542 17
+ 5 14019
= 14020 4342
imp 14021 89
all 14022
imp 14023 89
spec 13850 5 4850
+ 1 1051
* 394 0
+ 13888 14027
= 14026 14028
spec 14022 0 4850
= 14020 1
= 4341 1
+ 4132 1788
+ 4132 14033
* 542 0
+ 4341 14035
= 1 14036
= 14036 1
+ 14034 0
add0 14034
law 14040
+ 14034 14027
+ 1321 4340
+ 1321 14043
+ 14044 14035
+ 14044 1
= 14045 14046
mul0 394
law 14048
refl 14042
law 14050
subst 14047 14027 0 14049 14051
+ 1 14035
= 14036 14053
* 1788 5345
+ 51 17
* 4340 14056
= 14057 1
+ 10957 10957
+ 1321 142
+ 14060 14060
= 14061 1
+ 127 10957
+ 4132 14063
+ 142 14060
+ 1321 14065
+ 1321 1
= 14066 14067
+ 142 14067
+ 1321 143
= 14069 14070
+ 394 8
+ 5 2617
= 14072 14073
all 14074
spec 34 127 4850
spec 14075 4132 14076
spec 14071 127 14077
refl 14064
law 14079
subst 14068 14063 14033 14078 14080
+ 14060 1
= 14082 14070
+ 1598 5
+ 14084 1
+ 1598 8
= 14085 14086
all 14087
spec 23 4132 4850
spec 14088 127 14089
spec 14083 10957 14090
subst 14062 14064 14034 14081 14091
+ 11035 11035
* 142 14056
+ 14094 14094
= 14095 1
+ 10957 11035
+ 14060 14094
= 14098 14082
= 14094 1
+ 127 4132
+ 1 142
= 143 14102
spec 15 127 4850
spec 14103 4132 14104
* 142 51
+ 14106 161
= 14107 1
+ 142 161
= 14109 143
= 1086 10986
spec 66 127 4850
spec 14111 5 14112
refl 11047
law 14114
subst 14110 163 4132 14113 14115
+ 1 161
= 14107 14117
spec 53 127 4850
refl 11044
law 14120
subst 14118 11043 127 14119 14121
subst 14108 11047 14101 14116 14122
* 142 246
+ 14106 1086
= 14124 14125
* 394 8
+ 1051 1053
= 14127 14128
all 14129
spec 74 127 4850
spec 14130 51 14131
spec 14126 5 14132
subst 14100 11044 14101 14123 14133
subst 14100 14101 10957 14105 14134
refl 14097
law 14136
subst 14099 11035 10957 14135 14137
+ 1 14094
= 14095 14139
refl 14093
law 14141
subst 14140 11035 10957 14135 14142
subst 14096 14097 14059 14138 14143
* 4340 1
+ 1086 1086
= 14145 14146
* 505 1
+ 1053 59
= 14148 14149
all 14150
spec 80 127 4850
spec 14151 127 14152
spec 14147 5345 14153
subst 14058 14093 14059 14144 14154
subst 14058 14059 14034 14092 14155
= 4341 14145
= 183 1
= 25 42
spec 15 5 4850
spec 14159 51 14160
+ 17 51
= 1 14162
= 14162 1
+ 17 0
s 14165
= 14166 208
add0 5
law 14168
refl 11084
law 14170
subst 14167 11083 5 14169 14171
addS 5 0
law 14173
subst 14164 11084 6 14172 14174
refl 11078
law 14176
subst 14163 11078 6 14175 14177
subst 14158 11078 5345 14161 14178
refl 13888
law 14180
subst 14157 6 5345 14179 14181
subst 14032 14055 14034 14156 14182
refl 14028
law 14184
subst 14054 13888 14034 14183 14185
subst 14038 14042 14039 14052 14186
subst 14038 14039 14034 14041 14187
subst 14037 14028 14034 14188 14185
subst 14032 14034 14028 14189 14183
+ 14026 6
+ 13888 6
= 14191 14192
+ 14020 1
+ 4341 1
= 14194 14195
= 14020 4341
imp 14196 14197
* 549 127
+ 17 14199
+ 14200 1
= 14201 8
= 14200 5
imp 14202 14203
all 14204
spec 40 14026 4850
spec 14205 13888 14206
spec 14198 6 14207
+ 14020 183
= 14209 1
+ 825 1051
+ 5 183
+ 14212 14019
= 14213 1
+ 394 1051
+ 542 14019
= 14216 1
* 394 6
= 1847 1
* 1789 6
* 4388 183
= 14221 1
+ 5 14034
+ 51 14223
+ 4341 183
= 1 14225
= 14225 1
+ 14034 5345
+ 14044 14056
= 14229 1
+ 5 14033
+ 51 14231
+ 4132 14232
+ 17 14043
+ 51 14234
+ 1321 14235
= 14236 1
+ 4132 14231
+ 51 14238
+ 1321 14234
+ 51 14240
= 14241 246
+ 1321 25
+ 17 14067
= 14243 14244
+ 5 11111
= 14086 14246
all 14247
spec 34 4132 4850
spec 14248 5 14249
spec 14245 14033 14250
refl 14239
law 14252
subst 14242 14238 14223 14251 14253
+ 1321 246
+ 51 14067
= 14255 14256
spec 14248 51 14249
spec 14257 14231 14258
subst 14237 14239 14224 14254 14259
+ 14033 5345
+ 4132 14261
+ 14043 14056
+ 1321 14263
= 14264 14067
= 14263 1
+ 5 1788
+ 51 14267
+ 4132 14268
+ 17 4340
+ 51 14270
+ 1321 14271
= 14272 1
+ 4132 14267
+ 51 14274
+ 1321 14270
+ 51 14276
= 14277 246
spec 14245 1788 14250
refl 14275
law 14280
subst 14278 14274 14231 14279 14281
spec 14257 14267 14258
subst 14273 14275 14232 14282 14283
+ 1788 5345
+ 4132 14285
+ 4340 14056
+ 1321 14287
= 14288 14067
= 14287 1
+ 51 1568
+ 127 14291
+ 51 1520
+ 142 14293
= 14294 1
+ 127 1568
+ 51 14296
+ 142 1520
+ 51 14298
= 14299 246
+ 142 25
+ 17 143
= 14301 14302
spec 14075 5 14076
spec 14303 127 14304
refl 14297
law 14306
subst 14300 14296 14267 14305 14307
+ 142 246
+ 51 143
= 14309 14310
spec 14075 51 14076
spec 14311 1568 14312
subst 14295 14297 14268 14308 14313
+ 127 5345
+ 127 14315
+ 142 14056
+ 142 14317
= 14318 143
= 14317 1
+ 51 150
+ 51 148
= 14322 246
spec 14103 5 14104
refl 14321
law 14325
subst 14323 150 1568 14324 14326
spec 14311 5 14312
subst 14320 14321 14291 14327 14328
refl 14316
law 14330
subst 14319 14315 14291 14329 14331
+ 4340 1
+ 142 143
= 14333 14334
+ 505 1
= 14336 14072
all 14337
spec 23 127 4850
spec 14338 127 14339
spec 14335 5345 14340
subst 14290 14316 14292 14332 14341
subst 14290 14292 14268 14314 14342
refl 14286
law 14344
subst 14289 14285 14268 14343 14345
+ 14043 1
+ 1321 14333
= 14347 14348
spec 14088 1788 14089
spec 14349 5345 14350
subst 14266 14286 14269 14346 14351
subst 14266 14269 14232 14284 14352
refl 14262
law 14354
subst 14265 14261 14232 14353 14355
+ 1321 14347
= 14046 14357
spec 14088 14033 14089
spec 14358 5345 14359
subst 14230 14262 14233 14356 14360
subst 14230 14233 14224 14260 14361
+ 14034 6
+ 14044 183
= 14364 14046
refl 14363
law 14366
subst 14365 6 5345 14179 14367
+ 1 183
= 14225 14369
refl 14192
law 14371
subst 14370 13888 14034 14183 14372
subst 14227 14363 14228 14368 14373
subst 14227 14228 14224 14362 14374
subst 14226 14192 14224 14375 14372
+ 51 1788
* 14377 5345
+ 51 4340
* 14379 14056
= 14380 1
+ 5345 14034
+ 14056 1
+ 51 25
= 14383 14384
spec 5349 5 5350
spec 14385 14034 14386
* 51 5345
+ 14388 14055
* 51 14056
+ 14390 14057
= 14391 1
+ 5345 14055
+ 14056 14057
= 14394 14383
refl 14393
law 14396
subst 14395 14055 14034 14156 14397
+ 1 14057
= 14391 14399
= 14390 1
+ 8809 1991
+ 8809 8795
= 14403 1
+ 51 1991
+ 51 8795
= 14406 246
spec 56 5 4850
refl 14405
law 14409
subst 14407 1991 5 14408 14410
+ 1 8795
= 14403 14412
spec 56 51 4850
refl 14402
law 14415
subst 14413 8809 51 14414 14416
subst 14404 14405 5345 14411 14417
* 51 246
+ 8809 55
= 14419 14420
* 51 8
+ 1991 55
= 14422 14423
all 14424
spec 74 51 4850
spec 14425 51 14426
spec 14421 5 14427
subst 14401 14402 5345 14418 14428
refl 14389
law 14430
subst 14400 14388 5345 14429 14431
subst 14392 14393 14382 14398 14432
* 14379 1
+ 55 14145
= 14434 14435
spec 11440 1788 11441
spec 14436 5345 14437
subst 14381 14389 14382 14433 14438
subst 14381 14382 14224 14387 14439
* 14377 6
* 14379 183
= 14442 14434
refl 14441
law 14444
subst 14443 6 5345 14179 14445
* 1 183
= 14221 14447
= 4388 1
+ 1788 51
+ 4340 51
= 14451 1
+ 51 127
+ 127 14453
spec 14311 127 14312
+ 127 51
+ 127 14456
+ 142 51
+ 142 14458
= 14459 143
spec 14103 51 14104
refl 14457
law 14462
subst 14460 14456 14453 14461 14463
spec 14335 51 14340
subst 14452 14457 14454 14464 14465
subst 14452 14454 14377 14455 14466
= 1 14451
+ 1788 0
s 14469
+ 4340 0
s 14471
= 14472 208
add0 1788
law 14474
refl 14470
law 14476
subst 14473 14469 1788 14475 14477
addS 1788 0
law 14479
subst 14452 14470 1789 14478 14480
refl 14450
law 14482
subst 14468 14450 1789 14481 14483
subst 14449 14450 14377 14467 14484
refl 14220
law 14486
subst 14448 1789 14377 14485 14487
subst 14222 14441 14378 14446 14488
subst 14222 14378 14224 14440 14489
subst 14222 14224 14192 14376 14490
= 1847 14447
refl 14218
law 14493
subst 14492 394 1789 4850 14494
subst 14219 14220 14192 14491 14495
+ 3779 394
* 394 5345
* 542 14056
= 14499 1
+ 394 3779
+ 1 542
= 2770 14502
spec 15 394 4850
spec 14503 3779 14504
* 394 51
+ 14506 1051
* 542 51
+ 14508 14019
= 14509 1
= 14216 2770
* 1 542
= 1469 14512
spec 66 394 4850
spec 14513 5 14514
refl 14215
law 14516
subst 14511 1051 3779 14515 14517
+ 1 14019
= 14509 14519
spec 53 394 4850
refl 14507
law 14522
subst 14520 14506 394 14521 14523
subst 14510 14215 14501 14518 14524
* 542 246
+ 14508 1469
= 14526 14527
* 549 8
+ 13819 800
= 14529 14530
all 14531
spec 74 394 4850
spec 14532 51 14533
spec 14528 5 14534
subst 14500 14507 14501 14525 14535
subst 14500 14501 14497 14505 14536
= 1847 1469
subst 14538 6 5345 14179 14494
subst 14219 14498 14497 14537 14539
subst 1848 14218 14497 14540 14494
subst 14217 14501 14497 14505 14518
subst 14217 14497 14218 14541 14542
subst 14217 14218 14192 14496 14543
= 14213 14519
mp 1487 4850 4850
refl 14211
law 14547
subst 14545 825 394 14546 14548
subst 14214 14215 14192 14544 14549
+ 5 3779
+ 1 14551
+ 51 14552
= 1 14213
+ 51 13
+ 14555 3779
+ 5 17
+ 51 14557
* 17 542
+ 14558 14559
= 14560 1
+ 13 3779
+ 51 14562
+ 14557 14559
+ 51 14564
= 14565 246
+ 14557 1
= 14567 31
spec 23 1 4850
spec 22 5 14569
spec 14568 3779 14570
refl 14563
law 14572
subst 14566 14562 14552 14571 14573
+ 14558 1
+ 51 14567
= 14575 14576
spec 5349 13 5350
spec 14577 3779 14578
subst 14561 14563 14553 14574 14579
+ 14555 1051
+ 14558 14019
= 14582 14575
refl 14581
law 14584
subst 14583 1051 3779 14515 14585
= 14212 1
+ 1 5345
+ 5 246
= 14589 5347
spec 34 1 4850
spec 33 51 14591
spec 14590 5 14592
= 14212 8
refl 825
law 14595
subst 14594 6 5345 14179 14596
subst 14587 14588 14555 14593 14597
subst 14545 825 14555 14598 14548
subst 14214 14581 14556 14586 14599
subst 14214 14556 14553 14580 14600
subst 14554 14211 14553 14601 14548
+ 1 3779
+ 14603 5345
+ 5 14559
+ 14605 14056
= 14606 1
+ 51 14551
+ 1 14608
spec 14590 14551 14592
+ 3779 5345
+ 1 14611
+ 14559 14056
+ 5 14613
= 14614 8
= 14613 1
+ 3779 5
+ 51 14617
+ 14559 17
+ 51 14619
= 14620 246
+ 14559 1
+ 1 14559
= 14622 14623
spec 15 3779 4850
spec 14624 5 14625
refl 14618
law 14627
subst 14621 14617 14551 14626 14628
+ 14559 246
+ 51 14622
= 14630 14631
* 127 549
+ 14633 8
+ 14633 1
+ 5 14635
= 14634 14636
all 14637
spec 34 3779 4850
spec 14638 51 14639
spec 14632 5 14640
subst 14616 14618 14608 14629 14641
refl 14612
law 14643
subst 14615 14611 14608 14642 14644
+ 14605 1
+ 5 14622
= 14646 14647
spec 22 3779 14569
spec 14648 5345 14649
subst 14607 14612 14609 14645 14650
subst 14607 14609 14553 14610 14651
+ 14603 6
+ 14605 183
= 14654 14646
refl 14653
law 14656
subst 14655 6 5345 14179 14657
= 14209 14369
= 14020 8
refl 14026
law 14661
subst 14660 1051 3779 14515 14662
refl 14191
law 14664
subst 14659 14026 14603 14663 14665
subst 14210 14653 14604 14658 14666
subst 14210 14604 14553 14652 14667
subst 14210 14553 14211 14602 14668
subst 14210 14211 14192 14550 14669
mp 14193 14208 14670
subst 14031 13888 14028 14190 14671
mp 14029 14030 14672
intro 14673
mp 14024 14025 14674
intro 14675
mp 13852 14018 14676
intro 14677
mp 13831 4850 14678
spec 4217 1 4850
mp 1482 4850 4850
mp 1487 14681 4850
intro 14682
mp 3966 14680 14683
intro 14684
mp 4219 4850 14685
intro 14686
dne 14687
intro 14688
mp 13840 14679 14689
intro 14690
intro 14691
spec 589 1 4850
spec 588 127 14693
mp 13844 14694 4850
mp 1487 14692 14695
mp 13843 4850 14696
intro 14697
= 820 394
imp 14699 89
all 14700
imp 14701 89
spec 196 142 4850
= 25 394
imp 14704 89
all 14705
imp 14706 89
= 820 17
imp 14708 89
all 14709
imp 14710 89
= 1878 127
imp 14712 89
all 14713
imp 14714 89
imp 136 1882
imp 14715 14716
= 874 17
imp 14718 89
all 14719
imp 14720 89
imp 123 878
imp 14721 14722
all 14723
spec 140 591 4850
spec 14724 5 14725
spec 14717 142 14726
= 5 1471
imp 788 14728
+ 800 17
= 14730 1802
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 2382 14735
imp 14736 89
imp 795 14737
imp 14738 89
imp 14729 14739
imp 14740 89
= 5 1802
imp 1846 14742
+ 1858 17
= 14744 13861
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 3075 14749
imp 14750 89
imp 1853 14751
imp 14752 89
imp 14743 14753
imp 14754 89
imp 1846 13990
= 1859 13861
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 1857 14761
imp 14762 89
imp 1853 14763
imp 14764 89
imp 14756 14765
imp 14766 89
imp 14767 119
imp 14755 14768
= 5 13861
imp 842 14770
+ 854 17
= 14772 13889
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 3156 14777
imp 14778 89
imp 849 14779
imp 14780 89
imp 14771 14781
imp 14782 89
= 1 13861
imp 842 14784
= 855 13889
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 853 14790
imp 14791 89
imp 849 14792
imp 14793 89
imp 14785 14794
imp 14795 89
imp 14796 119
imp 14783 14797
all 14798
= 5 13889
imp 919 14800
* 753 873
= 4321 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 770 14807
imp 14808 89
imp 523 14809
imp 14810 89
imp 14801 14811
imp 14812 89
= 1 13889
imp 919 14814
= 922 14802
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 453 14820
imp 14821 89
imp 523 14822
imp 14823 89
imp 14815 14824
imp 14825 89
imp 14826 119
imp 14813 14827
all 14828
all 14829
spec 4337 1471 4850
spec 14830 542 14831
spec 14799 1 14832
spec 14769 5 14833
mp 1813 14834 4850
mp 14741 14835 4850
subst 1882 1 5 14836 4850
mp 14711 14727 14837
mp 14707 14838 4850
mp 14702 14703 14839
intro 14840
mp 824 4850 4850
intro 14842
intro 14843
mp 4215 4850 14844
intro 14845
dne 14846
mp 824 14841 14847
intro 14848
mp 1813 4850 4850
intro 14850
intro 14851
mp 4215 4850 14852
intro 14853
dne 14854
mp 1813 14849 14855
intro 14856
mp 4216 14857 4850
mp 89 4850 14858
intro 14859
gen 14860
mp 4218 4850 14861
intro 14862
dne 14863
intro 14864
mp 4219 14865 4850
intro 14866
dne 14867
intro 14868
mp 13831 4850 14869
mp 393 4850 4850
subst 13885 1 6 14871 14017
intro 14872
mp 13840 14870 14873
intro 14874
mp 13843 4850 14875
intro 14876
mp 13844 14698 14877
intro 14878
dne 14879
intro 14880
mp 1489 4850 4850
intro 14882
intro 14883
mp 1491 4850 14884
intro 14885
dne 14886
mp 1489 14881 14887
intro 14888
mp 1483 4850 4850
intro 14890
intro 14891
mp 1491 4850 14892
intro 14893
dne 14894
mp 1483 14889 14895
intro 14896
mp 1492 4850 4850
intro 14898
intro 14899
mp 1494 4850 14900
intro 14901
dne 14902
mp 1492 14897 14903
intro 14904
intro 14681
intro 14906
mp 1494 4850 14907
intro 14908
dne 14909
mp 1482 14905 14910
intro 14911
mp 1495 14912 4850
mp 13843 4850 14913
intro 14914
gen 14915
mp 1497 4850 14916
intro 14917
dne 14918
intro 14919
intro 14920
intro 14921
intro 14922
intro 14923
gen 14924
gen 14925
gen 14926
gen 14927
gen 14928
mp 4372 13818 14929
intro 14930
imp 1799 4323
imp 14932 89
= 1240 394
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 1239 14938
imp 14939 89
= 127 17
imp 1179 14935
imp 14942 89
imp 14941 89
imp 119 14944
= 592 394
imp 14946 89
all 14947
imp 14948 89
+ 1084 127
= 14950 394
imp 14951 89
imp 14949 14952
imp 14953 89
= 820 542
imp 14955 89
all 14956
imp 14957 89
+ 8811 142
= 14959 542
imp 14960 89
imp 14958 14961
imp 14962 89
+ 1051 1
= 14964 542
imp 14965 89
imp 1468 14966
imp 14967 89
= 142 1
imp 14969 89
imp 37 14970
imp 14971 89
imp 14968 14972
imp 14963 14973
= 1878 549
imp 14975 89
all 14976
imp 14977 89
+ 4650 394
= 14979 549
imp 14980 89
imp 14978 14981
imp 14982 89
+ 1599 1
= 14984 549
imp 14985 89
imp 799 14986
imp 14987 89
= 394 1
imp 14989 89
imp 1195 14990
imp 14991 89
imp 14988 14992
imp 14983 14993
all 14994
+ 9122 17
= 14996 720
imp 14997 89
imp 2828 14998
imp 14999 89
+ 13819 1
= 15001 720
imp 15002 89
imp 1857 15003
imp 15004 89
= 142 5
imp 15006 1197
imp 15007 89
imp 15005 15008
imp 15000 15009
all 15010
all 15011
* 720 127
+ 15013 17
= 15014 753
imp 15015 89
imp 4713 15016
imp 15017 89
+ 4857 1
= 15019 753
imp 15020 89
imp 853 15021
imp 15022 89
imp 15023 1199
imp 15018 15024
all 15025
all 15026
all 15027
= 1181 2190
imp 15029 89
imp 1179 15030
imp 15031 89
= 1190 2190
imp 15033 89
imp 1189 15034
imp 15035 89
imp 15036 1199
imp 15032 15037
all 15038
all 15039
all 15040
all 15041
spec 1206 394 4850
spec 15042 142 15043
spec 15028 5 15044
spec 15012 127 15045
spec 14995 1 15046
spec 14974 17 15047
mp 14954 15048 4850
mp 14943 15049 4850
mp 14941 4850 4850
intro 15051
intro 15052
mp 14945 15050 15053
intro 15054
dne 15055
intro 15056
mp 1179 4850 4850
mp 14934 15058 4850
intro 15059
mp 14943 15057 15060
mp 14941 4850 15061
intro 15062
gen 15063
mp 14936 4850 15064
intro 15065
dne 15066
intro 15067
mp 14937 4850 4850
intro 15069
intro 15070
mp 14939 4850 15071
intro 15072
dne 15073
mp 14937 15068 15074
intro 15075
mp 1239 4850 4850
intro 15077
intro 15078
mp 14939 4850 15079
intro 15080
dne 15081
mp 1239 15076 15082
intro 15083
= 5 142
imp 1233 15085
imp 389 14940
imp 15087 89
imp 15086 15088
mp 15087 4850 4850
intro 15090
intro 15091
mp 15089 4850 15092
intro 15093
dne 15094
= 0 127
imp 15096 89
= 2 142
imp 15098 89
all 15099
imp 15100 89
= 0 1
imp 15102 89
imp 15103 259
imp 112 15104
spec 225 0 4850
spec 15105 127 15106
spec 112 127 4850
mp 15101 15107 15108
refl 0
law 15110
subst 206 0 127 4850 15111
mp 1233 4850 15112
intro 15113
mp 15097 15109 15114
mp 389 15095 15115
mp 14940 15084 15116
intro 15117
mp 1799 4850 4850
mp 4322 15119 4850
intro 15120
mp 14933 15118 15121
mp 37 4850 15122
intro 15123
gen 15124
mp 4324 4850 15125
intro 15126
dne 15127
intro 15128
mp 4325 4850 4850
intro 15130
intro 15131
mp 4327 4850 15132
intro 15133
dne 15134
mp 4325 15129 15135
intro 15136
mp 770 4850 4850
intro 15138
intro 15139
mp 4327 4850 15140
intro 15141
dne 15142
mp 770 15137 15143
intro 15144
mp 4329 4850 4850
intro 15146
intro 15147
mp 4331 4850 15148
intro 15149
dne 15150
= 0 17
imp 15152 89
= 2 127
imp 15154 89
all 15155
imp 15156 89
spec 15105 17 15106
spec 112 17 4850
mp 15157 15158 15159
subst 206 0 17 4850 15111
mp 919 4850 15161
intro 15162
mp 15153 15160 15163
mp 523 15151 15164
mp 4328 15145 15165
mp 119 4850 15166
intro 15167
mp 921 4850 4850
intro 15169
intro 15170
mp 932 4850 15171
intro 15172
dne 15173
mp 919 15174 4850
subst 967 1 127 15175 5788
mp 4320 4850 4850
intro 15177
intro 15178
mp 4331 4850 15179
intro 15180
dne 15181
mp 919 15182 4850
subst 1196 127 1 15176 15183
mp 119 4850 15184
intro 15185
mp 1289 15168 15186
intro 15187
dne 15188
intro 15189
intro 15190
gen 15191
gen 15192
gen 15193
gen 15194
mp 4338 14931 15195
intro 15196
+ 1180 1599
= 15198 4305
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
+ 1180 1469
= 4304 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
+ 9257 13819
* 394 142
+ 15215 800
= 15214 15216
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
+ 15215 13819
= 15224 13853
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
= 15214 13853
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15231 15238
imp 15223 15239
+ 9303 4857
= 15241 4859
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
= 15241 13871
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 13878 15255
imp 15248 15256
all 15257
+ 142 4867
= 15259 13891
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
= 15259 13900
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 13907 15273
imp 15266 15274
all 15275
all 15276
spec 1082 142 4850
spec 15277 163 15278
spec 15258 69 15279
spec 15240 70 15280
+ 542 13819
+ 394 800
= 15282 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
+ 14019 13819
+ 8811 800
= 15291 15292
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15290 15299
+ 549 4857
= 15301 4859
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
+ 11796 4857
+ 378 1858
= 15309 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15308 15317
all 15318
+ 161 4867
+ 378 854
= 15320 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15266 15328
all 15329
all 15330
spec 4296 142 4850
spec 15331 127 15332
spec 15319 17 15333
spec 15300 5 15334
mp 1710 15335 4850
mp 15213 15281 15336
+ 142 13819
+ 127 800
= 15338 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
+ 1321 13819
+ 1326 800
= 15347 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 15346 15355
+ 1316 4857
+ 1326 1858
= 15357 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 4866 15365
all 15366
+ 1321 4867
+ 1326 854
= 15368 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15266 15376
all 15377
all 15378
spec 4301 142 4850
spec 15379 5 15380
spec 15367 1 15381
spec 15356 17 15382
mp 1745 15383 4850
mp 15205 15337 15384
intro 15385
intro 15386
gen 15387
gen 15388
gen 15389
gen 15390
gen 15391
mp 4319 15197 15392
intro 15393
+ 11182 13819
* 142 394
+ 15396 800
= 15395 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
* 542 378
+ 1598 15405
= 15406 1602
imp 15407 89
all 15408
imp 15409 89
spec 15402 69 4850
* 394 69
+ 1321 15412
* 394 70
+ 1326 15414
= 15413 15415
spec 15408 70 4850
= 15406 1
* 17 1052
+ 394 14019
* 127 15420
= 15421 1
* 17 1054
+ 142 1599
* 127 15424
= 15425 1
* 1 1316
+ 15427 1326
* 542 163
+ 1601 15429
= 1 15430
= 15430 1
+ 1326 15427
+ 1601 1
+ 1 1601
= 15434 15435
spec 15 1326 4850
spec 15436 15427 15437
= 15430 15434
= 15429 1
* 394 10954
* 542 4132
= 15442 1
* 1 8811
* 5 4650
= 15445 59
spec 14513 17 14514
refl 15444
law 15448
subst 15446 8811 1316 15447 15449
* 10970 17
* 3676 1
* 5 1469
= 15452 15453
spec 85 394 10991
spec 15454 17 15455
* 1053 17
* 1599 127
= 15458 4072
spec 14513 1 14514
refl 15457
law 15461
subst 15459 1053 10970 15460 15462
= 1 15458
* 13819 1
* 549 59
= 15465 15466
all 15467
spec 86 394 4850
spec 15468 1 15469
spec 11007 17 15470
subst 15464 15457 15441 15471 15462
subst 15443 15457 15451 15463 15472
subst 15443 15451 15444 15456 15473
subst 15443 15444 15427 15450 15474
= 15429 1469
refl 15414
law 15477
subst 15476 70 10954 11051 15478
subst 15440 15441 15427 15475 15479
refl 15415
law 15481
subst 15439 15414 15427 15480 15482
subst 15432 15433 15428 15438 15483
subst 15431 15415 15428 15484 15482
+ 10970 127
* 17 15486
+ 3676 142
* 127 15488
= 15489 1
* 17 10970
+ 15491 1326
* 127 3676
+ 15493 1601
= 15494 15435
= 15493 1
* 10954 394
spec 11133 394 11134
* 70 394
* 163 542
= 15500 14512
refl 15499
law 15502
subst 15501 70 10954 11051 15503
= 1 15500
spec 11145 394 11151
subst 15505 15499 15491 15506 15503
subst 15496 15499 15497 15504 15507
subst 15496 15497 15427 15498 15508
refl 15492
law 15510
subst 15495 15491 15427 15509 15511
+ 3676 1
* 127 15513
+ 15493 268
= 15514 15515
spec 11068 10970 11069
spec 15516 127 15517
subst 15490 15492 15428 15512 15518
= 15425 268
= 15424 1
+ 127 10970
spec 14103 10970 14104
= 15424 143
refl 1054
law 15525
subst 15524 1053 10970 15460 15526
subst 15521 15522 15486 15523 15527
refl 15423
law 15529
subst 15520 1054 15486 15528 15530
subst 15426 15487 15428 15519 15531
subst 15426 15428 15415 15485 15532
= 15421 268
refl 15419
law 15535
subst 15534 1052 1054 4850 15536
subst 15422 15423 15415 15533 15537
* 5 1316
+ 15539 1321
= 1 15421
+ 3779 142
* 17 15542
+ 14559 394
* 127 15544
= 15545 1
* 17 3779
+ 15547 1321
* 127 14559
+ 15549 1598
= 15550 11112
= 15549 1
* 5 17
* 15553 394
* 1326 1
* 17 268
= 15555 15556
all 11145
spec 86 5 4850
spec 15558 17 15559
spec 15557 394 15560
* 69 394
* 378 542
= 15563 14512
spec 11049 5 11050
refl 15562
law 15566
subst 15564 69 15553 15565 15567
= 1 15563
* 127 70
= 1280 15570
spec 11149 5 11150
spec 15571 394 15572
subst 15569 15562 15547 15573 15567
subst 15552 15562 15554 15568 15574
subst 15552 15554 15539 15561 15575
refl 15548
law 15577
subst 15551 15547 15539 15576 15578
* 127 14622
+ 15549 268
= 15580 15581
spec 11068 3779 11069
spec 15582 142 15583
subst 15546 15548 15540 15579 15584
= 15420 1
+ 142 3779
+ 1 394
= 2617 15588
spec 15 142 4850
spec 15589 3779 15590
= 15420 2617
refl 1052
law 15593
subst 15592 1051 3779 14515 15594
subst 15586 15587 15542 15591 15595
subst 15534 1052 15542 15596 15536
subst 15422 15543 15540 15585 15597
subst 15541 15419 15540 15598 15536
+ 1321 15539
spec 11113 15539 11114
= 15406 11111
= 15405 1
* 394 15553
* 542 1326
= 15605 1
* 5 8811
* 17 4650
= 15608 70
refl 15607
law 15610
subst 15609 8811 1316 15447 15611
* 3779 17
* 14559 1
* 17 1469
= 15614 15615
spec 15558 394 15559
spec 15616 17 15617
* 1051 17
* 14019 127
= 15620 4072
refl 15619
law 15622
subst 15621 1051 3779 14515 15623
= 1 15620
* 14019 1
* 542 70
= 15626 15627
spec 15468 5 15469
spec 15628 17 15629
subst 15625 15619 15604 15630 15623
subst 15606 15619 15613 15624 15631
subst 15606 15613 15607 15618 15632
subst 15606 15607 15539 15612 15633
= 15405 1469
refl 15412
law 15636
subst 15635 69 15553 15565 15637
subst 15603 15604 15539 15634 15638
refl 15413
law 15640
subst 15602 15412 15539 15639 15641
subst 15418 15600 15540 15601 15642
subst 15418 15540 15419 15599 15643
subst 15418 15419 15415 15538 15644
mp 15416 15417 15645
intro 15646
mp 15410 15411 15647
intro 15648
mp 15404 4850 15649
intro 15650
gen 15651
mp 1057 4850 15652
intro 15653
dne 15654
mp 1609 4850 15655
intro 15656
gen 15657
mp 1060 4850 15658
intro 15659
dne 15660
intro 15661
gen 15662
gen 15663
gen 15664
gen 15665
mp 4302 15394 15666
intro 15667
+ 4303 15405
= 15669 15206
imp 15670 89
all 15671
imp 15672 89
spec 15221 69 4850
+ 161 15412
+ 378 15414
= 15675 15676
spec 15671 70 4850
= 15669 1
* 1052 17
* 15420 127
= 15681 1
* 1054 17
* 15424 127
= 15684 1
+ 1180 15429
= 1 15686
= 15686 1
+ 1 15429
= 15686 15689
spec 14111 17 14112
refl 15676
law 15692
subst 15690 378 1326 15691 15693
subst 15688 15415 15433 15483 15694
subst 15688 15433 15428 15438 15695
subst 15687 15676 15428 15696 15693
* 15486 17
* 15488 127
= 15699 1
+ 15451 378
* 3676 127
+ 15702 1180
= 15703 1
+ 15427 378
* 5 11262
+ 15706 1180
+ 15706 1
= 15707 15708
refl 15705
law 15710
subst 15709 378 1326 15691 15711
+ 1 1180
= 15703 15713
= 15702 1
subst 15715 15444 15427 15450 15456
refl 15701
law 15717
subst 15714 15451 15427 15716 15718
subst 15704 15705 15428 15712 15719
* 15488 1
+ 15452 1086
= 15721 15722
+ 5396 5
* 15724 1
* 5396 1
+ 15726 59
= 15725 15727
all 15728
spec 80 10970 4850
spec 15729 127 15730
spec 15723 17 15731
subst 15700 15701 15428 15720 15732
= 15684 4072
refl 15683
law 15735
subst 15734 1054 15486 15528 15736
subst 15685 15698 15428 15733 15737
subst 15685 15428 15676 15697 15738
= 15681 4072
refl 15680
law 15741
subst 15740 1052 1054 4850 15742
subst 15682 15683 15676 15739 15743
= 1 15681
* 15542 17
* 15544 127
= 15747 1
+ 15613 161
* 14559 127
+ 15750 4303
= 15751 1
+ 15539 161
* 17 11262
+ 15754 4303
+ 15754 1
= 15755 15756
refl 15753
law 15758
subst 15757 161 1321 10973 15759
= 15751 10977
= 15750 1
subst 15762 15607 15539 15612 15618
refl 15749
law 15764
subst 15761 15613 15539 15763 15765
subst 15752 15753 15540 15760 15766
* 15544 1
+ 15614 1053
= 15768 15769
+ 14633 5
* 15771 1
* 14633 1
+ 15773 59
= 15772 15774
all 15775
spec 80 3779 4850
spec 15776 142 15777
spec 15770 17 15778
subst 15748 15749 15540 15767 15779
subst 15740 1052 15542 15596 15742
subst 15682 15746 15540 15780 15781
subst 15745 15680 15540 15782 15742
+ 1 15405
= 15669 15784
refl 15675
law 15786
subst 15785 161 1321 10973 15787
subst 15679 15413 15600 15642 15788
subst 15679 15600 15540 15601 15789
subst 15679 15540 15680 15783 15790
subst 15679 15680 15676 15744 15791
mp 15677 15678 15792
intro 15793
mp 15673 15674 15794
intro 15795
mp 15223 4850 15796
intro 15797
gen 15798
mp 1057 4850 15799
intro 15800
dne 15801
mp 15213 4850 15802
intro 15803
gen 15804
mp 1060 4850 15805
intro 15806
dne 15807
intro 15808
gen 15809
gen 15810
gen 15811
gen 15812
mp 4297 15668 15813
intro 15814
+ 2070 1
= 15816 2229
imp 15817 89
all 15818
imp 15819 89
+ 2234 591
= 17 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
imp 15828 89
imp 4259 15829
imp 15830 89
imp 15831 89
imp 3720 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
= 184 3931
imp 15841 89
all 15842
imp 15843 89
= 5223 5
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 4752 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 3740
imp 15854 89
imp 15856 3754
imp 15857 89
imp 15855 15858
imp 15859 89
imp 355 15860
imp 15844 15861
all 15862
all 15863
s 1877
* 15865 5
s 15866
= 592 15867
imp 15868 89
all 15869
imp 15870 89
* 1 15867
+ 15872 142
= 17 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15871 15878
imp 15879 89
imp 15880 89
imp 15864 15881
imp 15882 89
imp 15883 89
imp 3720 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
= 695 15867
imp 15893 89
all 15894
imp 15895 89
+ 15872 127
= 17 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 15896 15902
imp 15903 89
imp 15904 89
imp 15864 15905
imp 15906 89
imp 15907 89
imp 3720 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15916 119
imp 15892 15917
= 184 3174
imp 15919 89
all 15920
imp 15921 89
* 2548 183
= 1 15923
imp 4800 15924
* 3263 313
= 4811 15926
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 4809 15931
imp 15932 89
imp 4805 15933
imp 15934 89
imp 15925 15935
imp 15936 89
imp 5261 89
imp 15937 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 3740
imp 15943 89
imp 15945 3754
imp 15946 89
imp 15944 15947
imp 15948 89
imp 355 15949
imp 15922 15950
all 15951
all 15952
s 873
* 15954 5
s 15955
= 592 15956
imp 15957 89
all 15958
imp 15959 89
* 1 15956
+ 15961 142
= 17 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15960 15967
imp 15968 89
imp 15969 89
imp 15953 15970
imp 15971 89
imp 15972 89
imp 3720 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
= 695 15956
imp 15982 89
all 15983
imp 15984 89
+ 15961 127
= 17 15986
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 15985 15991
imp 15992 89
imp 15993 89
imp 15953 15994
imp 15995 89
imp 15996 89
imp 3720 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 119
imp 15981 16006
all 16007
= 3302 0
* 3263 183
= 1 16010
imp 16009 16011
= 246 3385
imp 16013 89
all 16014
imp 16015 89
+ 4653 5
* 3302 313
= 16017 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 5542 16023
imp 16024 89
imp 16016 16025
imp 16026 89
imp 16012 16027
imp 16028 89
= 5982 5
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16029 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 3740
imp 16039 89
imp 16041 3754
imp 16042 89
imp 16040 16043
imp 16044 89
imp 355 16045
imp 2382 16046
all 16047
all 16048
imp 16049 2445
imp 16050 89
imp 16051 89
imp 3720 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16049 2398
imp 16061 89
imp 16062 89
imp 3720 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 119
imp 16060 16072
all 16073
all 16074
imp 7233 4187
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16080 3740
imp 16080 89
imp 16082 3754
imp 16083 89
imp 16081 16084
imp 16085 89
imp 355 16086
imp 2382 16087
all 16088
all 16089
imp 16090 2445
imp 16091 89
imp 16092 89
imp 3720 16093
imp 16094 89
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16090 2398
imp 16102 89
imp 16103 89
imp 3720 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 119
imp 16101 16113
all 16114
all 16115
all 16116
imp 7270 4162
= 7278 4170
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 6493 16123
imp 16124 89
imp 7277 16125
imp 16126 89
imp 16118 16127
imp 16128 89
imp 16129 4187
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 3740
imp 16134 89
imp 16136 3754
imp 16137 89
imp 16135 16138
imp 16139 89
imp 355 16140
imp 2382 16141
all 16142
all 16143
imp 16144 2445
imp 16145 89
imp 16146 89
imp 3720 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16144 2398
imp 16156 89
imp 16157 89
imp 3720 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 119
imp 16155 16167
all 16168
all 16169
all 16170
all 16171
spec 4255 394 4850
spec 16172 142 16173
spec 16117 127 16174
spec 16075 183 16175
spec 16008 1 16176
spec 15918 6 16177
mp 4270 16178 4850
imp 3075 15861
all 16180
all 16181
= 695 2528
imp 16183 89
all 16184
imp 16185 89
+ 2533 127
= 17 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16186 16192
imp 16193 89
imp 16194 89
imp 16182 16195
imp 16196 89
imp 16197 89
imp 3720 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 14767 3878
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
= 3992 15867
imp 16212 89
all 16213
imp 16214 89
+ 15872 313
= 17 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16215 16221
imp 16222 89
imp 16223 89
imp 15864 16224
imp 16225 89
imp 16226 89
imp 3720 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16211 16235
imp 16206 16236
imp 713 15950
all 16238
all 16239
imp 16240 2048
imp 16241 89
imp 16242 89
imp 3720 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 2063 15950
all 16252
all 16253
imp 16254 4005
imp 16255 89
imp 16256 89
imp 3720 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 3726 16265
imp 16251 16266
all 16267
imp 16029 3937
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16273 3740
imp 16273 89
imp 16275 3754
imp 16276 89
imp 16274 16277
imp 16278 89
imp 355 16279
imp 713 16280
all 16281
all 16282
imp 16283 2048
imp 16284 89
imp 16285 89
imp 3720 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 3930 3964
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 2063 16280
all 16300
all 16301
imp 16302 4005
imp 16303 89
imp 16304 89
imp 3720 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16299 16313
imp 16294 16314
all 16315
all 16316
imp 7213 3911
= 7221 3919
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 6258 16323
imp 16324 89
imp 7220 16325
imp 16326 89
imp 16318 16327
imp 16328 89
imp 16329 3937
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16334 3740
imp 16334 89
imp 16336 3754
imp 16337 89
imp 16335 16338
imp 16339 89
imp 355 16340
imp 713 16341
all 16342
all 16343
imp 16344 2048
imp 16345 89
imp 16346 89
imp 3720 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 4160 1459
= 4169 1471
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 3508 16361
imp 16362 89
imp 4167 16363
imp 16364 89
imp 16356 16365
imp 16366 89
imp 16367 3964
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 2063 16341
all 16373
all 16374
imp 16375 4005
imp 16376 89
imp 16377 89
imp 3720 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16372 16386
imp 16355 16387
all 16388
all 16389
all 16390
spec 4022 394 4850
spec 16391 142 16392
spec 16317 127 16393
spec 16268 17 16394
spec 16237 5 16395
mp 4248 16396 4850
mp 4219 16397 4850
mp 15840 16179 16398
intro 16399
mp 4271 4850 16400
= 592 2229
imp 16402 89
all 16403
imp 16404 89
+ 2234 142
= 17 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16405 16411
imp 16412 89
imp 16413 89
imp 4259 16414
imp 16415 89
imp 16416 89
imp 3720 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
spec 15918 5 16177
mp 4270 16426 4850
imp 16211 89
imp 16428 15916
imp 16206 16429
imp 16254 2367
imp 16431 89
imp 16432 89
imp 3720 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 3742 16441
imp 16251 16442
all 16443
imp 16299 89
imp 16302 2367
imp 16446 89
imp 16447 89
imp 3720 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16445 16456
imp 16294 16457
all 16458
all 16459
imp 16372 89
imp 16375 2367
imp 16462 89
imp 16463 89
imp 3720 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 16461 16472
imp 16355 16473
all 16474
all 16475
all 16476
spec 3990 394 4850
spec 16477 142 16478
spec 16460 127 16479
spec 16444 17 16480
spec 16430 5 16481
mp 4248 16482 4850
mp 4221 16483 4850
mp 16425 16427 16484
intro 16485
mp 4272 16401 16486
intro 16487
intro 16488
intro 16489
gen 16490
gen 16491
gen 16492
gen 16493
gen 16494
gen 16495
mp 4283 15815 16496
intro 16497
imp 4270 119
imp 16425 16499
all 16500
all 16501
imp 4252 16502
all 16503
imp 2009 3949
all 16505
all 16506
imp 16507 8718
imp 16508 89
imp 16509 89
imp 3720 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16507 2341
imp 16519 89
imp 16520 89
imp 3720 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 119
imp 16518 16530
all 16531
all 16532
ind 4252
imp 2009 4199
all 16535
all 16536
imp 16537 2341
imp 16538 89
imp 16539 89
imp 3720 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 206
imp 4752 3721
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 3740
imp 16554 89
imp 16556 3754
imp 16557 89
imp 16555 16558
imp 16559 89
imp 355 16560
imp 2009 16561
all 16562
all 16563
imp 16564 2341
imp 16565 89
imp 16566 89
imp 3720 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 206
all 16576
imp 4800 844
= 4811 856
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 4809 16583
imp 16584 89
imp 4805 16585
imp 16586 89
imp 16578 16587
imp 16588 89
imp 16589 3721
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 3740
imp 16594 89
imp 16596 3754
imp 16597 89
imp 16595 16598
imp 16599 89
imp 355 16600
imp 2009 16601
all 16602
all 16603
imp 16604 2341
imp 16605 89
imp 16606 89
imp 3720 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 206
all 16616
all 16617
spec 3777 142 4850
spec 16618 127 16619
spec 16577 17 16620
spec 16549 1 16621
mp 16529 16622 4850
subst 967 1 0 16623 5788
spec 16549 5 16621
mp 16518 16625 4850
subst 1196 0 1 16624 16626
intro 16627
intro 16628
gen 16629
gen 16630
mp 16533 16534 16631
= 17 208
imp 16211 16633
imp 16428 1196
imp 16635 89
imp 16634 16636
imp 16637 89
imp 16638 89
imp 16206 16639
imp 16640 89
imp 16641 89
all 16642
imp 3156 15950
all 16644
all 16645
* 873 5
s 16647
= 695 16648
imp 16649 89
all 16650
imp 16651 89
* 1 16648
+ 16653 127
= 17 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16652 16659
imp 16660 89
imp 16661 89
imp 16646 16662
imp 16663 89
imp 16664 89
imp 3720 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
imp 14796 3721
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 209
imp 16678 89
imp 16680 119
imp 16681 89
imp 16679 16682
imp 16683 89
imp 16684 89
imp 16673 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 15916 16690
= 1 856
imp 3909 16692
* 753 591
= 3918 16694
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 3193 16699
imp 16700 89
imp 3916 16701
imp 16702 89
imp 16693 16703
imp 16704 89
imp 16705 3937
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 209
imp 16710 89
imp 16712 119
imp 16713 89
imp 16711 16714
imp 16715 89
imp 16716 89
imp 16071 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16441 16722
all 16723
= 1 3919
imp 4160 16725
* 2190 591
= 4169 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 3508 16732
imp 16733 89
imp 4167 16734
imp 16735 89
imp 16726 16736
imp 16737 89
imp 16738 4214
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 209
imp 16743 89
imp 16745 119
imp 16746 89
imp 16744 16747
imp 16748 89
imp 16749 89
imp 16112 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16456 16755
all 16756
all 16757
imp 4731 1800
= 4740 1802
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 3355 16764
imp 16765 89
imp 4738 16766
imp 16767 89
imp 16759 16768
imp 16769 89
imp 16770 4214
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 209
imp 16775 89
imp 16777 119
imp 16778 89
imp 16776 16779
imp 16780 89
imp 16781 89
imp 16166 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16472 16787
all 16788
all 16789
all 16790
spec 4236 394 4850
spec 16791 142 16792
spec 16758 127 16793
spec 16724 17 16794
spec 16691 5 16795
mp 16425 16796 4850
imp 16678 16633
imp 16680 1196
imp 16799 89
imp 16798 16800
imp 16801 89
imp 16802 89
imp 16673 16803
imp 16804 89
imp 16805 89
all 16806
imp 4431 16046
all 16808
all 16809
imp 4635 89
imp 16810 16811
imp 16812 89
imp 16813 89
imp 3720 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 3909 14814
= 3918 14802
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 3193 16828
imp 16829 89
imp 3916 16830
imp 16831 89
imp 16823 16832
imp 16833 89
imp 16834 3937
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 209
imp 16839 89
imp 16841 119
imp 16842 89
imp 16840 16843
imp 16844 89
imp 16845 89
imp 16822 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16005 16851
imp 2063 16046
all 16853
all 16854
imp 16855 2367
imp 16856 89
imp 16857 89
imp 3720 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 7242 89
imp 7233 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 3740
imp 16872 89
imp 16874 3754
imp 16875 89
imp 16873 16876
imp 16877 89
imp 355 16878
imp 2382 16879
all 16880
all 16881
imp 16882 2398
imp 16883 89
imp 16884 89
imp 3720 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16738 4187
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 209
imp 16898 89
imp 16900 119
imp 16901 89
imp 16899 16902
imp 16903 89
imp 16904 89
imp 16893 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16866 16910
all 16911
imp 7233 3937
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 3740
imp 16917 89
imp 16919 3754
imp 16920 89
imp 16918 16921
imp 16922 89
imp 355 16923
imp 2063 16924
all 16925
all 16926
imp 16927 2367
imp 16928 89
imp 16929 89
imp 3720 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 7290 4187
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 3740
imp 16943 89
imp 16945 3754
imp 16946 89
imp 16944 16947
imp 16948 89
imp 355 16949
imp 2382 16950
all 16951
all 16952
imp 16953 2398
imp 16954 89
imp 16955 89
imp 3720 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
= 1 4170
imp 4731 16965
* 2548 591
= 4740 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 3355 16972
imp 16973 89
imp 4738 16974
imp 16975 89
imp 16966 16976
imp 16977 89
imp 16978 4214
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16983 209
imp 16983 89
imp 16985 119
imp 16986 89
imp 16984 16987
imp 16988 89
imp 16989 89
imp 16964 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16938 16995
all 16996
all 16997
imp 7270 3911
= 7278 3919
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 6493 17004
imp 17005 89
imp 7277 17006
imp 17007 89
imp 16999 17008
imp 17009 89
imp 17010 3937
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 3740
imp 17015 89
imp 17017 3754
imp 17018 89
imp 17016 17019
imp 17020 89
imp 355 17021
imp 2063 17022
all 17023
all 17024
imp 17025 2367
imp 17026 89
imp 17027 89
imp 3720 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 5856 4162
= 5869 4170
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 5867 17042
imp 17043 89
imp 5863 17044
imp 17045 89
imp 17037 17046
imp 17047 89
imp 17048 4187
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 3740
imp 17053 89
imp 17055 3754
imp 17056 89
imp 17054 17057
imp 17058 89
imp 355 17059
imp 2382 17060
all 17061
all 17062
imp 17063 2398
imp 17064 89
imp 17065 89
imp 3720 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 4800 1800
= 4811 1802
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 4809 17080
imp 17081 89
imp 4805 17082
imp 17083 89
imp 17075 17084
imp 17085 89
imp 17086 4214
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 209
imp 17091 89
imp 17093 119
imp 17094 89
imp 17092 17095
imp 17096 89
imp 17097 89
imp 17074 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17036 17103
all 17104
all 17105
all 17106
spec 4236 542 4850
spec 17107 394 17108
spec 16998 142 17109
spec 16912 127 17110
spec 16852 5 17111
mp 15892 17112 4850
mp 16799 4850 4850
intro 17114
intro 17115
mp 16801 4850 17116
intro 17117
dne 17118
mp 16680 17119 4850
subst 920 17 1 17120 9049
= 592 16648
imp 17122 89
all 17123
imp 17124 89
+ 16653 142
= 17 17126
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 17125 17131
imp 17132 89
imp 17133 89
imp 16646 17134
imp 17135 89
imp 17136 89
imp 3720 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
= 820 4453
imp 17146 89
all 17147
imp 17148 89
+ 4458 394
= 17 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17149 17155
imp 17156 89
imp 17157 89
imp 16810 17158
imp 17159 89
imp 17160 89
imp 3720 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 16822 1196
imp 17169 17170
imp 3504 16879
all 17172
all 17173
imp 3189 89
imp 17174 17175
imp 17176 89
imp 17177 89
imp 3720 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17174 9089
imp 17187 89
imp 17188 89
imp 3720 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 119
imp 17186 17198
all 17199
spec 17200 5 4850
spec 17171 1 17201
mp 17145 17202 4850
mp 16673 17203 4850
subst 1196 1 17 17121 17204
= 127 6
imp 16678 17206
imp 16680 1195
imp 17208 89
imp 17207 17209
mp 17208 4850 4850
intro 17211
intro 17212
mp 17210 4850 17213
intro 17214
dne 17215
mp 16680 17216 4850
subst 14969 5 17 17205 17217
mp 14941 4850 17218
intro 17219
mp 16798 4850 4850
intro 17221
intro 17222
mp 16801 4850 17223
intro 17224
dne 17225
mp 16678 17226 4850
subst 920 17 208 17227 9049
= 183 208
refl 6
law 17230
subst 17229 5 1 17204 17231
subst 14158 208 17 17228 17232
mp 17207 4850 4850
intro 17234
intro 17235
mp 17210 4850 17236
intro 17237
dne 17238
mp 16678 17239 4850
subst 14969 6 17 17233 17240
mp 14941 4850 17241
intro 17242
mp 16680 17220 17243
intro 17244
dne 17245
intro 17246
mp 16802 4850 4850
intro 17248
intro 17249
mp 16804 4850 17250
intro 17251
dne 17252
mp 16802 17247 17253
intro 17254
mp 16673 4850 4850
intro 17256
intro 17257
mp 16804 4850 17258
intro 17259
dne 17260
mp 16673 17255 17261
intro 17262
mp 16805 17263 4850
mp 14941 4850 17264
intro 17265
gen 17266
mp 16807 17113 17267
intro 17268
dne 17269
intro 17270
mp 16638 4850 4850
intro 17272
intro 17273
mp 16640 4850 17274
intro 17275
dne 17276
mp 16638 17271 17277
intro 17278
mp 16206 4850 4850
intro 17280
intro 17281
mp 16640 4850 17282
intro 17283
dne 17284
mp 16206 17279 17285
intro 17286
mp 16641 17287 4850
mp 37 4850 17288
intro 17289
gen 17290
mp 16643 16797 17291
intro 17292
dne 17293
intro 17294
intro 17295
gen 17296
gen 17297
intro 17298
gen 17299
mp 16504 16632 17300
gen 17301
gen 17302
gen 17303
mp 4256 16498 17304
intro 17305
imp 16643 89
= 127 208
imp 16678 17308
= 127 1
imp 16680 17310
imp 17311 89
imp 17309 17312
imp 17313 89
imp 17314 89
imp 16673 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
* 593 17
s 17321
= 7 17322
imp 17323 89
all 17324
imp 17325 89
* 1 17322
+ 17327 5
= 127 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17326 17333
imp 17334 89
imp 17335 89
all 17336
= 394 348
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 337 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
all 17347
spec 365 5 4850
spec 17348 1 17349
spec 363 127 17350
= 142 208
imp 16839 17352
imp 16841 14969
imp 17354 89
imp 17353 17355
imp 17356 89
imp 17357 89
imp 16822 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
spec 17361 1 4850
= 142 3713
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 3712 17369
imp 17370 89
= 542 348
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
imp 337 17376
imp 17377 89
= 542 3733
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 3732 17383
imp 17384 89
imp 15854 17385
= 542 3747
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 3746 17391
imp 17392 89
imp 15856 17393
imp 17394 89
imp 17386 17395
imp 17396 89
imp 17378 17397
imp 3075 17398
all 17399
all 17400
= 184 2528
imp 17402 89
all 17403
imp 17404 89
+ 2533 17
= 142 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
imp 17405 17411
imp 17412 89
imp 17413 89
imp 17401 17414
imp 17415 89
imp 17416 89
imp 17371 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
spec 16671 17 4850
s 8795
= 246 17424
imp 17425 89
all 17426
imp 17427 89
* 1 17424
+ 17429 0
= 127 17430
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
imp 17428 17435
imp 17436 89
* 2013 142
s 17438
= 3728 17439
imp 17440 89
all 17441
imp 17442 89
* 1 17439
+ 17444 6
= 394 17445
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 17443 17450
imp 17451 89
imp 4192 17452
= 7 17439
imp 17454 89
all 17455
imp 17456 89
+ 17444 5
= 394 17458
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
imp 17457 17463
imp 17464 89
imp 4194 17465
imp 17466 89
imp 17453 17467
imp 17468 89
imp 777 17469
imp 2382 17470
all 17471
all 17472
imp 17473 17336
imp 17474 89
imp 17475 89
imp 17437 17476
imp 17477 89
spec 17420 5 4850
mp 17437 4850 4850
= 695 3931
imp 17481 89
all 17482
imp 17483 89
imp 16978 15849
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
* 2125 394
s 17490
= 3728 17491
imp 17492 89
all 17493
imp 17494 89
* 1 17491
+ 17496 6
= 542 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17495 17502
imp 17503 89
imp 17489 17504
imp 17489 89
= 7 17491
imp 17507 89
all 17508
imp 17509 89
+ 17496 5
= 542 17511
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 17510 17516
imp 17517 89
imp 17506 17518
imp 17519 89
imp 17505 17520
imp 17521 89
imp 1943 17522
imp 17484 17523
* 2013 542
s 17525
= 3728 17526
imp 17527 89
all 17528
imp 17529 89
* 1 17526
+ 17531 6
= 549 17532
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 17530 17537
imp 17538 89
imp 15943 17539
= 7 17526
imp 17541 89
all 17542
imp 17543 89
+ 17531 5
= 549 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
imp 17544 17550
imp 17551 89
imp 15945 17552
imp 17553 89
imp 17540 17554
imp 17555 89
imp 558 17556
imp 15922 17557
all 17558
spec 17559 5 4850
spec 17524 1 17560
= 2658 873
imp 17562 89
all 17563
imp 17564 89
= 2830 5
imp 17566 89
all 17567
imp 17568 89
imp 17569 2886
imp 2828 17570
= 592 17
imp 17572 89
all 17573
imp 17574 89
imp 123 1487
imp 17575 17576
all 17577
spec 140 6 4850
spec 17578 542 17579
spec 17571 1877 17580
mp 2382 17581 4850
spec 117 542 4850
mp 17565 17582 17583
mp 4104 17561 17584
mp 777 17585 4850
intro 17586
intro 17587
gen 17588
gen 17589
mp 17473 4850 17590
mp 17335 17591 4850
intro 17592
mp 17475 17480 17593
intro 17594
mp 17478 17479 17595
intro 17596
mp 17422 17423 17597
intro 17598
mp 16673 4850 17599
* 2227 17
s 17601
= 3728 17602
imp 17603 89
all 17604
imp 17605 89
* 1 17602
+ 17607 6
= 127 17608
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 17606 17613
imp 17614 89
= 592 17602
imp 17616 89
all 17617
imp 17618 89
+ 17607 142
= 127 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17619 17625
imp 17626 89
* 15865 127
s 17628
= 820 17629
imp 17630 89
all 17631
imp 17632 89
* 1 17629
+ 17634 394
= 142 17635
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
imp 17633 17640
imp 17641 89
= 7 17629
imp 17643 89
all 17644
imp 17645 89
+ 17634 5
= 142 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17646 17652
imp 17653 89
imp 17654 14969
imp 17642 17655
* 15954 142
s 17657
= 184 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 17
= 394 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
= 7 17658
imp 17672 89
all 17673
imp 17674 89
+ 17663 5
= 394 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17675 17681
imp 17682 89
imp 17683 119
imp 17671 17684
all 17685
= 184 414
imp 17687 89
all 17688
imp 17689 89
+ 1935 17
= 542 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17690 17696
imp 17697 89
imp 1943 119
imp 17698 17699
all 17700
all 17701
= 549 492
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 490 17707
imp 17708 89
= 549 647
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 646 17714
imp 17715 89
imp 17716 119
imp 17709 17717
all 17718
all 17719
all 17720
spec 660 17 4850
spec 17721 5 17722
spec 17702 591 17723
spec 17686 127 17724
spec 17656 208 17725
mp 17627 17726 4850
imp 16678 17615
= 7 17602
imp 17729 89
all 17730
imp 17731 89
+ 17607 5
= 127 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17732 17738
imp 17739 89
imp 16680 17740
imp 17741 89
imp 17728 17742
= 820 593
imp 17744 89
all 17745
imp 17746 89
= 1878 1877
imp 17748 89
all 17749
imp 17750 89
* 1877 127
s 17752
= 7 17753
imp 17754 89
all 17755
imp 17756 89
* 1 17753
+ 17758 5
= 142 17759
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 17757 17764
imp 17765 89
= 3728 17629
imp 17767 89
all 17768
imp 17769 89
+ 17634 6
= 142 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 17770 17776
imp 17777 89
imp 16839 17778
imp 16841 17654
imp 17780 89
imp 17779 17781
imp 17782 89
imp 17766 17783
imp 17751 17784
imp 4104 17470
all 17786
spec 17787 142 4850
spec 17785 1 17788
spec 107 591 4850
mp 17747 17789 17790
mp 17335 17791 4850
mp 17728 4850 4850
intro 17793
intro 17794
mp 17743 17792 17795
intro 17796
dne 17797
mp 16678 17798 4850
mp 17615 17727 17799
intro 17800
mp 17309 4850 17801
spec 17656 1 17725
mp 17627 17803 4850
mp 17741 4850 4850
intro 17805
intro 17806
mp 17743 17792 17807
intro 17808
dne 17809
mp 16680 17810 4850
mp 17740 17804 17811
intro 17812
mp 17311 17802 17813
intro 17814
mp 17314 17600 17815
intro 17816
mp 17317 17364 17817
intro 17818
mp 17363 4850 17819
intro 17820
gen 17821
mp 17337 17351 17822
intro 17823
dne 17824
intro 17825
mp 2366 4850 4850
intro 17827
intro 17828
mp 3974 4850 17829
intro 17830
dne 17831
mp 2366 17826 17832
intro 17833
mp 3973 4850 4850
intro 17835
intro 17836
mp 3974 4850 17837
intro 17838
dne 17839
mp 3973 17834 17840
intro 17841
mp 3975 4850 4850
intro 17843
intro 17844
mp 3977 4850 17845
intro 17846
dne 17847
mp 3975 17842 17848
intro 17849
mp 3720 4850 4850
intro 17851
intro 17852
mp 3977 4850 17853
intro 17854
dne 17855
mp 3720 17850 17856
intro 17857
mp 3978 17858 4850
mp 17320 4850 17859
intro 17860
gen 17861
mp 3980 4850 17862
intro 17863
dne 17864
mp 17307 4850 17865
intro 17866
gen 17867
mp 3983 4850 17868
intro 17869
dne 17870
intro 17871
gen 17872
gen 17873
gen 17874
gen 17875
gen 17876
mp 4237 17306 17877
intro 17878
* 593 142
s 17880
+ 17881 1
= 17882 2229
imp 17883 89
all 17884
imp 17885 89
+ 2234 17880
= 17 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17886 17892
imp 17893 89
imp 17894 89
imp 4142 17895
imp 17896 89
imp 17897 89
imp 2005 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 15844 2029
all 17907
all 17908
imp 17909 15881
imp 17910 89
imp 17911 89
imp 2005 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17909 15905
imp 17921 89
imp 17922 89
imp 2005 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 119
imp 17920 17932
imp 15922 2029
all 17934
all 17935
imp 17936 15970
imp 17937 89
imp 17938 89
imp 2005 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17936 15994
imp 17948 89
imp 17949 89
imp 2005 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 119
imp 17947 17959
all 17960
spec 2460 183 4850
spec 17961 1 17962
spec 17933 2010 17963
mp 4153 17964 4850
imp 3075 2029
all 17966
all 17967
imp 17968 16195
imp 17969 89
imp 17970 89
imp 2005 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
+ 17753 1
= 17980 15867
imp 17981 89
all 17982
imp 17983 89
+ 15872 17752
= 17 17985
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
imp 17984 17990
imp 17991 89
imp 17992 89
imp 17909 17993
imp 17994 89
imp 17995 89
imp 2005 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 17979 18004
spec 2099 17 4850
spec 18005 5 18006
mp 2456 18007 4850
mp 17906 17965 18008
intro 18009
intro 18010
gen 18011
gen 18012
gen 18013
mp 4159 17879 18014
intro 18015
s 11182
+ 18017 1
= 18018 2229
imp 18019 89
all 18020
imp 18021 89
+ 2234 11182
= 17 18023
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
imp 18022 18028
imp 18029 89
imp 18030 89
imp 4107 18031
imp 18032 89
imp 18033 89
imp 2005 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
* 5 753
s 18043
+ 18044 1
= 18045 2015
imp 18046 89
all 18047
imp 18048 89
+ 2020 18043
= 142 18050
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 18049 18055
imp 18056 89
imp 355 18057
imp 15844 18058
all 18059
all 18060
imp 18061 15881
imp 18062 89
imp 18063 89
imp 2005 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18061 15905
imp 18073 89
imp 18074 89
imp 2005 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 119
imp 18072 18084
* 5 2190
s 18086
+ 18087 1
= 18088 2015
imp 18089 89
all 18090
imp 18091 89
+ 2020 18086
= 142 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 18092 18098
imp 18099 89
imp 355 18100
imp 15922 18101
all 18102
all 18103
imp 18104 15970
imp 18105 89
imp 18106 89
imp 2005 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18104 15994
imp 18116 89
imp 18117 89
imp 2005 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 119
imp 18115 18127
all 18128
* 5 2548
s 18130
+ 18131 1
= 18132 2015
imp 18133 89
all 18134
imp 18135 89
+ 2020 18130
= 142 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18136 18142
imp 18143 89
imp 355 18144
imp 2382 18145
all 18146
all 18147
imp 18148 2445
imp 18149 89
imp 18150 89
imp 2005 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18148 2398
imp 18160 89
imp 18161 89
imp 2005 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 119
imp 18159 18171
all 18172
all 18173
spec 4099 127 4850
spec 18174 183 18175
spec 18129 1 18176
spec 18085 4132 18177
mp 4131 18178 4850
imp 3075 18058
all 18180
all 18181
imp 18182 16195
imp 18183 89
imp 18184 89
imp 2005 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
s 14633
+ 18194 1
= 18195 15867
imp 18196 89
all 18197
imp 18198 89
+ 15872 14633
= 17 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 18199 18205
imp 18206 89
imp 18207 89
imp 18061 18208
imp 18209 89
imp 18210 89
imp 2005 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18193 18219
imp 713 18101
all 18221
all 18222
imp 18223 2048
imp 18224 89
imp 18225 89
imp 2005 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 2063 18101
all 18235
all 18236
s 5048
+ 18238 1
= 18239 2072
imp 18240 89
all 18241
imp 18242 89
+ 2077 5048
= 17 18244
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 18243 18249
imp 18250 89
imp 18251 89
imp 18237 18252
imp 18253 89
imp 18254 89
imp 2005 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 18234 18263
all 18264
spec 3871 127 4850
spec 18265 17 18266
spec 18220 5 18267
mp 4094 18268 4850
mp 18042 18179 18269
intro 18270
intro 18271
gen 18272
gen 18273
gen 18274
gen 18275
mp 4139 18016 18276
intro 18277
imp 4107 16414
imp 18279 89
imp 18280 89
imp 2005 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 4131 119
imp 18289 18290
all 18291
all 18292
imp 4098 18293
all 18294
imp 2009 3825
all 18296
all 18297
imp 18298 8718
imp 18299 89
imp 18300 89
imp 2005 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18298 2341
imp 18310 89
imp 18311 89
imp 2005 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 119
imp 18309 18321
all 18322
all 18323
ind 4098
imp 2009 4057
all 18326
all 18327
imp 18328 2341
imp 18329 89
imp 18330 89
imp 2005 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 965
spec 3707 17 4850
spec 18340 1 18341
mp 18320 18342 4850
subst 967 1 51 18343 5788
spec 18340 5 18341
mp 18309 18345 4850
subst 1196 51 1 18344 18346
intro 18347
intro 18348
gen 18349
gen 18350
mp 18324 18325 18351
= 17 10986
imp 18353 89
imp 18193 18354
imp 18355 89
imp 18356 89
all 18357
imp 3156 18101
all 18359
all 18360
imp 18361 16662
imp 18362 89
imp 18363 89
imp 2005 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
= 5 10970
imp 18373 89
imp 18372 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18083 18379
imp 18237 2367
imp 18381 89
imp 18382 89
imp 2005 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
= 5 14512
imp 18392 89
imp 18170 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18391 18398
all 18399
spec 4082 127 4850
spec 18400 17 18401
spec 18380 5 18402
mp 18289 18403 4850
= 17 10970
imp 18405 89
imp 18372 18406
imp 18407 89
imp 18408 89
all 18409
imp 4431 18145
all 18411
all 18412
imp 18413 16811
imp 18414 89
imp 18415 89
imp 2005 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 18393
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18126 18429
imp 2063 18145
all 18431
all 18432
imp 18433 2367
imp 18434 89
imp 18435 89
imp 2005 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
* 5 3263
s 18445
+ 18446 1
= 18447 2015
imp 18448 89
all 18449
imp 18450 89
+ 2020 18445
= 142 18452
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
imp 18451 18457
imp 18458 89
imp 355 18459
imp 2382 18460
all 18461
all 18462
imp 18463 2398
imp 18464 89
imp 18465 89
imp 2005 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
= 5 5790
imp 18475 89
imp 18474 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18444 18481
all 18482
spec 4082 142 4850
spec 18483 127 18484
spec 18430 5 18485
mp 18072 18486 4850
= 14559 1
mp 18405 4850 4850
intro 18489
intro 18490
mp 18407 4850 18491
intro 18492
dne 18493
subst 920 17 10970 18494 9049
= 14559 14512
imp 18361 17134
imp 18497 89
imp 18498 89
imp 2005 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18413 17158
imp 18508 89
imp 18509 89
imp 2005 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
imp 18424 1196
imp 18518 18519
imp 3504 18460
all 18521
all 18522
imp 18523 17175
imp 18524 89
imp 18525 89
imp 2005 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18523 9089
imp 18535 89
imp 18536 89
imp 2005 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
imp 18545 119
imp 18534 18546
all 18547
spec 18548 5 4850
spec 18520 1 18549
= 127 3779
imp 18551 89
imp 18507 18552
mp 18507 4850 4850
intro 18554
intro 18555
mp 18553 4850 18556
intro 18557
dne 18558
mp 18507 18550 18559
mp 18372 4850 4850
intro 18561
intro 18562
mp 18407 4850 18563
intro 18564
dne 18565
mp 18372 18560 18566
refl 3779
law 18568
subst 18496 5 1 18567 18569
subst 18488 10970 17 18495 18570
mp 18551 4850 4850
intro 18572
intro 18573
mp 18553 4850 18574
intro 18575
dne 18576
subst 14969 3779 17 18571 18577
mp 14941 4850 18578
intro 18579
gen 18580
mp 18410 18487 18581
intro 18582
dne 18583
mp 37 4850 18584
intro 18585
gen 18586
mp 18358 18404 18587
intro 18588
dne 18589
intro 18590
intro 18591
gen 18592
gen 18593
intro 18594
gen 18595
mp 18295 18352 18596
gen 18597
mp 4100 18278 18598
intro 18599
imp 18358 89
= 127 10970
imp 18602 89
imp 18372 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
= 142 14512
imp 18609 89
imp 18424 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
spec 18613 1 4850
= 142 1998
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
imp 1996 18621
imp 18622 89
= 542 18050
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 18049 18628
imp 18629 89
imp 17378 18630
imp 3075 18631
all 18632
all 18633
imp 18634 17414
imp 18635 89
imp 18636 89
imp 18623 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
spec 18370 17 4850
= 960 17424
imp 18644 89
all 18645
imp 18646 89
+ 17429 51
= 127 18648
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
imp 18647 18653
imp 18654 89
= 4044 17439
imp 18656 89
all 18657
imp 18658 89
+ 17444 4042
= 394 18660
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
imp 18659 18665
imp 18666 89
imp 777 18667
imp 2382 18668
all 18669
all 18670
imp 18671 17336
imp 18672 89
imp 18673 89
imp 18655 18674
imp 18675 89
spec 18640 5 4850
mp 18655 4850 4850
= 18045 17491
imp 18679 89
all 18680
imp 18681 89
+ 17496 18043
= 542 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18682 18688
imp 18689 89
imp 1943 18690
imp 17484 18691
= 18088 17526
imp 18693 89
all 18694
imp 18695 89
+ 17531 18086
= 549 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
imp 558 18704
imp 15922 18705
all 18706
spec 18707 5 4850
spec 18692 1 18708
mp 4104 18709 17584
mp 777 18710 4850
intro 18711
intro 18712
gen 18713
gen 18714
mp 18671 4850 18715
mp 17335 18716 4850
intro 18717
mp 18673 18678 18718
intro 18719
mp 18676 18677 18720
intro 18721
mp 18642 18643 18722
intro 18723
mp 18372 4850 18724
= 3678 17602
imp 18726 89
all 18727
imp 18728 89
+ 17607 3676
= 127 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 18729 18735
imp 18736 89
spec 17656 10970 17725
mp 17627 18738 4850
= 3812 17629
imp 18740 89
all 18741
imp 18742 89
+ 17634 3810
= 142 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
imp 17766 18751
imp 17751 18752
imp 4104 18668
all 18754
spec 18755 142 4850
spec 18753 1 18756
mp 17747 18757 17790
mp 17335 18758 4850
mp 18737 18739 18759
mp 18602 18725 18760
intro 18761
mp 18605 18616 18762
intro 18763
mp 18615 4850 18764
intro 18765
gen 18766
mp 17337 17351 18767
intro 18768
dne 18769
intro 18770
mp 4031 4850 17829
intro 18772
dne 18773
mp 2366 18771 18774
intro 18775
mp 3842 4850 4850
intro 18777
intro 18778
mp 4031 4850 18779
intro 18780
dne 18781
mp 3842 18776 18782
intro 18783
mp 4032 4850 4850
intro 18785
intro 18786
mp 4034 4850 18787
intro 18788
dne 18789
mp 4032 18784 18790
intro 18791
mp 2005 4850 4850
intro 18793
intro 18794
mp 4034 4850 18795
intro 18796
dne 18797
mp 2005 18792 18798
intro 18799
mp 4035 18800 4850
mp 18608 4850 18801
intro 18802
gen 18803
mp 4037 4850 18804
intro 18805
dne 18806
mp 18601 4850 18807
intro 18808
gen 18809
mp 4040 4850 18810
intro 18811
dne 18812
intro 18813
gen 18814
gen 18815
gen 18816
mp 4083 18600 18817
intro 18818
imp 3984 89
all 18820
imp 18821 89
imp 4026 18822
all 18823
imp 3773 89
all 18825
imp 18826 89
ind 4026
spec 18825 0 4850
imp 867 3878
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 3740
imp 18834 89
imp 18836 3754
imp 18837 89
imp 18835 18838
imp 18839 89
imp 355 18840
imp 2009 18841
all 18842
all 18843
imp 18844 3894
imp 18845 89
imp 18846 89
imp 3720 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 3909 1848
= 3918 1860
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 3193 18861
imp 18862 89
imp 3916 18863
imp 18864 89
imp 18856 18865
imp 18866 89
imp 18867 3878
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 3740
imp 18872 89
imp 18874 3754
imp 18875 89
imp 18873 18876
imp 18877 89
imp 355 18878
imp 2009 18879
all 18880
all 18881
imp 18882 3894
imp 18883 89
imp 18884 89
imp 3720 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
all 18893
spec 3907 17 4850
spec 18894 5 18895
spec 18855 1 18896
mp 3905 18829 18897
intro 18898
mp 18827 18828 18899
imp 4270 89
all 18901
imp 18902 89
spec 18901 1 4850
imp 4221 4270
imp 4213 18905
imp 713 15861
all 18907
all 18908
imp 18909 2048
imp 18910 89
imp 18911 89
imp 3720 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 2063 15861
all 18921
all 18922
imp 18923 2367
imp 18924 89
imp 18925 89
imp 3720 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 3885 18934
imp 18920 18935
all 18936
imp 15937 3937
imp 18938 89
imp 18939 89
all 18940
imp 18941 89
imp 18942 3740
imp 18942 89
imp 18944 3754
imp 18945 89
imp 18943 18946
imp 18947 89
imp 355 18948
imp 713 18949
all 18950
all 18951
imp 18952 2048
imp 18953 89
imp 18954 89
imp 3720 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 867 3964
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 2063 18949
all 18970
all 18971
imp 18972 2367
imp 18973 89
imp 18974 89
imp 3720 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18969 18983
imp 18963 18984
all 18985
all 18986
imp 16009 3911
= 16017 3919
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
imp 5542 18993
imp 18994 89
imp 16016 18995
imp 18996 89
imp 18988 18997
imp 18998 89
imp 18999 3937
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 3740
imp 19004 89
imp 19006 3754
imp 19007 89
imp 19005 19008
imp 19009 89
imp 355 19010
imp 713 19011
all 19012
all 19013
imp 19014 2048
imp 19015 89
imp 19016 89
imp 3720 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 3909 1459
= 3918 1471
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 3193 19031
imp 19032 89
imp 3916 19033
imp 19034 89
imp 19026 19035
imp 19036 89
imp 19037 3964
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 2063 19011
all 19044
all 19045
imp 19046 2367
imp 19047 89
imp 19048 89
imp 3720 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19043 19057
imp 19025 19058
all 19059
all 19060
all 19061
spec 3990 142 4850
spec 19062 127 19063
spec 18987 17 19064
spec 18937 5 19065
spec 18906 1 19066
mp 3963 19067 4850
mp 3970 19068 4850
mp 3984 18904 19069
intro 19070
mp 18903 4850 19071
intro 19072
spec 18901 208 4850
= 3992 2229
imp 19075 89
all 19076
imp 19077 89
+ 2234 313
= 17 19079
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 19078 19084
imp 19085 89
imp 19086 89
imp 4259 19087
imp 19088 89
imp 19089 89
imp 3720 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 4219 19098
imp 4213 19099
imp 18923 4005
imp 19101 89
imp 19102 89
imp 3720 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 3883 19111
imp 18920 19112
all 19113
imp 18972 4005
imp 19115 89
imp 19116 89
imp 3720 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 18968 19125
imp 18963 19126
all 19127
all 19128
imp 19046 4005
imp 19130 89
imp 19131 89
imp 3720 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19042 19140
imp 19025 19141
all 19142
all 19143
all 19144
spec 4022 142 4850
spec 19145 127 19146
spec 19129 17 19147
spec 19114 5 19148
spec 19100 1 19149
mp 3963 19150 4850
mp 3969 19151 4850
mp 4016 19074 19152
intro 19153
mp 18903 4850 19154
intro 19155
mp 3970 19073 19156
intro 19157
dne 19158
mp 18903 4850 19159
intro 19160
gen 19161
mp 4025 4850 19162
intro 19163
dne 19164
intro 19165
gen 19166
mp 18824 18900 19167
gen 19168
gen 19169
gen 19170
mp 4030 18819 19171
intro 19172
+ 2227 1
= 19174 15867
imp 19175 89
all 19176
imp 19177 89
+ 15872 593
= 17 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 19178 19184
imp 19185 89
imp 19186 89
imp 15864 19187
imp 19188 89
imp 19189 89
imp 3720 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 3169 355
imp 15844 19199
all 19200
all 19201
imp 19202 89
imp 19186 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 558 355
imp 15922 19211
all 19212
all 19213
imp 19214 89
imp 15993 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
= 753 722
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
imp 719 19228
imp 19229 89
imp 19230 355
imp 713 19231
all 19232
all 19233
imp 19234 89
imp 709 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
all 19243
all 19244
spec 745 5 4850
spec 19245 1 19246
spec 743 313 19247
spec 19223 183 19248
+ 15865 1
= 19250 15956
imp 19251 89
all 19252
imp 19253 89
+ 15961 1877
= 17 19255
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
imp 19254 19260
imp 19261 89
imp 19262 89
imp 15953 19263
imp 19264 89
imp 19265 89
imp 3720 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 8505 16046
all 19275
all 19276
+ 15954 1
= 19278 8511
imp 19279 89
all 19280
imp 19281 89
+ 8516 873
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 19290 89
imp 19277 19291
imp 19292 89
imp 19293 89
imp 3720 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 16839 19186
= 820 15867
imp 19304 89
all 19305
imp 19306 89
+ 15872 394
= 17 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19307 19313
imp 19314 89
imp 16841 19315
imp 19316 89
imp 19303 19317
imp 19318 89
= 127 3713
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 3712 19324
imp 19325 89
= 394 3733
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 3732 19331
imp 19332 89
imp 15943 19333
= 394 3747
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 3746 19339
imp 19340 89
imp 15945 19341
imp 19342 89
imp 19334 19343
imp 19344 89
imp 17344 19345
imp 15922 19346
all 19347
all 19348
= 127 19255
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19254 19354
imp 19355 89
imp 19356 89
imp 19349 19357
imp 19358 89
imp 19359 89
imp 19326 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
spec 19300 5 4850
spec 19363 1 4850
s 11412
= 246 19368
imp 19369 89
all 19370
imp 19371 89
* 1 19368
+ 19373 0
= 142 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 19372 19379
imp 19380 89
= 246 1877
imp 19382 89
all 19383
imp 19384 89
= 246 873
imp 19386 89
all 19387
imp 19388 89
s 11414
= 7 19390
imp 19391 89
all 19392
imp 19393 89
* 1 19390
+ 19395 5
= 394 19396
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
imp 19394 19401
imp 19402 89
= 7 17424
imp 19404 89
all 19405
imp 19406 89
+ 17429 5
= 127 19408
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 19407 19413
imp 19414 89
imp 19403 19415
imp 19389 19416
spec 19201 0 4850
spec 19417 0 19418
spec 250 394 4850
mp 19385 19419 19420
mp 19381 19421 4850
mp 3720 4850 19422
= 5 549
imp 19424 89
* 2013 394
s 19426
= 3728 19427
imp 19428 89
all 19429
imp 19430 89
* 1 19427
+ 19432 6
= 542 19433
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 19431 19438
imp 19439 89
+ 2013 1
= 19441 3931
imp 19442 89
all 19443
imp 19444 89
= 3992 3174
imp 19446 89
all 19447
imp 19448 89
* 2125 542
s 19450
= 7 19451
imp 19452 89
all 19453
imp 19454 89
* 1 19451
+ 19456 5
= 549 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19455 19462
imp 19463 89
= 7 2127
imp 19465 89
all 19466
imp 19467 89
+ 2132 5
= 394 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19468 19474
imp 19475 89
imp 19464 19476
imp 19449 19477
imp 729 3169
imp 8505 19479
all 19480
spec 19481 6 4850
spec 19478 208 19482
= 3992 6
imp 19484 89
all 19485
imp 19486 89
imp 2886 19487
spec 190 6 4850
spec 19488 549 19489
mp 3075 19490 4850
mp 19445 19483 19491
imp 15854 19440
= 7 19427
imp 19494 89
all 19495
imp 19496 89
+ 19432 5
= 542 19498
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
imp 19497 19503
imp 19504 89
imp 15856 19505
imp 19506 89
imp 19493 19507
= 1 4741
imp 4800 19509
* 3263 591
= 4811 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 4809 19516
imp 19517 89
imp 4805 19518
imp 19519 89
imp 19510 19520
imp 19521 89
imp 19522 15938
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
= 3728 19451
imp 19528 89
all 19529
imp 19530 89
+ 19456 6
= 549 19532
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 19531 19537
imp 19538 89
imp 19527 19539
imp 19527 89
imp 19541 19464
imp 19542 89
imp 19540 19543
imp 19544 89
imp 2123 19545
imp 4713 19546
* 2013 549
s 19548
= 3728 19549
imp 19550 89
all 19551
imp 19552 89
* 1 19549
+ 19554 6
= 720 19555
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 19553 19560
imp 19561 89
imp 16039 19562
= 7 19549
imp 19564 89
all 19565
imp 19566 89
+ 19554 5
= 720 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 19567 19573
imp 19574 89
imp 16041 19575
imp 19576 89
imp 19563 19577
imp 19578 89
imp 729 19579
imp 4431 19580
all 19581
spec 19582 5 4850
spec 19547 1 19583
mp 3075 19584 4850
all 19481
imp 13053 763
all 19587
all 19588
= 695 3174
imp 19590 89
all 19591
imp 19592 89
imp 654 2123
imp 19593 19594
imp 19589 19595
imp 3020 729
imp 13092 19597
all 19598
all 19599
imp 8505 3170
imp 19600 19601
all 19602
imp 2824 762
imp 541 19604
all 19605
all 19606
imp 558 762
imp 770 19608
imp 19607 19609
all 19610
all 19611
= 2190 551
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
imp 548 19617
imp 19618 89
imp 3422 19619
imp 541 19620
all 19621
all 19622
= 720 673
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
imp 671 19628
imp 19629 89
imp 19630 3020
imp 770 19631
imp 19623 19632
all 19633
all 19634
all 19635
imp 5701 558
imp 541 19637
all 19638
all 19639
imp 777 2824
imp 770 19641
imp 19640 19642
all 19643
all 19644
all 19645
all 19646
imp 5750 558
imp 541 19648
all 19649
all 19650
= 3263 551
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 548 19656
imp 19657 89
imp 777 19658
imp 770 19659
imp 19651 19660
all 19661
all 19662
all 19663
all 19664
all 19665
spec 786 394 4850
spec 19666 142 19667
spec 19647 127 19668
spec 19636 17 19669
spec 19612 873 19670
spec 19603 5 19671
spec 19596 1 19672
mp 19586 19673 4850
mp 15844 19674 4850
mp 355 19675 4850
mp 3169 19585 19676
mp 19493 4850 4850
intro 19678
intro 19679
mp 19508 19677 19680
intro 19681
dne 19682
mp 15854 19683 4850
mp 19440 19492 19684
intro 19685
mp 15855 4850 19686
spec 19478 1 19482
mp 19445 19688 19491
mp 19506 4850 4850
intro 19690
intro 19691
mp 19508 19677 19692
intro 19693
dne 19694
mp 15856 19695 4850
mp 19505 19689 19696
intro 19697
mp 15857 19687 19698
intro 19699
intro 19700
= 25 720
imp 19702 89
all 19703
imp 19704 89
imp 1197 2886
imp 136 19706
spec 225 5 4850
spec 19707 549 19708
= 695 6
imp 19710 89
all 19711
imp 19712 89
imp 19713 136
spec 282 5 4850
spec 19714 549 19715
mp 15844 19716 4850
mp 19705 19709 19717
mp 19425 19718 4850
mp 3075 19701 19719
mp 15860 4850 19720
intro 19721
* 2548 6
= 1 19723
imp 4800 19724
= 4811 16010
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 4809 19730
imp 19731 89
imp 4805 19732
imp 19733 89
imp 19725 19734
imp 19735 89
imp 19736 15938
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
* 3727 142
s 19742
= 19441 19743
imp 19744 89
all 19745
imp 19746 89
* 1 19743
+ 19748 183
= 394 19749
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19747 19754
imp 19755 89
imp 19741 19756
imp 19741 89
= 184 19743
imp 19759 89
all 19760
imp 19761 89
+ 19748 17
= 394 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 19762 19768
imp 19769 89
imp 19758 19770
imp 19771 89
imp 19757 19772
imp 19773 89
subst 940 5 549 4850 8807
* 2548 3174
= 1 19776
imp 4800 19777
* 3263 5222
= 4811 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 4809 19784
imp 19785 89
imp 4805 19786
imp 19787 89
imp 19778 19788
imp 19789 89
imp 19790 15938
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
* 13057 142
s 19796
= 3728 19797
imp 19798 89
all 19799
imp 19800 89
* 1 19797
+ 19802 6
= 394 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19801 19808
imp 19809 89
imp 19795 19810
imp 19795 89
= 7 19797
imp 19813 89
all 19814
imp 19815 89
+ 19802 5
= 394 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
imp 19812 19824
imp 19825 89
imp 19811 19826
imp 19827 89
* 3931 127
s 19829
= 7 19830
imp 19831 89
all 19832
imp 19833 89
* 1 19830
+ 19835 5
= 142 19836
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 19834 19841
imp 19842 89
= 874 19830
imp 19844 89
all 19845
imp 19846 89
+ 19835 549
= 142 19848
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
imp 19847 19853
imp 19854 89
* 3174 142
s 19856
= 3932 19857
imp 19858 89
all 19859
imp 19860 89
* 1 19857
+ 19862 720
= 394 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
imp 19861 19868
imp 19869 89
= 7 19857
imp 19871 89
all 19872
imp 19873 89
+ 19862 5
= 394 19875
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19874 19880
imp 19881 89
= 549 1
imp 19882 19883
imp 19870 19884
* 5222 394
s 19886
= 184 19887
imp 19888 89
all 19889
imp 19890 89
* 1 19887
+ 19892 17
= 542 19893
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
imp 19891 19898
imp 19899 89
= 7 19887
imp 19901 89
all 19902
imp 19903 89
+ 19892 5
= 542 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19904 19910
imp 19911 89
imp 19912 119
imp 19900 19913
all 19914
imp 2123 119
imp 3478 19916
all 19917
all 19918
= 720 492
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 490 19924
imp 19925 89
= 720 647
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
imp 646 19931
imp 19932 89
imp 19933 119
imp 19926 19934
all 19935
all 19936
all 19937
spec 660 127 4850
spec 19938 17 19939
spec 19919 549 19940
spec 19915 542 19941
spec 19885 1 19942
* 3931 394
s 19944
= 874 19945
imp 19946 89
all 19947
imp 19948 89
* 1 19945
+ 19950 549
= 542 19951
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 19949 19956
imp 19957 89
= 3932 3931
imp 19959 89
all 19960
imp 19961 89
= 4182 3174
imp 19963 89
all 19964
imp 19965 89
* 3174 542
s 19967
= 7 19968
imp 19969 89
all 19970
imp 19971 89
* 1 19968
+ 19973 5
= 549 19974
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 19972 19979
imp 19980 89
imp 19981 19882
imp 19966 19982
spec 19481 549 4850
spec 19983 542 19984
spec 107 873 4850
mp 19962 19985 19986
mp 19958 19987 4850
mp 19855 19943 19988
= 184 455
imp 19990 89
all 19991
imp 19992 89
* 1 455
+ 19994 17
= 394 19995
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
imp 19993 20000
imp 20001 89
subst 20002 5 549 4850 4850
mp 19843 19989 20003
subst 19828 542 1 20004 4850
subst 19774 549 5 19775 20005
mp 15860 4850 20006
intro 20007
mp 19425 19722 20008
intro 20009
dne 20010
intro 20011
intro 20012
gen 20013
gen 20014
mp 15864 4850 20015
mp 19186 20016 4850
intro 20017
mp 19189 19423 20018
intro 20019
mp 19192 19367 20020
intro 20021
mp 19365 19366 20022
intro 20023
intro 20024
intro 4850
mp 19303 4850 20026
mp 16839 4850 4850
intro 20028
dne 20029
intro 20030
mp 19316 20027 20031
intro 20032
mp 19319 20025 20033
intro 20034
mp 19202 4850 4850
intro 20036
intro 20037
mp 19204 4850 20038
intro 20039
dne 20040
mp 19202 20035 20041
intro 20042
mp 19186 4850 4850
intro 20044
intro 20045
mp 19204 4850 20046
intro 20047
dne 20048
mp 19186 20043 20049
intro 20050
mp 19205 20051 4850
mp 19302 4850 20052
intro 20053
gen 20054
mp 19207 4850 20055
intro 20056
dne 20057
mp 19274 4850 20058
intro 20059
gen 20060
mp 19210 19249 20061
intro 20062
dne 20063
intro 20064
mp 709 4850 4850
intro 20066
intro 20067
mp 3953 4850 20068
intro 20069
dne 20070
mp 709 20065 20071
intro 20072
mp 3952 4850 4850
intro 20074
intro 20075
mp 3953 4850 20076
intro 20077
dne 20078
mp 3952 20073 20079
intro 20080
mp 3954 4850 4850
intro 20082
intro 20083
mp 3956 4850 20084
intro 20085
dne 20086
mp 3954 20081 20087
intro 20088
mp 3956 4850 17853
intro 20090
dne 20091
mp 3720 20089 20092
intro 20093
mp 3957 20094 4850
mp 19198 4850 20095
intro 20096
gen 20097
mp 3959 4850 20098
intro 20099
dne 20100
mp 15840 4850 20101
intro 20102
gen 20103
mp 3962 4850 20104
intro 20105
dne 20106
intro 20107
intro 20108
gen 20109
gen 20110
gen 20111
gen 20112
gen 20113
mp 4023 19173 20114
intro 20115
imp 19315 89
imp 15864 20117
imp 20118 89
imp 20119 89
imp 3720 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 19315 19203
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
spec 19223 17 19248
= 1878 15956
imp 20137 89
all 20138
imp 20139 89
+ 15961 542
= 17 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20140 20146
imp 20147 89
imp 20148 89
imp 15953 20149
imp 20150 89
imp 20151 89
imp 3720 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 19277 8525
imp 20161 89
imp 20162 89
imp 3720 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
= 127 20141
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
imp 20140 20176
imp 20177 89
imp 20178 89
imp 19349 20179
imp 20180 89
imp 20181 89
imp 19326 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
spec 20169 5 4850
spec 20185 1 4850
mp 19315 20016 4850
intro 20190
mp 20119 19423 20191
intro 20192
mp 20122 20189 20193
intro 20194
mp 20187 20188 20195
intro 20196
intro 20197
mp 19303 4850 20031
mp 19316 20199 20026
intro 20200
mp 19319 20198 20201
intro 20202
mp 20129 4850 20038
intro 20204
dne 20205
mp 19202 20203 20206
intro 20207
mp 19315 4850 4850
intro 20209
intro 20210
mp 20129 4850 20211
intro 20212
dne 20213
mp 19315 20208 20214
intro 20215
mp 20130 20216 4850
mp 20171 4850 20217
intro 20218
gen 20219
mp 20132 4850 20220
intro 20221
dne 20222
mp 20160 4850 20223
intro 20224
gen 20225
mp 20135 20136 20226
intro 20227
dne 20228
intro 20229
mp 709 20230 20071
intro 20231
mp 3952 20232 20079
intro 20233
mp 3954 20234 20087
intro 20235
mp 3720 20236 20092
intro 20237
mp 3957 20238 4850
mp 20128 4850 20239
intro 20240
gen 20241
mp 3959 4850 20242
intro 20243
dne 20244
mp 16425 4850 20245
intro 20246
gen 20247
mp 3962 4850 20248
intro 20249
dne 20250
intro 20251
intro 20252
gen 20253
gen 20254
gen 20255
gen 20256
gen 20257
mp 3991 20116 20258
intro 20259
= 0 3713
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 3712 20265
imp 20266 89
= 0 348
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 337 20272
imp 20273 89
imp 813 4214
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
= 0 3733
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 3732 20284
imp 20285 89
imp 20279 20286
imp 20279 89
= 0 3747
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 3746 20293
imp 20294 89
imp 20288 20295
imp 20296 89
imp 20287 20297
imp 20298 89
imp 20274 20299
imp 2009 20300
all 20301
all 20302
imp 20267 89
imp 20303 20304
imp 20305 89
imp 20306 89
imp 20267 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
spec 3903 0 4850
* 51 0
s 20314
= 246 20315
imp 20316 89
all 20317
imp 20318 89
* 1 20315
+ 20320 0
= 0 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20319 20326
imp 20327 89
* 183 0
s 20329
= 7 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 5
= 0 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
* 2013 0
s 20344
= 3728 20345
imp 20346 89
all 20347
imp 20348 89
* 1 20345
+ 20350 6
= 0 20351
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20349 20356
imp 20357 89
imp 3969 20358
= 7 20345
imp 20360 89
all 20361
imp 20362 89
+ 20350 5
= 0 20364
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 20363 20369
imp 20370 89
imp 3970 20371
imp 20372 89
imp 20359 20373
imp 20374 89
imp 20343 20375
imp 2009 20376
all 20377
all 20378
imp 20328 89
imp 20379 20380
imp 20381 89
imp 20382 89
imp 20328 20383
imp 20384 89
spec 20310 0 4850
+ 51 0
= 20387 20315
spec 20317 0 4850
= 20387 1
= 1 20315
= 20315 208
mul0 51
law 20393
refl 20315
law 20395
subst 20392 20314 0 20394 20396
subst 20391 20315 51 20397 20396
add0 51
law 20399
subst 20390 51 20315 20398 20400
mp 20388 20389 20401
intro 20402
mp 20319 4850 20403
* 0 20315
+ 20405 0
= 0 20406
spec 20323 0 4850
= 1 20406
= 20406 1
+ 0 0
add0 0
law 20412
= 20406 11081
= 20405 1
* 0 51
spec 49 51 4850
= 20405 48
refl 20405
law 20419
subst 20418 20315 51 20397 20420
subst 20415 20416 0 20417 20421
refl 20406
law 20423
subst 20414 20405 0 20422 20424
subst 20410 20411 0 20413 20425
subst 20409 20406 0 20426 20424
mp 20407 20408 20427
intro 20428
mp 20325 20404 20429
intro 20430
mp 20328 4850 20431
= 184 17
imp 20433 89
all 20434
imp 20435 89
spec 196 5 4850
= 2 17
imp 20438 89
all 20439
imp 20440 89
= 695 0
imp 20442 89
all 20443
imp 20444 89
imp 112 2886
imp 20445 20446
spec 17578 0 17579
spec 20447 5 20448
mp 2009 20449 4850
spec 112 5 4850
mp 20441 20450 20451
mp 20436 20437 20452
intro 20453
dne 20454
intro 20455
intro 20456
gen 20457
gen 20458
mp 20379 4850 20459
mp 20328 20460 20431
intro 20461
mp 20382 20432 20462
intro 20463
mp 20385 20386 20464
intro 20465
mp 20312 20313 20466
intro 20467
gen 20468
gen 20469
gen 20470
mp 3908 20260 20471
intro 20472
imp 4041 89
all 20474
imp 20475 89
imp 3875 20476
all 20477
imp 3705 89
all 20479
imp 20480 89
ind 3875
spec 20479 51 4850
spec 3808 1 4850
mp 3808 20483 20484
intro 20485
mp 20481 20482 20486
imp 4131 89
all 20488
imp 20489 89
spec 20488 10954 4850
s 11262
+ 20492 1
= 20493 2229
imp 20494 89
all 20495
imp 20496 89
+ 2234 11262
= 17 20498
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
imp 20497 20503
imp 20504 89
imp 20505 89
imp 4107 20506
imp 20507 89
imp 20508 89
imp 2005 20509
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 4071 20517
imp 713 18058
all 20519
all 20520
imp 20521 2048
imp 20522 89
imp 20523 89
imp 2005 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 2063 18058
all 20533
all 20534
= 18195 2072
imp 20536 89
all 20537
imp 20538 89
+ 2077 14633
= 17 20540
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
imp 20539 20545
imp 20546 89
imp 20547 89
imp 20535 20548
imp 20549 89
imp 20550 89
imp 2005 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20532 20559
all 20560
spec 3871 17 4850
spec 20561 5 20562
spec 20518 1 20563
mp 3839 20564 4850
mp 3868 20491 20565
intro 20566
mp 20490 4850 20567
intro 20568
gen 20569
mp 3874 4850 20570
intro 20571
dne 20572
intro 20573
gen 20574
mp 20478 20487 20575
gen 20576
mp 3877 20473 20577
intro 20578
* 394 549
s 20580
+ 20581 1
= 20582 15867
imp 20583 89
all 20584
imp 20585 89
+ 15872 20580
= 17 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 20586 20592
imp 20593 89
imp 20594 89
imp 18061 20595
imp 20596 89
imp 20597 89
imp 2005 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
imp 20594 19203
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
spec 19223 1321 19248
* 542 720
s 20615
+ 20616 1
= 20617 15956
imp 20618 89
all 20619
imp 20620 89
+ 15961 20615
= 17 20622
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 20621 20627
imp 20628 89
imp 20629 89
imp 18104 20630
imp 20631 89
imp 20632 89
imp 2005 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 8505 18145
all 20642
all 20643
* 549 753
s 20645
+ 20646 1
= 20647 8511
imp 20648 89
all 20649
imp 20650 89
+ 8516 20645
= 17 20652
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
imp 20651 20657
imp 20658 89
imp 20659 89
imp 20644 20660
imp 20661 89
imp 20662 89
imp 2005 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
= 127 1998
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 1996 20676
imp 20677 89
= 394 18093
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 18092 20683
imp 20684 89
imp 17344 20685
imp 15922 20686
all 20687
all 20688
= 127 20622
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20621 20694
imp 20695 89
imp 20696 89
imp 20689 20697
imp 20698 89
imp 20699 89
imp 20678 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
spec 20669 5 4850
spec 20703 1 4850
= 960 19368
imp 20708 89
all 20709
imp 20710 89
+ 19373 51
= 142 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20711 20717
imp 20718 89
spec 19417 51 19418
mp 19385 20720 19420
mp 20719 20721 4850
mp 2005 4850 20722
= 18045 19427
imp 20724 89
all 20725
imp 20726 89
+ 19432 18043
= 542 20728
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
imp 20727 20733
imp 20734 89
* 1 720
spec 19478 20736 19482
mp 19445 20737 19491
= 18088 19451
imp 20739 89
all 20740
imp 20741 89
+ 19456 18086
= 549 20743
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
imp 20742 20748
imp 20749 89
imp 2123 20750
imp 4713 20751
= 18132 19549
imp 20753 89
all 20754
imp 20755 89
+ 19554 18130
= 720 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20756 20762
imp 20763 89
imp 729 20764
imp 4431 20765
all 20766
spec 20767 5 4850
spec 20752 1 20768
mp 3075 20769 4850
mp 3169 20770 19676
mp 20735 20738 20771
intro 20772
mp 3075 20773 19719
mp 18057 4850 20774
intro 20775
* 17 2190
s 20777
+ 20778 1
= 20779 19743
imp 20780 89
all 20781
imp 20782 89
+ 19748 20777
= 394 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
= 18088 19797
imp 20792 89
all 20793
imp 20794 89
+ 19802 18086
= 394 20796
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 20795 20801
imp 20802 89
subst 20803 542 1 20004 4850
subst 20791 549 5 19775 20804
mp 18057 4850 20805
intro 20806
mp 19425 20776 20807
intro 20808
dne 20809
intro 20810
intro 20811
gen 20812
gen 20813
mp 18061 4850 20814
mp 20594 20815 4850
intro 20816
mp 20597 20723 20817
intro 20818
mp 20600 20707 20819
intro 20820
mp 20705 20706 20821
intro 20822
intro 20823
mp 20607 4850 20038
intro 20825
dne 20826
mp 19202 20824 20827
intro 20828
mp 20594 4850 4850
intro 20830
intro 20831
mp 20607 4850 20832
intro 20833
dne 20834
mp 20594 20829 20835
intro 20836
mp 20608 20837 4850
mp 20671 4850 20838
intro 20839
gen 20840
mp 20610 4850 20841
intro 20842
dne 20843
mp 20641 4850 20844
intro 20845
gen 20846
mp 20613 20614 20847
intro 20848
dne 20849
intro 20850
mp 3829 4850 20068
intro 20852
dne 20853
mp 709 20851 20854
intro 20855
mp 3828 4850 4850
intro 20857
intro 20858
mp 3829 4850 20859
intro 20860
dne 20861
mp 3828 20856 20862
intro 20863
mp 3830 4850 4850
intro 20865
intro 20866
mp 3832 4850 20867
intro 20868
dne 20869
mp 3830 20864 20870
intro 20871
mp 3832 4850 18795
intro 20873
dne 20874
mp 2005 20872 20875
intro 20876
mp 3833 20877 4850
mp 20606 4850 20878
intro 20879
gen 20880
mp 3835 4850 20881
intro 20882
dne 20883
mp 18042 4850 20884
intro 20885
gen 20886
mp 3838 4850 20887
intro 20888
dne 20889
intro 20890
gen 20891
gen 20892
gen 20893
mp 3872 20579 20894
intro 20895
= 51 1998
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
imp 1996 20901
imp 20902 89
= 51 348
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 337 20908
imp 20909 89
* 5 142
s 20911
+ 20912 1
= 20913 2015
imp 20914 89
all 20915
imp 20916 89
+ 2020 20911
= 51 20918
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 20917 20923
imp 20924 89
imp 20910 20925
imp 2009 20926
all 20927
all 20928
imp 20903 89
imp 20929 20930
imp 20931 89
imp 20932 89
imp 20903 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
spec 3806 51 4850
s 8809
= 960 20940
imp 20941 89
all 20942
imp 20943 89
* 1 20940
+ 20945 51
= 51 20946
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 20944 20951
imp 20952 89
* 183 51
s 20954
= 7 20955
imp 20956 89
all 20957
imp 20958 89
* 1 20955
+ 20960 5
= 51 20961
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
imp 20959 20966
imp 20967 89
s 4132
+ 20969 1
* 2013 51
s 20971
= 20970 20972
imp 20973 89
all 20974
imp 20975 89
* 1 20972
+ 20977 4132
= 51 20978
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
imp 20976 20983
imp 20984 89
imp 20968 20985
imp 2009 20986
all 20987
all 20988
imp 20953 89
imp 20989 20990
imp 20991 89
imp 20992 89
imp 20953 20993
imp 20994 89
spec 20936 51 4850
+ 959 0
= 20997 20940
spec 20942 0 4850
= 20997 1
+ 51 51
= 1 20940
= 20940 1
= 1 21001
= 21001 1
s 20387
= 21006 208
refl 21006
law 21008
subst 21007 20387 51 20400 21009
addS 51 0
law 21011
subst 21005 21006 959 21010 21012
refl 21001
law 21014
subst 21004 21001 959 21013 21015
= 20940 208
refl 20940
law 21018
subst 21017 8809 51 14414 21019
subst 21003 959 21001 21016 21020
subst 21002 20940 21001 21021 21019
+ 21001 0
add0 21001
law 21024
= 20997 11081
refl 20997
law 21027
subst 21026 959 21001 21016 21028
subst 21000 21023 21001 21025 21029
subst 21000 21001 20940 21022 21030
mp 20998 20999 21031
intro 21032
mp 20944 4850 21033
* 0 20940
+ 21035 51
= 51 21036
spec 20948 0 4850
= 1 21036
= 21036 1
+ 0 51
spec 3 51 4850
= 21036 11075
= 21035 1
* 0 21001
spec 49 21001 4850
= 21035 48
refl 21035
law 21048
subst 21047 20940 21001 21021 21049
subst 21044 21045 0 21046 21050
refl 21036
law 21052
subst 21043 21035 0 21051 21053
subst 21040 21041 51 21042 21054
subst 21039 21036 51 21055 21053
mp 21037 21038 21056
intro 21057
mp 20950 21034 21058
intro 21059
mp 20953 4850 21060
mp 20989 4850 20459
mp 20953 21062 21060
intro 21063
mp 20992 21061 21064
intro 21065
mp 20995 20996 21066
intro 21067
mp 20938 20939 21068
intro 21069
gen 21070
mp 3809 20896 21071
intro 21072
= 592 17424
imp 21074 89
all 21075
imp 21076 89
+ 17429 142
= 127 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
imp 21077 21083
imp 21084 89
imp 19415 17310
imp 21085 21086
= 184 19368
imp 21088 89
all 21089
imp 21090 89
+ 19373 17
= 142 21092
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
imp 21091 21097
imp 21098 89
= 7 19368
imp 21100 89
all 21101
imp 21102 89
+ 19373 5
= 142 21104
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 21103 21109
imp 21110 89
imp 21111 119
imp 21099 21112
all 21113
= 542 492
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
imp 490 21119
imp 21120 89
= 542 647
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
imp 646 21126
imp 21127 89
imp 21128 119
imp 21121 21129
all 21130
all 21131
all 21132
spec 660 5 4850
spec 21133 1 21134
spec 658 0 21135
spec 21114 17 21136
spec 21087 0 21137
mp 2340 21138 4850
mp 3720 21139 4850
intro 21140
mp 2340 4850 4850
intro 21142
intro 21143
mp 3763 4850 21144
intro 21145
dne 21146
mp 2340 21141 21147
intro 21148
mp 3762 4850 4850
intro 21150
intro 21151
mp 3763 4850 21152
intro 21153
dne 21154
mp 3762 21149 21155
intro 21156
mp 3764 4850 4850
intro 21158
intro 21159
mp 3766 4850 21160
intro 21161
dne 21162
mp 3764 21157 21163
intro 21164
mp 3766 4850 17853
intro 21166
dne 21167
mp 3720 21165 21168
intro 21169
mp 3767 21170 4850
mp 919 4850 21171
intro 21172
gen 21173
mp 3769 4850 21174
intro 21175
dne 21176
mp 939 4850 21177
intro 21178
gen 21179
mp 3772 4850 21180
intro 21181
dne 21182
intro 21183
gen 21184
gen 21185
gen 21186
gen 21187
mp 3778 21073 21188
intro 21189
= 5 51
= 17 51
spec 21087 51 21137
mp 2340 21193 4850
mp 2005 21194 4850
intro 21195
mp 3695 4850 21144
intro 21197
dne 21198
mp 2340 21196 21199
intro 21200
mp 3694 4850 4850
intro 21202
intro 21203
mp 3695 4850 21204
intro 21205
dne 21206
mp 3694 21201 21207
intro 21208
mp 3696 4850 4850
intro 21210
intro 21211
mp 3698 4850 21212
intro 21213
dne 21214
mp 3696 21209 21215
intro 21216
mp 3698 4850 18795
intro 21218
dne 21219
mp 2005 21217 21220
intro 21221
mp 3699 21222 4850
mp 21192 4850 21223
intro 21224
gen 21225
mp 3701 4850 21226
intro 21227
dne 21228
mp 21191 4850 21229
intro 21230
gen 21231
mp 3704 4850 21232
intro 21233
dne 21234
intro 21235
gen 21236
gen 21237
mp 3708 21190 21238
intro 21239
imp 713 2467
all 21241
all 21242
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
all 21247
spec 2476 5 4850
imp 17968 4585
imp 21250 89
imp 21251 89
imp 2005 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 1857 2490
all 21261
imp 21262 89
imp 16661 21263
imp 21264 89
imp 21265 89
imp 2005 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
= 2190 2275
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 2273 21281
imp 21282 89
imp 21283 2141
imp 21284 89
imp 21285 89
imp 499 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
imp 1189 21294
all 21295
imp 21296 89
imp 709 21297
imp 21298 89
imp 21299 89
imp 2005 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
all 21311
spec 2312 5 4850
spec 21312 1 21313
spec 2310 127 21314
imp 3156 2029
all 21316
all 21317
= 1878 16648
imp 21319 89
all 21320
imp 21321 89
+ 16653 542
= 17 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21322 21328
imp 21329 89
imp 21330 89
imp 21318 21331
imp 21332 89
imp 21333 89
imp 2005 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 4599 16811
imp 21343 89
imp 21344 89
imp 2005 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
= 2617 394
imp 21354 89
all 21355
imp 21356 89
= 2770 542
imp 21358 89
all 21359
imp 21360 89
imp 853 2293
all 21362
imp 21363 89
imp 4635 21364
imp 21365 89
imp 21366 89
imp 2005 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 21353
imp 21361 21376
= 25 549
imp 21378 89
all 21379
imp 21380 89
imp 21381 3636
all 21382
imp 2382 3590
all 21384
all 21385
imp 3169 818
imp 770 21387
all 21388
all 21389
imp 405 5597
all 21391
all 21392
imp 21390 21393
= 549 673
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
imp 671 21399
imp 21400 89
imp 21401 818
imp 770 21402
all 21403
all 21404
= 3263 2192
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 2189 21410
imp 21411 89
imp 21412 2141
imp 21413 89
imp 21414 89
imp 499 21415
imp 21416 89
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 1189 21423
all 21424
imp 21425 89
imp 709 21426
imp 21427 89
imp 21428 89
imp 2005 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21437 2059
imp 405 21438
all 21439
all 21440
imp 21405 21441
all 21442
spec 3642 17 4850
spec 21443 5 21444
spec 21394 142 21445
mp 21386 21446 4850
spec 21383 142 21447
spec 21377 1 21448
spec 107 142 4850
mp 21357 21449 21450
mp 21274 21451 4850
subst 21353 1 127 4850 21452
intro 21453
imp 1857 6504
all 21455
imp 21456 89
imp 21330 21457
imp 21458 89
imp 21459 89
imp 2005 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
= 184 5606
imp 21469 89
all 21470
imp 21471 89
+ 5611 17
= 3263 21473
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
imp 21472 21478
imp 21479 89
imp 2199 3169
imp 21480 21481
imp 2828 21482
all 21483
all 21484
all 21485
imp 2824 799
imp 2382 21487
all 21488
all 21489
imp 3075 5621
imp 2828 21491
all 21492
all 21493
all 21494
imp 21495 89
imp 21490 21496
imp 21497 89
imp 3422 1857
imp 3075 21499
all 21500
all 21501
imp 3156 5703
imp 4713 21503
all 21504
all 21505
all 21506
imp 21507 89
imp 21502 21508
imp 21509 89
= 184 3297
imp 21511 89
all 21512
imp 21513 89
+ 3303 17
= 3302 21515
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
imp 21514 21520
imp 21521 89
imp 2557 558
imp 21522 21523
imp 4713 21524
all 21525
all 21526
all 21527
imp 4611 21364
imp 21529 89
imp 21530 89
imp 2005 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 4649 119
imp 21539 21540
imp 21528 21541
imp 21510 21542
imp 5701 853
imp 3156 21544
all 21545
all 21546
= 695 2190
imp 21548 89
all 21549
imp 21550 89
* 183 3302
s 21552
= 7 21553
imp 21554 89
all 21555
imp 21556 89
* 1 21553
+ 21558 5
= 3385 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 21557 21564
imp 21565 89
imp 21566 37
imp 6981 21567
imp 4431 21568
imp 21551 21569
all 21570
all 21571
all 21572
imp 21573 89
imp 21547 21574
imp 21575 89
= 184 6968
imp 21577 89
all 21578
imp 21579 89
+ 6973 17
= 3385 21581
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 21580 21586
imp 21587 89
imp 5619 729
imp 21588 21589
imp 21551 21590
all 21591
all 21592
all 21593
imp 3193 2210
all 21595
imp 21596 89
imp 3189 21597
imp 21598 89
imp 21599 89
imp 2005 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 3193 6992
all 21609
imp 21610 89
imp 3219 21611
imp 21612 89
imp 21613 89
imp 2005 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 119
imp 21608 21623
imp 21594 21624
imp 21576 21625
all 21626
= 3385 3162
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
imp 3160 21632
imp 21633 89
imp 21634 3193
imp 4431 21635
all 21636
all 21637
= 695 2548
imp 21639 89
all 21640
imp 21641 89
= 3392 2116
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
imp 2114 21647
imp 21648 89
= 3392 551
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
imp 548 21654
imp 21655 89
imp 21656 37
imp 21649 21657
imp 3504 21658
imp 21642 21659
all 21660
all 21661
all 21662
imp 21663 89
imp 21638 21664
imp 21665 89
= 3392 3471
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 3470 21671
imp 21672 89
imp 21673 3479
imp 21642 21674
all 21675
all 21676
all 21677
imp 3508 2568
all 21679
imp 21680 89
imp 10373 21681
imp 21682 89
imp 21683 89
imp 2005 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 3508 7177
all 21693
imp 21694 89
imp 9146 21695
imp 21696 89
imp 21697 89
imp 2005 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 119
imp 21692 21707
imp 21678 21708
imp 21666 21709
all 21710
all 21711
imp 6981 3020
imp 3478 21713
imp 3267 21714
all 21715
all 21716
all 21717
imp 3355 6504
all 21719
imp 21720 89
imp 3541 21721
imp 21722 89
imp 21723 89
imp 2005 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
* 313 3392
s 21733
= 7 21734
imp 21735 89
all 21736
imp 21737 89
* 1 21734
+ 21739 5
= 4432 21740
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
imp 21738 21745
imp 21746 89
imp 21747 2141
imp 21748 89
imp 21749 89
imp 499 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 3355 21758
all 21759
imp 21760 89
imp 3351 21761
imp 21762 89
imp 21763 89
imp 2005 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 119
imp 21732 21773
imp 21718 21774
imp 3524 21775
all 21776
all 21777
all 21778
imp 3169 3355
imp 3516 21780
all 21781
all 21782
imp 4934 3436
imp 5511 21784
all 21785
all 21786
all 21787
imp 21788 89
imp 21783 21789
imp 21790 89
= 3392 2275
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
imp 2273 21796
imp 21797 89
imp 21798 2824
imp 3478 21799
imp 5511 21800
all 21801
all 21802
all 21803
imp 4809 3322
all 21805
imp 21806 89
imp 5173 21807
imp 21808 89
imp 21809 89
imp 2005 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
= 4479 2550
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 2547 21823
imp 21824 89
imp 21825 2141
imp 21826 89
imp 21827 89
imp 499 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 4809 21836
all 21837
imp 21838 89
imp 4977 21839
imp 21840 89
imp 21841 89
imp 2005 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 119
imp 21818 21851
imp 21804 21852
imp 21791 21853
all 21854
all 21855
all 21856
all 21857
imp 3169 4809
imp 4934 21859
all 21860
all 21861
imp 5158 3436
imp 5527 21863
all 21864
all 21865
all 21866
imp 21867 89
imp 21862 21868
imp 21869 89
imp 2282 3422
imp 3478 21871
imp 5527 21872
all 21873
all 21874
all 21875
imp 5542 6992
all 21877
imp 21878 89
imp 5421 21879
imp 21880 89
imp 21881 89
imp 2005 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
imp 5542 2568
all 21891
imp 21892 89
imp 5208 21893
imp 21894 89
imp 21895 89
imp 2005 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 21904 119
imp 21890 21905
imp 21876 21906
imp 21870 21907
all 21908
all 21909
all 21910
all 21911
all 21912
imp 3169 5542
imp 5158 21914
all 21915
all 21916
= 695 3392
imp 21918 89
all 21919
imp 21920 89
imp 5189 3436
imp 21921 21922
all 21923
all 21924
all 21925
imp 21926 89
imp 21917 21927
imp 21928 89
= 3302 2817
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 2815 21934
imp 21935 89
imp 2282 21936
imp 3478 21937
imp 21921 21938
all 21939
all 21940
all 21941
= 3392 3304
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
imp 3301 21947
imp 21948 89
imp 21949 2141
imp 21950 89
imp 21951 89
imp 499 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
imp 6258 21960
all 21961
imp 21962 89
imp 5458 21963
imp 21964 89
imp 21965 89
imp 2005 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 6272 119
imp 21974 21975
imp 21942 21976
imp 21929 21977
all 21978
all 21979
all 21980
all 21981
all 21982
all 21983
imp 3169 6258
imp 5189 21985
all 21986
all 21987
= 695 4432
imp 21989 89
all 21990
imp 21991 89
imp 5439 3436
imp 21992 21993
all 21994
all 21995
all 21996
imp 21997 89
imp 21988 21998
imp 21999 89
imp 21992 3525
all 22001
all 22002
all 22003
imp 6493 3322
all 22005
imp 22006 89
imp 6465 22007
imp 22008 89
imp 22009 89
imp 2005 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 6493 2568
all 22019
imp 22020 89
imp 6489 22021
imp 22022 89
imp 22023 89
imp 2005 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
imp 22032 119
imp 22018 22033
imp 22004 22034
imp 22000 22035
all 22036
all 22037
all 22038
all 22039
all 22040
all 22041
all 22042
spec 3567 142 4850
spec 22043 17 22044
spec 21984 5 22045
spec 21913 542 22046
spec 21858 394 22047
spec 21779 720 22048
spec 21712 549 22049
spec 21627 1 22050
spec 21543 127 22051
mp 21498 22052 4850
imp 762 5641
imp 2382 22054
all 22055
all 22056
imp 3422 453
imp 770 22058
all 22059
all 22060
imp 1239 5703
imp 1799 22062
all 22063
all 22064
all 22065
imp 22066 89
imp 22061 22067
imp 22068 89
imp 3020 5716
imp 770 22070
all 22071
all 22072
imp 1799 21524
all 22074
all 22075
all 22076
imp 21390 22077
imp 22073 22078
imp 22069 22079
imp 5701 453
imp 770 22081
all 22082
all 22083
imp 1239 21568
imp 1799 22085
all 22086
all 22087
all 22088
imp 22089 89
imp 22084 22090
imp 22091 89
imp 6981 210
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 2824 22097
imp 770 22098
all 22099
all 22100
= 720 3162
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
imp 3160 22106
imp 22107 89
imp 5619 22108
imp 21588 22109
imp 1799 22110
all 22111
all 22112
all 22113
imp 21405 22114
imp 22101 22115
imp 22092 22116
all 22117
imp 21566 453
imp 770 22119
all 22120
all 22121
imp 3401 37
imp 7166 22123
imp 1239 22124
imp 1799 22125
all 22126
all 22127
all 22128
imp 22129 89
imp 22122 22130
imp 22131 89
imp 7166 210
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 3422 22137
imp 770 22138
all 22139
all 22140
= 184 7153
imp 22142 89
all 22143
imp 22144 89
+ 7158 17
= 3392 22146
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 22145 22151
imp 22152 89
imp 3311 3169
imp 22153 22154
imp 1799 22155
all 22156
all 22157
all 22158
imp 3593 22159
imp 22141 22160
imp 22132 22161
all 22162
all 22163
imp 3401 453
imp 770 22165
all 22166
all 22167
imp 9837 37
imp 21747 22169
imp 1239 22170
imp 1799 22171
all 22172
all 22173
all 22174
imp 22175 89
imp 22168 22176
imp 22177 89
= 3302 551
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
imp 548 22183
imp 22184 89
imp 21747 210
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22185 22190
imp 770 22191
all 22192
all 22193
= 184 21734
imp 22195 89
all 22196
imp 22197 89
+ 21739 17
= 4432 22199
imp 22200 89
all 22201
imp 22202 89
imp 22203 89
imp 22198 22204
imp 22205 89
imp 8841 3169
imp 22206 22207
imp 1799 22208
all 22209
all 22210
all 22211
imp 3593 22212
imp 22194 22213
imp 22178 22214
all 22215
all 22216
all 22217
imp 9837 453
imp 770 22219
all 22220
all 22221
* 183 4432
s 22223
= 7 22224
imp 22225 89
all 22226
imp 22227 89
* 1 22224
+ 22229 5
= 4479 22230
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
imp 22228 22235
imp 22236 89
imp 22237 37
imp 9427 22238
imp 1239 22239
imp 1799 22240
all 22241
all 22242
all 22243
imp 22244 89
imp 22222 22245
imp 22246 89
imp 9427 210
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 558 22252
imp 770 22253
all 22254
all 22255
= 184 9414
imp 22257 89
all 22258
imp 22259 89
+ 9419 17
= 4479 22261
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 22260 22266
imp 22267 89
imp 22268 3606
imp 1799 22269
all 22270
all 22271
all 22272
imp 3593 22273
imp 22256 22274
imp 22247 22275
all 22276
all 22277
all 22278
all 22279
= 4479 755
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 752 22285
imp 22286 89
imp 22287 453
imp 770 22288
all 22289
all 22290
= 4484 2192
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 2189 22296
imp 22297 89
= 4484 3013
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
imp 3011 22303
imp 22304 89
imp 22305 37
imp 22298 22306
imp 1239 22307
imp 1799 22308
all 22309
all 22310
all 22311
imp 22312 89
imp 22291 22313
imp 22314 89
imp 22298 210
imp 22316 89
imp 22317 89
all 22318
imp 22319 89
imp 558 22320
imp 770 22321
all 22322
all 22323
= 4484 3598
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
imp 3597 22329
imp 22330 89
imp 22331 3606
imp 1799 22332
all 22333
all 22334
all 22335
imp 3593 22336
imp 22324 22337
imp 22315 22338
all 22339
all 22340
all 22341
all 22342
all 22343
spec 3620 720 4850
spec 22344 549 22345
spec 22280 542 22346
spec 22218 394 22347
spec 22164 17 22348
spec 22118 5 22349
spec 22080 142 22350
mp 21498 22351 4850
mp 22057 22352 4850
mp 21386 22353 4850
mp 21486 22053 22354
mp 21274 22355 4850
mp 21468 22356 4850
mp 920 21454 22357
mp 21342 4850 22358
intro 22359
gen 22360
mp 21276 21315 22361
intro 22362
dne 22363
mp 21260 4850 22364
intro 22365
gen 22366
mp 21245 4850 22367
intro 22368
dne 22369
mp 2456 4850 22370
intro 22371
gen 22372
mp 21248 21249 22373
intro 22374
dne 22375
intro 22376
intro 22377
intro 22378
gen 22379
gen 22380
gen 22381
gen 22382
gen 22383
gen 22384
mp 3675 21240 22385
intro 22386
imp 2512 2210
all 22388
imp 22389 89
imp 2366 22390
imp 22391 89
imp 22392 89
imp 2005 22393
imp 22394 89
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
imp 22401 2378
imp 770 22402
all 22403
imp 3638 22404
all 22405
imp 2108 2293
all 22407
imp 22408 89
imp 2340 22409
imp 22410 89
imp 22411 89
imp 2005 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 2352
imp 20441 22421
all 22422
ind 3638
imp 2108 2210
all 22425
imp 22426 89
imp 2340 22427
imp 22428 89
imp 22429 89
imp 2005 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 22438 965
= 2548 1961
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 1959 22444
imp 22445 89
imp 22446 2141
imp 22447 89
imp 22448 89
imp 499 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 2108 22457
all 22458
imp 22459 89
imp 2340 22460
imp 22461 89
imp 22462 89
imp 2005 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 22471 965
all 22472
spec 2507 127 4850
spec 22473 17 22474
spec 22439 1 22475
mp 22420 22476 4850
subst 967 1 51 22477 5788
subst 2352 51 1 22478 4850
intro 22479
intro 22480
gen 22481
mp 22423 22424 22482
imp 799 6504
all 22484
imp 22485 89
imp 2541 22486
imp 22487 89
imp 22488 89
imp 2005 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
= 7 3085
imp 22498 89
all 22499
imp 22500 89
+ 3090 5
= 549 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22501 22507
imp 22508 89
imp 22509 2599
imp 22510 89
imp 22511 89
imp 22497 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 22517 89
all 22518
imp 2246 2568
all 22520
imp 22521 89
imp 4119 22522
imp 22523 89
imp 22524 89
imp 2005 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
imp 1857 3322
all 22534
imp 22535 89
imp 17133 22536
imp 22537 89
imp 22538 89
imp 2005 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
* 593 549
s 22548
= 7 22549
imp 22550 89
all 22551
imp 22552 89
* 1 22549
+ 22554 5
= 720 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 22553 22560
imp 22561 89
imp 22562 2599
imp 22563 89
imp 22564 89
imp 22547 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
all 22571
imp 22572 89
imp 22533 22573
imp 2512 6504
all 22575
imp 22576 89
imp 2366 22577
imp 22578 89
imp 22579 89
imp 2005 22580
imp 22581 89
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
imp 799 6992
all 22589
imp 22590 89
imp 2541 22591
imp 22592 89
imp 22593 89
imp 2005 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
= 7 2959
imp 22603 89
all 22604
imp 22605 89
+ 2964 5
= 753 22607
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22606 22612
imp 22613 89
imp 22614 2599
imp 22615 89
imp 22616 89
imp 22602 22617
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22588 22625
all 22626
= 3302 2275
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 2273 22632
imp 22633 89
imp 22634 2141
imp 22635 89
imp 22636 89
imp 499 22637
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
all 22643
imp 22644 89
imp 2512 22645
all 22646
imp 22647 89
imp 2366 22648
imp 22649 89
imp 22650 89
imp 2005 22651
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
= 3392 2550
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
imp 2547 22664
imp 22665 89
imp 22666 2141
imp 22667 89
imp 22668 89
imp 499 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 799 22677
all 22678
imp 22679 89
imp 2541 22680
imp 22681 89
imp 22682 89
imp 2005 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
= 2190 2590
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
imp 2588 22696
imp 22697 89
imp 22698 2599
imp 22699 89
imp 22700 89
imp 22691 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
all 22707
imp 22708 89
imp 22659 22709
all 22710
all 22711
spec 2614 142 4850
spec 22712 127 22713
spec 22627 5 22714
spec 22574 1 22715
mp 22401 22716 4850
imp 4142 16414
imp 22718 89
imp 22719 89
imp 2005 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 17909 20117
imp 22729 89
imp 22730 89
imp 2005 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
= 1 313
imp 2541 89
imp 17968 22741
imp 22742 89
imp 22743 89
imp 2005 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
* 591 17
= 22753 1
subst 920 17 59 4850 9049
= 22753 70
subst 967 1 313 4850 5788
+ 5 4132
* 5 313
* 17 591
= 1 22760
= 22760 1
* 5 14453
+ 51 142
* 17 22764
= 22765 1
* 5 51
+ 22767 4132
+ 8874 1321
+ 1 1321
= 22769 22770
spec 53 5 4850
refl 22768
law 22773
subst 22771 22767 5 22772 22774
= 11034 11042
* 127 8
+ 163 268
= 22777 22778
all 22779
spec 74 5 4850
spec 22780 51 22781
spec 22776 127 22782
subst 22766 22768 22758 22775 22783
= 22760 70
= 591 1
= 1 14458
= 14458 1
+ 127 0
s 22789
+ 142 0
s 22791
= 22792 208
add0 127
law 22794
refl 22790
law 22796
subst 22793 22789 127 22795 22797
addS 127 0
law 22799
subst 22788 22790 313 22798 22800
refl 14456
law 22802
subst 22787 14456 313 22801 22803
subst 22786 14456 14453 14461 22804
refl 22759
law 22806
subst 22785 313 14453 22805 22807
subst 22762 22763 22758 22784 22808
subst 22761 22759 22758 22809 22807
* 14453 5
* 22764 17
= 22812 1
+ 1991 163
+ 8795 161
= 22815 1
+ 5 163
+ 17 161
= 22818 25
refl 22817
law 22820
subst 22819 163 4132 14113 22821
= 22815 14117
refl 22814
law 22824
subst 22823 1991 5 14408 22825
subst 22816 22817 22758 22822 22826
* 22764 1
+ 55 1086
= 22828 22829
spec 11440 127 11441
spec 22830 5 22831
subst 22813 22814 22758 22827 22832
= 22753 10954
refl 8930
law 22835
subst 22834 313 14453 22805 22836
subst 22754 22811 22758 22833 22837
subst 22754 22758 22759 22810 22838
subst 22756 313 1 22757 22839
subst 22754 59 17 22755 22840
imp 21318 16662
imp 22842 89
imp 22843 89
imp 2005 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
* 873 127
s 22853
+ 22854 1
= 22855 15956
imp 22856 89
all 22857
imp 22858 89
+ 15961 22853
= 17 22860
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
imp 22859 22865
imp 22866 89
imp 22867 89
imp 17936 22868
imp 22869 89
imp 22870 89
imp 2005 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22852 22879
spec 2099 127 4850
spec 22880 5 22881
mp 22752 22882 4850
subst 17958 8930 17 22841 22883
intro 22884
= 143 394
imp 22886 89
all 22887
imp 22888 89
= 2617 542
imp 22890 89
all 22891
imp 22892 89
imp 16661 22536
imp 22894 89
imp 22895 89
imp 2005 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
imp 22904 22852
imp 22893 22905
spec 22906 5 4850
= 143 591
imp 22908 89
all 22909
imp 22910 89
= 2617 593
imp 22912 89
all 22913
imp 22914 89
= 2617 5
imp 22916 89
all 22917
imp 22918 89
imp 824 22919
imp 22915 22920
= 2770 17
imp 22922 89
all 22923
imp 22924 89
= 2770 5
imp 22926 89
all 22927
imp 22928 89
imp 123 22929
imp 22925 22930
all 22931
spec 140 127 4850
spec 22932 313 22933
spec 22921 142 22934
spec 117 127 4850
mp 22911 22935 22936
mp 14949 22937 4850
mp 22889 22907 22938
mp 22497 22939 4850
mp 22752 22885 22940
intro 22941
= 1 591
imp 22562 22943
imp 14958 22944
imp 762 818
imp 2382 22946
all 22947
spec 22948 127 4850
spec 22945 1 22949
mp 14949 22950 4850
mp 22509 22951 4850
mp 22740 22942 22952
intro 22953
mp 2598 4850 4850
intro 22955
intro 22956
mp 22510 4850 22957
intro 22958
dne 22959
mp 2598 22954 22960
intro 22961
mp 22509 4850 4850
intro 22963
intro 22964
mp 22510 4850 22965
intro 22966
dne 22967
mp 22509 22962 22968
intro 22969
mp 22511 4850 4850
intro 22971
intro 22972
mp 22513 4850 22973
intro 22974
dne 22975
mp 22511 22970 22976
intro 22977
mp 22497 4850 4850
intro 22979
intro 22980
mp 22513 4850 22981
intro 22982
dne 22983
mp 22497 22978 22984
intro 22985
mp 22514 22986 4850
mp 22739 4850 22987
intro 22988
gen 22989
mp 22516 4850 22990
intro 22991
dne 22992
mp 22728 4850 22993
intro 22994
gen 22995
mp 22519 22717 22996
intro 22997
dne 22998
intro 22999
intro 23000
gen 23001
intro 23002
gen 23003
mp 22406 22483 23004
intro 23005
gen 23006
gen 23007
gen 23008
mp 3643 22387 23009
intro 23010
* 591 2190
s 23012
= 7 23013
imp 23014 89
all 23015
imp 23016 89
* 1 23013
+ 23018 5
= 2548 23019
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
imp 23017 23024
imp 23025 89
imp 23026 210
imp 23027 89
imp 23028 89
all 23029
* 593 2548
s 23031
= 7 23032
imp 23033 89
all 23034
imp 23035 89
* 1 23032
+ 23037 5
= 3263 23038
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
imp 23036 23043
imp 23044 89
imp 23045 210
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
imp 22614 23050
imp 14949 23051
imp 713 22070
all 23053
spec 23054 17 4850
spec 23052 1 23055
mp 1799 23056 4850
mp 1968 23057 4850
= 7 3249
imp 23059 89
all 23060
imp 23061 89
+ 3254 5
= 720 23063
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
imp 23062 23068
imp 23069 89
imp 23070 89
all 23071
imp 762 89
all 23073
imp 23074 89
= 2190 348
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 337 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
all 23085
spec 365 542 4850
spec 23086 394 23087
spec 23075 17 23088
* 593 720
s 23090
= 7 23091
imp 23092 89
all 23093
imp 23094 89
* 1 23091
+ 23096 5
= 753 23097
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 23095 23102
imp 23103 89
subst 920 17 6 4850 9049
= 591 208
subst 940 5 127 4850 8807
refl 313
law 23108
subst 23106 127 5 23107 23109
subst 22786 6 17 23105 23110
subst 119 313 17 23111 4850
subst 23104 1 17 23112 4850
intro 23113
= 820 549
imp 23115 89
all 23116
imp 23117 89
imp 23104 22943
imp 23118 23119
imp 3020 818
imp 3075 23121
all 23122
spec 23123 127 4850
spec 23120 1 23124
= 592 23032
imp 23126 89
all 23127
imp 23128 89
+ 23037 142
= 3263 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
imp 23129 23135
imp 23136 89
* 1877 3263
s 23138
= 7 23139
imp 23140 89
all 23141
imp 23142 89
* 1 23139
+ 23144 5
= 3302 23145
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
imp 23143 23150
imp 23151 89
imp 23152 799
imp 14978 23153
imp 21566 1857
imp 3075 23155
all 23156
spec 23157 142 4850
spec 23154 127 23158
mp 14958 23159 4850
mp 23137 23160 4850
mp 2976 23125 23161
mp 23070 23162 4850
mp 22740 23114 23163
mp 3262 4850 23164
intro 23165
gen 23166
mp 23072 23089 23167
intro 23168
dne 23169
intro 23170
= 695 23013
imp 23172 89
all 23173
imp 23174 89
+ 23018 127
= 2548 23176
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
imp 23175 23181
imp 23182 89
= 184 23032
imp 23184 89
all 23185
imp 23186 89
+ 23037 17
= 3263 23188
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 23187 23193
imp 23194 89
imp 23045 119
imp 23195 23196
= 184 23139
imp 23198 89
all 23199
imp 23200 89
+ 23144 17
= 3302 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23201 23207
imp 23208 89
imp 23152 119
imp 23209 23210
all 23211
imp 6981 119
imp 21588 23213
all 23214
all 23215
= 3392 492
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
imp 490 23221
imp 23222 89
= 3392 647
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 646 23228
imp 23229 89
imp 23230 119
imp 23223 23231
all 23232
all 23233
all 23234
spec 660 2190 4850
spec 23235 753 23236
spec 23216 127 23237
spec 23212 1 23238
spec 23197 17 23239
mp 23026 23240 4850
mp 23183 23241 4850
mp 940 23171 23242
intro 23243
mp 23027 4850 13700
intro 23245
dne 23246
mp 209 23244 23247
intro 23248
mp 23026 4850 4850
intro 23250
intro 23251
mp 23027 4850 23252
intro 23253
dne 23254
mp 23026 23249 23255
intro 23256
mp 23028 23257 4850
mp 3478 4850 23258
intro 23259
gen 23260
mp 23030 23058 23261
intro 23262
dne 23263
intro 23264
intro 23265
intro 23266
gen 23267
gen 23268
gen 23269
intro 23270
mp 3577 4850 4850
intro 23272
intro 23273
mp 3579 4850 23274
intro 23275
dne 23276
mp 3577 23271 23277
intro 23278
mp 3572 4850 4850
intro 23280
intro 23281
mp 3579 4850 23282
intro 23283
dne 23284
mp 3572 23279 23285
intro 23286
mp 3580 23287 4850
intro 23288
intro 23289
intro 23290
gen 23291
gen 23292
gen 23293
gen 23294
gen 23295
gen 23296
gen 23297
mp 3621 23011 23298
intro 23299
= 7 3274
imp 23301 89
all 23302
imp 23303 89
imp 3169 23304
imp 13053 23305
all 23306
all 23307
= 695 3291
imp 23309 89
all 23310
imp 23311 89
imp 13092 3436
imp 23312 23313
all 23314
all 23315
all 23316
imp 23317 89
imp 23308 23318
imp 23319 89
imp 23312 3525
all 23321
all 23322
all 23323
= 695 3277
imp 23325 89
all 23326
imp 23327 89
+ 3282 127
= 17 23329
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
imp 23328 23334
imp 23335 89
imp 3295 2568
all 23337
imp 23338 89
imp 23336 23339
imp 23340 89
imp 23341 89
imp 2005 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 23350 119
imp 3336 23351
imp 23324 23352
imp 23320 23353
all 23354
all 23355
all 23356
all 23357
all 23358
all 23359
all 23360
all 23361
imp 3567 23362
all 23363
imp 3169 2108
imp 2009 23365
all 23366
all 23367
imp 2009 3436
imp 20445 23369
all 23370
all 23371
all 23372
imp 23373 89
imp 23368 23374
imp 23375 89
imp 20445 3525
all 23377
all 23378
all 23379
imp 8717 8822
imp 23381 89
imp 23382 89
imp 2005 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 2108 2568
all 23392
imp 23393 89
imp 2340 23394
imp 23395 89
imp 23396 89
imp 2005 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 119
imp 23391 23406
imp 23380 23407
imp 23376 23408
all 23409
all 23410
all 23411
all 23412
all 23413
all 23414
all 23415
all 23416
ind 3567
imp 8743 965
= 3302 1961
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
imp 1959 23424
imp 23425 89
imp 23426 2141
imp 23427 89
imp 23428 89
imp 499 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 2108 23437
all 23438
imp 23439 89
imp 2340 23440
imp 23441 89
imp 23442 89
imp 2005 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
imp 23451 965
all 23452
spec 2507 394 4850
spec 23453 142 23454
spec 23419 1 23455
mp 23405 23456 4850
subst 967 1 51 23457 5788
imp 2108 6992
all 23459
imp 23460 89
imp 2340 23461
imp 23462 89
imp 23463 89
imp 2005 23464
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
imp 23472 965
= 3392 1961
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 1959 23478
imp 23479 89
imp 23480 2141
imp 23481 89
imp 23482 89
imp 499 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 2108 23491
all 23492
imp 23493 89
imp 2340 23494
imp 23495 89
imp 23496 89
imp 2005 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 965
all 23506
spec 2507 549 4850
spec 23507 542 23508
spec 23473 5 23509
mp 23391 23510 4850
subst 1196 51 1 23458 23511
intro 23512
intro 23513
intro 23514
intro 23515
gen 23516
gen 23517
gen 23518
gen 23519
gen 23520
gen 23521
gen 23522
gen 23523
mp 23417 23418 23524
* 5222 142
s 23526
= 7 23527
imp 23528 89
all 23529
imp 23530 89
* 1 23527
+ 23532 5
= 394 23533
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
imp 23531 23538
imp 23539 89
imp 23540 89
all 23541
imp 3169 89
all 23543
imp 23544 89
imp 7321 89
all 23546
imp 23547 89
all 23548
spec 365 127 4850
spec 23549 17 23550
spec 23545 720 23551
= 8 2190
imp 23553 89
all 23554
imp 23555 89
imp 3020 89
all 23557
imp 2824 89
all 23559
imp 23560 89
= 3263 348
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 337 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
all 23571
spec 365 720 4850
spec 23572 549 23573
spec 23561 1 23574
imp 6493 7177
all 23576
imp 23577 89
imp 6465 23578
imp 23579 89
imp 23580 89
imp 2005 23581
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
all 23587
imp 23588 89
* 5193 753
s 23590
= 7 23591
imp 23592 89
all 23593
imp 23594 89
* 1 23591
+ 23596 5
= 2190 23597
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
imp 23595 23602
imp 23603 89
= 142 59
imp 23605 89
imp 23604 23606
imp 23607 89
imp 23608 89
imp 23589 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
all 23615
= 820 9455
imp 23617 89
all 23618
imp 23619 89
+ 9460 394
= 17 23621
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 23620 23626
imp 23627 89
imp 9472 3322
all 23629
imp 23630 89
imp 23628 23631
imp 23632 89
imp 23633 89
imp 2005 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
s 5443
* 23643 5
s 23644
= 695 23645
imp 23646 89
all 23647
imp 23648 89
* 1 23645
+ 23650 127
= 17 23651
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 23649 23656
imp 23657 89
= 7 5882
imp 23659 89
all 23660
imp 23661 89
imp 23662 6992
all 23663
imp 23664 89
imp 23658 23665
imp 23666 89
imp 23667 89
imp 2005 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 5867 21758
all 23677
imp 23678 89
imp 6710 23679
imp 23680 89
imp 23681 89
imp 2005 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
* 5443 2190
s 23691
= 7 23692
imp 23693 89
all 23694
imp 23695 89
* 1 23692
+ 23697 5
= 2548 23698
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23696 23703
imp 23704 89
imp 23705 2599
imp 23706 89
imp 23707 89
imp 23690 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23676 23716
imp 2512 7177
all 23718
imp 23719 89
imp 2366 23720
imp 23721 89
imp 23722 89
imp 2005 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 799 9438
all 23732
imp 23733 89
imp 2541 23734
imp 23735 89
imp 23736 89
imp 2005 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
* 591 2548
s 23746
= 7 23747
imp 23748 89
all 23749
imp 23750 89
* 1 23747
+ 23752 5
= 3263 23753
imp 23754 89
all 23755
imp 23756 89
imp 23757 89
imp 23751 23758
imp 23759 89
imp 23760 2599
imp 23761 89
imp 23762 89
imp 23745 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
imp 23731 23771
all 23772
= 4432 2275
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 2273 23778
imp 23779 89
imp 23780 2141
imp 23781 89
imp 23782 89
imp 499 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
imp 2512 23791
all 23792
imp 23793 89
imp 2366 23794
imp 23795 89
imp 23796 89
imp 2005 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
= 4484 2550
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
imp 2547 23810
imp 23811 89
imp 23812 2141
imp 23813 89
imp 23814 89
imp 499 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 799 23823
all 23824
imp 23825 89
imp 2541 23826
imp 23827 89
imp 23828 89
imp 2005 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
= 3302 2590
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
imp 2588 23842
imp 23843 89
imp 23844 2599
imp 23845 89
imp 23846 89
imp 23837 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23805 23855
all 23856
all 23857
spec 2614 549 4850
spec 23858 542 23859
spec 23773 2190 23860
spec 23717 17 23861
mp 23642 23862 4850
= 142 127
= 394 142
= 695 4484
imp 23866 89
all 23867
imp 23868 89
imp 4713 1234
= 2801 127
imp 23871 89
all 23872
imp 23873 89
imp 23874 2718
imp 23875 89
imp 23870 23876
imp 23877 89
imp 654 22237
imp 23878 23879
imp 23869 23880
all 23881
all 23882
all 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 21551 1234
= 5285 127
imp 23891 89
all 23892
imp 23893 89
imp 23894 2718
imp 23895 89
imp 23890 23896
imp 23897 89
* 183 4479
s 23899
= 7 23900
imp 23901 89
all 23902
imp 23903 89
* 1 23900
+ 23905 5
= 4484 23906
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 23904 23911
imp 23912 89
imp 654 23913
imp 23898 23914
imp 1905 23915
all 23916
all 23917
all 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 654 12996
imp 2738 23926
imp 1905 23927
all 23928
all 23929
all 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
all 23937
= 6351 755
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
imp 752 23943
imp 23944 89
imp 654 23945
imp 2738 23946
imp 1905 23947
all 23948
all 23949
all 23950
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
all 23957
all 23958
spec 2753 2548 4850
spec 23959 2190 23960
spec 23938 127 23961
spec 23925 3263 23962
= 542 394
= 549 542
imp 355 6163
imp 6777 23966
all 23967
all 23968
= 695 6351
imp 23970 89
all 23971
imp 23972 89
imp 11940 1907
imp 23973 23974
all 23975
all 23976
all 23977
imp 23978 89
imp 23969 23979
imp 23980 89
* 6178 2548
s 23982
= 3932 23983
imp 23984 89
all 23985
imp 23986 89
* 1 23983
+ 23988 720
= 3263 23989
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
imp 23987 23994
imp 23995 89
= 592 6596
imp 23997 89
all 23998
imp 23999 89
imp 24000 1676
+ 6596 1
= 24002 142
imp 24003 89
all 24004
imp 24005 89
imp 24006 2764
imp 24007 89
imp 24001 24008
imp 24009 89
imp 3267 940
= 6102 127
imp 24012 89
all 24013
imp 24014 89
imp 24015 2622
imp 24016 89
imp 24011 24017
imp 24018 89
imp 9837 24019
imp 24010 24020
imp 3110 24021
imp 24000 24022
all 24023
all 24024
all 24025
all 24026
imp 24027 89
imp 23996 24028
imp 24029 89
imp 24030 89
imp 23981 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
= 7 6178
imp 24039 89
all 24040
imp 24041 89
imp 3422 24042
imp 9896 24043
all 24044
all 24045
= 695 6374
imp 24047 89
all 24048
imp 24049 89
imp 9985 5703
imp 24050 24051
all 24052
all 24053
all 24054
imp 24055 89
imp 24046 24056
imp 24057 89
* 5882 753
s 24059
= 1878 24060
imp 24061 89
all 24062
imp 24063 89
* 1 24060
+ 24065 542
= 2190 24066
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 24064 24071
imp 24072 89
= 2770 3392
imp 24074 89
all 24075
imp 24076 89
= 11932 4432
imp 24078 89
all 24079
imp 24080 89
* 4507 2190
s 24082
= 7 24083
imp 24084 89
all 24085
imp 24086 89
* 1 24083
+ 24088 5
= 2548 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 24087 24094
imp 24095 89
= 7 6374
imp 24097 89
all 24098
imp 24099 89
imp 5701 24100
imp 9985 24101
all 24102
all 24103
= 695 6619
imp 24105 89
all 24106
imp 24107 89
imp 10038 21568
imp 24108 24109
all 24110
all 24111
all 24112
imp 24113 89
imp 24104 24114
imp 24115 89
imp 355 6359
imp 11940 24117
all 24118
all 24119
= 695 6596
imp 24121 89
all 24122
imp 24123 89
imp 12129 1907
imp 24124 24125
all 24126
all 24127
all 24128
imp 24129 89
imp 24120 24130
imp 24131 89
* 6374 3263
s 24133
= 695 24134
imp 24135 89
all 24136
imp 24137 89
* 1 24134
+ 24139 127
= 3302 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24138 24145
imp 24146 89
= 592 6828
imp 24148 89
all 24149
imp 24150 89
imp 24151 1676
+ 6828 1
= 24153 142
imp 24154 89
all 24155
imp 24156 89
imp 24157 2764
imp 24158 89
imp 24152 24159
imp 24160 89
imp 22237 2666
imp 24161 24162
imp 3110 24163
imp 24151 24164
all 24165
all 24166
all 24167
all 24168
imp 24169 89
imp 24147 24170
imp 24171 89
imp 24172 89
imp 24132 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24116 24181
imp 24096 24182
imp 7735 24183
imp 24081 24184
= 25 4479
imp 24186 89
all 24187
imp 24188 89
= 7 6619
imp 24190 89
all 24191
imp 24192 89
imp 21566 24193
imp 10038 24194
all 24195
all 24196
= 695 6851
imp 24198 89
all 24199
imp 24200 89
= 184 6851
imp 24202 89
all 24203
imp 24204 89
imp 24205 22124
imp 24201 24206
all 24207
all 24208
all 24209
imp 24210 89
imp 24197 24211
imp 24212 89
imp 355 6604
imp 12129 24214
all 24215
all 24216
= 695 6828
imp 24218 89
all 24219
imp 24220 89
imp 12357 1907
imp 24221 24222
all 24223
all 24224
all 24225
imp 24226 89
imp 24217 24227
imp 24228 89
* 591 3302
s 24230
= 695 24231
imp 24232 89
all 24233
imp 24234 89
* 1 24231
+ 24236 127
= 3385 24237
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
imp 24235 24242
imp 24243 89
= 592 7065
imp 24245 89
all 24246
imp 24247 89
imp 23913 2666
imp 3123 24249
imp 3110 24250
imp 24248 24251
all 24252
all 24253
all 24254
all 24255
imp 24256 89
imp 24244 24257
imp 24258 89
imp 24259 89
imp 24229 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 24213 24268
imp 3422 24269
imp 7948 24270
imp 24189 24271
all 24272
imp 3401 2512
imp 2997 24274
all 24275
all 24276
imp 2063 22170
imp 3005 24278
all 24279
all 24280
all 24281
imp 24282 89
imp 24277 24283
imp 24284 89
* 591 3385
s 24286
= 695 24287
imp 24288 89
all 24289
imp 24290 89
* 1 24287
+ 24292 127
= 3392 24293
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
imp 24291 24298
imp 24299 89
imp 12996 2666
imp 3123 24301
imp 3110 24302
imp 2799 24303
all 24304
all 24305
all 24306
all 24307
imp 24308 89
imp 24300 24309
imp 24310 89
imp 24311 89
imp 3083 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24285 24320
imp 5701 24321
imp 294 24322
imp 405 24323
all 24324
all 24325
= 3385 673
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
imp 671 24331
imp 24332 89
= 4432 551
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 548 24338
imp 24339 89
imp 24340 2512
imp 2997 24341
all 24342
all 24343
= 4479 1961
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
imp 1959 24349
imp 24350 89
= 4479 722
imp 24352 89
all 24353
imp 24354 89
imp 24355 89
imp 719 24356
imp 24357 89
imp 24358 37
imp 24351 24359
imp 2063 24360
imp 3005 24361
all 24362
all 24363
all 24364
imp 24365 89
imp 24344 24366
imp 24367 89
= 4432 3091
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 3089 24373
imp 24374 89
= 6351 2817
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 2815 24380
imp 24381 89
imp 24382 2666
imp 3123 24383
imp 3110 24384
imp 2799 24385
all 24386
all 24387
all 24388
all 24389
imp 24390 89
imp 24375 24391
imp 24392 89
imp 24393 89
imp 3083 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
all 24400
imp 24401 89
imp 24368 24402
imp 24333 24403
imp 294 24404
imp 405 24405
all 24406
all 24407
all 24408
spec 3151 753 4850
spec 24409 720 24410
spec 24326 3385 24411
spec 24273 3385 24412
spec 24185 394 24413
spec 107 3385 4850
mp 6773 24414 24415
mp 24077 24416 4850
mp 24073 24417 4850
mp 24058 24418 4850
= 720 549
= 753 720
imp 6604 2210
all 24422
imp 24423 89
imp 12534 24424
imp 24425 89
imp 24426 89
imp 2005 24427
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 5596 89
all 24438
imp 24439 89
imp 5677 89
all 24441
imp 24442 89
all 24443
spec 2312 127 4850
spec 24444 17 24445
spec 24440 4432 24446
= 2190 753
= 1 2548
s 6851
* 24450 5
s 24451
= 6126 24452
imp 24453 89
all 24454
imp 24455 89
* 1 24452
+ 24457 3302
= 17 24458
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
imp 24456 24463
imp 24464 89
= 7 7088
imp 24466 89
all 24467
imp 24468 89
imp 24469 11899
all 24470
imp 24471 89
imp 24465 24472
imp 24473 89
imp 24474 89
imp 2005 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 3267 1234
imp 24015 2718
imp 24485 89
imp 24484 24486
imp 24487 89
* 183 6155
s 24489
= 7 24490
imp 24491 89
all 24492
imp 24493 89
* 1 24490
+ 24495 5
= 6351 24496
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 24494 24501
imp 24502 89
imp 1968 24503
imp 24488 24504
imp 24124 24505
all 24506
all 24507
all 24508
* 3174 4432
s 24510
= 3932 24511
imp 24512 89
all 24513
imp 24514 89
* 1 24511
+ 24516 720
= 4479 24517
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 24515 24522
imp 24523 89
= 2801 4484
imp 24525 89
all 24526
imp 24527 89
= 5285 6155
imp 24529 89
all 24530
imp 24531 89
* 5222 4479
s 24533
= 4182 24534
imp 24535 89
all 24536
imp 24537 89
* 1 24534
+ 24539 753
= 4484 24540
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
imp 24538 24545
imp 24546 89
imp 5511 1234
= 6291 127
imp 24549 89
all 24550
imp 24551 89
imp 24552 2718
imp 24553 89
imp 24548 24554
imp 24555 89
* 183 6351
s 24557
= 7 24558
imp 24559 89
all 24560
imp 24561 89
* 1 24558
+ 24563 5
= 6596 24564
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
imp 24562 24569
imp 24570 89
imp 2282 24571
imp 24556 24572
imp 24221 24573
all 24574
all 24575
all 24576
s 7088
* 24578 5
s 24579
= 6319 24580
imp 24581 89
all 24582
imp 24583 89
* 1 24580
+ 24585 3385
= 17 24586
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 24584 24591
imp 24592 89
= 7 7387
imp 24594 89
all 24595
imp 24596 89
imp 24597 12089
all 24598
imp 24599 89
imp 24593 24600
imp 24601 89
imp 24602 89
imp 2005 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
* 7088 5
s 24612
= 695 24613
imp 24614 89
all 24615
imp 24616 89
* 1 24613
+ 24618 127
= 17 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24617 24624
imp 24625 89
imp 6836 2568
all 24627
imp 24628 89
imp 24626 24629
imp 24630 89
imp 24631 89
imp 2005 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
= 2548 1858
imp 24640 24641
imp 24611 24642
imp 24577 24643
imp 24547 24644
imp 24532 24645
= 5289 6351
imp 24647 89
all 24648
imp 24649 89
* 3274 4484
s 24651
= 5223 24652
imp 24653 89
all 24654
imp 24655 89
* 1 24652
+ 24657 2190
= 6155 24658
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
imp 24656 24663
imp 24664 89
= 695 7065
imp 24666 89
all 24667
imp 24668 89
imp 5527 1234
= 6537 127
imp 24671 89
all 24672
imp 24673 89
imp 24674 2718
imp 24675 89
imp 24670 24676
imp 24677 89
* 183 6596
s 24679
= 7 24680
imp 24681 89
all 24682
imp 24683 89
* 1 24680
+ 24685 5
= 6828 24686
imp 24687 89
all 24688
imp 24689 89
imp 24690 89
imp 24684 24691
imp 24692 89
imp 2199 24693
imp 24678 24694
imp 24669 24695
all 24696
all 24697
all 24698
s 7387
* 24700 5
s 24701
= 592 24702
imp 24703 89
all 24704
imp 24705 89
* 1 24702
+ 24707 142
= 17 24708
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
imp 24706 24713
imp 24714 89
= 7 7614
imp 24716 89
all 24717
imp 24718 89
imp 24719 12317
all 24720
imp 24721 89
imp 24715 24722
imp 24723 89
imp 24724 89
imp 2005 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
* 7387 5
s 24734
= 695 24735
imp 24736 89
all 24737
imp 24738 89
* 1 24735
+ 24740 127
= 17 24741
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
imp 24739 24746
imp 24747 89
imp 7073 6504
all 24749
imp 24750 89
imp 24748 24751
imp 24752 89
imp 24753 89
imp 2005 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
= 5 854
imp 24762 24763
imp 24733 24764
imp 24699 24765
imp 24665 24766
imp 24650 24767
all 24768
= 6102 6596
imp 24770 89
all 24771
imp 24772 89
* 3291 6155
s 24774
= 695 24775
imp 24776 89
all 24777
imp 24778 89
* 1 24775
+ 24780 127
= 6351 24781
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
imp 24779 24786
imp 24787 89
= 695 7364
imp 24789 89
all 24790
imp 24791 89
imp 21921 1234
= 6769 127
imp 24794 89
all 24795
imp 24796 89
imp 24797 2718
imp 24798 89
imp 24793 24799
imp 24800 89
* 183 6828
s 24802
= 7 24803
imp 24804 89
all 24805
imp 24806 89
* 1 24803
+ 24808 5
= 7065 24809
imp 24810 89
all 24811
imp 24812 89
imp 24813 89
imp 24807 24814
imp 24815 89
imp 2557 24816
imp 24801 24817
imp 24792 24818
all 24819
all 24820
all 24821
s 7614
* 24823 5
s 24824
= 592 24825
imp 24826 89
all 24827
imp 24828 89
* 1 24825
+ 24830 142
= 17 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24829 24836
imp 24837 89
= 7 7829
imp 24839 89
all 24840
imp 24841 89
imp 24842 12560
all 24843
imp 24844 89
imp 24838 24845
imp 24846 89
imp 24847 89
imp 2005 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
* 7614 5
s 24857
= 695 24858
imp 24859 89
all 24860
imp 24861 89
* 1 24858
+ 24863 127
= 17 24864
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
imp 24862 24869
imp 24870 89
imp 7372 3322
all 24872
imp 24873 89
imp 24871 24874
imp 24875 89
imp 24876 89
imp 2005 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 24885 3370
imp 24856 24886
imp 24822 24887
imp 24788 24888
imp 24773 24889
all 24890
all 24891
= 143 6828
imp 24893 89
all 24894
imp 24895 89
* 591 6351
s 24897
= 695 24898
imp 24899 89
all 24900
imp 24901 89
* 1 24898
+ 24903 127
= 6596 24904
imp 24905 89
all 24906
imp 24907 89
imp 24908 89
imp 24902 24909
imp 24910 89
= 695 7591
imp 24912 89
all 24913
imp 24914 89
* 183 7065
s 24916
= 7 24917
imp 24918 89
all 24919
imp 24920 89
* 1 24917
+ 24922 5
= 7364 24923
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
imp 24921 24928
imp 24929 89
imp 5619 24930
imp 2738 24931
imp 24915 24932
all 24933
all 24934
all 24935
s 7829
* 24937 5
s 24938
= 592 24939
imp 24940 89
all 24941
imp 24942 89
* 1 24939
+ 24944 142
= 17 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24943 24950
imp 24951 89
= 7 8029
imp 24953 89
all 24954
imp 24955 89
* 313 7591
s 24957
= 7 24958
imp 24959 89
all 24960
imp 24961 89
* 1 24958
+ 24963 5
= 7806 24964
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
imp 24962 24969
imp 24970 89
imp 24971 2141
imp 24972 89
imp 24973 89
imp 499 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 24956 24982
all 24983
imp 24984 89
imp 24952 24985
imp 24986 89
imp 24987 89
imp 2005 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
* 7829 5
s 24997
= 695 24998
imp 24999 89
all 25000
imp 25001 89
* 1 24998
+ 25003 127
= 17 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 25002 25009
imp 25010 89
imp 7599 6992
all 25012
imp 25013 89
imp 25011 25014
imp 25015 89
imp 25016 89
imp 2005 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
imp 25025 3370
imp 24996 25026
imp 24936 25027
imp 24911 25028
imp 24896 25029
all 25030
all 25031
all 25032
= 143 7065
imp 25034 89
all 25035
imp 25036 89
* 591 6596
s 25038
= 695 25039
imp 25040 89
all 25041
imp 25042 89
* 1 25039
+ 25044 127
= 6828 25045
imp 25046 89
all 25047
imp 25048 89
imp 25049 89
imp 25043 25050
imp 25051 89
= 695 7806
imp 25053 89
all 25054
imp 25055 89
* 183 7364
s 25057
= 7 25058
imp 25059 89
all 25060
imp 25061 89
* 1 25058
+ 25063 5
= 7591 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25062 25069
imp 25070 89
imp 22634 25071
imp 2738 25072
imp 25056 25073
all 25074
all 25075
all 25076
s 8029
* 25078 5
s 25079
= 592 25080
imp 25081 89
all 25082
imp 25083 89
* 1 25080
+ 25085 142
= 17 25086
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 25084 25091
imp 25092 89
= 7 10662
imp 25094 89
all 25095
imp 25096 89
* 313 7806
s 25098
= 7 25099
imp 25100 89
all 25101
imp 25102 89
* 1 25099
+ 25104 5
= 8006 25105
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
imp 25103 25110
imp 25111 89
imp 25112 2141
imp 25113 89
imp 25114 89
imp 499 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
imp 25097 25123
all 25124
imp 25125 89
imp 25093 25126
imp 25127 89
imp 25128 89
imp 2005 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
* 8029 5
s 25138
= 695 25139
imp 25140 89
all 25141
imp 25142 89
* 1 25139
+ 25144 127
= 17 25145
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 25143 25150
imp 25151 89
imp 7814 22677
all 25153
imp 25154 89
imp 25152 25155
imp 25156 89
imp 25157 89
imp 2005 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
imp 25163 89
all 25164
imp 25165 89
imp 25166 3370
imp 25137 25167
imp 25077 25168
imp 25052 25169
imp 25037 25170
all 25171
all 25172
all 25173
all 25174
= 143 7364
imp 25176 89
all 25177
imp 25178 89
* 591 6828
s 25180
= 695 25181
imp 25182 89
all 25183
imp 25184 89
* 1 25181
+ 25186 127
= 7065 25187
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
imp 25185 25192
imp 25193 89
= 695 8006
imp 25195 89
all 25196
imp 25197 89
* 183 7591
s 25199
= 7 25200
imp 25201 89
all 25202
imp 25203 89
* 1 25200
+ 25205 5
= 7806 25206
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 25204 25211
imp 25212 89
imp 2282 25213
imp 2738 25214
imp 25198 25215
all 25216
all 25217
all 25218
s 10662
* 25220 5
s 25221
= 592 25222
imp 25223 89
all 25224
imp 25225 89
* 1 25222
+ 25227 142
= 17 25228
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
imp 25226 25233
imp 25234 89
= 7 12176
imp 25236 89
all 25237
imp 25238 89
* 313 8006
s 25240
= 7 25241
imp 25242 89
all 25243
imp 25244 89
* 1 25241
+ 25246 5
= 8193 25247
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
imp 25245 25252
imp 25253 89
imp 25254 2141
imp 25255 89
imp 25256 89
imp 499 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25239 25265
all 25266
imp 25267 89
imp 25235 25268
imp 25269 89
imp 25270 89
imp 2005 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
* 10662 5
s 25280
= 695 25281
imp 25282 89
all 25283
imp 25284 89
* 1 25281
+ 25286 127
= 17 25287
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
imp 25285 25292
imp 25293 89
imp 8014 2568
all 25295
imp 25296 89
imp 25294 25297
imp 25298 89
imp 25299 89
imp 2005 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
all 25306
imp 25307 89
imp 25308 3370
imp 25279 25309
imp 25219 25310
imp 25194 25311
imp 25179 25312
all 25313
all 25314
all 25315
all 25316
all 25317
= 143 7591
imp 25319 89
all 25320
imp 25321 89
= 7364 3255
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 3253 25327
imp 25328 89
= 695 8193
imp 25330 89
all 25331
imp 25332 89
= 8006 2817
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 2815 25338
imp 25339 89
imp 2282 25340
imp 2738 25341
imp 25333 25342
all 25343
all 25344
all 25345
s 12176
* 25347 5
s 25348
= 592 25349
imp 25350 89
all 25351
imp 25352 89
* 1 25349
+ 25354 142
= 17 25355
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 25353 25360
imp 25361 89
= 7 12419
imp 25363 89
all 25364
imp 25365 89
= 8323 3304
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
imp 3301 25371
imp 25372 89
imp 25373 2141
imp 25374 89
imp 25375 89
imp 499 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25366 25384
all 25385
imp 25386 89
imp 25362 25387
imp 25388 89
imp 25389 89
imp 2005 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
* 12176 5
s 25399
= 695 25400
imp 25401 89
all 25402
imp 25403 89
* 1 25400
+ 25405 127
= 17 25406
imp 25407 89
all 25408
imp 25409 89
imp 25410 89
imp 25404 25411
imp 25412 89
imp 8201 2568
all 25414
imp 25415 89
imp 25413 25416
imp 25417 89
imp 25418 89
imp 2005 25419
imp 25420 89
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 25427 3370
imp 25398 25428
imp 25346 25429
imp 25329 25430
imp 25322 25431
all 25432
all 25433
all 25434
all 25435
all 25436
all 25437
= 143 7806
imp 25439 89
all 25440
imp 25441 89
= 695 8323
imp 25443 89
all 25444
imp 25445 89
imp 25446 3269
all 25447
all 25448
all 25449
s 12419
* 25451 5
s 25452
= 592 25453
imp 25454 89
all 25455
imp 25456 89
* 1 25453
+ 25458 142
= 17 25459
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
imp 25457 25464
imp 25465 89
s 8323
= 7 25467
imp 25468 89
all 25469
imp 25470 89
imp 25471 3322
all 25472
imp 25473 89
imp 25466 25474
imp 25475 89
imp 25476 89
imp 2005 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
imp 25482 89
all 25483
imp 25484 89
* 12419 5
s 25486
= 695 25487
imp 25488 89
all 25489
imp 25490 89
* 1 25487
+ 25492 127
= 17 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
imp 25491 25498
imp 25499 89
imp 8331 2568
all 25501
imp 25502 89
imp 25500 25503
imp 25504 89
imp 25505 89
imp 2005 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 3370
imp 25485 25515
imp 25450 25516
imp 3262 25517
imp 25442 25518
all 25519
all 25520
all 25521
all 25522
all 25523
all 25524
all 25525
spec 3383 4479 4850
spec 25526 4432 25527
spec 25438 3392 25528
spec 25318 142 25529
spec 25175 127 25530
spec 25033 720 25531
spec 24892 549 25532
spec 24769 2190 25533
spec 24646 1 25534
mp 24528 25535 4850
mp 24524 25536 4850
mp 24509 25537 4850
mp 24483 25538 4850
mp 24435 25539 4850
refl 2190
law 25541
subst 24449 2190 800 25540 25542
= 4857 1
* 542 394
subst 10279 753 25545 4850 10935
* 549 542
= 1858 25547
= 4182 12378
imp 25549 89
all 25550
imp 25551 89
+ 12383 753
= 17 25553
imp 25554 89
all 25555
imp 25556 89
imp 25557 89
imp 25552 25558
imp 25559 89
imp 6604 9538
all 25561
imp 25562 89
imp 25560 25563
imp 25564 89
imp 25565 89
imp 2005 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
all 25572
imp 25573 89
imp 9487 729
imp 17698 25575
imp 24124 25576
all 25577
all 25578
all 25579
imp 777 6359
imp 11940 25581
all 25582
all 25583
imp 3169 37
imp 1943 25585
imp 12129 25586
imp 24124 25587
all 25588
all 25589
all 25590
imp 25591 89
imp 25584 25592
imp 25593 89
imp 3169 6604
imp 12129 25595
all 25596
all 25597
imp 12357 3436
imp 24221 25599
all 25600
all 25601
all 25602
imp 25603 89
imp 25598 25604
imp 25605 89
imp 9340 762
imp 3478 25607
imp 24221 25608
all 25609
all 25610
all 25611
= 592 24613
imp 25613 89
all 25614
imp 25615 89
+ 24618 142
= 17 25617
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 25616 25622
imp 25623 89
imp 25624 24629
imp 25625 89
imp 25626 89
imp 2005 25627
imp 25628 89
imp 25629 89
all 25630
imp 25631 89
imp 25632 89
all 25633
imp 25634 89
imp 6836 9619
all 25636
imp 25637 89
imp 24626 25638
imp 25639 89
imp 25640 89
imp 2005 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
all 25647
imp 25648 89
imp 25649 119
imp 25635 25650
imp 25612 25651
imp 25606 25652
imp 558 6836
imp 12357 25654
all 25655
all 25656
= 184 7065
imp 25658 89
all 25659
imp 25660 89
imp 25661 3036
imp 24669 25662
all 25663
all 25664
all 25665
imp 25666 89
imp 25657 25667
imp 25668 89
= 184 1955
imp 25670 89
all 25671
imp 25672 89
+ 1960 17
= 720 25674
imp 25675 89
all 25676
imp 25677 89
imp 25678 89
imp 25673 25679
imp 25680 89
imp 9527 3020
imp 25681 25682
imp 24669 25683
all 25684
all 25685
all 25686
= 592 24735
imp 25688 89
all 25689
imp 25690 89
+ 24740 142
= 17 25692
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25691 25697
imp 25698 89
imp 25699 24751
imp 25700 89
imp 25701 89
imp 2005 25702
imp 25703 89
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
all 25708
imp 25709 89
imp 7073 11899
all 25711
imp 25712 89
imp 24748 25713
imp 25714 89
imp 25715 89
imp 2005 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
imp 25724 119
imp 25710 25725
imp 25687 25726
imp 25669 25727
all 25728
imp 22108 7073
imp 25661 25730
all 25731
all 25732
= 184 7364
imp 25734 89
all 25735
imp 25736 89
= 753 2116
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
imp 2114 25742
imp 25743 89
= 753 551
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
imp 548 25749
imp 25750 89
imp 25751 37
imp 25744 25752
imp 25737 25753
imp 24792 25754
all 25755
all 25756
all 25757
imp 25758 89
imp 25733 25759
imp 25760 89
= 753 3471
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
imp 3470 25766
imp 25767 89
imp 9608 2824
imp 25768 25769
imp 24792 25770
all 25771
all 25772
all 25773
= 592 24858
imp 25775 89
all 25776
imp 25777 89
+ 24863 142
= 17 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25778 25784
imp 25785 89
imp 25786 24874
imp 25787 89
imp 25788 89
imp 2005 25789
imp 25790 89
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
imp 7372 12089
all 25798
imp 25799 89
imp 24871 25800
imp 25801 89
imp 25802 89
imp 2005 25803
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
imp 25808 89
all 25809
imp 25810 89
imp 25811 119
imp 25797 25812
imp 25774 25813
imp 25761 25814
all 25815
all 25816
imp 3169 7372
imp 25737 25818
all 25819
all 25820
= 184 7591
imp 25822 89
all 25823
imp 25824 89
imp 25825 3436
imp 24915 25826
all 25827
all 25828
all 25829
imp 25830 89
imp 25821 25831
imp 25832 89
imp 11888 3422
imp 3478 25834
imp 24915 25835
all 25836
all 25837
all 25838
= 592 24998
imp 25840 89
all 25841
imp 25842 89
+ 25003 142
= 17 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25843 25849
imp 25850 89
imp 25851 25014
imp 25852 89
imp 25853 89
imp 2005 25854
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
all 25860
imp 25861 89
imp 7599 12317
all 25863
imp 25864 89
imp 25011 25865
imp 25866 89
imp 25867 89
imp 2005 25868
imp 25869 89
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
all 25874
imp 25875 89
imp 25876 119
imp 25862 25877
imp 25839 25878
imp 25833 25879
all 25880
all 25881
all 25882
imp 3169 7599
imp 25825 25884
all 25885
all 25886
= 184 7806
imp 25888 89
all 25889
imp 25890 89
imp 25891 3436
imp 25056 25892
all 25893
all 25894
all 25895
imp 25896 89
imp 25887 25897
imp 25898 89
= 7065 2275
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
imp 2273 25904
imp 25905 89
imp 25906 5701
imp 3478 25907
imp 25056 25908
all 25909
all 25910
all 25911
= 592 25139
imp 25913 89
all 25914
imp 25915 89
+ 25144 142
= 17 25917
imp 25918 89
all 25919
imp 25920 89
imp 25921 89
imp 25916 25922
imp 25923 89
imp 7814 7177
all 25925
imp 25926 89
imp 25924 25927
imp 25928 89
imp 25929 89
imp 2005 25930
imp 25931 89
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
= 7591 2550
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 2547 25943
imp 25944 89
imp 25945 2141
imp 25946 89
imp 25947 89
imp 499 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 7814 25956
all 25957
imp 25958 89
imp 25152 25959
imp 25960 89
imp 25961 89
imp 2005 25962
imp 25963 89
imp 25964 89
all 25965
imp 25966 89
imp 25967 89
all 25968
imp 25969 89
imp 25970 119
imp 25938 25971
imp 25912 25972
imp 25899 25973
all 25974
all 25975
all 25976
all 25977
imp 3169 7814
imp 25891 25979
all 25980
all 25981
= 184 8006
imp 25983 89
all 25984
imp 25985 89
imp 25986 3436
imp 25198 25987
all 25988
all 25989
all 25990
imp 25991 89
imp 25982 25992
imp 25993 89
imp 2282 21566
imp 3478 25995
imp 25198 25996
all 25997
all 25998
all 25999
= 592 25281
imp 26001 89
all 26002
imp 26003 89
+ 25286 142
= 17 26005
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
imp 26004 26010
imp 26011 89
imp 8014 21758
all 26013
imp 26014 89
imp 26012 26015
imp 26016 89
imp 26017 89
imp 2005 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
imp 25308 119
imp 26026 26027
imp 26000 26028
imp 25994 26029
all 26030
all 26031
all 26032
all 26033
all 26034
imp 3169 8014
imp 25986 26036
all 26037
all 26038
= 184 8193
imp 26040 89
all 26041
imp 26042 89
imp 26043 3436
imp 25333 26044
all 26045
all 26046
all 26047
imp 26048 89
imp 26039 26049
imp 26050 89
= 3392 2817
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
imp 2815 26056
imp 26057 89
imp 2282 26058
imp 3478 26059
imp 25333 26060
all 26061
all 26062
all 26063
= 592 25400
imp 26065 89
all 26066
imp 26067 89
+ 25405 142
= 17 26069
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
imp 26068 26074
imp 26075 89
= 4479 3304
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
imp 3301 26081
imp 26082 89
imp 26083 2141
imp 26084 89
imp 26085 89
imp 499 26086
imp 26087 89
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
all 26092
imp 26093 89
imp 8201 26094
all 26095
imp 26096 89
imp 26076 26097
imp 26098 89
imp 26099 89
imp 2005 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 25427 119
imp 26108 26109
imp 26064 26110
imp 26051 26111
all 26112
all 26113
all 26114
all 26115
all 26116
all 26117
imp 3169 8201
imp 26043 26119
all 26120
all 26121
= 184 8323
imp 26123 89
all 26124
imp 26125 89
imp 26126 3436
imp 25446 26127
all 26128
all 26129
all 26130
imp 26131 89
imp 26122 26132
imp 26133 89
imp 25446 3525
all 26135
all 26136
all 26137
= 592 25487
imp 26139 89
all 26140
imp 26141 89
+ 25492 142
= 17 26143
imp 26144 89
all 26145
imp 26146 89
imp 26147 89
imp 26142 26148
imp 26149 89
imp 8331 3322
all 26151
imp 26152 89
imp 26150 26153
imp 26154 89
imp 26155 89
imp 2005 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 25514 119
imp 26164 26165
imp 26138 26166
imp 26134 26167
all 26168
all 26169
all 26170
all 26171
all 26172
all 26173
all 26174
spec 26175 142 4850
spec 26118 127 26176
spec 26035 3385 26177
spec 25978 3302 26178
spec 25883 17 26179
spec 25817 5 26180
spec 25729 1 26181
spec 25653 542 26182
mp 25594 26183 4850
= 695 7088
imp 26185 89
all 26186
imp 26187 89
imp 9487 24503
imp 22206 26189
imp 26188 26190
all 26191
all 26192
all 26193
imp 5511 940
imp 24552 2622
imp 26196 89
imp 26195 26197
imp 26198 89
imp 22237 26199
imp 24161 26200
imp 3098 26201
imp 24151 26202
all 26203
all 26204
all 26205
all 26206
imp 2722 24572
imp 24221 26208
all 26209
all 26210
all 26211
imp 24248 1676
+ 7065 1
= 26214 142
imp 26215 89
all 26216
imp 26217 89
imp 26218 2764
imp 26219 89
imp 26213 26220
imp 26221 89
imp 23913 2626
imp 26222 26223
imp 3262 26224
imp 24248 26225
all 26226
all 26227
all 26228
all 26229
= 695 7387
imp 26231 89
all 26232
imp 26233 89
imp 9340 24571
imp 22268 26235
imp 26234 26236
all 26237
all 26238
all 26239
imp 26240 25612
imp 25606 26241
imp 26230 26242
imp 26212 26243
imp 2722 24694
imp 1179 26245
all 26246
all 26247
all 26248
imp 12996 2626
imp 2985 26250
imp 2972 26251
imp 2976 26252
all 26253
all 26254
all 26255
all 26256
imp 558 1148
imp 1239 26258
all 26259
all 26260
imp 541 3036
imp 1179 26262
all 26263
all 26264
all 26265
imp 26266 89
imp 26261 26267
imp 26268 89
= 184 9474
imp 26270 89
all 26271
imp 26272 89
+ 9479 17
= 4484 26274
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 26273 26279
imp 26280 89
imp 9527 24693
imp 26281 26282
imp 3448 26283
all 26284
all 26285
all 26286
imp 1179 25683
all 26288
all 26289
all 26290
imp 26287 26291
imp 26269 26292
imp 26257 26293
imp 26249 26294
all 26295
imp 2722 24817
imp 1179 26297
all 26298
all 26299
all 26300
= 2190 3255
imp 26302 89
all 26303
imp 26304 89
imp 26305 89
imp 3253 26306
imp 26307 89
imp 24503 2626
imp 2985 26309
imp 26308 26310
imp 2976 26311
all 26312
all 26313
all 26314
all 26315
imp 22108 1148
imp 1239 26317
all 26318
all 26319
imp 541 25753
imp 1179 26321
all 26322
all 26323
all 26324
imp 26325 89
imp 26320 26326
imp 26327 89
= 184 9327
imp 26329 89
all 26330
imp 26331 89
+ 9332 17
= 6155 26333
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
imp 26332 26338
imp 26339 89
imp 9608 24816
imp 26340 26341
imp 3448 26342
all 26343
all 26344
all 26345
imp 1179 25770
all 26347
all 26348
all 26349
imp 26346 26350
imp 26328 26351
imp 26316 26352
imp 26301 26353
all 26354
all 26355
imp 2722 24931
imp 1179 26357
all 26358
all 26359
all 26360
imp 24571 2626
imp 2985 26362
imp 3262 26363
imp 2976 26364
all 26365
all 26366
all 26367
all 26368
= 184 9514
imp 26370 89
all 26371
imp 26372 89
+ 9519 17
= 6351 26374
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
imp 26373 26379
imp 26380 89
imp 11888 24930
imp 26381 26382
imp 3448 26383
all 26384
all 26385
all 26386
imp 1179 25835
all 26388
all 26389
all 26390
imp 26387 26391
imp 3444 26392
imp 26369 26393
imp 26361 26394
all 26395
all 26396
all 26397
imp 2722 25072
imp 1179 26399
all 26400
all 26401
all 26402
imp 24693 2626
imp 2985 26404
imp 3262 26405
imp 2976 26406
all 26407
all 26408
all 26409
all 26410
= 184 9595
imp 26412 89
all 26413
imp 26414 89
+ 9600 17
= 6596 26416
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 26415 26421
imp 26422 89
imp 12078 25071
imp 26423 26424
imp 3448 26425
all 26426
all 26427
all 26428
= 3302 755
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
imp 752 26434
imp 26435 89
imp 12078 26436
imp 3478 26437
imp 1179 26438
all 26439
all 26440
all 26441
imp 26429 26442
imp 3444 26443
imp 26411 26444
imp 26403 26445
all 26446
all 26447
all 26448
all 26449
imp 2722 25214
imp 1179 26451
all 26452
all 26453
all 26454
imp 24816 2626
imp 2985 26456
imp 3262 26457
imp 2976 26458
all 26459
all 26460
all 26461
all 26462
= 184 11875
imp 26464 89
all 26465
imp 26466 89
+ 11880 17
= 6828 26468
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 26467 26473
imp 26474 89
imp 12306 25213
imp 26475 26476
imp 3448 26477
all 26478
all 26479
all 26480
imp 12306 762
imp 3478 26482
imp 1179 26483
all 26484
all 26485
all 26486
imp 26481 26487
imp 3444 26488
imp 26463 26489
imp 26455 26490
all 26491
all 26492
all 26493
all 26494
all 26495
* 183 7806
s 26497
= 7 26498
imp 26499 89
all 26500
imp 26501 89
* 1 26498
+ 26503 5
= 8006 26504
imp 26505 89
all 26506
imp 26507 89
imp 26508 89
imp 26502 26509
imp 26510 89
imp 2282 26511
imp 2722 26512
imp 1179 26513
all 26514
all 26515
all 26516
= 7364 3415
imp 26518 89
all 26519
imp 26520 89
imp 26521 89
imp 3413 26522
imp 26523 89
imp 26524 2626
imp 2985 26525
imp 3262 26526
imp 2976 26527
all 26528
all 26529
all 26530
all 26531
= 7065 3453
imp 26533 89
all 26534
imp 26535 89
imp 26536 89
imp 3452 26537
imp 26538 89
imp 12549 26511
imp 26539 26540
imp 3448 26541
all 26542
all 26543
all 26544
imp 12549 762
imp 3478 26546
imp 1179 26547
all 26548
all 26549
all 26550
imp 26545 26551
imp 3444 26552
imp 26532 26553
imp 26517 26554
all 26555
all 26556
all 26557
all 26558
all 26559
all 26560
* 183 8006
s 26562
= 7 26563
imp 26564 89
all 26565
imp 26566 89
* 1 26563
+ 26568 5
= 8193 26569
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
imp 26567 26574
imp 26575 89
imp 2282 26576
imp 2722 26577
imp 1179 26578
all 26579
all 26580
all 26581
imp 24971 26576
imp 3460 26583
imp 3448 26584
all 26585
all 26586
all 26587
imp 24971 762
imp 3478 26589
imp 1179 26590
all 26591
all 26592
all 26593
imp 26588 26594
imp 3444 26595
imp 3430 26596
imp 26582 26597
all 26598
all 26599
all 26600
all 26601
all 26602
all 26603
all 26604
* 183 8193
s 26606
= 7 26607
imp 26608 89
all 26609
imp 26610 89
* 1 26607
+ 26612 5
= 8323 26613
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
imp 26611 26618
imp 26619 89
imp 2282 26620
imp 2722 26621
imp 1179 26622
all 26623
all 26624
all 26625
= 8006 3304
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 3301 26631
imp 26632 89
imp 26633 26620
imp 3460 26634
imp 3448 26635
all 26636
all 26637
all 26638
imp 26633 762
imp 3478 26640
imp 1179 26641
all 26642
all 26643
all 26644
imp 26639 26645
imp 3444 26646
imp 3430 26647
imp 26626 26648
all 26649
all 26650
all 26651
all 26652
all 26653
all 26654
all 26655
all 26656
* 183 8323
s 26658
= 7 26659
imp 26660 89
all 26661
imp 26662 89
* 1 26659
+ 26664 5
= 10825 26665
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 26663 26670
imp 26671 89
imp 2282 26672
imp 2722 26673
imp 1179 26674
all 26675
all 26676
all 26677
imp 3311 26672
imp 3460 26679
imp 3448 26680
all 26681
all 26682
all 26683
imp 26684 3484
imp 3444 26685
imp 3430 26686
imp 26678 26687
all 26688
all 26689
all 26690
all 26691
all 26692
all 26693
all 26694
all 26695
all 26696
v n31
= 26698 3394
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
imp 3391 26703
imp 26704 89
imp 2282 26705
imp 2722 26706
imp 1179 26707
all 26708
all 26709
all 26710
imp 3311 26705
imp 3460 26712
imp 3448 26713
all 26714
all 26715
all 26716
imp 26717 3484
imp 3444 26718
imp 3430 26719
imp 26711 26720
all 26721
all 26722
all 26723
all 26724
all 26725
all 26726
all 26727
all 26728
all 26729
all 26730
spec 3499 4432 4850
spec 26731 3392 26732
spec 26697 3385 26733
spec 26657 3302 26734
spec 26605 3263 26735
spec 26561 2548 26736
spec 26496 142 26737
spec 26450 127 26738
spec 26398 17 26739
spec 26356 5 26740
spec 26296 4479 26741
spec 26244 720 26742
mp 24509 26743 4850
mp 26207 26744 4850
mp 25594 26745 4850
mp 26194 26746 4850
mp 25580 26184 26747
mp 24435 26748 4850
mp 25574 26749 4850
subst 967 1 542 26750 5788
= 5790 25547
= 1878 24511
imp 26753 89
all 26754
imp 26755 89
+ 24516 542
= 4479 26757
imp 26758 89
all 26759
imp 26760 89
imp 26761 89
imp 26756 26762
imp 26763 89
= 7 24534
imp 26765 89
all 26766
imp 26767 89
+ 24539 5
= 4484 26769
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
imp 26768 26774
imp 26775 89
= 720 1
imp 26776 26777
imp 24547 26778
= 184 24652
imp 26780 89
all 26781
imp 26782 89
+ 24657 17
= 6155 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 26783 26789
imp 26790 89
= 7 24652
imp 26792 89
all 26793
imp 26794 89
+ 24657 5
= 6155 26796
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
imp 26795 26801
imp 26802 89
imp 26803 119
imp 26791 26804
all 26805
imp 9527 119
imp 26381 26807
all 26808
all 26809
= 6596 492
imp 26811 89
all 26812
imp 26813 89
imp 26814 89
imp 490 26815
imp 26816 89
= 6596 647
imp 26818 89
all 26819
imp 26820 89
imp 26821 89
imp 646 26822
imp 26823 89
imp 26824 119
imp 26817 26825
all 26826
all 26827
all 26828
spec 660 4432 4850
spec 26829 3392 26830
spec 26810 720 26831
spec 26806 549 26832
spec 26779 394 26833
mp 24524 26834 4850
* 6374 3385
s 26836
= 1878 26837
imp 26838 89
all 26839
imp 26840 89
* 1 26837
+ 26842 542
= 3392 26843
imp 26844 89
all 26845
imp 26846 89
imp 26847 89
imp 26841 26848
imp 26849 89
= 4182 24134
imp 26851 89
all 26852
imp 26853 89
+ 24139 753
= 3302 26855
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
imp 26854 26860
imp 26861 89
= 6375 6374
imp 26863 89
all 26864
imp 26865 89
= 6620 6619
imp 26867 89
all 26868
imp 26869 89
* 6619 3302
s 26871
= 5223 26872
imp 26873 89
all 26874
imp 26875 89
* 1 26872
+ 26877 2190
= 3385 26878
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 26876 26883
imp 26884 89
* 6619 3392
s 26886
= 7 26887
imp 26888 89
all 26889
imp 26890 89
* 1 26887
+ 26892 5
= 4432 26893
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
imp 26891 26898
imp 26899 89
imp 26900 26776
imp 26885 26901
imp 26870 26902
= 6852 6851
imp 26904 89
all 26905
imp 26906 89
* 6851 3385
s 26908
= 184 26909
imp 26910 89
all 26911
imp 26912 89
* 1 26909
+ 26914 17
= 3392 26915
imp 26916 89
all 26917
imp 26918 89
imp 26919 89
imp 26913 26920
imp 26921 89
* 6851 4432
s 26923
= 7 26924
imp 26925 89
all 26926
imp 26927 89
* 1 26924
+ 26929 5
= 4479 26930
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
imp 26928 26935
imp 26936 89
imp 26937 12996
imp 26922 26938
imp 26907 26939
all 26940
spec 26193 4479 4850
spec 26941 720 26942
spec 26903 394 26943
spec 107 6178 4850
mp 26866 26944 26945
mp 26862 26946 4850
mp 26850 26947 4850
mp 26764 26835 26948
subst 4787 549 394 26949 10258
= 1 25547
* 394 542
spec 5791 394 5792
refl 25545
law 26954
subst 26951 25545 26952 26953 26955
subst 26752 394 549 26950 26956
subst 25548 542 1 26751 26957
subst 25544 25545 753 25546 26958
subst 10279 800 2190 25543 26959
mp 24448 4850 26960
intro 26961
gen 26962
mp 24437 24447 26963
intro 26964
dne 26965
intro 26966
mp 24027 4850 4850
intro 26968
intro 26969
mp 24029 4850 26970
intro 26971
dne 26972
mp 24027 26967 26973
intro 26974
mp 23996 4850 4850
intro 26976
intro 26977
mp 24029 4850 26978
intro 26979
dne 26980
mp 23996 26975 26981
intro 26982
mp 24030 26983 4850
intro 26984
mp 24030 4850 4850
intro 26986
intro 26987
mp 24032 4850 26988
intro 26989
dne 26990
mp 24030 26985 26991
intro 26992
mp 23981 4850 4850
intro 26994
intro 26995
mp 24032 4850 26996
intro 26997
dne 26998
mp 23981 26993 26999
intro 27000
mp 24033 27001 4850
mp 24421 4850 27002
intro 27003
gen 27004
mp 24035 4850 27005
intro 27006
dne 27007
mp 24420 4850 27008
intro 27009
gen 27010
mp 24038 24419 27011
intro 27012
dne 27013
mp 23965 4850 27014
intro 27015
gen 27016
mp 23886 4850 27017
intro 27018
dne 27019
mp 23964 4850 27020
intro 27021
gen 27022
mp 23889 23963 27023
intro 27024
dne 27025
intro 27026
mp 23605 4850 4850
intro 27028
intro 27029
mp 23607 4850 27030
intro 27031
dne 27032
mp 23605 27027 27033
intro 27034
mp 23604 4850 4850
intro 27036
intro 27037
mp 23607 4850 27038
intro 27039
dne 27040
mp 23604 27035 27041
intro 27042
mp 23608 4850 4850
intro 27044
intro 27045
mp 23610 4850 27046
intro 27047
dne 27048
mp 23608 27043 27049
intro 27050
mp 23589 4850 4850
intro 27052
intro 27053
mp 23610 4850 27054
intro 27055
dne 27056
mp 23589 27051 27057
intro 27058
mp 23611 27059 4850
mp 23865 4850 27060
intro 27061
gen 27062
mp 23613 4850 27063
intro 27064
dne 27065
mp 23864 4850 27066
intro 27067
gen 27068
mp 23616 23863 27069
intro 27070
dne 27071
mp 14941 4850 27072
intro 27073
gen 27074
mp 23558 23575 27075
intro 27076
dne 27077
intro 27078
= 7 5222
imp 27080 89
all 27081
imp 27082 89
spec 282 1 4850
spec 281 753 27084
= 5223 5222
imp 27086 89
all 27087
imp 27088 89
= 5257 3274
imp 27090 89
all 27091
imp 27092 89
* 3274 394
s 27094
= 7 27095
imp 27096 89
all 27097
imp 27098 89
* 1 27095
+ 27100 5
= 542 27101
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 27099 27106
imp 27107 89
imp 27108 23304
imp 27093 27109
imp 558 3295
imp 13092 27111
all 27112
spec 27113 753 4850
spec 27110 1 27114
spec 107 3174 4850
mp 27089 27115 27116
mp 23540 27117 4850
mp 27083 27085 27118
mp 23556 27079 27119
mp 37 4850 27120
intro 27121
gen 27122
mp 23542 23552 27123
intro 27124
dne 27125
intro 27126
mp 23317 4850 4850
intro 27128
intro 27129
mp 23319 4850 27130
intro 27131
dne 27132
mp 23317 27127 27133
intro 27134
mp 23308 4850 4850
intro 27136
intro 27137
mp 23319 4850 27138
intro 27139
dne 27140
mp 23308 27135 27141
intro 27142
mp 23320 27143 4850
intro 27144
intro 27145
intro 27146
intro 27147
gen 27148
gen 27149
gen 27150
gen 27151
gen 27152
gen 27153
gen 27154
gen 27155
intro 27156
gen 27157
mp 23364 23525 27158
mp 3568 23300 27159
intro 27160
imp 23760 89
all 27162
imp 5701 89
all 27164
imp 27165 89
= 3385 348
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
imp 337 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
all 27176
spec 365 2190 4850
spec 27177 753 27178
spec 27166 17 27179
imp 23026 89
all 27181
imp 3422 89
all 27183
imp 27184 89
= 3302 348
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 337 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
all 27195
spec 365 753 4850
spec 27196 720 27197
spec 27185 17 27198
= 695 22224
imp 27200 89
all 27201
imp 27202 89
+ 22229 127
= 4479 27204
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 27203 27209
imp 27210 89
imp 9487 119
imp 26281 27212
* 591 4484
s 27214
= 184 27215
imp 27216 89
all 27217
imp 27218 89
* 1 27215
+ 27220 17
= 6155 27221
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
imp 27219 27226
imp 27227 89
= 7 27215
imp 27229 89
all 27230
imp 27231 89
+ 27220 5
= 6155 27233
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 27232 27238
imp 27239 89
imp 27240 119
imp 27228 27241
all 27242
spec 26810 5 26831
spec 27243 1 27244
spec 27213 17 27245
= 820 720
imp 27247 89
all 27248
imp 27249 89
= 17 142
imp 23118 27251
= 2658 394
imp 27253 89
all 27254
imp 27255 89
= 17 591
imp 27256 27257
imp 27258 89
imp 27252 27259
imp 27260 89
imp 23045 9487
imp 27261 27262
imp 27250 27263
= 1878 753
imp 27265 89
all 27266
imp 27267 89
= 1878 720
imp 27269 89
all 27270
imp 27271 89
= 5 394
imp 27272 27273
= 2830 542
imp 27275 89
all 27276
imp 27277 89
= 5 593
imp 27278 27279
imp 27280 89
imp 27274 27281
imp 27282 89
imp 23152 12996
imp 27283 27284
imp 27268 27285
all 27286
imp 6981 24503
imp 23878 27288
imp 21551 27289
all 27290
all 27291
spec 27292 127 4850
spec 27287 5 27293
spec 27264 1 27294
mp 2758 27295 4850
mp 2985 27296 4850
mp 23026 27297 4850
mp 22237 27246 27298
* 593 3385
s 27300
= 695 27301
imp 27302 89
all 27303
imp 27304 89
* 1 27301
+ 27306 127
= 3392 27307
imp 27308 89
all 27309
imp 27310 89
imp 27311 89
imp 27305 27312
imp 27313 89
* 593 3263
s 27315
= 184 27316
imp 27317 89
all 27318
imp 27319 89
* 1 27316
+ 27321 17
= 3302 27322
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
imp 27320 27327
imp 27328 89
= 820 873
imp 27330 89
all 27331
imp 27332 89
= 1878 3931
imp 27334 89
all 27335
imp 27336 89
* 1877 3302
s 27338
= 695 27339
imp 27340 89
all 27341
imp 27342 89
* 1 27339
+ 27344 127
= 3385 27345
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
imp 27343 27350
imp 27351 89
* 1877 3392
s 27353
= 7 27354
imp 27355 89
all 27356
imp 27357 89
* 1 27354
+ 27359 5
= 4432 27360
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
imp 27358 27365
imp 27366 89
imp 27367 9487
imp 27352 27368
imp 27337 27369
= 874 3174
imp 27371 89
all 27372
imp 27373 89
* 873 3385
s 27375
= 184 27376
imp 27377 89
all 27378
imp 27379 89
* 1 27376
+ 27381 17
= 3392 27382
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
imp 27380 27387
imp 27388 89
* 873 4432
s 27390
= 7 27391
imp 27392 89
all 27393
imp 27394 89
* 1 27391
+ 27396 5
= 4479 27397
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27395 27402
imp 27403 89
imp 27404 12996
imp 27389 27405
imp 27374 27406
all 27407
= 695 5222
imp 27409 89
all 27410
imp 27411 89
imp 27412 26190
all 27413
all 27414
spec 27415 142 4850
spec 27408 5 27416
spec 27370 17 27417
imp 17569 1882
imp 27272 27419
spec 14724 542 14725
spec 27420 1877 27421
mp 23118 27422 4850
mp 17565 27423 17583
mp 27333 27418 27424
mp 27329 27425 4850
mp 27314 27426 4850
mp 27211 27299 27427
subst 23045 1 17 27428 4850
mp 23183 4850 27429
intro 27430
gen 27431
mp 27182 27199 27432
intro 27433
dne 27434
intro 27435
= 127 127
imp 2976 27437
= 127 313
imp 2981 27439
imp 27440 89
imp 27438 27441
imp 27442 89
= 592 23091
imp 27444 89
all 27445
imp 27446 89
+ 23096 142
= 753 27448
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
imp 27447 27453
imp 27454 89
= 142 142
imp 23118 27456
= 142 591
imp 27256 27458
imp 27459 89
imp 27457 27460
imp 27461 89
= 7 27316
imp 27463 89
all 27464
imp 27465 89
+ 27321 5
= 3302 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27466 27472
imp 27473 89
imp 2976 920
imp 2981 22740
imp 27476 89
imp 27475 27477
imp 27478 89
imp 27474 27479
imp 27462 27480
imp 27455 27481
imp 23118 27482
* 1877 753
s 27484
= 820 27485
imp 27486 89
all 27487
imp 27488 89
* 1 27485
+ 27490 394
= 2190 27491
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
imp 27489 27496
imp 27497 89
imp 23118 1447
imp 27256 22943
imp 27500 89
imp 27499 27501
imp 27502 89
imp 21566 27503
imp 27283 27504
imp 27498 27505
imp 27272 27506
all 27507
= 874 753
imp 27509 89
all 27510
imp 27511 89
* 873 2190
s 27513
= 695 27514
imp 27515 89
all 27516
imp 27517 89
* 1 27514
+ 27519 127
= 2548 27520
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
imp 27518 27525
imp 27526 89
= 5 542
imp 27512 27528
= 2801 549
imp 27530 89
all 27531
imp 27532 89
= 5 1877
imp 27533 27534
imp 27535 89
imp 27529 27536
imp 27537 89
imp 3401 2838
imp 27538 27539
imp 27527 27540
imp 27512 27541
all 27542
all 27543
= 592 2190
imp 27545 89
all 27546
imp 27547 89
= 695 23747
imp 27549 89
all 27550
imp 27551 89
+ 23752 127
= 3263 27553
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
imp 27552 27558
imp 27559 89
imp 27548 1676
= 5285 142
imp 27562 89
all 27563
imp 27564 89
imp 27565 2764
imp 27566 89
imp 27561 27567
imp 27568 89
imp 4713 940
imp 23874 2622
imp 27571 89
imp 27570 27572
imp 27573 89
imp 9837 27574
imp 27569 27575
imp 27560 27576
imp 27548 27577
all 27578
all 27579
all 27580
spec 27581 127 4850
spec 27544 17 27582
spec 27508 127 27583
spec 27483 1 27584
mp 2976 27585 4850
mp 3262 27586 4850
refl 127
law 27588
intro 27589
mp 27438 4850 27590
= 592 142
imp 27592 89
all 27593
imp 27594 89
spec 196 127 4850
= 2658 5
imp 27597 89
all 27598
imp 27599 89
imp 27600 824
imp 23118 27601
= 1878 17
imp 27603 89
all 27604
imp 27605 89
imp 123 1882
imp 27606 27607
all 27608
spec 140 313 4850
spec 27609 394 27610
spec 27602 127 27611
mp 2976 27612 4850
mp 2981 27613 4850
mp 27595 27596 27614
intro 27615
dne 27616
intro 27617
mp 27440 27591 27618
intro 27619
mp 27443 27587 27620
mp 23760 27621 4850
mp 2626 27436 27622
mp 3605 4850 27623
intro 27624
gen 27625
mp 27163 27180 27626
intro 27627
dne 27628
intro 27629
imp 23070 1468
imp 2976 27631
imp 762 799
imp 2382 27633
all 27634
spec 27635 17 4850
spec 27632 5 27636
mp 1179 27637 4850
mp 3478 27638 4850
mp 541 27630 27639
intro 27640
intro 27641
intro 27642
gen 27643
gen 27644
gen 27645
intro 27646
mp 3441 4850 4850
intro 27648
intro 27649
mp 3443 4850 27650
intro 27651
dne 27652
mp 3441 27647 27653
intro 27654
mp 3434 4850 4850
intro 27656
intro 27657
mp 3443 4850 27658
intro 27659
dne 27660
mp 3434 27655 27661
intro 27662
mp 3444 27663 4850
intro 27664
intro 27665
intro 27666
intro 27667
gen 27668
gen 27669
gen 27670
gen 27671
gen 27672
gen 27673
gen 27674
gen 27675
gen 27676
gen 27677
gen 27678
gen 27679
mp 3500 27161 27680
intro 27681
= 143 3174
imp 27683 89
all 27684
imp 27685 89
imp 23312 3269
all 27687
all 27688
all 27689
s 3275
* 27691 5
s 27692
= 592 27693
imp 27694 89
all 27695
imp 27696 89
* 1 27693
+ 27698 142
= 17 27699
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
imp 27697 27704
imp 27705 89
= 7 9393
imp 27707 89
all 27708
imp 27709 89
imp 27710 3322
all 27711
imp 27712 89
imp 27706 27713
imp 27714 89
imp 27715 89
imp 2005 27716
imp 27717 89
imp 27718 89
all 27719
imp 27720 89
imp 27721 89
all 27722
imp 27723 89
imp 23350 3370
imp 27724 27725
imp 27690 27726
imp 3262 27727
imp 27686 27728
all 27729
all 27730
all 27731
all 27732
all 27733
all 27734
all 27735
all 27736
imp 3383 27737
all 27738
= 143 0
imp 27740 89
all 27741
imp 27742 89
imp 20445 3269
all 27744
all 27745
all 27746
* 959 5
s 27748
= 592 27749
imp 27750 89
all 27751
imp 27752 89
* 1 27749
+ 27754 142
= 17 27755
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
imp 27753 27760
imp 27761 89
= 7 51
imp 27763 89
all 27764
imp 27765 89
imp 27766 3322
all 27767
imp 27768 89
imp 27762 27769
imp 27770 89
imp 27771 89
imp 2005 27772
imp 27773 89
imp 27774 89
all 27775
imp 27776 89
imp 27777 89
all 27778
imp 27779 89
imp 23405 3370
imp 27780 27781
imp 27747 27782
imp 3262 27783
imp 27743 27784
all 27785
all 27786
all 27787
all 27788
all 27789
all 27790
all 27791
all 27792
ind 3383
imp 2108 7177
all 27795
imp 27796 89
imp 8717 27797
imp 27798 89
imp 27799 89
imp 2005 27800
imp 27801 89
imp 27802 89
all 27803
imp 27804 89
imp 27805 89
all 27806
imp 27807 89
* 51 753
s 27809
= 7 27810
imp 27811 89
all 27812
imp 27813 89
* 1 27810
+ 27815 5
= 2190 27816
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
imp 27814 27821
imp 27822 89
= 127 59
imp 27824 89
imp 27823 27825
imp 27826 89
imp 27827 89
imp 27808 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 27833 89
all 27834
= 695 27749
imp 27836 89
all 27837
imp 27838 89
+ 27754 127
= 17 27840
imp 27841 89
all 27842
imp 27843 89
imp 27844 89
imp 27839 27845
imp 27846 89
imp 27766 6992
all 27848
imp 27849 89
imp 27847 27850
imp 27851 89
imp 27852 89
imp 2005 27853
imp 27854 89
imp 27855 89
all 27856
imp 27857 89
imp 27858 89
all 27859
imp 27860 89
imp 2108 21758
all 27862
imp 27863 89
imp 8717 27864
imp 27865 89
imp 27866 89
imp 2005 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
imp 27872 89
all 27873
imp 27874 89
* 51 2190
s 27876
= 7 27877
imp 27878 89
all 27879
imp 27880 89
* 1 27877
+ 27882 5
= 2548 27883
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
imp 27881 27888
imp 27889 89
imp 27890 2599
imp 27891 89
imp 27892 89
imp 27875 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 27861 27901
spec 23773 0 23860
spec 27902 5 27903
mp 27780 27904 4850
= 17 163
= 127 161
= 1 4303
subst 1447 127 59 4850 27589
= 64 4303
imp 2340 27864
imp 27911 89
imp 27912 89
imp 2005 27913
imp 27914 89
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
all 27919
imp 27920 89
imp 27921 965
imp 24351 2141
imp 27923 89
imp 27924 89
imp 499 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
imp 2108 27933
all 27934
imp 27935 89
imp 2340 27936
imp 27937 89
imp 27938 89
imp 2005 27939
imp 27940 89
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 27947 965
all 27948
spec 2507 753 4850
spec 27949 720 27950
spec 27922 5 27951
mp 27808 27952 4850
subst 940 5 51 27953 8807
= 1991 1053
imp 8897 8822
imp 27956 89
imp 27957 89
imp 2005 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
spec 23473 17 23509
mp 27966 27967 4850
subst 920 17 51 27968 9049
= 55 14506
= 820 27810
imp 27971 89
all 27972
imp 27973 89
+ 27815 394
= 2190 27975
imp 27976 89
all 27977
imp 27978 89
imp 27979 89
imp 27974 27980
imp 27981 89
= 184 27877
imp 27983 89
all 27984
imp 27985 89
+ 27882 17
= 2548 27987
imp 27988 89
all 27989
imp 27990 89
imp 27991 89
imp 27986 27992
imp 27993 89
imp 27890 119
imp 27994 27995
* 51 2548
s 27997
= 184 27998
imp 27999 89
all 28000
imp 28001 89
* 1 27998
+ 28003 17
= 3263 28004
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
imp 28002 28009
imp 28010 89
= 7 27998
imp 28012 89
all 28013
imp 28014 89
+ 28003 5
= 3263 28016
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
imp 28015 28021
imp 28022 89
imp 28023 119
imp 28011 28024
all 28025
imp 3311 119
imp 21522 28027
all 28028
all 28029
= 3385 492
imp 28031 89
all 28032
imp 28033 89
imp 28034 89
imp 490 28035
imp 28036 89
= 3385 647
imp 28038 89
all 28039
imp 28040 89
imp 28041 89
imp 646 28042
imp 28043 89
imp 28044 119
imp 28037 28045
all 28046
all 28047
all 28048
spec 660 753 4850
spec 28049 720 28050
spec 28030 0 28051
spec 28026 1 28052
spec 27996 142 28053
mp 27823 28054 4850
* 6 2190
s 28056
= 1878 28057
imp 28058 89
all 28059
imp 28060 89
* 1 28057
+ 28062 542
= 2548 28063
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
imp 28061 28068
imp 28069 89
subst 28070 394 0 4850 4850
mp 27982 28055 28071
subst 967 1 142 28072 5788
* 51 394
= 28074 1
= 1 14506
spec 53 142 4850
refl 14106
law 28078
subst 28076 14106 142 28077 28079
spec 56 142 4850
subst 28075 142 14106 28080 28081
subst 27970 142 1 28073 28082
subst 27955 51 17 27969 28083
subst 27910 51 5 27954 28084
subst 27908 59 127 27909 28085
intro 28086
mp 27824 4850 4850
intro 28088
intro 28089
mp 27826 4850 28090
intro 28091
dne 28092
mp 27824 28087 28093
intro 28094
mp 27823 4850 4850
intro 28096
intro 28097
mp 27826 4850 28098
intro 28099
dne 28100
mp 27823 28095 28101
intro 28102
mp 27827 4850 4850
intro 28104
intro 28105
mp 27829 4850 28106
intro 28107
dne 28108
mp 27827 28103 28109
intro 28110
mp 27808 4850 4850
intro 28112
intro 28113
mp 27829 4850 28114
intro 28115
dne 28116
mp 27808 28111 28117
intro 28118
mp 27830 28119 4850
mp 27907 4850 28120
intro 28121
gen 28122
mp 27832 4850 28123
intro 28124
dne 28125
mp 27906 4850 28126
intro 28127
gen 28128
mp 27835 27905 28129
intro 28130
dne 28131
intro 28132
imp 817 14969
imp 22919 28134
spec 229 127 4850
spec 28135 0 28136
mp 27743 28137 4850
mp 15101 28138 15108
mp 1233 28133 28139
intro 28140
intro 28141
intro 28142
intro 28143
intro 28144
gen 28145
gen 28146
gen 28147
gen 28148
gen 28149
gen 28150
gen 28151
gen 28152
mp 27793 27794 28153
= 127 3931
imp 28155 89
= 592 9455
imp 28157 89
all 28158
imp 28159 89
+ 9460 142
= 17 28161
imp 28162 89
all 28163
imp 28164 89
imp 28165 89
imp 28160 28166
imp 28167 89
imp 9472 7177
all 28169
imp 28170 89
imp 28168 28171
imp 28172 89
imp 28173 89
imp 2005 28174
imp 28175 89
imp 28176 89
all 28177
imp 28178 89
imp 28179 89
all 28180
imp 28181 89
* 3275 753
s 28183
= 7 28184
imp 28185 89
all 28186
imp 28187 89
* 1 28184
+ 28189 5
= 2190 28190
imp 28191 89
all 28192
imp 28193 89
imp 28194 89
imp 28188 28195
imp 28196 89
imp 28197 27825
imp 28198 89
imp 28199 89
imp 28182 28200
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
all 28206
s 9393
* 28208 5
s 28209
= 695 28210
imp 28211 89
all 28212
imp 28213 89
* 1 28210
+ 28215 127
= 17 28216
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
imp 28214 28221
imp 28222 89
= 7 9453
imp 28224 89
all 28225
imp 28226 89
imp 28227 6992
all 28228
imp 28229 89
imp 28223 28230
imp 28231 89
imp 28232 89
imp 2005 28233
imp 28234 89
imp 28235 89
all 28236
imp 28237 89
imp 28238 89
all 28239
imp 28240 89
= 592 23645
imp 28242 89
all 28243
imp 28244 89
+ 23650 142
= 17 28246
imp 28247 89
all 28248
imp 28249 89
imp 28250 89
imp 28245 28251
imp 28252 89
imp 23662 21758
all 28254
imp 28255 89
imp 28253 28256
imp 28257 89
imp 28258 89
imp 2005 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
* 9393 2190
s 28268
= 7 28269
imp 28270 89
all 28271
imp 28272 89
* 1 28269
+ 28274 5
= 2548 28275
imp 28276 89
all 28277
imp 28278 89
imp 28279 89
imp 28273 28280
imp 28281 89
imp 28282 2599
imp 28283 89
imp 28284 89
imp 28267 28285
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28241 28293
spec 23773 3931 23860
spec 28294 5 28295
mp 27724 28296 4850
= 142 4303
= 394 9257
= 1 9303
refl 394
law 28301
subst 1781 394 378 4850 28302
= 1180 800
subst 1397 142 59 4850 8793
* 549 69
= 4072 28306
= 1878 9902
imp 28308 89
all 28309
imp 28310 89
+ 9907 542
= 17 28312
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
imp 28311 28317
imp 28318 89
= 7 4507
imp 28320 89
all 28321
imp 28322 89
imp 28323 9438
all 28324
imp 28325 89
imp 28319 28326
imp 28327 89
imp 28328 89
imp 2005 28329
imp 28330 89
imp 28331 89
all 28332
imp 28333 89
imp 28334 89
all 28335
imp 28336 89
imp 21642 1234
= 5289 127
imp 28339 89
all 28340
imp 28341 89
imp 28342 2718
imp 28343 89
imp 28338 28344
imp 28345 89
imp 28346 3461
imp 21992 28347
all 28348
all 28349
all 28350
* 3931 2548
s 28352
= 874 28353
imp 28354 89
all 28355
imp 28356 89
* 1 28353
+ 28358 549
= 3263 28359
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
imp 28357 28364
imp 28365 89
= 2830 3302
imp 28367 89
all 28368
imp 28369 89
= 2801 3385
imp 28371 89
all 28372
imp 28373 89
* 3174 3263
s 28375
= 3932 28376
imp 28377 89
all 28378
imp 28379 89
* 1 28376
+ 28381 720
= 3302 28382
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
imp 28380 28387
imp 28388 89
= 695 4479
imp 28390 89
all 28391
imp 28392 89
imp 6981 9837
imp 24488 28394
imp 28393 28395
all 28396
all 28397
all 28398
= 874 9991
imp 28400 89
all 28401
imp 28402 89
+ 9996 549
= 17 28404
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
imp 28403 28409
imp 28410 89
imp 24042 9498
all 28412
imp 28413 89
imp 28411 28414
imp 28415 89
imp 28416 89
imp 2005 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 6734 23679
imp 28426 89
imp 28427 89
imp 2005 28428
imp 28429 89
imp 28430 89
all 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
= 142 800
imp 28436 28437
imp 28425 28438
imp 28399 28439
imp 28389 28440
imp 28374 28441
= 5285 3392
imp 28443 89
all 28444
imp 28445 89
* 5222 3302
s 28447
= 4182 28448
imp 28449 89
all 28450
imp 28451 89
* 1 28448
+ 28453 753
= 3385 28454
imp 28455 89
all 28456
imp 28457 89
imp 28458 89
imp 28452 28459
imp 28460 89
imp 7166 22237
imp 24556 28462
imp 23869 28463
all 28464
all 28465
all 28466
= 592 10044
imp 28468 89
all 28469
imp 28470 89
+ 10049 142
= 17 28472
imp 28473 89
all 28474
imp 28475 89
imp 28476 89
imp 28471 28477
imp 28478 89
imp 24100 9351
all 28480
imp 28481 89
imp 28479 28482
imp 28483 89
imp 28484 89
imp 2005 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
imp 4492 9438
all 28494
imp 28495 89
imp 6966 28496
imp 28497 89
imp 28498 89
imp 2005 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
imp 28504 89
all 28505
imp 28506 89
= 5 1858
imp 28507 28508
imp 28493 28509
imp 28467 28510
imp 28461 28511
imp 28446 28512
all 28513
= 5289 4432
imp 28515 89
all 28516
imp 28517 89
* 3274 3385
s 28519
= 695 28520
imp 28521 89
all 28522
imp 28523 89
* 1 28520
+ 28525 127
= 3392 28526
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
imp 28524 28531
imp 28532 89
= 695 6155
imp 28534 89
all 28535
imp 28536 89
imp 21747 23913
imp 24678 28538
imp 28537 28539
all 28540
all 28541
all 28542
s 6374
* 28544 5
s 28545
= 592 28546
imp 28547 89
all 28548
imp 28549 89
* 1 28546
+ 28551 142
= 17 28552
imp 28553 89
all 28554
imp 28555 89
imp 28556 89
imp 28550 28557
imp 28558 89
imp 24193 9538
all 28560
imp 28561 89
imp 28559 28562
imp 28563 89
imp 28564 89
imp 2005 28565
imp 28566 89
imp 28567 89
all 28568
imp 28569 89
imp 28570 89
all 28571
imp 28572 89
imp 6163 9498
all 28574
imp 28575 89
imp 12063 28576
imp 28577 89
imp 28578 89
imp 2005 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
all 28585
imp 28586 89
imp 28587 3370
imp 28573 28588
imp 28543 28589
imp 28533 28590
imp 28518 28591
all 28592
all 28593
= 143 4479
imp 28595 89
all 28596
imp 28597 89
= 695 9635
imp 28599 89
all 28600
imp 28601 89
+ 9640 127
= 4432 28603
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
imp 28602 28608
imp 28609 89
imp 9427 12996
imp 2738 28611
imp 23973 28612
all 28613
all 28614
all 28615
s 6619
* 28617 5
s 28618
= 592 28619
imp 28620 89
all 28621
imp 28622 89
* 1 28619
+ 28624 142
= 17 28625
imp 28626 89
all 28627
imp 28628 89
imp 28629 89
imp 28623 28630
imp 28631 89
= 7 6851
imp 28633 89
all 28634
imp 28635 89
imp 28636 9619
all 28637
imp 28638 89
imp 28632 28639
imp 28640 89
imp 28641 89
imp 2005 28642
imp 28643 89
imp 28644 89
all 28645
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 6359 9351
all 28651
imp 28652 89
imp 12291 28653
imp 28654 89
imp 28655 89
imp 2005 28656
imp 28657 89
imp 28658 89
all 28659
imp 28660 89
imp 28661 89
all 28662
imp 28663 89
imp 28664 3370
imp 28650 28665
imp 28616 28666
imp 28610 28667
imp 28598 28668
all 28669
all 28670
all 28671
= 143 4484
imp 28673 89
all 28674
imp 28675 89
* 591 4432
s 28677
= 695 28678
imp 28679 89
all 28680
imp 28681 89
* 1 28678
+ 28683 127
= 4479 28684
imp 28685 89
all 28686
imp 28687 89
imp 28688 89
imp 28682 28689
imp 28690 89
= 4484 2275
imp 28692 89
all 28693
imp 28694 89
imp 28695 89
imp 2273 28696
imp 28697 89
imp 28698 24503
imp 2738 28699
imp 24124 28700
all 28701
all 28702
all 28703
= 592 24452
imp 28705 89
all 28706
imp 28707 89
+ 24457 142
= 17 28709
imp 28710 89
all 28711
imp 28712 89
imp 28713 89
imp 28708 28714
imp 28715 89
imp 28716 24472
imp 28717 89
imp 28718 89
imp 2005 28719
imp 28720 89
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
= 6351 2550
imp 28728 89
all 28729
imp 28730 89
imp 28731 89
imp 2547 28732
imp 28733 89
imp 28734 2141
imp 28735 89
imp 28736 89
imp 499 28737
imp 28738 89
imp 28739 89
all 28740
imp 28741 89
imp 28742 89
all 28743
imp 28744 89
imp 6604 28745
all 28746
imp 28747 89
imp 12534 28748
imp 28749 89
imp 28750 89
imp 2005 28751
imp 28752 89
imp 28753 89
all 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
imp 28759 3370
imp 28727 28760
imp 28704 28761
imp 28691 28762
imp 28676 28763
all 28764
all 28765
all 28766
all 28767
= 143 6155
imp 28769 89
all 28770
imp 28771 89
* 591 4479
s 28773
= 695 28774
imp 28775 89
all 28776
imp 28777 89
* 1 28774
+ 28779 127
= 4484 28780
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
imp 28778 28785
imp 28786 89
imp 2738 24572
imp 24221 28788
all 28789
all 28790
all 28791
= 592 24580
imp 28793 89
all 28794
imp 28795 89
+ 24585 142
= 17 28797
imp 28798 89
all 28799
imp 28800 89
imp 28801 89
imp 28796 28802
imp 28803 89
imp 28804 24600
imp 28805 89
imp 28806 89
imp 2005 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
imp 28812 89
all 28813
imp 28814 89
imp 24640 3370
imp 28815 28816
imp 28792 28817
imp 28787 28818
imp 28772 28819
all 28820
all 28821
all 28822
all 28823
all 28824
= 143 6351
imp 28826 89
all 28827
imp 28828 89
= 6155 3255
imp 28830 89
all 28831
imp 28832 89
imp 28833 89
imp 3253 28834
imp 28835 89
= 6828 2817
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 2815 28841
imp 28842 89
imp 2282 28843
imp 2738 28844
imp 24669 28845
all 28846
all 28847
all 28848
= 7364 3304
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
imp 3301 28854
imp 28855 89
imp 28856 2141
imp 28857 89
imp 28858 89
imp 499 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 24719 28867
all 28868
imp 28869 89
imp 24715 28870
imp 28871 89
imp 28872 89
imp 2005 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 7073 2568
all 28882
imp 28883 89
imp 24748 28884
imp 28885 89
imp 28886 89
imp 2005 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
imp 28895 3370
imp 28881 28896
imp 28849 28897
imp 28836 28898
imp 28829 28899
all 28900
all 28901
all 28902
all 28903
all 28904
all 28905
= 143 6596
imp 28907 89
all 28908
imp 28909 89
imp 24792 3269
all 28911
all 28912
all 28913
imp 24842 3322
all 28915
imp 28916 89
imp 24838 28917
imp 28918 89
imp 28919 89
imp 2005 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
imp 28925 89
all 28926
imp 28927 89
imp 7372 2568
all 28929
imp 28930 89
imp 24871 28931
imp 28932 89
imp 28933 89
imp 2005 28934
imp 28935 89
imp 28936 89
all 28937
imp 28938 89
imp 28939 89
all 28940
imp 28941 89
imp 28942 3370
imp 28928 28943
imp 28914 28944
imp 3262 28945
imp 28910 28946
all 28947
all 28948
all 28949
all 28950
all 28951
all 28952
all 28953
spec 28954 2548 4850
spec 28906 2190 28955
spec 28825 753 28956
spec 28768 720 28957
spec 28672 549 28958
spec 28594 542 28959
spec 28514 127 28960
spec 28442 5 28961
= 3932 5193
imp 28963 89
all 28964
imp 28965 89
= 4182 6
imp 28967 89
all 28968
imp 28969 89
= 2801 5
imp 28971 89
all 28972
imp 28973 89
imp 28970 28974
spec 282 549 4850
spec 28975 3263 28976
= 549 3291
imp 28978 89
= 2830 5193
imp 28980 89
all 28981
imp 28982 89
imp 26777 89
imp 28984 4186
imp 28974 28985
spec 225 549 4850
spec 28986 3291 28987
mp 28983 28988 4850
mp 28978 4850 4850
intro 28990
mp 28979 28989 28991
mp 28966 28977 28992
mp 28370 28962 28993
mp 28366 28994 4850
= 695 4507
imp 28996 89
all 28997
imp 28998 89
= 592 6178
imp 29000 89
all 29001
imp 29002 89
= 592 3263
imp 29004 89
all 29005
imp 29006 89
imp 29007 2899
= 6102 142
imp 29009 89
all 29010
imp 29011 89
= 17 313
imp 29012 29013
imp 29014 89
imp 29008 29015
imp 29016 89
= 7 24231
imp 29018 89
all 29019
imp 29020 89
+ 24236 5
= 3385 29022
imp 29023 89
all 29024
imp 29025 89
imp 29026 89
imp 29021 29027
imp 29028 89
imp 29029 21747
imp 29017 29030
imp 29003 29031
= 820 6374
imp 29033 89
all 29034
imp 29035 89
= 820 3302
imp 29037 89
all 29038
imp 29039 89
imp 29040 15085
= 6291 394
imp 29042 89
all 29043
imp 29044 89
= 5 591
imp 29045 29046
imp 29047 89
imp 29041 29048
imp 29049 89
= 7 27301
imp 29051 89
all 29052
imp 29053 89
+ 27306 5
= 3392 29055
imp 29056 89
all 29057
imp 29058 89
imp 29059 89
imp 29054 29060
imp 29061 89
imp 29062 22237
imp 29050 29063
imp 29036 29064
all 29065
imp 24108 28539
all 29067
all 29068
spec 29069 17 4850
spec 29066 5 29070
spec 29032 1 29071
= 11932 4507
imp 29073 89
all 29074
imp 29075 89
= 592 4479
imp 29077 89
all 29078
imp 29079 89
= 12121 5
imp 29081 89
all 29082
imp 29083 89
imp 29084 1487
imp 29080 29085
imp 123 824
imp 14711 29087
all 29088
spec 140 183 4850
spec 29089 3392 29090
spec 29086 5882 29091
mp 21992 29092 4850
spec 117 3392 4850
mp 29076 29093 29094
mp 28999 29072 29095
mp 28346 29096 4850
mp 3311 29097 4850
intro 29098
intro 29099
intro 29100
gen 29101
gen 29102
gen 29103
mp 28351 28995 29104
mp 28337 29105 4850
mp 23589 29106 4850
subst 1447 127 1599 29107 27589
* 11796 1
= 29109 28306
* 9453 2548
s 29111
= 7 29112
imp 29113 89
all 29114
imp 29115 89
* 1 29112
+ 29117 5
= 3263 29118
imp 29119 89
all 29120
imp 29121 89
imp 29122 89
imp 29116 29123
imp 29124 89
= 695 29112
imp 29126 89
all 29127
imp 29128 89
+ 29117 127
= 3263 29130
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
imp 29129 29135
imp 29136 89
* 23643 3263
s 29138
= 592 29139
imp 29140 89
all 29141
imp 29142 89
* 1 29139
+ 29144 142
= 3302 29145
imp 29146 89
all 29147
imp 29148 89
imp 29149 89
imp 29143 29150
imp 29151 89
= 7 29139
imp 29153 89
all 29154
imp 29155 89
+ 29144 5
= 3302 29157
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
imp 29156 29162
imp 29163 89
imp 29164 17310
imp 29152 29165
* 9900 3302
s 29167
= 184 29168
imp 29169 89
all 29170
imp 29171 89
* 1 29168
+ 29173 17
= 3385 29174
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
imp 29172 29179
imp 29180 89
= 7 29168
imp 29182 89
all 29183
imp 29184 89
+ 29173 5
= 3385 29186
imp 29187 89
all 29188
imp 29189 89
imp 29190 89
imp 29185 29191
imp 29192 89
imp 29193 119
imp 29181 29194
all 29195
imp 7166 119
imp 22153 29197
all 29198
all 29199
= 4432 492
imp 29201 89
all 29202
imp 29203 89
imp 29204 89
imp 490 29205
imp 29206 89
= 4432 647
imp 29208 89
all 29209
imp 29210 89
imp 29211 89
imp 646 29212
imp 29213 89
imp 29214 119
imp 29207 29215
all 29216
all 29217
all 29218
spec 660 2548 4850
spec 29219 2190 29220
spec 29200 3291 29221
spec 29196 17 29222
spec 29166 1 29223
mp 29137 29224 4850
= 6126 720
imp 29226 89
all 29227
imp 29228 89
= 3291 3263
imp 29229 29230
= 3291 3291
imp 28370 29232
imp 29233 89
imp 29231 29234
imp 29235 89
= 6126 5193
imp 29237 89
all 29238
imp 29239 89
= 6319 5443
imp 29241 89
all 29242
imp 29243 89
= 6319 753
imp 29245 89
all 29246
imp 29247 89
= 5193 3302
imp 29248 29249
= 5193 5193
imp 28374 29251
imp 29252 89
imp 29250 29253
imp 29254 89
imp 23705 29164
imp 29255 29256
imp 29244 29257
= 5883 5882
imp 29259 89
all 29260
imp 29261 89
= 5883 2190
imp 29263 89
all 29264
imp 29265 89
= 5 3385
imp 29266 29267
= 5 5443
imp 28446 29269
imp 29270 89
imp 29268 29271
imp 29272 89
* 5882 2548
s 29274
= 7 29275
imp 29276 89
all 29277
imp 29278 89
* 1 29275
+ 29280 5
= 3263 29281
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
imp 29279 29286
imp 29287 89
imp 29288 21566
imp 29273 29289
imp 29262 29290
all 29291
imp 28999 28347
all 29293
all 29294
spec 29295 3263 4850
spec 29292 3291 29296
spec 29258 1 29297
spec 107 3291 4850
mp 29240 29298 29299
= 6126 3302
imp 29301 89
all 29302
imp 29303 89
spec 196 3263 4850
imp 28974 7299
imp 29248 29306
= 5883 17
imp 29308 89
all 29309
imp 29310 89
imp 123 5887
imp 29311 29312
all 29313
spec 140 3291 4850
spec 29314 549 29315
spec 29307 3263 29316
mp 29229 29317 4850
mp 28370 29318 28993
mp 29304 29305 29319
intro 29320
dne 29321
intro 29322
mp 29231 4850 29323
refl 3291
law 29325
intro 29326
mp 29233 29324 29327
intro 29328
mp 29236 29300 29329
mp 23604 29330 4850
mp 29125 29225 29331
subst 920 17 1 29332 9049
* 11796 5
= 29334 1
* 1 3676
= 1 28306
= 28306 1
* 542 64
* 549 15553
= 29340 1
* 1 1599
* 5 11796
= 29343 59
refl 29342
law 29345
subst 29344 1599 3676 5793 29346
* 14512 5
* 3810 1
* 5 800
= 29349 29350
spec 85 542 10991
spec 29351 5 29352
* 1469 5
* 13819 17
= 29355 10954
spec 5791 1 5792
refl 29354
law 29358
subst 29356 1469 14512 29357 29359
= 1 29355
spec 11287 1 11288
spec 15467 5 29362
subst 29361 29354 29339 29363 29359
subst 29341 29354 29348 29360 29364
subst 29341 29348 29342 29353 29365
subst 29341 29342 29336 29347 29366
= 28306 800
= 70 10954
spec 66 5 4850
spec 29369 1 29370
refl 11006
law 29372
subst 29368 59 64 29371 29373
subst 29338 29339 29336 29367 29374
subst 29337 11006 29336 29375 29373
* 5396 5
= 29377 1
* 5 14512
* 17 3810
= 29380 1
* 64 542
* 15553 1
* 5 70
= 29383 29384
spec 85 5 10991
spec 29385 542 29386
* 59 542
* 69 549
= 29389 5790
refl 29388
law 29391
subst 29390 59 64 29371 29392
= 1 29389
spec 15558 1 15559
spec 84 542 29395
subst 29394 29388 29379 29396 29392
subst 29381 29388 29382 29393 29397
subst 29381 29382 29336 29387 29398
* 17 13819
= 29400 70
refl 15453
law 29402
subst 29401 1469 14512 29357 29403
* 17 800
= 15726 29405
spec 15558 542 15559
spec 29406 1 29407
subst 29378 15453 29379 29404 29408
subst 29378 29379 29336 29399 29409
= 29334 64
refl 11005
law 29412
subst 29411 1599 3676 5793 29413
subst 29335 15452 29336 29410 29414
subst 29335 29336 11006 29376 29415
subst 29110 1 17 29333 29416
subst 28307 1599 127 29108 29417
subst 28304 59 142 28305 29418
subst 28300 378 394 28303 29419
intro 29420
mp 23605 29421 27033
intro 29422
mp 23604 29423 27041
intro 29424
mp 23608 29425 27049
intro 29426
mp 23589 29427 27057
intro 29428
mp 23611 29429 4850
mp 28299 4850 29430
intro 29431
gen 29432
mp 23613 4850 29433
intro 29434
dne 29435
mp 28298 4850 29436
intro 29437
gen 29438
mp 23616 23863 29439
intro 29440
dne 29441
intro 29442
mp 28198 4850 28090
intro 29444
dne 29445
mp 27824 29443 29446
intro 29447
mp 28197 4850 4850
intro 29449
intro 29450
mp 28198 4850 29451
intro 29452
dne 29453
mp 28197 29448 29454
intro 29455
mp 28199 4850 4850
intro 29457
intro 29458
mp 28201 4850 29459
intro 29460
dne 29461
mp 28199 29456 29462
intro 29463
mp 28182 4850 4850
intro 29465
intro 29466
mp 28201 4850 29467
intro 29468
dne 29469
mp 28182 29464 29470
intro 29471
mp 28202 29472 4850
mp 27907 4850 29473
intro 29474
gen 29475
mp 28204 4850 29476
intro 29477
dne 29478
mp 27906 4850 29479
intro 29480
gen 29481
mp 28207 28297 29482
intro 29483
dne 29484
mp 3370 4850 29485
intro 29486
= 184 5193
imp 29488 89
all 29489
imp 29490 89
imp 3020 3422
imp 29491 29492
all 29493
all 29494
= 184 5443
imp 29496 89
all 29497
imp 29498 89
imp 2824 5701
imp 29499 29500
all 29501
all 29502
= 820 23645
imp 29504 89
all 29505
imp 29506 89
+ 23650 394
= 17 29508
imp 29509 89
all 29510
imp 29511 89
imp 29512 89
imp 29507 29513
imp 29514 89
imp 29515 28256
imp 29516 89
imp 29517 89
imp 2005 29518
imp 29519 89
imp 29520 89
all 29521
imp 29522 89
imp 29523 89
all 29524
imp 29525 89
imp 23676 1196
imp 29526 29527
imp 29503 29528
= 184 5882
imp 29530 89
all 29531
imp 29532 89
imp 3422 21566
imp 29533 29534
all 29535
all 29536
= 592 9902
imp 29538 89
all 29539
imp 29540 89
+ 9907 142
= 17 29542
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
imp 29541 29547
imp 29548 89
imp 29549 28326
imp 29550 89
imp 29551 89
imp 2005 29552
imp 29553 89
imp 29554 89
all 29555
imp 29556 89
imp 29557 89
all 29558
imp 29559 89
= 695 9902
imp 29561 89
all 29562
imp 29563 89
+ 9907 127
= 17 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
imp 29564 29570
imp 29571 89
imp 28323 7177
all 29573
imp 29574 89
imp 29572 29575
imp 29576 89
imp 29577 89
imp 2005 29578
imp 29579 89
imp 29580 89
all 29581
imp 29582 89
imp 29583 89
all 29584
imp 29585 89
imp 29586 119
imp 29560 29587
imp 29537 29588
all 29589
= 184 4507
imp 29591 89
all 29592
imp 29593 89
= 3302 3162
imp 29595 89
all 29596
imp 29597 89
imp 29598 89
imp 3160 29599
imp 29600 89
imp 29601 3401
imp 29594 29602
all 29603
all 29604
= 592 9991
imp 29606 89
all 29607
imp 29608 89
+ 9996 142
= 17 29610
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
imp 29609 29615
imp 29616 89
imp 29617 28414
imp 29618 89
imp 29619 89
imp 2005 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 24042 23791
all 29629
imp 29630 89
imp 10004 29631
imp 29632 89
imp 29633 89
imp 2005 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
imp 29642 119
imp 29628 29643
imp 29605 29644
all 29645
all 29646
imp 3169 9837
imp 9896 29648
all 29649
all 29650
imp 24100 2293
all 29652
imp 29653 89
imp 10057 29654
imp 29655 89
imp 29656 89
imp 2005 29657
imp 29658 89
imp 29659 89
all 29660
imp 29661 89
imp 29662 89
all 29663
imp 29664 89
imp 29665 119
imp 28493 29666
imp 29651 29667
all 29668
all 29669
all 29670
imp 3169 24358
imp 9985 29672
all 29673
all 29674
imp 24193 28745
all 29676
imp 29677 89
imp 28559 29678
imp 29679 89
imp 29680 89
imp 2005 29681
imp 29682 89
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
all 29687
imp 29688 89
= 695 28546
imp 29690 89
all 29691
imp 29692 89
+ 28551 127
= 17 29694
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
imp 29693 29699
imp 29700 89
imp 24193 2293
all 29702
imp 29703 89
imp 29701 29704
imp 29705 89
imp 29706 89
imp 2005 29707
imp 29708 89
imp 29709 89
all 29710
imp 29711 89
imp 29712 89
all 29713
imp 29714 89
imp 29715 119
imp 29689 29716
imp 29675 29717
all 29718
all 29719
all 29720
all 29721
imp 10038 3170
all 29723
all 29724
imp 28636 2568
all 29726
imp 29727 89
imp 28632 29728
imp 29729 89
imp 29730 89
imp 2005 29731
imp 29732 89
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
all 29737
imp 29738 89
= 695 28619
imp 29740 89
all 29741
imp 29742 89
+ 28624 127
= 17 29744
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
imp 29743 29749
imp 29750 89
imp 28636 2293
all 29752
imp 29753 89
imp 29751 29754
imp 29755 89
imp 29756 89
imp 2005 29757
imp 29758 89
imp 29759 89
all 29760
imp 29761 89
imp 29762 89
all 29763
imp 29764 89
imp 29765 119
imp 29739 29766
imp 29725 29767
all 29768
all 29769
all 29770
all 29771
all 29772
spec 3242 5222 4850
spec 29773 753 29774
spec 29722 720 29775
spec 29671 549 29776
spec 29647 542 29777
spec 29590 5 29778
spec 29529 17 29779
= 5 5
imp 3075 29781
= 2830 17
imp 29783 89
all 29784
imp 29785 89
= 5 6
imp 29786 29787
imp 29788 89
imp 29782 29789
imp 29790 89
= 695 5443
imp 29792 89
all 29793
imp 29794 89
= 17 17
imp 4713 29796
= 17 183
imp 23874 29798
imp 29799 89
imp 29797 29800
imp 29801 89
imp 2557 3311
imp 29802 29803
imp 29795 29804
= 592 5882
imp 29806 89
all 29807
imp 29808 89
imp 23760 21566
imp 27569 29810
imp 29809 29811
all 29812
spec 29295 5 4850
spec 29813 5 29814
spec 29805 1 29815
mp 29491 29816 4850
intro 8807
mp 29782 4850 29818
imp 28974 2886
imp 4713 29820
spec 17578 549 17579
spec 29821 5 29822
subst 4787 549 3291 4850 10258
subst 2886 3291 549 29824 4850
mp 3075 29823 29825
mp 29786 29826 4850
mp 20436 20437 29827
intro 29828
dne 29829
intro 29830
mp 29788 29819 29831
intro 29832
mp 29791 29817 29833
mp 3020 29834 4850
intro 29835
intro 29836
gen 29837
gen 29838
mp 29495 29780 29839
mp 28182 29840 4850
mp 23642 29841 4850
subst 940 5 17 29842 8807
= 268 4303
= 820 28184
imp 29845 89
all 29846
imp 29847 89
+ 28189 394
= 2190 29849
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
imp 29848 29854
imp 29855 89
= 184 28269
imp 29857 89
all 29858
imp 29859 89
+ 28274 17
= 2548 29861
imp 29862 89
all 29863
imp 29864 89
imp 29865 89
imp 29860 29866
imp 29867 89
imp 28282 119
imp 29868 29869
= 184 29112
imp 29871 89
all 29872
imp 29873 89
+ 29117 17
= 3263 29875
imp 29876 89
all 29877
imp 29878 89
imp 29879 89
imp 29874 29880
imp 29881 89
imp 29125 119
imp 29882 29883
all 29884
spec 28030 5222 28051
spec 29885 1 29886
spec 29870 142 29887
mp 28197 29888 4850
subst 28070 394 5222 4850 4850
mp 29856 29889 29890
subst 967 1 142 29891 5788
refl 161
law 29893
subst 27908 161 1321 10973 29894
subst 29844 142 1 29892 29895
subst 27910 17 5 29843 29896
subst 27908 59 127 27909 29897
intro 29898
mp 27824 29899 29446
intro 29900
mp 28197 29901 29454
intro 29902
mp 28199 29903 29462
intro 29904
mp 28182 29905 29470
intro 29906
mp 28202 29907 4850
mp 27907 4850 29908
intro 29909
gen 29910
mp 28204 4850 29911
intro 29912
dne 29913
mp 27906 4850 29914
intro 29915
gen 29916
mp 28207 28297 29917
intro 29918
dne 29919
mp 3370 4850 29920
intro 29921
mp 28156 29487 29922
intro 29923
dne 29924
intro 29925
intro 29926
intro 29927
intro 29928
intro 29929
gen 29930
gen 29931
gen 29932
gen 29933
gen 29934
gen 29935
gen 29936
gen 29937
intro 29938
gen 29939
mp 27739 28154 29940
mp 3384 27682 29941
intro 29942
imp 15922 3170
all 29944
all 29945
= 592 13059
imp 29947 89
all 29948
imp 29949 89
+ 13064 142
= 17 29951
imp 29952 89
all 29953
imp 29954 89
imp 29955 89
imp 29950 29956
imp 29957 89
imp 27083 2568
all 29959
imp 29960 89
imp 29958 29961
imp 29962 89
imp 29963 89
imp 2005 29964
imp 29965 89
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
all 29970
imp 29971 89
imp 27083 2293
all 29973
imp 29974 89
imp 13072 29975
imp 29976 89
imp 29977 89
imp 2005 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29983 89
all 29984
imp 29985 89
imp 29986 119
imp 29972 29987
imp 29946 29988
all 29989
all 29990
all 29991
all 29992
all 29993
all 29994
imp 3242 29995
all 29996
imp 2009 3170
all 29998
all 29999
imp 8717 23394
imp 30001 89
imp 30002 89
imp 2005 30003
imp 30004 89
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
all 30009
imp 30010 89
imp 22420 119
imp 30011 30012
imp 30000 30013
all 30014
all 30015
all 30016
all 30017
all 30018
all 30019
ind 3242
spec 23419 5 23455
mp 30011 30022 4850
subst 1196 51 1 22478 30023
intro 30024
intro 30025
intro 30026
gen 30027
gen 30028
gen 30029
gen 30030
gen 30031
gen 30032
mp 30020 30021 30033
* 3174 549
s 30035
= 7 30036
imp 30037 89
all 30038
imp 30039 89
* 1 30036
+ 30041 5
= 720 30042
imp 30043 89
all 30044
imp 30045 89
imp 30046 89
imp 30040 30047
imp 30048 89
imp 30049 27825
imp 30050 89
imp 30051 89
imp 3555 30052
imp 30053 89
imp 30054 89
all 30055
imp 30056 89
imp 30057 89
all 30058
imp 23304 6504
all 30060
imp 30061 89
imp 13111 30062
imp 30063 89
imp 30064 89
imp 2005 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 4809 6992
all 30074
imp 30075 89
imp 5173 30076
imp 30077 89
imp 30078 89
imp 2005 30079
imp 30080 89
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
all 30085
imp 30086 89
* 5222 720
s 30088
= 7 30089
imp 30090 89
all 30091
imp 30092 89
* 1 30089
+ 30094 5
= 753 30095
imp 30096 89
all 30097
imp 30098 89
imp 30099 89
imp 30093 30100
imp 30101 89
imp 30102 2599
imp 30103 89
imp 30104 89
imp 30087 30105
imp 30106 89
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 30073 30113
imp 2512 3322
all 30115
imp 30116 89
imp 2366 30117
imp 30118 89
imp 30119 89
imp 2005 30120
imp 30121 89
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 799 7177
all 30129
imp 30130 89
imp 2541 30131
imp 30132 89
imp 30133 89
imp 2005 30134
imp 30135 89
imp 30136 89
all 30137
imp 30138 89
imp 30139 89
all 30140
imp 30141 89
* 591 753
s 30143
= 7 30144
imp 30145 89
all 30146
imp 30147 89
* 1 30144
+ 30149 5
= 2190 30150
imp 30151 89
all 30152
imp 30153 89
imp 30154 89
imp 30148 30155
imp 30156 89
imp 30157 2599
imp 30158 89
imp 30159 89
imp 30142 30160
imp 30161 89
imp 30162 89
all 30163
imp 30164 89
imp 30165 89
all 30166
imp 30167 89
imp 30128 30168
all 30169
imp 5743 2141
imp 30171 89
imp 30172 89
imp 499 30173
imp 30174 89
imp 30175 89
all 30176
imp 30177 89
imp 30178 89
all 30179
imp 30180 89
imp 2512 30181
all 30182
imp 30183 89
imp 2366 30184
imp 30185 89
imp 30186 89
imp 2005 30187
imp 30188 89
imp 30189 89
all 30190
imp 30191 89
imp 30192 89
all 30193
imp 30194 89
= 4432 2550
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
imp 2547 30200
imp 30201 89
imp 30202 2141
imp 30203 89
imp 30204 89
imp 499 30205
imp 30206 89
imp 30207 89
all 30208
imp 30209 89
imp 30210 89
all 30211
imp 30212 89
imp 799 30213
all 30214
imp 30215 89
imp 2541 30216
imp 30217 89
imp 30218 89
imp 2005 30219
imp 30220 89
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
all 30225
imp 30226 89
= 2548 2590
imp 30228 89
all 30229
imp 30230 89
imp 30231 89
imp 2588 30232
imp 30233 89
imp 30234 2599
imp 30235 89
imp 30236 89
imp 30227 30237
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
imp 30242 89
all 30243
imp 30244 89
imp 30195 30245
all 30246
all 30247
spec 2614 394 4850
spec 30248 142 30249
spec 30170 542 30250
spec 30114 5 30251
mp 29972 30252 4850
imp 5542 3322
all 30254
imp 30255 89
imp 5421 30256
imp 30257 89
imp 30258 89
imp 2005 30259
imp 30260 89
imp 30261 89
all 30262
imp 30263 89
imp 30264 89
all 30265
imp 30266 89
* 3274 549
s 30268
= 7 30269
imp 30270 89
all 30271
imp 30272 89
* 1 30269
+ 30274 5
= 720 30275
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
imp 30273 30280
imp 30281 89
imp 30282 23606
imp 30283 89
imp 30284 89
imp 30267 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
imp 30290 89
all 30291
= 820 3277
imp 30293 89
all 30294
imp 30295 89
+ 3282 394
= 17 30297
imp 30298 89
all 30299
imp 30300 89
imp 30301 89
imp 30296 30302
imp 30303 89
imp 30304 23339
imp 30305 89
imp 30306 89
imp 2005 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
= 695 9395
imp 30316 89
all 30317
imp 30318 89
+ 9400 127
= 17 30320
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
imp 30319 30325
imp 30326 89
imp 9412 6504
all 30328
imp 30329 89
imp 30327 30330
imp 30331 89
imp 30332 89
imp 2005 30333
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
all 30339
imp 30340 89
imp 6258 6992
all 30342
imp 30343 89
imp 5458 30344
imp 30345 89
imp 30346 89
imp 2005 30347
imp 30348 89
imp 30349 89
all 30350
imp 30351 89
imp 30352 89
all 30353
imp 30354 89
* 3291 720
s 30356
= 7 30357
imp 30358 89
all 30359
imp 30360 89
* 1 30357
+ 30362 5
= 753 30363
imp 30364 89
all 30365
imp 30366 89
imp 30367 89
imp 30361 30368
imp 30369 89
imp 30370 2599
imp 30371 89
imp 30372 89
imp 30355 30373
imp 30374 89
imp 30375 89
all 30376
imp 30377 89
imp 30378 89
all 30379
imp 30380 89
imp 30341 30381
spec 30170 720 30250
spec 30382 17 30383
mp 30315 30384 4850
= 1180 1
= 4072 69
= 1878 5195
imp 30388 89
all 30389
imp 30390 89
+ 5200 542
= 17 30392
imp 30393 89
all 30394
imp 30395 89
imp 30396 89
imp 30391 30397
imp 30398 89
imp 5542 7177
all 30400
imp 30401 89
imp 30399 30402
imp 30403 89
imp 30404 89
imp 2005 30405
imp 30406 89
imp 30407 89
all 30408
imp 30409 89
imp 30410 89
all 30411
imp 30412 89
imp 4934 29492
all 30414
all 30415
imp 5158 29500
all 30417
all 30418
= 874 5445
imp 30420 89
all 30421
imp 30422 89
+ 5450 549
= 17 30424
imp 30425 89
all 30426
imp 30427 89
imp 30428 89
imp 30423 30429
imp 30430 89
imp 6258 21758
all 30432
imp 30433 89
imp 30431 30434
imp 30435 89
imp 30436 89
imp 2005 30437
imp 30438 89
imp 30439 89
all 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
imp 5482 30344
imp 30446 89
imp 30447 89
imp 2005 30448
imp 30449 89
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 14969
imp 30445 30457
imp 30419 30458
imp 5189 29534
all 30460
all 30461
imp 6493 9438
all 30463
imp 30464 89
imp 6465 30465
imp 30466 89
imp 30467 89
imp 2005 30468
imp 30469 89
imp 30470 89
all 30471
imp 30472 89
imp 30473 89
all 30474
imp 30475 89
imp 6489 23578
imp 30477 89
imp 30478 89
imp 2005 30479
imp 30480 89
imp 30481 89
all 30482
imp 30483 89
imp 30484 89
all 30485
imp 30486 89
imp 30487 119
imp 30476 30488
imp 30462 30489
all 30490
imp 5439 29602
all 30492
all 30493
imp 5867 9498
all 30495
imp 30496 89
imp 6710 30497
imp 30498 89
imp 30499 89
imp 2005 30500
imp 30501 89
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
all 30506
imp 30507 89
imp 5867 23791
all 30509
imp 30510 89
imp 6734 30511
imp 30512 89
imp 30513 89
imp 2005 30514
imp 30515 89
imp 30516 89
all 30517
imp 30518 89
imp 30519 89
all 30520
imp 30521 89
imp 30522 119
imp 30508 30523
imp 30494 30524
all 30525
all 30526
imp 6299 29648
all 30528
all 30529
imp 4492 9351
all 30531
imp 30532 89
imp 6942 30533
imp 30534 89
imp 30535 89
imp 2005 30536
imp 30537 89
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
imp 4492 2293
all 30545
imp 30546 89
imp 6966 30547
imp 30548 89
imp 30549 89
imp 2005 30550
imp 30551 89
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 30558 119
imp 30544 30559
imp 30530 30560
all 30561
all 30562
all 30563
imp 6545 29672
all 30565
all 30566
imp 6163 28745
all 30568
imp 30569 89
imp 12039 30570
imp 30571 89
imp 30572 89
imp 2005 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
imp 30578 89
all 30579
imp 30580 89
imp 6163 2293
all 30582
imp 30583 89
imp 12063 30584
imp 30585 89
imp 30586 89
imp 2005 30587
imp 30588 89
imp 30589 89
all 30590
imp 30591 89
imp 30592 89
all 30593
imp 30594 89
imp 30595 119
imp 30581 30596
imp 30567 30597
all 30598
all 30599
all 30600
all 30601
imp 6777 3170
all 30603
all 30604
imp 6359 2568
all 30606
imp 30607 89
imp 12267 30608
imp 30609 89
imp 30610 89
imp 2005 30611
imp 30612 89
imp 30613 89
all 30614
imp 30615 89
imp 30616 89
all 30617
imp 30618 89
imp 6359 2293
all 30620
imp 30621 89
imp 12291 30622
imp 30623 89
imp 30624 89
imp 2005 30625
imp 30626 89
imp 30627 89
all 30628
imp 30629 89
imp 30630 89
all 30631
imp 30632 89
imp 30633 119
imp 30619 30634
imp 30605 30635
all 30636
all 30637
all 30638
all 30639
all 30640
spec 30641 753 4850
spec 30602 720 30642
spec 30564 549 30643
spec 30527 542 30644
spec 30491 127 30645
spec 30459 5 30646
imp 29795 29803
spec 29536 5 4850
spec 30648 1 30649
imp 12611 2886
imp 5527 30651
spec 17578 3263 17579
spec 30652 3291 30653
mp 4934 30654 4850
mp 12603 30655 12628
mp 29491 30650 30656
mp 3020 30657 4850
intro 30658
intro 30659
gen 30660
gen 30661
mp 30416 30647 30662
mp 30413 30663 4850
mp 30267 30664 4850
subst 1447 127 5 30665 27589
= 70 69
* 3274 753
s 30668
= 7 30669
imp 30670 89
all 30671
imp 30672 89
* 1 30669
+ 30674 5
= 2190 30675
imp 30676 89
all 30677
imp 30678 89
imp 30679 89
imp 30673 30680
imp 30681 89
= 695 30669
imp 30683 89
all 30684
imp 30685 89
+ 30674 127
= 2190 30687
imp 30688 89
all 30689
imp 30690 89
imp 30691 89
imp 30686 30692
imp 30693 89
* 3291 2190
s 30695
= 592 30696
imp 30697 89
all 30698
imp 30699 89
* 1 30696
+ 30701 142
= 2548 30702
imp 30703 89
all 30704
imp 30705 89
imp 30706 89
imp 30700 30707
imp 30708 89
= 7 30696
imp 30710 89
all 30711
imp 30712 89
+ 30701 5
= 2548 30714
imp 30715 89
all 30716
imp 30717 89
imp 30718 89
imp 30713 30719
imp 30720 89
imp 30721 17310
imp 30709 30722
* 5193 2548
s 30724
= 184 30725
imp 30726 89
all 30727
imp 30728 89
* 1 30725
+ 30730 17
= 3263 30731
imp 30732 89
all 30733
imp 30734 89
imp 30735 89
imp 30729 30736
imp 30737 89
= 7 30725
imp 30739 89
all 30740
imp 30741 89
+ 30730 5
= 3263 30743
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
imp 30742 30748
imp 30749 89
imp 30750 119
imp 30738 30751
all 30752
spec 28030 2190 28051
spec 30753 17 30754
spec 30723 1 30755
mp 30694 30756 4850
= 5982 3291
imp 30758 89
all 30759
imp 30760 89
imp 30370 30721
imp 30761 30762
spec 29494 2190 4850
spec 30763 1 30764
spec 107 5222 4850
mp 27093 30765 30766
mp 30282 30767 4850
mp 30682 30757 30768
subst 920 17 1 30769 9049
refl 59
law 30771
subst 30667 1 17 30770 30772
subst 30387 5 127 30666 30773
subst 30386 59 142 28305 30774
subst 1397 378 394 28303 30775
intro 30776
mp 30283 4850 27030
intro 30778
dne 30779
mp 23605 30777 30780
intro 30781
mp 30282 4850 4850
intro 30783
intro 30784
mp 30283 4850 30785
intro 30786
dne 30787
mp 30282 30782 30788
intro 30789
mp 30284 4850 4850
intro 30791
intro 30792
mp 30286 4850 30793
intro 30794
dne 30795
mp 30284 30790 30796
intro 30797
mp 30267 4850 4850
intro 30799
intro 30800
mp 30286 4850 30801
intro 30802
dne 30803
mp 30267 30798 30804
intro 30805
mp 30287 30806 4850
mp 23865 4850 30807
intro 30808
gen 30809
mp 30289 4850 30810
intro 30811
dne 30812
mp 23864 4850 30813
intro 30814
gen 30815
mp 30292 30385 30816
intro 30817
dne 30818
intro 30819
mp 30050 4850 28090
intro 30821
dne 30822
mp 27824 30820 30823
intro 30824
mp 30049 4850 4850
intro 30826
intro 30827
mp 30050 4850 30828
intro 30829
dne 30830
mp 30049 30825 30831
intro 30832
mp 30051 4850 4850
intro 30834
intro 30835
mp 30053 4850 30836
intro 30837
dne 30838
mp 30051 30833 30839
intro 30840
mp 3555 4850 4850
intro 30842
intro 30843
mp 30053 4850 30844
intro 30845
dne 30846
mp 3555 30841 30847
intro 30848
mp 30054 30849 4850
mp 14941 4850 30850
intro 30851
gen 30852
mp 30056 4850 30853
intro 30854
dne 30855
mp 37 4850 30856
intro 30857
gen 30858
mp 30059 30253 30859
intro 30860
dne 30861
intro 30862
intro 30863
intro 30864
gen 30865
gen 30866
gen 30867
gen 30868
gen 30869
gen 30870
intro 30871
gen 30872
mp 29997 30034 30873
mp 3243 29943 30874
intro 30875
imp 2666 89
imp 2824 30877
imp 30878 89
imp 30879 89
imp 3123 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 355 30888
imp 2382 30889
all 30890
all 30891
imp 30892 89
all 30893
imp 30894 89
imp 30895 89
all 30896
imp 2626 89
imp 762 30898
imp 30899 89
imp 30900 89
imp 2985 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 30906 89
all 30907
imp 30908 89
imp 30909 89
all 30910
imp 30911 89
imp 1148 30912
all 30913
imp 3020 2779
imp 30915 89
imp 30916 89
imp 2768 30917
imp 30918 89
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 30925 89
all 30926
imp 30927 89
imp 409 30928
all 30929
imp 3422 2839
imp 30931 89
imp 30932 89
imp 2809 30933
imp 30934 89
imp 30935 89
all 30936
imp 30937 89
imp 30938 89
all 30939
imp 30940 89
imp 355 30941
imp 541 30942
all 30943
all 30944
imp 30945 89
all 30946
imp 30947 89
imp 30948 89
all 30949
imp 30950 89
imp 30930 30951
imp 2824 2779
imp 30953 89
imp 30954 89
imp 3123 30955
imp 30956 89
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
all 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
imp 409 30966
all 30967
imp 5701 2839
imp 30969 89
imp 30970 89
imp 27569 30971
imp 30972 89
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
all 30977
imp 30978 89
imp 355 30979
imp 541 30980
all 30981
all 30982
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
all 30987
imp 30988 89
imp 30968 30989
all 30990
imp 3422 2779
imp 30992 89
imp 30993 89
imp 2768 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
imp 409 31005
all 31006
imp 21566 2839
imp 31008 89
imp 31009 89
imp 2809 31010
imp 31011 89
imp 31012 89
all 31013
imp 31014 89
imp 31015 89
all 31016
imp 31017 89
imp 355 31018
imp 541 31019
all 31020
all 31021
imp 31022 89
all 31023
imp 31024 89
imp 31025 89
all 31026
imp 31027 89
imp 31007 31028
all 31029
all 31030
imp 26436 2779
imp 31032 89
imp 31033 89
imp 2768 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
imp 31039 89
all 31040
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
imp 409 31045
all 31046
imp 26058 2839
imp 31048 89
imp 31049 89
imp 2809 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
imp 31055 89
all 31056
imp 31057 89
imp 355 31058
imp 541 31059
all 31060
all 31061
imp 31062 89
all 31063
imp 31064 89
imp 31065 89
all 31066
imp 31067 89
imp 31047 31068
all 31069
all 31070
all 31071
spec 2865 142 4850
spec 31072 127 31073
spec 31031 5 31074
spec 30991 1 31075
spec 30952 17 31076
imp 2951 89
all 31078
imp 541 967
= 2617 17
imp 31081 89
all 31082
imp 31083 89
imp 31084 818
imp 31085 89
imp 31080 31086
imp 31087 89
imp 31088 89
all 31089
imp 31090 89
spec 2715 17 4850
spec 31091 1 31092
imp 23118 15085
imp 27256 29046
imp 31095 89
imp 31094 31096
imp 31097 89
imp 31098 30917
imp 31099 89
imp 31100 89
all 31101
imp 31102 89
imp 31103 89
all 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
imp 729 89
all 31110
spec 23075 1 23088
imp 27283 30880
imp 31113 89
imp 31114 89
all 31115
imp 31116 89
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
all 31121
imp 31122 89
imp 1189 119
imp 22919 209
imp 31125 89
imp 31124 31126
imp 31127 89
imp 31128 89
all 31129
imp 920 89
imp 1447 89
imp 1468 119
imp 22929 209
imp 31134 89
imp 31133 31135
imp 31136 89
imp 31137 89
all 31138
imp 31139 89
imp 31132 31140
spec 2876 127 4850
spec 31141 1 31142
imp 1179 1234
imp 2621 2718
imp 31145 89
imp 31144 31146
imp 31147 89
imp 1397 89
imp 27479 31149
imp 2382 967
= 2658 17
imp 31152 89
all 31153
imp 31154 89
imp 31155 818
imp 31156 89
imp 31151 31157
imp 31158 89
imp 1781 89
imp 31159 31160
all 31161
spec 2881 142 4850
spec 31162 17 31163
spec 31150 5 31164
mp 31148 31165 4850
= 592 22549
imp 31167 89
all 31168
imp 31169 89
+ 22554 142
= 720 31171
imp 31172 89
all 31173
imp 31174 89
imp 31175 89
imp 31170 31176
imp 31177 89
= 592 715
imp 31179 89
all 31180
imp 31181 89
+ 721 142
= 720 31183
imp 31184 89
all 31185
imp 31186 89
imp 31187 89
imp 31182 31188
imp 31189 89
= 820 1877
imp 31191 89
all 31192
imp 31193 89
= 695 873
imp 31195 89
all 31196
imp 31197 89
= 1878 873
imp 31199 89
all 31200
imp 31201 89
* 1877 720
s 31203
= 7 31204
imp 31205 89
all 31206
imp 31207 89
* 1 31204
+ 31209 5
= 753 31210
imp 31211 89
all 31212
imp 31213 89
imp 31214 89
imp 31208 31215
imp 31216 89
= 17 394
imp 31217 31218
imp 2282 31219
imp 31202 31220
imp 31198 31221
= 592 3931
imp 31223 89
all 31224
imp 31225 89
imp 3020 1195
imp 30157 31227
imp 15844 31228
imp 31226 31229
all 31230
imp 15922 5565
imp 19593 31232
all 31233
all 31234
spec 31235 5 4850
spec 31231 142 31236
spec 31222 127 31237
imp 1905 2063
imp 2063 1905
imp 31240 89
imp 31239 31241
imp 2976 2899
imp 2981 29013
imp 31244 89
imp 31243 31245
imp 31246 89
imp 1487 19713
imp 19713 1487
imp 31249 89
imp 31248 31250
imp 31251 89
imp 31247 31252
imp 22929 31253
imp 824 188
imp 188 824
imp 31256 89
imp 31255 31257
imp 31258 89
imp 31098 31259
imp 27600 31260
all 31261
imp 2828 1234
imp 2834 2718
imp 31264 89
imp 31263 31265
imp 31266 89
imp 31267 2891
imp 17569 31268
all 31269
all 31270
spec 2896 142 4850
spec 31271 17 31272
spec 31262 5 31273
spec 31254 394 31274
mp 22893 31275 4850
mp 31148 31276 4850
mp 31239 4850 4850
intro 31278
intro 31279
mp 31242 31277 31280
intro 31281
dne 31282
mp 1905 31283 4850
mp 2063 31238 31284
= 1878 6
imp 31286 89
all 31287
imp 31288 89
imp 22929 31289
spec 190 142 4850
spec 31290 394 31291
mp 22893 31292 4850
mp 31194 31285 31293
subst 2282 1 127 4850 4850
mp 31190 31294 31295
mp 31178 31296 4850
mp 15085 31166 31297
intro 31298
mp 31131 31143 31299
imp 27538 30933
imp 31301 89
imp 31302 89
all 31303
imp 31304 89
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
spec 31309 1 4850
= 127 142
imp 23118 31313
= 127 591
imp 27256 31315
imp 31316 89
imp 31314 31317
imp 31318 89
imp 713 967
imp 22925 818
imp 31321 89
imp 31320 31322
imp 31323 89
imp 31324 89
imp 30157 31325
imp 31326 89
imp 31327 89
imp 31319 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
spec 31118 17 4850
= 184 2269
imp 31335 89
all 31336
imp 31337 89
+ 2274 17
= 753 31339
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
imp 31338 31344
imp 31345 89
imp 31346 31129
imp 31347 89
imp 31348 89
imp 31247 31349
imp 31350 89
spec 31331 5 4850
mp 31247 4850 4850
mp 31346 4850 4850
mp 31128 31354 4850
intro 31355
mp 31348 31353 31356
intro 31357
mp 31351 31352 31358
intro 31359
mp 31333 31334 31360
intro 31361
mp 31120 31312 31362
intro 31363
mp 31311 4850 31364
intro 31365
gen 31366
mp 31130 31300 31367
intro 31368
dne 31369
mp 31123 4850 31370
intro 31371
gen 31372
mp 31111 31112 31373
intro 31374
dne 31375
mp 31109 4850 31376
intro 31377
gen 31378
mp 31079 31093 31379
intro 31380
dne 31381
intro 31382
gen 31383
mp 30914 31077 31384
imp 3422 2838
imp 2809 31386
imp 3110 31387
imp 27548 31388
all 31389
all 31390
all 31391
all 31392
imp 31393 89
imp 31178 31394
imp 31395 89
imp 31396 89
imp 4721 31397
imp 31398 89
imp 31399 89
all 31400
imp 31401 89
imp 31402 89
all 31403
imp 31404 89
imp 355 853
imp 3156 31406
all 31407
all 31408
imp 4431 1907
imp 21551 31410
all 31411
all 31412
all 31413
imp 31414 89
imp 31409 31415
imp 31416 89
= 820 31204
imp 31418 89
all 31419
imp 31420 89
+ 31209 394
= 753 31422
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
imp 31421 31427
imp 31428 89
= 592 2548
imp 31430 89
all 31431
imp 31432 89
imp 5701 27574
imp 27569 31434
imp 3110 31435
imp 31433 31436
all 31437
all 31438
all 31439
all 31440
imp 31441 89
imp 31429 31442
imp 31443 89
imp 31444 89
imp 31417 31445
imp 31446 89
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
all 31451
imp 31452 89
imp 17344 1857
imp 3075 31454
all 31455
all 31456
= 542 673
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
imp 671 31462
imp 31463 89
imp 31464 37
imp 21128 31465
imp 3156 31466
imp 4713 31467
all 31468
all 31469
all 31470
imp 31471 89
imp 31457 31472
imp 31473 89
= 549 3103
imp 31475 89
all 31476
imp 31477 89
imp 31478 89
imp 3102 31479
imp 31480 89
imp 31481 31387
imp 27548 31482
all 31483
all 31484
all 31485
all 31486
imp 31487 89
imp 31178 31488
imp 31489 89
imp 31490 89
imp 31474 31491
imp 31492 89
imp 31493 89
all 31494
imp 31495 89
spec 31451 5 4850
spec 31494 1 4850
= 7 873
imp 31499 89
all 31500
imp 31501 89
imp 762 31502
imp 4104 31503
all 31504
all 31505
imp 15844 3022
imp 17484 31507
all 31508
all 31509
all 31510
imp 31511 89
imp 31506 31512
imp 31513 89
= 128 394
imp 31515 89
all 31516
imp 31517 89
imp 2809 3423
imp 3098 31519
imp 27548 31520
all 31521
all 31522
all 31523
all 31524
= 7 3931
imp 31526 89
all 31527
imp 31528 89
imp 3020 31529
imp 15844 31530
all 31531
all 31532
all 31235
imp 31534 89
imp 31533 31535
imp 31536 89
imp 777 1857
imp 3075 31538
all 31539
all 31540
imp 3156 25586
imp 4713 31542
all 31543
all 31544
all 31545
imp 31546 89
imp 31541 31547
imp 31548 89
imp 31537 31549
imp 31525 31550
imp 1875 31551
imp 22893 31552
imp 5701 2626
imp 2985 31554
imp 3262 31555
imp 31433 31556
all 31557
all 31558
all 31559
all 31560
imp 2824 8606
imp 15922 31562
all 31563
all 31564
imp 8505 5621
imp 27412 31566
all 31567
all 31568
all 31569
imp 31570 89
imp 31565 31571
imp 31572 89
imp 3169 853
imp 3156 31574
all 31575
all 31576
imp 4431 3436
imp 21551 31578
all 31579
all 31580
all 31581
imp 31582 89
imp 31577 31583
imp 31584 89
imp 31573 31585
imp 31561 31586
imp 871 31587
imp 21381 31588
all 31589
imp 21566 2626
imp 2985 31591
imp 2972 31592
imp 2758 31593
all 31594
all 31595
all 31596
all 31597
imp 3422 2512
imp 2997 31599
all 31600
all 31601
imp 2063 5703
imp 3005 31603
all 31604
all 31605
all 31606
imp 31607 89
imp 31602 31608
imp 31609 89
imp 31610 3044
imp 31598 31611
imp 294 31612
imp 405 31613
all 31614
all 31615
= 2190 2965
imp 31617 89
all 31618
imp 31619 89
imp 31620 89
imp 2963 31621
imp 31622 89
imp 3401 2626
imp 2985 31624
imp 31623 31625
imp 2758 31626
all 31627
all 31628
all 31629
all 31630
imp 5701 2512
imp 2997 31632
all 31633
all 31634
imp 2063 21568
imp 3005 31636
all 31637
all 31638
all 31639
imp 31640 89
imp 31635 31641
imp 31642 89
= 720 551
imp 31644 89
all 31645
imp 31646 89
imp 31647 89
imp 548 31648
imp 31649 89
imp 31650 1189
imp 541 31651
all 31652
all 31653
imp 19230 37
imp 4891 31655
imp 713 31656
imp 1905 31657
all 31658
all 31659
all 31660
imp 31661 89
imp 31654 31662
imp 31663 89
imp 31643 31664
imp 31631 31665
imp 294 31666
imp 405 31667
all 31668
all 31669
all 31670
imp 9837 2626
imp 2985 31672
imp 2972 31673
imp 2758 31674
all 31675
all 31676
all 31677
all 31678
imp 21566 2512
imp 2997 31680
all 31681
all 31682
imp 2063 22124
imp 3005 31684
all 31685
all 31686
all 31687
imp 31688 89
imp 31683 31689
imp 31690 89
imp 31691 3044
imp 31679 31692
imp 294 31693
imp 405 31694
all 31695
all 31696
all 31697
all 31698
= 4479 2817
imp 31700 89
all 31701
imp 31702 89
imp 31703 89
imp 2815 31704
imp 31705 89
imp 31706 2626
imp 2985 31707
imp 2972 31708
imp 2758 31709
all 31710
all 31711
all 31712
all 31713
= 3392 755
imp 31715 89
all 31716
imp 31717 89
imp 31718 89
imp 752 31719
imp 31720 89
imp 31721 2512
imp 2997 31722
all 31723
all 31724
= 4432 2192
imp 31726 89
all 31727
imp 31728 89
imp 31729 89
imp 2189 31730
imp 31731 89
= 4432 3013
imp 31733 89
all 31734
imp 31735 89
imp 31736 89
imp 3011 31737
imp 31738 89
imp 31739 37
imp 31732 31740
imp 2063 31741
imp 3005 31742
all 31743
all 31744
all 31745
imp 31746 89
imp 31725 31747
imp 31748 89
imp 31749 3044
imp 31714 31750
imp 294 31751
imp 405 31752
all 31753
all 31754
all 31755
all 31756
all 31757
spec 3054 542 4850
spec 31758 394 31759
spec 31699 5 31760
spec 31671 1 31761
spec 31616 142 31762
spec 31590 127 31763
spec 31553 17 31764
mp 22889 31765 4850
mp 31518 31766 4850
mp 3131 31767 4850
mp 31514 31768 4850
mp 3083 4850 31769
mp 3098 4850 4850
mp 3131 31771 4850
intro 31772
mp 3134 31770 31773
intro 31774
mp 3137 31498 31775
intro 31776
mp 31496 31497 31777
intro 31778
intro 31779
= 1878 2190
imp 31781 89
all 31782
imp 31783 89
imp 31784 27273
= 5285 542
imp 31786 89
all 31787
imp 31788 89
imp 31789 27279
imp 31790 89
imp 31785 31791
imp 31792 89
= 820 753
imp 31794 89
all 31795
imp 31796 89
imp 31797 1447
= 2801 394
imp 31799 89
all 31800
imp 31801 89
imp 31802 22943
imp 31803 89
imp 31798 31804
imp 31805 89
imp 31806 89
imp 5701 31807
imp 31808 89
imp 31809 89
imp 31793 31810
imp 31811 89
imp 31812 89
all 31813
imp 31814 89
imp 31815 89
all 31816
= 820 2190
imp 31818 89
all 31819
imp 31820 89
* 593 542
s 31822
= 7 31823
imp 31824 89
all 31825
imp 31826 89
* 1 31823
+ 31828 5
= 549 31829
imp 31830 89
all 31831
imp 31832 89
imp 31833 89
imp 31827 31834
imp 31835 89
= 874 2548
imp 31837 89
all 31838
imp 31839 89
imp 31840 27528
= 5289 549
imp 31842 89
all 31843
imp 31844 89
imp 31845 27534
imp 31846 89
imp 31841 31847
imp 31848 89
imp 21551 940
imp 23894 2622
imp 31851 89
imp 31850 31852
imp 31853 89
imp 31854 89
imp 21566 31855
imp 31856 89
imp 31857 89
imp 31849 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 31836 31866
imp 31821 31867
imp 29007 1676
imp 29012 2764
imp 31870 89
imp 31869 31871
imp 31872 89
imp 21642 940
imp 28342 2622
imp 31875 89
imp 31874 31876
imp 31877 89
imp 31878 89
imp 3401 31879
imp 31880 89
imp 31881 89
imp 31873 31882
imp 31883 89
imp 31884 89
all 31885
imp 31886 89
imp 31887 89
all 31888
imp 31889 89
imp 729 31890
imp 3504 31891
all 31892
spec 31893 127 4850
spec 31868 17 31894
mp 2799 31895 4850
mp 3110 31896 4850
imp 31797 27251
imp 31802 27257
imp 31899 89
imp 31898 31900
imp 31901 89
imp 31784 1397
= 1 593
imp 31789 31904
imp 31905 89
imp 31903 31906
imp 31907 89
* 591 3263
s 31909
= 695 31910
imp 31911 89
all 31912
imp 31913 89
* 1 31910
+ 31915 127
= 3302 31916
imp 31917 89
all 31918
imp 31919 89
imp 31920 89
imp 31914 31921
imp 31922 89
= 7 31910
imp 31924 89
all 31925
imp 31926 89
+ 31915 5
= 3302 31928
imp 31929 89
all 31930
imp 31931 89
imp 31932 89
imp 31927 31933
imp 31934 89
* 593 3302
s 31936
= 184 31937
imp 31938 89
all 31939
imp 31940 89
* 1 31937
+ 31942 17
= 3385 31943
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
imp 31941 31948
imp 31949 89
= 7 31937
imp 31951 89
all 31952
imp 31953 89
+ 31942 5
= 3385 31955
imp 31956 89
all 31957
imp 31958 89
imp 31959 89
imp 31954 31960
imp 31961 89
imp 31962 119
imp 31950 31963
* 1877 3385
s 31965
= 184 31966
imp 31967 89
all 31968
imp 31969 89
* 1 31966
+ 31971 17
= 3392 31972
imp 31973 89
all 31974
imp 31975 89
imp 31976 89
imp 31970 31977
imp 31978 89
= 7 31966
imp 31980 89
all 31981
imp 31982 89
+ 31971 5
= 3392 31984
imp 31985 89
all 31986
imp 31987 89
imp 31988 89
imp 31983 31989
imp 31990 89
imp 31991 119
imp 31979 31992
all 31993
imp 21747 119
imp 22206 31995
all 31996
all 31997
= 4479 492
imp 31999 89
all 32000
imp 32001 89
imp 32002 89
imp 490 32003
imp 32004 89
= 4479 647
imp 32006 89
all 32007
imp 32008 89
imp 32009 89
imp 646 32010
imp 32011 89
imp 32012 119
imp 32005 32013
all 32014
all 32015
all 32016
spec 660 3263 4850
spec 32017 2548 32018
spec 31998 127 32019
spec 31994 1 32020
spec 31964 17 32021
* 6 3302
s 32023
= 184 32024
imp 32025 89
all 32026
imp 32027 89
* 1 32024
+ 32029 17
= 3385 32030
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
imp 32028 32035
imp 32036 89
= 127 394
imp 31784 32038
= 127 593
imp 31789 32040
imp 32041 89
imp 32039 32042
imp 32043 89
= 142 542
imp 31840 32045
= 142 1877
imp 31845 32047
imp 32048 89
imp 32046 32049
imp 32050 89
imp 31840 1781
imp 31845 10597
imp 32053 89
imp 32052 32054
imp 32055 89
imp 32056 14969
imp 32051 32057
= 3932 3263
imp 32059 89
all 32060
imp 32061 89
imp 32062 19424
= 6102 720
imp 32064 89
all 32065
imp 32066 89
= 5 873
imp 32067 32068
imp 32069 89
imp 32063 32070
imp 32071 89
imp 32062 4381
= 1 873
imp 32067 32074
imp 32075 89
imp 32073 32076
imp 32077 89
imp 32078 119
imp 32072 32079
all 32080
imp 26199 119
imp 24556 32082
all 32083
all 32084
spec 2732 753 4850
spec 32085 394 32086
spec 32081 127 32087
spec 32058 5 32088
mp 32044 32089 4850
mp 31793 32090 4850
subst 1447 127 5 32091 27589
subst 32037 5 127 32092 4850
mp 31935 32022 32093
mp 31923 32094 4850
subst 31908 1 17 32095 4850
intro 32096
mp 31806 4850 4850
intro 32098
intro 32099
mp 31808 4850 32100
intro 32101
dne 32102
mp 31806 32097 32103
intro 32104
mp 5701 4850 4850
intro 32106
intro 32107
mp 31808 4850 32108
intro 32109
dne 32110
mp 5701 32105 32111
intro 32112
mp 31809 4850 4850
intro 32114
intro 32115
mp 31811 4850 32116
intro 32117
dne 32118
mp 31809 32113 32119
intro 32120
mp 31793 4850 4850
intro 32122
intro 32123
mp 31811 4850 32124
intro 32125
dne 32126
mp 31793 32121 32127
intro 32128
mp 31812 32129 4850
mp 31902 4850 32130
intro 32131
gen 32132
mp 31814 4850 32133
intro 32134
dne 32135
mp 3123 4850 32136
intro 32137
gen 32138
mp 31817 31897 32139
intro 32140
dne 32141
intro 32142
intro 32143
intro 32144
intro 32145
gen 32146
gen 32147
gen 32148
gen 32149
mp 3131 31780 32150
mp 31453 4850 32151
intro 32152
gen 32153
mp 30894 4850 32154
intro 32155
dne 32156
mp 31405 4850 32157
intro 32158
gen 32159
mp 30897 31385 32160
intro 32161
dne 32162
intro 32163
mp 3064 4850 4850
intro 32165
intro 32166
mp 3066 4850 32167
intro 32168
dne 32169
mp 3064 32164 32170
intro 32171
mp 3059 4850 4850
intro 32173
intro 32174
mp 3066 4850 32175
intro 32176
dne 32177
mp 3059 32172 32178
intro 32179
mp 3067 32180 4850
intro 32181
intro 32182
intro 32183
intro 32184
gen 32185
gen 32186
gen 32187
gen 32188
gen 32189
mp 3152 30876 32190
intro 32191
all 30898
all 31325
imp 32194 89
spec 2715 127 4850
spec 32195 5 32196
spec 27185 1 27198
imp 2656 31502
imp 31502 2656
imp 32200 89
imp 32199 32201
= 2617 549
imp 32203 89
all 32204
imp 32205 89
imp 1487 188
imp 188 1487
imp 32208 89
imp 32207 32209
imp 32210 89
imp 2985 32211
imp 22929 32212
spec 31262 1 31273
spec 32213 542 32214
mp 32206 32215 4850
* 593 753
s 32217
= 592 32218
imp 32219 89
all 32220
imp 32221 89
* 1 32218
+ 32223 142
= 2190 32224
imp 32225 89
all 32226
imp 32227 89
imp 32228 89
imp 32222 32229
imp 32230 89
imp 5619 27479
imp 27261 32232
imp 32231 32233
imp 27250 32234
* 1877 2190
s 32236
= 820 32237
imp 32238 89
all 32239
imp 32240 89
* 1 32237
+ 32242 394
= 2548 32243
imp 32244 89
all 32245
imp 32246 89
imp 32247 89
imp 32241 32248
imp 32249 89
imp 5701 27503
imp 27283 32251
imp 32250 32252
imp 27268 32253
all 32254
= 874 2190
imp 32256 89
all 32257
imp 32258 89
* 873 2548
s 32260
= 695 32261
imp 32262 89
all 32263
imp 32264 89
* 1 32261
+ 32266 127
= 3263 32267
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
imp 32265 32272
imp 32273 89
imp 21566 2838
imp 27538 32275
imp 32274 32276
imp 32259 32277
all 32278
all 32279
imp 3401 27574
imp 27569 32281
imp 31923 32282
imp 31433 32283
all 32284
all 32285
all 32286
spec 32287 127 4850
spec 32280 17 32288
spec 32255 5 32289
spec 32235 1 32290
mp 2758 32291 4850
mp 2972 32292 4850
mp 2985 32293 4850
mp 2824 32294 4850
mp 2626 32216 32295
mp 32200 4850 4850
intro 32297
intro 32298
mp 32202 32296 32299
intro 32300
dne 32301
imp 5619 31529
imp 17484 32303
imp 5701 8606
imp 15922 32305
all 32306
spec 32307 5 4850
spec 32304 1 32308
imp 2758 4104
imp 4104 2758
imp 32311 89
imp 32310 32312
= 2770 549
imp 32314 89
all 32315
imp 32316 89
imp 824 19713
imp 19713 824
imp 32319 89
imp 32318 32320
imp 32321 89
imp 27261 32322
imp 27600 32323
imp 1882 188
imp 188 1882
imp 32326 89
imp 32325 32327
imp 32328 89
imp 27283 32329
imp 17569 32330
all 32331
imp 23878 2891
imp 28974 32333
all 32334
all 32335
spec 2896 394 4850
spec 32336 127 32337
spec 32332 5 32338
spec 32324 542 32339
mp 32317 32340 4850
mp 2985 32341 4850
mp 32310 4850 4850
intro 32343
intro 32344
mp 32313 32342 32345
intro 32346
dne 32347
mp 2758 32348 4850
mp 4104 32309 32349
mp 2824 32350 4850
mp 31502 32302 32351
mp 2656 4850 32352
intro 32353
gen 32354
mp 23560 32198 32355
intro 32356
dne 32357
mp 713 4850 32358
intro 32359
gen 32360
mp 32193 32197 32361
intro 32362
dne 32363
intro 32364
intro 32365
gen 32366
gen 32367
mp 3034 4850 32368
imp 27479 89
all 32370
imp 31159 89
all 32372
imp 32373 89
spec 2715 142 4850
spec 32374 17 32375
imp 2758 920
imp 2763 22740
imp 32378 89
imp 32377 32379
imp 32380 89
imp 32381 89
all 32382
imp 3075 967
imp 29786 818
imp 32385 89
imp 32384 32386
imp 32387 89
imp 32388 89
all 32389
imp 32390 89
spec 2715 394 4850
spec 32391 17 32392
imp 3311 89
all 32394
imp 21566 89
all 32396
imp 32397 89
= 3392 348
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
imp 337 32403
imp 32404 89
imp 32405 89
all 32406
imp 32407 89
all 32408
spec 365 2548 4850
spec 32409 2190 32410
spec 32398 5 32411
imp 6981 89
all 32413
imp 3401 89
all 32415
imp 32416 89
= 4432 348
imp 32418 89
all 32419
imp 32420 89
imp 32421 89
imp 337 32422
imp 32423 89
imp 32424 89
all 32425
imp 32426 89
all 32427
spec 365 3263 4850
spec 32428 2548 32429
spec 32417 5 32430
imp 27268 32038
= 2801 542
imp 32433 89
all 32434
imp 32435 89
imp 32436 32040
imp 32437 89
imp 32432 32438
imp 32439 89
= 127 542
imp 27512 32441
= 127 1877
imp 27533 32443
imp 32444 89
imp 32442 32445
imp 32446 89
= 3932 2190
imp 32448 89
all 32449
imp 32450 89
imp 32451 4381
= 5285 720
imp 32453 89
all 32454
imp 32455 89
imp 32456 32074
imp 32457 89
imp 32452 32458
imp 32459 89
imp 32259 1781
= 5285 549
imp 32462 89
all 32463
imp 32464 89
imp 32465 10597
imp 32466 89
imp 32461 32467
imp 32468 89
imp 32469 23965
imp 32460 32470
= 4182 2548
imp 32472 89
all 32473
imp 32474 89
imp 32475 4787
= 5289 753
imp 32477 89
all 32478
imp 32479 89
= 1 3931
imp 32480 32481
imp 32482 89
imp 32476 32483
imp 32484 89
imp 3504 967
= 5289 17
imp 32487 89
all 32488
imp 32489 89
imp 32490 818
imp 32491 89
imp 32486 32492
imp 32493 89
= 720 5
imp 32494 32495
imp 32485 32496
all 32497
imp 3516 967
= 6102 17
imp 32500 89
all 32501
imp 32502 89
imp 32503 818
imp 32504 89
imp 32499 32505
imp 32506 89
imp 32507 37
imp 24019 32508
all 32509
all 32510
spec 2956 720 4850
spec 32511 542 32512
spec 32498 394 32513
spec 32471 127 32514
mp 32447 32515 4850
= 184 24231
imp 32517 89
all 32518
imp 32519 89
+ 24236 17
= 3385 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 32520 32526
imp 32527 89
= 592 5222
imp 32529 89
all 32530
imp 32531 89
= 820 3274
imp 32533 89
all 32534
imp 32535 89
= 592 3274
imp 32537 89
all 32538
imp 32539 89
= 7 24287
imp 32541 89
all 32542
imp 32543 89
+ 24292 5
= 3392 32545
imp 32546 89
all 32547
imp 32548 89
imp 32549 89
imp 32544 32550
imp 32551 89
imp 32552 23864
imp 29062 32553
imp 32540 32554
imp 32536 32555
= 1878 3291
imp 32557 89
all 32558
imp 32559 89
= 394 5
imp 9837 32561
imp 27367 32562
imp 13092 32563
imp 32560 32564
all 32565
= 695 5193
imp 32567 89
all 32568
imp 32569 89
imp 29491 22239
imp 32570 32571
all 32572
all 32573
spec 32574 127 4850
spec 32566 17 32575
spec 32556 5 32576
imp 32259 32532
imp 32532 32259
imp 32579 89
imp 32578 32580
= 2801 2190
imp 32582 89
all 32583
imp 32584 89
= 5285 5
imp 32586 89
all 32587
imp 32588 89
= 142 549
imp 32451 32590
= 142 873
imp 32456 32592
imp 32593 89
imp 32591 32594
imp 32595 89
= 820 6
imp 32597 89
all 32598
imp 32599 89
imp 3936 32600
imp 32600 3936
imp 32602 89
imp 32601 32603
imp 32604 89
imp 32596 32605
imp 32589 32606
= 5289 5
imp 32608 89
all 32609
imp 32610 89
= 5 720
imp 32475 32612
= 5 3931
imp 32480 32614
imp 32615 89
imp 32613 32616
imp 32617 89
imp 4186 188
imp 188 4186
imp 32620 89
imp 32619 32621
imp 32622 89
imp 32618 32623
imp 32611 32624
all 32625
= 6102 5
imp 32627 89
all 32628
imp 32629 89
imp 24488 2891
imp 32630 32631
all 32632
all 32633
spec 2896 720 4850
spec 32634 542 32635
spec 32626 127 32636
spec 32607 753 32637
mp 32585 32638 4850
mp 32447 32639 4850
mp 32578 4850 4850
intro 32641
intro 32642
mp 32581 32640 32643
intro 32644
dne 32645
mp 32259 32646 4850
mp 32532 32577 32647
imp 31784 27412
imp 27412 31784
imp 32650 89
imp 32649 32651
imp 27268 31218
= 17 593
imp 32436 32654
imp 32655 89
imp 32653 32656
imp 32657 89
imp 32259 32441
imp 32465 32443
imp 32660 89
imp 32659 32661
imp 32662 89
= 592 6
imp 32664 89
all 32665
imp 32666 89
imp 878 32667
imp 32667 878
imp 32669 89
imp 32668 32670
imp 32671 89
imp 32663 32672
imp 32589 32673
= 3932 2548
imp 32675 89
all 32676
imp 32677 89
imp 32678 19424
= 5289 720
imp 32680 89
all 32681
imp 32682 89
imp 32683 32068
imp 32684 89
imp 32679 32685
imp 32686 89
imp 3936 188
imp 188 3936
imp 32689 89
imp 32688 32690
imp 32691 89
imp 32687 32692
imp 32611 32693
all 32694
spec 32634 394 32635
spec 32695 17 32696
spec 32674 753 32697
mp 32585 32698 4850
mp 32658 32699 4850
mp 32649 4850 4850
intro 32701
intro 32702
mp 32652 32700 32703
intro 32704
dne 32705
mp 31784 32706 4850
mp 27412 32648 32707
mp 32528 32708 4850
imp 27250 1447
= 2830 394
imp 32711 89
all 32712
imp 32713 89
imp 32714 22943
imp 32715 89
imp 32710 32716
imp 32717 89
imp 27250 15085
imp 32714 29046
imp 32720 89
imp 32719 32721
imp 32722 89
imp 27268 1397
imp 32436 31904
imp 32725 89
imp 32724 32726
imp 32727 89
imp 32728 1196
imp 32658 32729
imp 32259 27528
imp 32465 27534
imp 32732 89
imp 32731 32733
imp 32734 89
imp 32469 119
imp 32735 32736
all 32737
imp 31878 119
imp 28346 32739
all 32740
all 32741
spec 2732 549 4850
spec 32742 142 32743
spec 32738 5 32744
spec 32730 1 32745
= 820 32261
imp 32747 89
all 32748
imp 32749 89
+ 32266 394
= 3263 32751
imp 32752 89
all 32753
imp 32754 89
imp 32755 89
imp 32750 32756
imp 32757 89
* 3931 3263
s 32759
= 1878 32760
imp 32761 89
all 32762
imp 32763 89
* 1 32760
+ 32765 542
= 3302 32766
imp 32767 89
all 32768
imp 32769 89
imp 32770 89
imp 32764 32771
imp 32772 89
imp 29062 32728
imp 32596 32774
imp 32773 32775
imp 32678 32776
= 4182 3263
imp 32778 89
all 32779
imp 32780 89
* 3174 3302
s 32782
= 874 32783
imp 32784 89
all 32785
imp 32786 89
* 1 32783
+ 32788 549
= 3385 32789
imp 32790 89
all 32791
imp 32792 89
imp 32793 89
imp 32787 32794
imp 32795 89
imp 9837 32469
imp 32618 32797
imp 32796 32798
imp 32781 32799
all 32800
= 5223 3302
imp 32802 89
all 32803
imp 32804 89
* 5222 3385
s 32806
= 695 32807
imp 32808 89
all 32809
imp 32810 89
* 1 32807
+ 32812 127
= 3392 32813
imp 32814 89
all 32815
imp 32816 89
imp 32817 89
imp 32811 32818
imp 32819 89
= 5 753
imp 5227 32821
= 6102 2190
imp 32823 89
all 32824
imp 32825 89
= 5 3174
imp 32826 32827
imp 32828 89
imp 32822 32829
imp 32830 89
imp 22237 31878
imp 32831 32832
imp 32820 32833
imp 32805 32834
all 32835
all 32836
= 592 3385
imp 32838 89
all 32839
imp 32840 89
= 592 3302
imp 32842 89
all 32843
imp 32844 89
imp 32845 1676
= 6291 142
imp 32847 89
all 32848
imp 32849 89
imp 32850 2764
imp 32851 89
imp 32846 32852
imp 32853 89
imp 23913 24019
imp 32854 32855
imp 28610 32856
imp 32841 32857
all 32858
all 32859
all 32860
spec 32861 542 4850
spec 32837 142 32862
spec 32801 127 32863
spec 32777 5 32864
mp 32259 32865 4850
mp 32758 32866 4850
mp 32447 32867 4850
mp 32528 32868 4850
mp 32723 32746 32869
* 1877 2548
s 32871
= 820 32872
imp 32873 89
all 32874
imp 32875 89
* 1 32872
+ 32877 394
= 3263 32878
imp 32879 89
all 32880
imp 32881 89
imp 32882 89
imp 32876 32883
imp 32884 89
* 873 3263
s 32886
= 1878 32887
imp 32888 89
all 32889
imp 32890 89
* 1 32887
+ 32892 542
= 3302 32893
imp 32894 89
all 32895
imp 32896 89
imp 32897 89
imp 32891 32898
imp 32899 89
imp 32552 32728
imp 32663 32901
imp 32900 32902
imp 31840 32903
* 3931 3302
s 32905
= 874 32906
imp 32907 89
all 32908
imp 32909 89
* 1 32906
+ 32911 549
= 3385 32912
imp 32913 89
all 32914
imp 32915 89
imp 32916 89
imp 32910 32917
imp 32918 89
imp 32687 32797
imp 32919 32920
imp 32062 32921
all 32922
= 4182 3302
imp 32924 89
all 32925
imp 32926 89
* 3174 3385
s 32928
= 695 32929
imp 32930 89
all 32931
imp 32932 89
* 1 32929
+ 32934 127
= 3392 32935
imp 32936 89
all 32937
imp 32938 89
imp 32939 89
imp 32933 32940
imp 32941 89
imp 32781 32612
= 6102 753
imp 32944 89
all 32945
imp 32946 89
imp 32947 32614
imp 32948 89
imp 32943 32949
imp 32950 89
imp 32951 32832
imp 32942 32952
imp 32927 32953
all 32954
all 32955
spec 32861 394 4850
spec 32956 142 32957
spec 32923 17 32958
spec 32904 1 32959
mp 31784 32960 4850
mp 32885 32961 4850
mp 32658 32962 4850
mp 6981 32963 4850
mp 32718 32870 32964
subst 940 5 1 32965 8807
subst 32552 1 5 32966 4850
mp 21588 32709 32967
subst 1447 127 17 32968 27589
subst 32469 17 127 32969 4850
mp 32440 32516 32970
mp 23964 4850 32971
intro 32972
gen 32973
mp 32414 32431 32974
intro 32975
dne 32976
mp 23865 4850 32977
intro 32978
gen 32979
mp 32395 32412 32980
intro 32981
dne 32982
mp 23864 4850 32983
intro 32984
gen 32985
mp 32383 32393 32986
intro 32987
dne 32988
mp 14941 4850 32989
intro 32990
gen 32991
mp 32371 32376 32992
intro 32993
dne 32994
intro 32995
intro 32996
intro 32997
intro 32998
gen 32999
gen 33000
gen 33001
mp 3041 32369 33002
intro 33003
intro 33004
mp 3027 4850 4850
intro 33006
intro 33007
mp 3029 4850 33008
intro 33009
dne 33010
mp 3027 33005 33011
intro 33012
mp 3001 4850 4850
intro 33014
intro 33015
mp 3029 4850 33016
intro 33017
dne 33018
mp 3001 33013 33019
intro 33020
mp 3030 33021 4850
intro 33022
intro 33023
intro 33024
intro 33025
gen 33026
gen 33027
gen 33028
gen 33029
gen 33030
gen 33031
gen 33032
mp 3055 32192 33033
intro 33034
= 183 6
inj 17 5
law 33037
imp 1148 2927
imp 920 2929
imp 1487 2931
imp 33041 89
imp 33040 33042
imp 33043 89
imp 33044 89
imp 33039 33045
imp 33046 89
imp 1148 17229
= 183 0
imp 920 33049
imp 1487 14158
imp 33051 89
imp 33050 33052
imp 33053 89
imp 33054 89
imp 33048 33055
imp 33056 89
= 313 6
imp 541 33058
= 313 0
imp 15085 33060
= 313 5
imp 14711 33062
imp 33063 89
imp 33061 33064
imp 33065 89
imp 33066 89
imp 33059 33067
imp 33068 89
imp 541 818
imp 15085 206
imp 14711 967
imp 33072 89
imp 33071 33073
imp 33074 89
imp 33075 89
imp 33070 33076
imp 33077 89
= 313 1
imp 33078 33079
imp 33069 33080
imp 1905 2718
imp 31218 939
imp 14715 1234
imp 33084 89
imp 33083 33085
imp 33086 89
imp 33087 89
imp 33082 33088
imp 33089 89
imp 1905 2622
imp 31218 206
imp 14715 940
imp 33093 89
imp 33092 33094
imp 33095 89
imp 33096 89
imp 33091 33097
imp 33098 89
imp 33099 119
imp 33090 33100
all 33101
imp 2656 2718
= 17 542
imp 33104 939
= 874 127
imp 33106 89
all 33107
imp 33108 89
imp 33109 1234
imp 33110 89
imp 33105 33111
imp 33112 89
imp 33113 89
imp 33103 33114
imp 33115 89
imp 2656 2622
imp 33104 206
imp 33109 940
imp 33119 89
imp 33118 33120
imp 33121 89
imp 33122 89
imp 33117 33123
imp 33124 89
imp 33125 119
imp 33116 33126
all 33127
all 33128
spec 2925 127 4850
spec 33129 1 33130
spec 33102 183 33131
spec 33081 6 33132
imp 14949 920
= 2617 142
imp 33135 89
all 33136
imp 33137 89
imp 33138 22740
imp 33139 89
imp 33134 33140
imp 33141 89
= 313 208
imp 1189 33143
imp 1447 33060
imp 824 33079
imp 33146 89
imp 33145 33147
imp 33148 89
imp 33149 89
imp 33144 33150
imp 33151 89
imp 33142 33152
imp 1468 2927
imp 1397 2929
imp 1882 2931
imp 33156 89
imp 33155 33157
imp 33158 89
imp 33159 89
imp 33154 33160
imp 33161 89
imp 31324 33162
all 33163
spec 2941 127 4850
spec 33164 17 33165
spec 33153 1 33166
mp 2727 33167 4850
mp 33057 33133 33168
imp 1189 17229
imp 1447 33049
imp 824 14158
imp 33172 89
imp 33171 33173
imp 33174 89
imp 33175 89
imp 33170 33176
imp 33177 89
imp 2626 33178
spec 33164 5 33165
spec 33179 1 33180
mp 2951 33181 4850
mp 33047 33169 33182
mp 33036 33038 33183
intro 33184
intro 33185
gen 33186
gen 33187
gen 33188
gen 33189
mp 2957 33035 33190
intro 33191
imp 770 89
= 695 183
imp 33194 89
all 33195
imp 33196 89
mp 2708 4850 4850
intro 33198
intro 33199
mp 2710 4850 33200
intro 33201
dne 33202
mp 132 33203 4850
subst 967 1 6 33204 5788
= 6 17
imp 33206 2929
= 6 6
imp 33197 33208
imp 33209 89
imp 33207 33210
imp 33211 89
= 19441 127
imp 33213 89
all 33214
imp 33215 89
= 6 3727
imp 33216 33217
= 695 127
imp 33219 89
all 33220
imp 33221 89
spec 196 17 4850
= 592 313
imp 33224 89
all 33225
imp 33226 89
imp 2886 1487
imp 33227 33228
spec 29089 6 29090
spec 33229 17 33230
mp 33197 33231 4850
= 184 2013
imp 33233 89
all 33234
imp 33235 89
= 695 2125
imp 33237 89
all 33238
imp 33239 89
= 3992 5
imp 33241 89
all 33242
imp 33243 89
imp 33244 2886
imp 33240 33245
spec 17578 3727 17579
spec 33246 17 33247
spec 117 6 4850
mp 33236 33248 33249
mp 33216 33250 4850
mp 770 33232 33251
mp 33222 33223 33252
intro 33253
dne 33254
intro 33255
mp 33218 4850 33256
= 17 6
imp 17310 89
imp 1487 33259
spec 204 17 4850
spec 33260 6 33261
mp 33197 33262 4850
subst 2622 6 17 4850 17231
mp 33258 33263 33264
intro 33265
dne 33266
intro 33267
mp 33207 4850 33268
intro 17231
mp 33209 33269 33270
intro 33271
mp 33212 33257 33272
intro 33273
subst 33057 6 1 33205 33274
intro 33275
imp 665 32667
spec 190 17 4850
spec 33277 5 33278
mp 132 33279 4850
mp 33197 33276 33280
intro 33281
imp 2886 89
imp 33283 294
spec 2705 5 4850
spec 33284 17 33285
mp 33193 33286 4850
mp 132 33282 33287
mp 2938 4850 33288
intro 33289
mp 2707 4850 4850
intro 33291
intro 33292
mp 2710 4850 33293
intro 33294
dne 33295
mp 770 33296 4850
subst 967 1 5 33297 5788
imp 1234 2929
= 695 17
imp 33300 89
all 33301
imp 33302 89
= 6 5
imp 33303 33304
imp 33305 89
imp 33299 33306
imp 33307 89
imp 770 33208
mp 33309 4850 33270
imp 2886 1197
spec 204 5 4850
spec 33311 17 33312
mp 770 33313 4850
mp 1234 33314 4850
intro 33315
dne 33316
intro 33317
mp 33299 4850 33318
imp 665 2886
imp 1799 33320
spec 17578 17 17579
spec 33321 5 33322
mp 770 33323 4850
= 128 313
imp 33325 89
all 33326
imp 33327 89
imp 1487 665
imp 22911 33329
imp 123 22919
imp 31084 33331
all 33332
spec 140 17 4850
spec 33333 183 33334
spec 33330 5 33335
spec 117 17 4850
mp 33328 33336 33337
mp 33303 33338 4850
mp 132 33324 33339
mp 20436 20437 33340
intro 33341
dne 33342
intro 33343
mp 33305 33319 33344
intro 33345
mp 33308 33310 33346
intro 33347
subst 33057 5 1 33298 33348
mp 2938 4850 33349
intro 33350
mp 33193 33290 33351
intro 33352
dne 33353
intro 33354
gen 33355
gen 33356
gen 33357
mp 2942 33192 33358
intro 33359
imp 1799 89
imp 2899 89
mp 2904 4850 4850
subst 967 1 17 33363 5788
subst 1196 17 1 33364 33363
intro 33365
imp 14970 824
imp 22919 33367
spec 225 127 4850
spec 33368 17 33369
imp 3964 393
spec 2705 17 4850
spec 33371 127 33372
mp 33361 33373 4850
mp 147 33370 33374
subst 1447 127 17 4850 27589
mp 2899 4850 33376
intro 33377
mp 14944 33375 33378
mp 2904 33366 33379
mp 119 4850 33380
intro 33381
mp 2899 4850 4850
subst 967 1 0 33383 5788
subst 1196 0 1 33384 33383
mp 119 4850 33385
intro 33386
mp 33362 33382 33387
intro 33388
dne 33389
mp 119 4850 33390
intro 33391
subst 967 1 183 15119 5788
subst 1196 183 1 33393 15119
mp 119 4850 33394
intro 33395
mp 33361 33392 33396
intro 33397
dne 33398
intro 33399
mp 2914 4850 4850
intro 33401
intro 33402
mp 2916 4850 33403
intro 33404
dne 33405
mp 2914 33400 33406
intro 33407
mp 2913 4850 4850
intro 33409
intro 33410
mp 2916 4850 33411
intro 33412
dne 33413
mp 2913 33408 33414
intro 33415
mp 2917 4850 4850
intro 33417
intro 33418
mp 2919 4850 33419
intro 33420
dne 33421
mp 2917 33416 33422
intro 33423
mp 2912 4850 4850
intro 33425
intro 33426
mp 2919 4850 33427
intro 33428
dne 33429
mp 2912 33424 33430
intro 33431
mp 2920 33432 4850
intro 33433
mp 2905 4850 4850
intro 33435
intro 33436
mp 2907 4850 33437
intro 33438
dne 33439
mp 2905 33434 33440
intro 33441
mp 2900 4850 4850
intro 33443
intro 33444
mp 2907 4850 33445
intro 33446
dne 33447
mp 2900 33442 33448
intro 33449
mp 2908 4850 4850
intro 33451
intro 33452
mp 2910 4850 33453
intro 33454
dne 33455
mp 2908 33450 33456
intro 33457
mp 2898 4850 4850
intro 33459
intro 33460
mp 2910 4850 33461
intro 33462
dne 33463
mp 2898 33458 33464
intro 33465
mp 2911 33466 4850
intro 33467
intro 33468
gen 33469
gen 33470
gen 33471
gen 33472
mp 2926 33360 33473
intro 33474
= 7 183
imp 33476 89
all 33477
imp 33478 89
mp 2719 4850 4850
intro 33480
intro 33481
mp 2721 4850 33482
intro 33483
dne 33484
mp 147 33485 4850
subst 940 5 183 33486 8807
= 15816 6
imp 33488 89
all 33489
imp 33490 89
imp 1487 33491
spec 190 183 4850
spec 33492 1 33493
mp 2886 33494 4850
subst 33479 183 5 33487 33495
intro 33496
mp 2887 4850 33497
imp 33491 1487
spec 282 183 4850
spec 33499 1 33500
subst 33479 5 183 33486 4850
mp 19487 33501 33502
intro 33503
mp 2888 33498 33504
intro 33505
intro 33506
mp 147 33507 33374
mp 2891 4850 33508
intro 33509
mp 2717 4850 4850
intro 33511
intro 33512
mp 2721 4850 33513
intro 33514
dne 33515
mp 1799 33516 4850
subst 940 5 17 33517 8807
spec 29089 1 29090
spec 17577 208 33519
mp 2886 33520 4850
spec 117 1 4850
mp 117 33521 33522
subst 33479 17 5 33518 33523
intro 33524
mp 2887 4850 33525
imp 22919 1487
imp 14949 33527
spec 29089 127 29090
spec 33528 1 33529
mp 1799 33530 4850
mp 665 33531 4850
intro 33532
mp 2888 33526 33533
intro 33534
mp 2891 4850 33535
intro 33536
mp 33361 33510 33537
intro 33538
dne 33539
intro 33540
intro 33541
gen 33542
gen 33543
gen 33544
gen 33545
mp 2897 33475 33546
intro 33547
mp 33197 33262 33280
subst 967 1 17 4850 5788
subst 17310 1 6 33204 33550
mp 33258 33549 33551
intro 33552
intro 33553
mp 132 33554 33287
mp 2878 4850 33555
intro 33556
subst 31131 5 1 33298 33314
mp 2878 4850 33558
intro 33559
mp 33193 33557 33560
intro 33561
dne 33562
intro 33563
gen 33564
gen 33565
gen 33566
mp 2882 33548 33567
intro 33568
imp 409 89
spec 367 1 4850
= 246 183
imp 33572 89
all 33573
imp 33574 89
= 246 313
imp 33576 89
all 33577
imp 33578 89
imp 2886 259
imp 33579 33580
imp 123 259
imp 255 33582
all 33583
spec 140 51 4850
spec 33584 6 33585
spec 33581 1 33586
imp 112 250
spec 190 0 4850
spec 33588 5 33589
mp 20441 33590 20451
mp 33575 33587 33591
mp 201 33592 4850
mp 259 33571 33593
imp 1148 1196
imp 665 16633
imp 33596 89
imp 33595 33597
imp 33598 89
imp 33599 89
all 33600
imp 33601 89
spec 33600 1 4850
= 208 208
imp 136 33604
= 208 1
imp 453 33606
spec 196 1 4850
imp 665 201
imp 1239 33609
imp 123 2886
imp 33303 33611
all 33612
spec 140 208 4850
spec 33613 17 33614
spec 33610 1 33615
mp 453 33616 4850
mp 136 33617 4850
mp 195 33608 33618
intro 33619
dne 33620
intro 33621
mp 33607 4850 33622
refl 208
law 33624
intro 33625
mp 33605 33623 33626
intro 33627
subst 2951 208 5 10269 33628
mp 2871 33603 33629
intro 33630
intro 33631
imp 32667 665
spec 282 17 4850
spec 33633 1 33634
subst 1487 5 208 4850 4850
mp 19713 33635 33636
mp 136 33632 33637
mp 33602 4850 33638
intro 33639
gen 33640
mp 211 33594 33641
intro 33642
dne 33643
intro 33644
spec 19707 1 19708
spec 2705 1 4850
spec 2704 5 33647
mp 33570 33648 4850
mp 123 33646 33649
subst 940 5 1 4850 8807
mp 967 4850 33651
intro 33652
mp 202 33650 33653
mp 201 33645 33654
mp 2874 4850 33655
intro 33656
= 1 1
imp 409 33658
= 1 208
imp 123 33660
imp 33661 89
imp 33659 33662
imp 33663 89
spec 2872 1 4850
intro 5788
mp 33659 4850 33666
imp 136 201
imp 770 33668
spec 33613 5 33614
spec 33669 1 33670
mp 409 33671 4850
mp 123 33672 4850
mp 195 33608 33673
intro 33674
dne 33675
intro 33676
mp 33661 33667 33677
intro 33678
mp 33664 33665 33679
intro 33680
mp 2874 4850 33681
intro 33682
mp 33570 33657 33683
intro 33684
dne 33685
intro 33686
gen 33687
gen 33688
mp 2877 33569 33689
intro 33690
imp 33479 2793
all 33692
imp 2997 2851
all 33694
all 33695
imp 33696 89
all 33697
imp 33698 89
imp 33699 89
all 33700
imp 33701 89
imp 33693 33702
imp 2861 33703
all 33704
imp 729 30898
imp 33706 89
imp 33707 89
imp 2985 33708
imp 33709 89
imp 33710 89
all 33711
imp 33712 89
imp 33713 89
all 33714
imp 33715 89
imp 33716 89
all 33717
imp 33718 89
imp 2108 33719
all 33720
imp 3020 30877
imp 33722 89
imp 33723 89
imp 3123 33724
imp 33725 89
imp 33726 89
all 33727
imp 33728 89
imp 33729 89
all 33730
imp 33731 89
imp 355 33732
imp 2009 33733
all 33734
all 33735
imp 33736 89
all 33737
imp 33738 89
imp 33739 89
all 33740
imp 33741 89
imp 33721 33742
ind 2861
imp 20274 2790
imp 2009 33745
all 33746
all 33747
imp 33748 89
all 33749
imp 33750 89
spec 33740 0 4850
imp 20343 33716
imp 2009 33753
all 33754
all 33755
spec 33749 0 4850
mp 33756 33757 20459
intro 33758
mp 33751 33752 33759
intro 33760
intro 33761
mp 33743 33744 33762
imp 33732 89
all 33764
imp 33765 89
imp 317 33766
spec 33767 1 4850
= 25 183
imp 33769 89
all 33770
imp 33771 89
spec 33669 6 33670
mp 409 33773 4850
spec 117 5 4850
mp 33772 33774 33775
mp 33479 33768 33776
intro 33777
gen 33778
mp 2795 4850 33779
imp 27574 89
imp 3422 33781
imp 33782 89
imp 33783 89
imp 27569 33784
imp 33785 89
imp 33786 89
all 33787
imp 33788 89
imp 33789 89
all 33790
imp 33791 89
imp 355 33792
imp 2063 33793
all 33794
all 33795
imp 33796 89
all 33797
imp 33798 89
imp 33799 89
all 33800
imp 33801 89
imp 31433 1676
= 5289 142
imp 33804 89
all 33805
imp 33806 89
imp 33807 2764
imp 33808 89
imp 33803 33809
imp 33810 89
imp 5701 31855
imp 33812 89
imp 33813 89
imp 33811 33814
imp 33815 89
imp 33816 89
all 33817
imp 33818 89
imp 33819 89
all 33820
imp 33821 89
imp 355 33822
imp 4104 33823
all 33824
all 33825
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 27283 33724
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
imp 33837 89
all 33838
imp 33839 89
imp 33840 89
all 33841
= 695 313
imp 33843 89
all 33844
imp 33845 89
= 7 591
imp 33847 89
all 33848
imp 33849 89
imp 2850 89
all 33851
imp 33852 89
imp 33850 33853
spec 33854 17 4850
spec 107 183 4850
mp 33846 33855 33856
imp 21566 31879
imp 33858 89
imp 33859 89
imp 31873 33860
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
imp 33865 89
all 33866
imp 33867 89
imp 355 33868
imp 15844 33869
all 33870
all 33871
imp 33872 89
all 33873
imp 33874 89
imp 33875 89
all 33876
imp 33877 89
imp 3075 19211
all 33879
all 33880
imp 33881 89
imp 16194 33882
imp 33883 89
imp 33884 89
all 33885
imp 33886 89
imp 33887 89
all 33888
imp 3156 730
all 33890
all 33891
imp 33892 89
imp 16661 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
imp 33898 89
all 33899
imp 33900 89
imp 762 355
imp 713 33902
all 33903
all 33904
imp 33905 89
imp 709 33906
imp 33907 89
imp 33908 89
all 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
all 33914
= 2190 722
imp 33916 89
all 33917
imp 33918 89
imp 33919 89
imp 719 33920
imp 33921 89
imp 33922 355
imp 713 33923
all 33924
all 33925
imp 33926 89
imp 709 33927
imp 33928 89
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
all 33933
imp 33934 89
all 33935
all 33936
spec 745 17 4850
spec 33937 5 33938
spec 33915 127 33939
spec 33901 1 33940
imp 24019 89
imp 3401 33942
imp 33943 89
imp 33944 89
imp 32854 33945
imp 33946 89
imp 33947 89
all 33948
imp 33949 89
imp 33950 89
all 33951
imp 33952 89
imp 355 33953
imp 15922 33954
all 33955
all 33956
imp 33957 89
all 33958
imp 33959 89
imp 33960 89
all 33961
imp 33962 89
imp 32841 1676
= 6537 142
imp 33965 89
all 33966
imp 33967 89
imp 33968 2764
imp 33969 89
imp 33964 33970
imp 33971 89
imp 26199 89
imp 9837 33973
imp 33974 89
imp 33975 89
imp 33972 33976
imp 33977 89
imp 33978 89
all 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 355 33984
imp 8505 33985
all 33986
all 33987
imp 33988 89
all 33989
imp 33990 89
imp 33991 89
all 33992
imp 33993 89
imp 17344 33953
imp 15922 33995
all 33996
all 33997
imp 33998 89
all 33999
imp 34000 89
spec 33992 5 4850
spec 33999 1 4850
imp 29050 33945
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
imp 34008 89
all 34009
imp 34010 89
imp 1968 34011
imp 4713 34012
imp 762 33984
imp 4431 34014
all 34015
spec 34016 5 4850
spec 34013 1 34017
mp 3075 34018 4850
imp 762 3169
imp 4431 34020
all 34021
all 34022
imp 3020 558
imp 3504 34024
all 34025
all 34026
imp 654 1968
imp 4713 34028
imp 34027 34029
imp 2824 729
imp 3516 34031
all 34032
all 34033
imp 3169 762
imp 4431 34035
imp 34034 34036
all 34037
imp 3422 762
imp 541 34039
all 34040
all 34041
imp 558 3020
imp 770 34043
imp 34042 34044
all 34045
all 34046
imp 5701 19619
imp 541 34048
all 34049
all 34050
imp 19630 2824
imp 770 34052
imp 34051 34053
all 34054
all 34055
all 34056
imp 21566 558
imp 541 34058
all 34059
all 34060
imp 777 3422
imp 770 34062
imp 34061 34063
all 34064
all 34065
all 34066
all 34067
imp 31721 558
imp 541 34069
all 34070
all 34071
imp 777 22185
imp 770 34073
imp 34072 34074
all 34075
all 34076
all 34077
all 34078
all 34079
spec 786 542 4850
spec 34080 394 34081
spec 34068 127 34082
spec 34057 17 34083
spec 34047 549 34084
spec 34038 5 34085
spec 34030 1 34086
mp 34023 34087 4850
mp 3075 34088 4850
mp 355 34089 4850
mp 558 34019 34090
intro 34091
mp 3075 34092 19719
mp 33868 4850 34093
intro 34094
imp 29007 920
imp 29012 22740
imp 34097 89
imp 34096 34098
imp 34099 89
imp 34100 89
imp 3401 34101
imp 34102 89
imp 34103 89
imp 24556 34104
imp 34105 89
imp 34106 89
all 34107
imp 34108 89
imp 34109 89
all 34110
imp 34111 89
= 5257 3302
imp 34113 89
all 34114
imp 34115 89
= 5 2190
imp 34116 34117
= 6291 2548
imp 34119 89
all 34120
imp 34121 89
= 5 5222
imp 34122 34123
imp 34124 89
imp 34118 34125
imp 34126 89
imp 34127 33945
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
imp 34132 89
all 34133
imp 34134 89
= 820 19830
imp 34136 89
all 34137
imp 34138 89
+ 19835 394
= 142 34140
imp 34141 89
all 34142
imp 34143 89
imp 34144 89
imp 34139 34145
imp 34146 89
= 1878 19857
imp 34148 89
all 34149
imp 34150 89
+ 19862 542
= 394 34152
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
imp 34151 34157
imp 34158 89
imp 19882 14989
imp 34159 34160
spec 19915 142 19941
spec 34161 1 34162
mp 34147 34163 4850
mp 19843 34164 20003
subst 34135 142 1 34165 4850
subst 34112 549 5 19775 34166
mp 33868 4850 34167
intro 34168
mp 19425 34095 34169
intro 34170
dne 34171
intro 34172
intro 34173
gen 34174
gen 34175
mp 33872 34003 34176
intro 34177
mp 34001 34002 34178
intro 34179
intro 34180
mp 33881 4850 4850
intro 34182
intro 34183
mp 33883 4850 34184
intro 34185
dne 34186
mp 33881 34181 34187
intro 34188
mp 16194 4850 4850
intro 34190
intro 34191
mp 33883 4850 34192
intro 34193
dne 34194
mp 16194 34189 34195
intro 34196
mp 33884 34197 4850
mp 33994 4850 34198
intro 34199
gen 34200
mp 33886 4850 34201
intro 34202
dne 34203
mp 33963 4850 34204
intro 34205
gen 34206
mp 33889 33941 34207
intro 34208
dne 34209
mp 33878 4850 34210
intro 34211
gen 34212
mp 33842 33857 34213
intro 34214
dne 34215
mp 33832 4850 34216
intro 34217
gen 34218
mp 2856 4850 34219
intro 34220
dne 34221
mp 33802 4850 34222
intro 34223
gen 34224
mp 2859 33780 34225
intro 34226
dne 34227
intro 34228
intro 34229
gen 34230
mp 33705 33763 34231
gen 34232
gen 34233
gen 34234
gen 34235
mp 2866 33691 34236
intro 34237
* 6 549
s 34239
= 184 34240
imp 34241 89
all 34242
imp 34243 89
* 1 34240
+ 34245 17
= 720 34246
imp 34247 89
all 34248
imp 34249 89
imp 34250 89
imp 34244 34251
imp 34252 89
imp 34253 89
imp 2778 34254
imp 34255 89
imp 34256 89
all 34257
imp 34258 89
imp 34259 89
all 34260
imp 34261 89
imp 409 34262
all 34263
* 6 753
s 34265
= 184 34266
imp 34267 89
all 34268
imp 34269 89
* 1 34266
+ 34271 17
= 2190 34272
imp 34273 89
all 34274
imp 34275 89
imp 34276 89
imp 34270 34277
imp 34278 89
imp 34279 89
imp 2838 34280
imp 34281 89
imp 34282 89
all 34283
imp 34284 89
imp 355 34285
imp 541 34286
all 34287
all 34288
imp 34289 89
all 34290
imp 34291 89
imp 34292 89
all 34293
imp 34294 89
imp 34264 34295
imp 2626 2682
imp 34297 89
imp 34298 89
all 34299
imp 34300 89
imp 34301 89
all 34302
imp 34303 89
imp 409 34304
all 34305
= 184 28057
imp 34307 89
all 34308
imp 34309 89
+ 28062 17
= 2548 34311
imp 34312 89
all 34313
imp 34314 89
imp 34315 89
imp 34310 34316
imp 34317 89
imp 34318 89
imp 2666 34319
imp 34320 89
imp 34321 89
all 34322
imp 34323 89
imp 355 34324
imp 541 34325
all 34326
all 34327
imp 34328 89
all 34329
imp 34330 89
imp 34331 89
all 34332
imp 34333 89
imp 34306 34334
all 34335
= 2190 2634
imp 34337 89
all 34338
imp 34339 89
imp 34340 89
imp 2632 34341
imp 34342 89
imp 34343 89
imp 2626 34344
imp 34345 89
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
all 34350
imp 34351 89
imp 409 34352
all 34353
= 3263 2674
imp 34355 89
all 34356
imp 34357 89
imp 34358 89
imp 2672 34359
imp 34360 89
imp 34361 89
imp 2666 34362
imp 34363 89
imp 34364 89
all 34365
imp 34366 89
imp 355 34367
imp 541 34368
all 34369
all 34370
imp 34371 89
all 34372
imp 34373 89
imp 34374 89
all 34375
imp 34376 89
imp 34354 34377
all 34378
all 34379
spec 2701 127 4850
spec 34380 17 34381
spec 34336 5 34382
spec 34296 1 34383
imp 27479 34254
imp 34385 89
imp 34386 89
all 34387
imp 34388 89
imp 34389 89
all 34390
imp 34391 89
imp 558 89
all 34393
imp 31111 89
= 753 348
imp 34396 89
all 34397
imp 34398 89
imp 34399 89
imp 337 34400
imp 34401 89
imp 34402 89
all 34403
imp 34404 89
all 34405
spec 365 394 4850
spec 34406 142 34407
spec 34395 1 34408
imp 27503 2682
imp 34410 89
imp 34411 89
all 34412
imp 34413 89
imp 34414 89
all 34415
imp 34416 89
spec 34415 1 4850
imp 31148 34393
imp 34419 89
spec 34387 5 4850
mp 31148 4850 4850
mp 558 34422 4850
intro 34423
mp 34420 34421 34424
intro 34425
mp 34389 34418 34426
intro 34427
mp 34417 4850 34428
intro 34429
gen 34430
mp 34394 34409 34431
intro 34432
dne 34433
mp 34392 4850 34434
intro 34435
gen 34436
mp 31079 31093 34437
intro 34438
dne 34439
intro 34440
gen 34441
mp 2652 34384 34442
imp 654 3020
imp 31267 34444
imp 2656 34445
all 34446
all 34447
all 34448
imp 34449 89
all 34450
imp 34451 89
imp 34452 89
all 34453
imp 34454 89
imp 654 2824
imp 23878 34456
imp 2828 34457
all 34458
all 34459
all 34460
imp 34461 89
all 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 21128 3020
imp 31267 34468
imp 2656 34469
all 34470
all 34471
all 34472
imp 34473 89
all 34474
imp 34475 89
spec 34465 5 4850
spec 34474 1 4850
imp 3114 920
imp 3119 22740
imp 34480 89
imp 34479 34481
imp 34482 89
imp 34483 34280
imp 34484 89
imp 34485 89
all 34486
imp 31806 34319
imp 34488 89
imp 34489 89
all 34490
imp 34491 89
imp 2597 34492
imp 2758 34493
* 6 2548
s 34495
= 184 34496
imp 34497 89
all 34498
imp 34499 89
* 1 34496
+ 34501 17
= 3263 34502
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
imp 34500 34507
imp 34508 89
imp 34509 89
imp 31854 34510
imp 34511 89
imp 34512 89
all 34513
imp 34514 89
imp 558 34515
imp 3075 34516
all 34517
spec 34518 17 4850
spec 34494 1 34519
mp 1905 34520 4850
mp 654 34521 4850
= 695 28057
imp 34523 89
all 34524
imp 34525 89
+ 28062 127
= 2548 34527
imp 34528 89
all 34529
imp 34530 89
imp 34531 89
imp 34526 34532
imp 34533 89
imp 3114 2899
imp 3119 29013
imp 34536 89
imp 34535 34537
imp 34538 89
imp 31797 15085
imp 31802 29046
imp 34541 89
imp 34540 34542
imp 34543 89
imp 31806 119
imp 34544 34545
imp 31908 119
imp 31793 34547
all 34548
spec 32742 127 32743
spec 34549 1 34550
spec 34546 17 34551
mp 34483 34552 4850
mp 34539 34553 4850
subst 34534 1 17 34554 4850
intro 34555
mp 34279 4850 4850
intro 34557
intro 34558
mp 34484 4850 34559
intro 34560
dne 34561
mp 34279 34556 34562
intro 34563
mp 34483 4850 4850
intro 34565
intro 34566
mp 34484 4850 34567
intro 34568
dne 34569
mp 34483 34564 34570
intro 34571
mp 34485 34572 4850
mp 3605 4850 34573
intro 34574
gen 34575
mp 34487 34522 34576
intro 34577
dne 34578
intro 34579
intro 34580
intro 34581
gen 34582
gen 34583
gen 34584
mp 2744 34478 34585
intro 34586
mp 34476 34477 34587
intro 34588
mp 34467 4850 34589
intro 34590
gen 34591
mp 2693 4850 34592
intro 34593
dne 34594
mp 34455 4850 34595
intro 34596
gen 34597
mp 2696 34443 34598
intro 34599
dne 34600
gen 34601
gen 34602
gen 34603
gen 34604
mp 2754 34238 34605
intro 34606
mp 2724 4850 4850
intro 34608
intro 34609
mp 2726 4850 34610
intro 34611
dne 34612
mp 147 34613 4850
subst 967 1 183 34614 5788
subst 1196 183 1 34615 33486
intro 34616
mp 147 34617 33374
mp 119 4850 34618
intro 34619
mp 2723 4850 4850
intro 34621
intro 34622
mp 2726 4850 34623
intro 34624
dne 34625
mp 1799 34626 4850
subst 967 1 17 34627 5788
subst 1196 17 1 34628 33517
mp 119 4850 34629
intro 34630
mp 33361 34620 34631
intro 34632
dne 34633
intro 34634
intro 34635
gen 34636
gen 34637
gen 34638
gen 34639
mp 2733 34607 34640
intro 34641
imp 409 33606
imp 123 33604
imp 34644 89
imp 34643 34645
imp 34646 89
spec 2712 208 4850
mp 34643 4850 33677
mp 34644 34649 33626
intro 34650
mp 34647 34648 34651
intro 34652
intro 34653
mp 123 34654 33649
mp 2714 4850 34655
intro 34656
spec 2712 1 4850
mp 33664 34658 33679
intro 34659
mp 2714 4850 34660
intro 34661
mp 33570 34657 34662
intro 34663
dne 34664
gen 34665
gen 34666
mp 2716 34642 34667
intro 34668
imp 219 89
spec 588 5 14693
mp 34670 34671 4850
mp 201 4850 34672
intro 34673
dne 34674
intro 34675
gen 34676
gen 34677
mp 2706 34669 34678
intro 34679
imp 33479 2650
all 34681
imp 2997 2688
all 34683
all 34684
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
all 34689
imp 34690 89
imp 34682 34691
imp 2698 34692
all 34693
* 6 394
s 34695
= 184 34696
imp 34697 89
all 34698
imp 34699 89
* 1 34696
+ 34701 17
= 542 34702
imp 34703 89
all 34704
imp 34705 89
imp 34706 89
imp 34700 34707
imp 34708 89
imp 34709 89
imp 2727 34710
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 2108 34718
all 34719
imp 355 34259
imp 2009 34721
all 34722
all 34723
imp 34724 89
all 34725
imp 34726 89
imp 34727 89
all 34728
imp 34729 89
imp 34720 34730
ind 2698
imp 20274 2647
imp 2009 34733
all 34734
all 34735
imp 34736 89
all 34737
imp 34738 89
spec 34728 0 4850
imp 20343 34715
imp 2009 34741
all 34742
all 34743
spec 34737 0 4850
mp 34744 34745 20459
intro 34746
mp 34739 34740 34747
intro 34748
intro 34749
mp 34731 34732 34750
imp 317 34262
spec 34752 1 4850
mp 33479 34753 33776
intro 34754
gen 34755
mp 2652 4850 34756
imp 2063 34286
all 34758
all 34759
imp 34760 89
all 34761
imp 34762 89
imp 34763 89
all 34764
imp 34765 89
imp 27574 34319
imp 34767 89
imp 34768 89
all 34769
imp 34770 89
imp 355 34771
imp 4104 34772
all 34773
all 34774
imp 34775 89
all 34776
imp 34777 89
imp 34778 89
all 34779
imp 34780 89
imp 14958 1447
= 2770 394
imp 34783 89
all 34784
imp 34785 89
imp 34786 22943
imp 34787 89
imp 34782 34788
imp 34789 89
imp 34790 34254
imp 34791 89
imp 34792 89
all 34793
imp 34794 89
imp 34795 89
all 34796
imp 2687 89
all 34798
imp 34799 89
imp 33850 34800
spec 34801 17 4850
mp 33846 34802 33856
imp 355 34515
imp 15844 34804
all 34805
all 34806
imp 34807 89
all 34808
imp 34809 89
imp 34810 89
all 34811
imp 34812 89
* 6 3263
s 34814
= 184 34815
imp 34816 89
all 34817
imp 34818 89
* 1 34815
+ 34820 17
= 3302 34821
imp 34822 89
all 34823
imp 34824 89
imp 34825 89
imp 34819 34826
imp 34827 89
imp 34828 89
imp 31878 34829
imp 34830 89
imp 34831 89
all 34832
imp 34833 89
imp 355 34834
imp 15922 34835
all 34836
all 34837
imp 34838 89
all 34839
imp 34840 89
imp 34841 89
all 34842
imp 34843 89
imp 32037 89
imp 24019 34845
imp 34846 89
imp 34847 89
all 34848
imp 34849 89
imp 355 34850
imp 8505 34851
all 34852
all 34853
imp 34854 89
all 34855
imp 34856 89
imp 34857 89
all 34858
imp 34859 89
imp 17344 34834
imp 15922 34861
all 34862
all 34863
imp 34864 89
all 34865
imp 34866 89
spec 34858 5 4850
spec 34865 1 4850
imp 31433 920
imp 33807 22740
imp 34871 89
imp 34870 34872
imp 34873 89
imp 34874 34829
imp 34875 89
imp 34876 89
all 34877
imp 34878 89
imp 1968 34879
imp 4713 34880
imp 762 34850
imp 4431 34882
all 34883
spec 34884 5 4850
spec 34881 1 34885
mp 3075 34886 4850
mp 558 34887 34090
intro 34888
mp 3075 34889 19719
mp 34515 4850 34890
intro 34891
= 695 34815
imp 34893 89
all 34894
imp 34895 89
+ 34820 127
= 3302 34897
imp 34898 89
all 34899
imp 34900 89
imp 34901 89
imp 34896 34902
imp 34903 89
imp 34904 89
imp 32494 34905
imp 34906 89
imp 34907 89
all 34908
imp 34909 89
= 5223 2548
imp 34911 89
all 34912
imp 34913 89
imp 34914 10125
= 5289 2190
imp 34916 89
all 34917
imp 34918 89
= 1 3174
imp 34919 34920
imp 34921 89
imp 34915 34922
imp 34923 89
imp 34924 34829
imp 34925 89
imp 34926 89
all 34927
imp 34928 89
subst 34929 142 1 34165 4850
subst 34910 549 5 19775 34930
mp 34515 4850 34931
intro 34932
mp 19425 34892 34933
intro 34934
dne 34935
intro 34936
intro 34937
gen 34938
gen 34939
mp 34807 34869 34940
intro 34941
mp 34867 34868 34942
intro 34943
intro 34944
mp 33881 34945 34187
intro 34946
mp 16194 34947 34195
intro 34948
mp 33884 34949 4850
mp 34860 4850 34950
intro 34951
gen 34952
mp 33886 4850 34953
intro 34954
dne 34955
mp 34844 4850 34956
intro 34957
gen 34958
mp 33889 33941 34959
intro 34960
dne 34961
mp 34813 4850 34962
intro 34963
gen 34964
mp 34797 34803 34965
intro 34966
dne 34967
mp 34781 4850 34968
intro 34969
gen 34970
mp 2693 4850 34971
intro 34972
dne 34973
mp 34766 4850 34974
intro 34975
gen 34976
mp 2696 34757 34977
intro 34978
dne 34979
intro 34980
intro 34981
gen 34982
mp 34694 34751 34983
gen 34984
gen 34985
gen 34986
mp 2702 34680 34987
intro 34988
imp 17133 21457
imp 34990 89
imp 34991 89
imp 2005 34992
imp 34993 89
imp 34994 89
all 34995
imp 34996 89
imp 34997 89
all 34998
imp 34999 89
imp 31836 27825
imp 35001 89
imp 35002 89
imp 35000 35003
imp 35004 89
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
imp 4611 4638
imp 35012 89
imp 35013 89
imp 2005 35014
imp 35015 89
imp 35016 89
all 35017
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
* 1877 549
s 35023
= 7 35024
imp 35025 89
all 35026
imp 35027 89
* 1 35024
+ 35029 5
= 720 35030
imp 35031 89
all 35032
imp 35033 89
imp 35034 89
imp 35028 35035
imp 35036 89
imp 35037 23606
imp 35038 89
imp 35039 89
imp 35022 35040
imp 35041 89
imp 35042 89
all 35043
imp 35044 89
imp 35045 89
all 35046
imp 35047 89
= 184 17753
imp 35049 89
all 35050
imp 35051 89
+ 17758 17
= 142 35053
imp 35054 89
all 35055
imp 35056 89
imp 35057 89
imp 35052 35058
imp 35059 89
= 2124 17629
imp 35061 89
all 35062
imp 35063 89
+ 17634 69
= 142 35065
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
imp 35064 35070
imp 35071 89
imp 35072 89
imp 35037 35073
imp 35074 89
imp 35075 89
imp 35060 35076
imp 35077 89
imp 35078 89
all 35079
imp 35080 89
imp 35081 89
all 35082
= 592 591
imp 35084 89
all 35085
imp 35086 89
spec 2513 127 4850
spec 107 313 4850
mp 35087 35088 35089
imp 3189 21611
imp 35091 89
imp 35092 89
imp 2005 35093
imp 35094 89
imp 35095 89
all 35096
imp 35097 89
imp 35098 89
all 35099
imp 35100 89
* 873 720
s 35102
= 7 35103
imp 35104 89
all 35105
imp 35106 89
* 1 35103
+ 35108 5
= 753 35109
imp 35110 89
all 35111
imp 35112 89
imp 35113 89
imp 35107 35114
imp 35115 89
= 394 59
imp 35117 89
imp 35116 35118
imp 35119 89
imp 35120 89
imp 35101 35121
imp 35122 89
imp 35123 89
all 35124
imp 35125 89
imp 35126 89
all 35127
imp 35128 89
imp 10373 21695
imp 35130 89
imp 35131 89
imp 2005 35132
imp 35133 89
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
all 35138
imp 35139 89
* 3931 753
s 35141
= 7 35142
imp 35143 89
all 35144
imp 35145 89
* 1 35142
+ 35147 5
= 2190 35148
imp 35149 89
all 35150
imp 35151 89
imp 35152 89
imp 35146 35153
imp 35154 89
imp 35155 9382
imp 35156 89
imp 35157 89
imp 35140 35158
imp 35159 89
imp 35160 89
all 35161
imp 35162 89
imp 35163 89
all 35164
imp 35165 89
= 820 3176
imp 35167 89
all 35168
imp 35169 89
+ 3181 394
= 17 35171
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
imp 35170 35176
imp 35177 89
imp 35178 21611
imp 35179 89
imp 35180 89
imp 2005 35181
imp 35182 89
imp 35183 89
all 35184
imp 35185 89
imp 35186 89
all 35187
imp 35188 89
= 394 70
imp 35190 89
imp 35116 35191
imp 35192 89
imp 35193 89
imp 35189 35194
imp 35195 89
imp 35196 89
all 35197
imp 35198 89
spec 35164 5 4850
spec 35197 1 4850
= 394 1998
imp 35202 89
all 35203
imp 35204 89
imp 35205 89
imp 1996 35206
imp 35207 89
= 394 16654
imp 35209 89
all 35210
imp 35211 89
imp 35212 89
imp 16652 35213
imp 35214 89
= 720 2133
imp 35216 89
all 35217
imp 35218 89
imp 35219 89
imp 2131 35220
imp 35221 89
imp 35222 89
imp 5619 35223
imp 35224 89
imp 35225 89
imp 19926 35226
imp 35227 89
imp 35228 89
all 35229
imp 35230 89
imp 35231 89
all 35232
imp 35233 89
imp 1857 35234
all 35235
imp 35236 89
imp 35215 35237
imp 35238 89
imp 35239 89
imp 35208 35240
imp 35241 89
imp 35242 89
all 35243
imp 35244 89
spec 35020 127 4850
= 2124 19451
imp 35247 89
all 35248
imp 35249 89
+ 19456 69
= 549 35251
imp 35252 89
all 35253
imp 35254 89
imp 35255 89
imp 35250 35256
imp 35257 89
imp 35258 89
imp 2557 35259
imp 35260 89
imp 35261 89
imp 3478 35262
imp 35263 89
imp 35264 89
all 35265
imp 35266 89
imp 35267 89
all 35268
imp 35269 89
imp 799 35270
all 35271
imp 35272 89
imp 35060 35273
imp 35274 89
imp 35275 89
imp 20719 35276
imp 35277 89
spec 35243 17 4850
mp 20719 4850 4850
mp 35060 4850 4850
* 2125 549
s 35282
= 2124 35283
imp 35284 89
all 35285
imp 35286 89
* 1 35283
+ 35288 69
= 720 35289
imp 35290 89
all 35291
imp 35292 89
imp 35293 89
imp 35287 35294
imp 35295 89
imp 35296 89
imp 5619 35297
imp 35298 89
imp 35299 89
imp 25681 35300
imp 35301 89
imp 35302 89
all 35303
imp 35304 89
imp 35305 89
all 35306
imp 35307 89
imp 31529 35308
spec 35309 1 4850
imp 17569 201
imp 3075 35311
spec 33613 542 33614
spec 35312 1877 35313
mp 799 35314 4850
mp 17565 35315 17583
mp 31502 35310 35316
intro 35317
gen 35318
mp 35272 35281 35319
intro 35320
mp 35275 35280 35321
intro 35322
mp 35278 35279 35323
intro 35324
mp 35245 35246 35325
intro 35326
mp 35022 4850 35327
mp 35037 4850 4850
= 1878 17658
imp 35330 89
all 35331
imp 35332 89
+ 17663 542
= 394 35334
imp 35335 89
all 35336
imp 35337 89
imp 35338 89
imp 35333 35339
imp 35340 89
imp 17683 14989
imp 35341 35342
* 8509 394
s 35344
= 184 35345
imp 35346 89
all 35347
imp 35348 89
* 1 35345
+ 35350 17
= 542 35351
imp 35352 89
all 35353
imp 35354 89
imp 35355 89
imp 35349 35356
imp 35357 89
= 7 35345
imp 35359 89
all 35360
imp 35361 89
+ 35350 5
= 542 35363
imp 35364 89
all 35365
imp 35366 89
imp 35367 89
imp 35362 35368
imp 35369 89
imp 35370 119
imp 35358 35371
all 35372
spec 19919 593 19940
spec 35373 142 35374
spec 35343 59 35375
mp 17642 35376 4850
mp 35072 35377 4850
mp 23605 35329 35378
intro 35379
mp 35039 35328 35380
intro 35381
mp 35042 35201 35382
intro 35383
mp 35199 35200 35384
intro 35385
intro 35386
mp 35072 4850 4850
intro 35388
intro 35389
mp 35074 4850 35390
intro 35391
dne 35392
mp 35072 35387 35393
intro 35394
intro 35329
intro 35396
mp 35074 4850 35397
intro 35398
dne 35399
mp 35037 35395 35400
intro 35401
mp 35075 4850 4850
intro 35403
intro 35404
mp 35077 4850 35405
intro 35406
dne 35407
mp 35075 35402 35408
intro 35409
intro 35281
intro 35411
mp 35077 4850 35412
intro 35413
dne 35414
mp 35060 35410 35415
intro 35416
mp 35078 35417 4850
mp 35166 4850 35418
intro 35419
gen 35420
mp 35080 4850 35421
intro 35422
dne 35423
mp 35129 4850 35424
intro 35425
gen 35426
mp 35083 35090 35427
intro 35428
dne 35429
intro 35430
mp 2514 4850 4850
intro 35432
intro 35433
mp 2516 4850 35434
intro 35435
dne 35436
mp 2514 35431 35437
intro 35438
mp 2516 4850 17829
intro 35440
dne 35441
mp 2366 35439 35442
intro 35443
mp 2517 4850 4850
intro 35445
intro 35446
mp 2519 4850 35447
intro 35448
dne 35449
mp 2517 35444 35450
intro 35451
mp 2519 4850 18795
intro 35453
dne 35454
mp 2005 35452 35455
intro 35456
mp 2520 35457 4850
mp 35048 4850 35458
intro 35459
gen 35460
mp 2522 4850 35461
intro 35462
dne 35463
mp 35011 4850 35464
intro 35465
gen 35466
mp 2525 4850 35467
intro 35468
dne 35469
intro 35470
gen 35471
gen 35472
gen 35473
gen 35474
mp 2615 34989 35475
intro 35476
mp 2492 4850 4850
intro 35478
intro 35479
mp 2494 4850 35480
intro 35481
dne 35482
mp 2492 21196 35483
intro 35484
mp 2494 4850 21144
intro 35486
dne 35487
mp 2340 35485 35488
intro 35489
mp 2495 4850 4850
intro 35491
intro 35492
mp 2497 4850 35493
intro 35494
dne 35495
mp 2495 35490 35496
intro 35497
mp 2497 4850 18795
intro 35499
dne 35500
mp 2005 35498 35501
intro 35502
mp 2498 35503 4850
mp 21192 4850 35504
intro 35505
gen 35506
mp 2500 4850 35507
intro 35508
dne 35509
mp 21191 4850 35510
intro 35511
gen 35512
mp 2503 4850 35513
intro 35514
dne 35515
intro 35516
gen 35517
gen 35518
gen 35519
mp 2508 35477 35520
intro 35521
spec 2477 1 4850
spec 2462 208 4850
mp 33604 35524 33625
intro 35525
intro 35526
gen 35527
mp 2466 35523 35528
gen 35529
mp 2479 35522 35530
intro 35531
imp 33479 2464
all 35533
imp 2997 2467
all 35535
all 35536
imp 35537 89
all 35538
imp 35539 89
imp 35540 89
all 35541
imp 35542 89
imp 35534 35543
imp 2477 35544
all 35545
imp 2108 2464
all 35547
imp 2009 2467
all 35549
all 35550
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 35548 35557
ind 2477
imp 20274 818
imp 2009 35560
all 35561
all 35562
imp 35563 89
all 35564
imp 35565 89
spec 35555 0 4850
imp 20343 818
imp 2009 35568
all 35569
all 35570
spec 35564 0 4850
mp 35571 35572 20459
intro 35573
mp 35566 35567 35574
intro 35575
intro 35576
mp 35558 35559 35577
imp 317 2464
spec 35579 1 4850
mp 33479 35580 33776
intro 35581
gen 35582
mp 2466 4850 35583
imp 2063 2467
all 35585
all 35586
imp 35587 89
all 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 4104 2467
all 35594
all 35595
imp 35596 89
all 35597
imp 35598 89
imp 35599 89
all 35600
imp 35601 89
imp 22740 89
all 35603
imp 33850 2464
spec 35605 17 4850
mp 33846 35606 33856
imp 15844 2467
all 35608
all 35609
imp 35610 89
all 35611
imp 35612 89
imp 35613 89
all 35614
imp 35615 89
imp 15922 2467
all 35617
all 35618
imp 35619 89
all 35620
imp 35621 89
imp 35622 89
all 35623
imp 35624 89
imp 8505 2467
all 35626
all 35627
imp 35628 89
all 35629
imp 35630 89
imp 35631 89
all 35632
imp 35633 89
imp 17344 818
imp 15922 35635
all 35636
all 35637
imp 35638 89
all 35639
imp 35640 89
spec 35632 5 4850
spec 35639 1 4850
imp 1968 2622
imp 4713 35644
imp 4431 22946
all 35646
spec 35647 5 4850
spec 35645 1 35648
mp 3075 35649 4850
mp 558 35650 34090
intro 35651
mp 3075 35652 19719
mp 818 4850 35653
intro 35654
subst 32481 142 1 34165 4850
subst 209 549 5 19775 35656
mp 818 4850 35657
intro 35658
mp 19425 35655 35659
intro 35660
dne 35661
intro 35662
intro 35663
gen 35664
gen 35665
mp 35610 35643 35666
intro 35667
mp 35641 35642 35668
intro 35669
intro 35670
mp 33881 35671 34187
intro 35672
mp 16194 35673 34195
intro 35674
mp 33884 35675 4850
mp 35634 4850 35676
intro 35677
gen 35678
mp 33886 4850 35679
intro 35680
dne 35681
mp 35625 4850 35682
intro 35683
gen 35684
mp 33889 33941 35685
intro 35686
dne 35687
mp 35616 4850 35688
intro 35689
gen 35690
mp 35604 35607 35691
intro 35692
dne 35693
mp 35602 4850 35694
intro 35695
gen 35696
mp 2472 4850 35697
intro 35698
dne 35699
mp 35593 4850 35700
intro 35701
gen 35702
mp 2475 35584 35703
intro 35704
dne 35705
intro 35706
intro 35707
gen 35708
mp 35546 35578 35709
mp 2478 35532 35710
intro 35711
imp 4153 119
imp 22728 35713
all 35714
all 35715
imp 2460 35716
all 35717
imp 2352 119
imp 8729 35719
all 35720
all 35721
ind 2460
spec 2353 1 4850
mp 2352 35724 4850
subst 967 1 51 35725 5788
subst 1196 51 1 35726 8805
intro 35727
intro 35728
gen 35729
gen 35730
mp 35722 35723 35731
= 17 318
imp 35733 89
imp 17979 35734
imp 35735 89
imp 35736 89
all 35737
= 5 601
imp 35739 89
imp 22852 35740
imp 35741 89
imp 35742 89
all 35743
imp 35744 89
imp 17931 35745
spec 2419 17 4850
spec 35746 5 35747
mp 22728 35748 4850
= 17 601
imp 35750 89
imp 22852 35751
imp 35752 89
imp 35753 89
all 35754
* 593 1
= 5 35756
imp 35757 89
imp 21353 35758
imp 35759 89
imp 35760 89
all 35761
imp 35762 89
imp 17958 35763
spec 2419 127 4850
spec 35764 5 35765
mp 17920 35766 4850
= 17321 1
mp 35750 4850 4850
intro 35769
intro 35770
mp 35752 4850 35771
intro 35772
dne 35773
subst 920 17 601 35774 9049
= 17321 35756
imp 21318 17134
imp 35777 89
imp 35778 89
imp 2005 35779
imp 35780 89
imp 35781 89
all 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
imp 4599 17158
imp 35788 89
imp 35789 89
imp 2005 35790
imp 35791 89
imp 35792 89
all 35793
imp 35794 89
imp 35795 89
all 35796
imp 35797 89
imp 21353 1196
imp 35798 35799
imp 3504 2029
all 35801
all 35802
imp 35803 17175
imp 35804 89
imp 35805 89
imp 2005 35806
imp 35807 89
imp 35808 89
all 35809
imp 35810 89
imp 35811 89
all 35812
imp 35813 89
imp 35803 9089
imp 35815 89
imp 35816 89
imp 2005 35817
imp 35818 89
imp 35819 89
all 35820
imp 35821 89
imp 35822 89
all 35823
imp 35824 89
imp 35825 119
imp 35814 35826
all 35827
spec 35828 5 4850
spec 35800 1 35829
= 127 598
imp 35831 89
imp 35787 35832
mp 35787 4850 4850
intro 35834
intro 35835
mp 35833 4850 35836
intro 35837
dne 35838
mp 35787 35830 35839
mp 22852 4850 4850
intro 35841
intro 35842
mp 35752 4850 35843
intro 35844
dne 35845
mp 22852 35840 35846
refl 598
law 35848
subst 35776 5 1 35847 35849
subst 35768 601 17 35775 35850
mp 35831 4850 4850
intro 35852
intro 35853
mp 35833 4850 35854
intro 35855
dne 35856
subst 14969 598 17 35851 35857
mp 14941 4850 35858
intro 35859
gen 35860
mp 35755 35767 35861
intro 35862
dne 35863
mp 37 4850 35864
intro 35865
gen 35866
mp 35738 35749 35867
intro 35868
dne 35869
intro 35870
intro 35871
gen 35872
gen 35873
intro 35874
gen 35875
mp 35718 35732 35876
mp 2461 35712 35877
intro 35878
= 1086 17
imp 35880 89
all 35881
imp 35882 89
spec 33528 17 33529
mp 1799 35884 4850
= 1053 5
imp 35886 89
all 35887
imp 35888 89
imp 35889 33138
imp 17979 35890
= 1469 5
imp 35892 89
all 35893
imp 35894 89
imp 35895 22925
imp 2059 35896
all 35897
spec 2425 127 4850
mp 1453 35899 4850
spec 35898 17 35900
spec 35891 5 35901
mp 2456 35902 4850
mp 35883 35903 4850
mp 147 35885 35904
mp 33222 33223 35905
intro 35906
mp 1450 4850 4850
intro 35908
intro 35909
mp 1452 4850 35910
intro 35911
dne 35912
spec 1449 1 35913
mp 527 35914 4850
mp 966 35915 4850
subst 446 1 127 35916 4850
mp 35883 35907 35917
intro 35918
dne 35919
intro 35920
intro 35921
gen 35922
intro 35923
gen 35924
intro 35925
intro 35926
gen 35927
gen 35928
mp 2444 35879 35929
intro 35930
= 128 183
imp 35932 89
all 35933
imp 35934 89
imp 1028 35935
imp 2378 35936
all 35937
imp 2423 35938
all 35939
= 25 0
imp 35941 89
all 35942
imp 35943 89
imp 979 35944
imp 2352 35945
all 35946
ind 2423
= 70 51
imp 35949 89
all 35950
imp 35951 89
spec 2327 5 4850
mp 2436 35953 4850
subst 1028 1 51 35725 4850
mp 35952 35954 35955
intro 35956
dne 35957
intro 35958
intro 35959
gen 35960
mp 35947 35948 35961
= 5 318
imp 35963 89
imp 17979 35964
imp 35965 89
imp 35966 89
all 35967
imp 35968 89
imp 4153 35969
spec 2419 5 4850
spec 35970 1 35971
mp 2378 35972 4850
= 143 313
imp 35974 89
all 35975
imp 35976 89
= 1086 313
imp 35978 89
all 35979
imp 35980 89
imp 35981 89
imp 665 22919
imp 33138 35983
spec 22932 17 22933
spec 35984 183 35985
spec 35891 1 4850
mp 2409 35987 4850
= 1086 8930
imp 35989 89
all 35990
imp 35991 89
imp 35992 1587
imp 1587 35992
imp 35994 89
imp 35993 35995
= 59 591
imp 35997 89
all 35998
imp 35999 89
imp 36000 965
imp 398 36001
all 36002
= 59 593
imp 36004 89
all 36005
imp 36006 89
imp 36007 965
imp 298 36008
all 36009
= 59 22753
imp 36011 89
all 36012
imp 36013 89
imp 36014 298
imp 298 36014
imp 36016 89
imp 36015 36017
imp 36018 89
imp 36010 36019
= 59 1877
imp 36021 89
all 36022
imp 36023 89
imp 36024 965
imp 298 36025
all 36026
= 59 17321
imp 36028 89
all 36029
imp 36030 89
imp 36031 298
imp 298 36031
imp 36033 89
imp 36032 36034
imp 36035 89
imp 36027 36036
all 36037
spec 1391 183 4850
spec 36038 1 36039
spec 36020 127 36040
= 1053 591
imp 36042 89
all 36043
imp 36044 89
mp 1400 4850 4850
intro 36046
intro 36047
mp 1402 4850 36048
intro 36049
dne 36050
spec 1399 1 36051
mp 398 36052 4850
mp 966 36053 4850
subst 36007 1 142 36054 4850
mp 36045 4850 36055
intro 36056
dne 36057
intro 36058
intro 36059
gen 36060
mp 36003 36041 36061
mp 35993 4850 4850
intro 36063
intro 36064
mp 35996 36062 36065
intro 36066
dne 36067
subst 35889 5 2410 4850 4850
mp 35992 36068 36069
mp 1587 35988 36070
mp 147 35986 36071
mp 33328 36072 33337
mp 35977 4850 36073
intro 36074
imp 33049 89
imp 207 22919
imp 35889 36077
spec 982 127 4850
spec 36078 183 36079
mp 35981 36080 4850
nz 17
law 36082
mp 36076 36081 36083
mp 35977 4850 36084
intro 36085
mp 35982 36075 36086
intro 36087
dne 36088
intro 36089
mp 2411 4850 4850
intro 36091
intro 36092
mp 2413 4850 36093
intro 36094
dne 36095
mp 2411 36090 36096
intro 36097
mp 2409 4850 4850
intro 36099
intro 36100
mp 2413 4850 36101
intro 36102
dne 36103
mp 2409 36098 36104
intro 36105
mp 2414 36106 4850
mp 35977 4850 36107
intro 36108
gen 36109
mp 2416 35973 36110
intro 36111
dne 36112
intro 36113
intro 36114
gen 36115
intro 36116
gen 36117
mp 35940 35962 36118
intro 36119
gen 36120
mp 2426 35931 36121
intro 36122
imp 35738 89
= 127 601
imp 36125 89
imp 22852 36126
imp 36127 89
imp 36128 89
all 36129
imp 36130 89
= 142 35756
imp 36132 89
imp 21353 36133
imp 36134 89
imp 36135 89
all 36136
imp 36137 89
spec 36136 1 4850
= 542 2021
imp 36140 89
all 36141
imp 36142 89
imp 36143 89
imp 2019 36144
imp 36145 89
imp 17378 36146
imp 3075 36147
all 36148
all 36149
imp 36150 17414
imp 36151 89
imp 36152 89
imp 18623 36153
imp 36154 89
imp 36155 89
all 36156
imp 36157 89
spec 22850 17 4850
= 2012 17439
imp 36160 89
all 36161
imp 36162 89
+ 17444 2010
= 394 36164
imp 36165 89
all 36166
imp 36167 89
imp 36168 89
imp 36163 36169
imp 36170 89
imp 777 36171
imp 2382 36172
all 36173
all 36174
imp 36175 17336
imp 36176 89
imp 36177 89
imp 18655 36178
imp 36179 89
spec 36156 5 4850
+ 8931 1
= 36182 17491
imp 36183 89
all 36184
imp 36185 89
+ 17496 8930
= 542 36187
imp 36188 89
all 36189
imp 36190 89
imp 36191 89
imp 36186 36192
imp 36193 89
imp 1943 36194
imp 17484 36195
= 2012 17526
imp 36197 89
all 36198
imp 36199 89
+ 17531 2010
= 549 36201
imp 36202 89
all 36203
imp 36204 89
imp 36205 89
imp 36200 36206
imp 36207 89
imp 558 36208
imp 15922 36209
all 36210
spec 36211 5 4850
spec 36196 1 36212
mp 4104 36213 17584
mp 777 36214 4850
intro 36215
intro 36216
gen 36217
gen 36218
mp 36175 4850 36219
mp 17335 36220 4850
intro 36221
mp 36177 18678 36222
intro 36223
mp 36180 36181 36224
intro 36225
mp 36158 36159 36226
intro 36227
mp 22852 4850 36228
+ 2170 1
= 36230 17602
imp 36231 89
all 36232
imp 36233 89
+ 17607 2169
= 127 36235
imp 36236 89
all 36237
imp 36238 89
imp 36239 89
imp 36234 36240
imp 36241 89
spec 17656 601 17725
mp 17627 36243 4850
+ 2528 1
= 36245 17629
imp 36246 89
all 36247
imp 36248 89
+ 17634 2527
= 142 36250
imp 36251 89
all 36252
imp 36253 89
imp 36254 89
imp 36249 36255
imp 36256 89
imp 17766 36257
imp 17751 36258
imp 4104 36172
all 36260
spec 36261 142 4850
spec 36259 1 36262
mp 17747 36263 17790
mp 17335 36264 4850
mp 36242 36244 36265
mp 36125 36229 36266
intro 36267
mp 36128 36139 36268
intro 36269
mp 36138 4850 36270
intro 36271
gen 36272
mp 17337 17351 36273
intro 36274
dne 36275
intro 36276
mp 2368 4850 17829
intro 36278
dne 36279
mp 2366 36277 36280
intro 36281
mp 2066 4850 4850
intro 36283
intro 36284
mp 2368 4850 36285
intro 36286
dne 36287
mp 2066 36282 36288
intro 36289
mp 2369 4850 4850
intro 36291
intro 36292
mp 2371 4850 36293
intro 36294
dne 36295
mp 2369 36290 36296
intro 36297
mp 2371 4850 18795
intro 36299
dne 36300
mp 2005 36298 36301
intro 36302
mp 2372 36303 4850
mp 36131 4850 36304
intro 36305
gen 36306
mp 2374 4850 36307
intro 36308
dne 36309
mp 36124 4850 36310
intro 36311
gen 36312
mp 2377 4850 36313
intro 36314
dne 36315
intro 36316
gen 36317
gen 36318
mp 2420 36123 36319
intro 36320
mp 2342 4850 21144
intro 36322
dne 36323
mp 2340 21196 36324
intro 36325
mp 2032 4850 4850
intro 36327
intro 36328
mp 2342 4850 36329
intro 36330
dne 36331
mp 2032 36326 36332
intro 36333
mp 2343 4850 4850
intro 36335
intro 36336
mp 2345 4850 36337
intro 36338
dne 36339
mp 2343 36334 36340
intro 36341
mp 2345 4850 18795
intro 36343
dne 36344
mp 2005 36342 36345
intro 36346
mp 2346 36347 4850
mp 21192 4850 36348
intro 36349
gen 36350
mp 2348 4850 36351
intro 36352
dne 36353
mp 21191 4850 36354
intro 36355
gen 36356
mp 2351 4850 36357
intro 36358
dne 36359
intro 36360
gen 36361
mp 2354 36321 36362
intro 36363
= 51 1
imp 36365 89
imp 964 36366
spec 204 51 4850
spec 36367 1 36368
mp 964 4850 4850
intro 36370
intro 36371
mp 972 4850 36372
intro 36373
dne 36374
mp 964 36369 36375
subst 967 1 51 4850 5788
mp 36365 36376 36377
intro 36378
spec 2324 1 4850
mp 1352 36380 4850
mp 965 36379 36381
intro 36382
intro 36383
gen 36384
mp 2328 36364 36385
intro 36386
spec 2322 1 4850
spec 2321 51 36388
mp 1352 36389 4850
spec 97 1 4850
mp 97 36390 36391
intro 36392
gen 36393
mp 2325 36387 36394
intro 36395
imp 939 89
imp 294 1196
imp 136 36398
spec 229 5 4850
spec 36399 1 36400
imp 207 136
imp 1028 36402
spec 982 5 4850
spec 36403 1 36404
mp 979 36405 4850
mp 207 36406 4850
mp 123 36401 36407
spec 982 1 4850
spec 981 5 36409
mp 298 36410 4850
mp 36397 36411 4850
mp 219 36408 36412
mp 119 4850 36413
intro 36414
subst 940 5 0 4850 8807
subst 119 0 5 36416 4850
intro 36417
= 48 17
imp 36419 89
all 36420
imp 36421 89
spec 2318 5 4850
subst 446 1 0 4850 4850
mp 36422 36423 36424
mp 939 36418 36425
subst 967 1 5 36426 5788
mp 119 4850 36427
intro 36428
mp 207 36415 36429
intro 36430
dne 36431
mp 119 4850 36432
intro 36433
subst 967 1 0 4850 5788
subst 1196 0 1 36435 4850
intro 36436
spec 2318 1 4850
subst 298 5 0 4850 4850
mp 2317 36438 36439
mp 206 36437 36440
mp 119 4850 36441
intro 36442
mp 36397 36434 36443
intro 36444
dne 36445
intro 36446
intro 36447
gen 36448
gen 36449
mp 2323 36396 36450
intro 36451
spec 49 1 4850
= 1 1659
refl 48
law 36455
subst 36454 48 5 4850 36456
subst 1196 48 0 36453 36457
mp 939 4850 36458
intro 36459
gen 36460
mp 2316 4850 36461
intro 36462
dne 36463
intro 36464
gen 36465
mp 2319 36452 36466
intro 36467
imp 2526 89
all 36469
imp 36470 89
imp 2310 36471
all 36472
imp 2504 89
all 36474
imp 36475 89
ind 2310
spec 36474 51 4850
= 720 2116
imp 36479 89
all 36480
imp 36481 89
imp 36482 89
imp 2114 36483
imp 36484 89
imp 36485 2141
imp 36486 89
imp 36487 89
imp 499 36488
imp 36489 89
imp 36490 89
all 36491
imp 36492 89
imp 36493 89
all 36494
imp 36495 89
imp 2108 36496
all 36497
imp 36498 89
imp 2005 36499
imp 36500 89
imp 36501 89
imp 2005 36502
imp 36503 89
imp 36504 89
all 36505
imp 36506 89
imp 36507 89
all 36508
imp 36509 89
spec 2167 5 4850
spec 36510 1 36511
mp 2166 36478 36512
intro 36513
mp 36476 36477 36514
imp 4119 2249
imp 36516 89
imp 36517 89
imp 2005 36518
imp 36519 89
imp 36520 89
all 36521
imp 36522 89
imp 36523 89
all 36524
imp 36525 89
imp 36526 89
all 36527
imp 36528 89
imp 654 89
all 36530
spec 23545 5 23551
imp 31502 2568
all 36533
imp 36534 89
imp 15904 36535
imp 36536 89
imp 36537 89
imp 2005 36538
imp 36539 89
imp 36540 89
all 36541
imp 36542 89
imp 36543 89
all 36544
imp 36545 89
imp 36546 89
all 36547
imp 36548 89
spec 36547 59 4850
imp 4584 2571
imp 36551 89
imp 36552 89
imp 2005 36553
imp 36554 89
imp 36555 89
all 36556
imp 36557 89
imp 36558 89
all 36559
imp 36560 89
s 4303
+ 36562 1
= 36563 15867
imp 36564 89
all 36565
imp 36566 89
+ 15872 4303
= 17 36568
imp 36569 89
all 36570
imp 36571 89
imp 36572 89
imp 36567 36573
imp 36574 89
imp 36575 36535
imp 36576 89
imp 36577 89
imp 2005 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
imp 36583 89
all 36584
imp 36585 89
imp 2597 36586
imp 36561 36587
= 2226 15956
imp 36589 89
all 36590
imp 36591 89
+ 15961 1180
= 17 36593
imp 36594 89
all 36595
imp 36596 89
imp 36597 89
imp 36592 36598
imp 36599 89
imp 31529 6504
all 36601
imp 36602 89
imp 36600 36603
imp 36604 89
imp 36605 89
imp 2005 36606
imp 36607 89
imp 36608 89
all 36609
imp 36610 89
imp 36611 89
all 36612
imp 36613 89
imp 31836 36614
imp 35000 36615
all 36616
imp 1468 3322
all 36618
imp 36619 89
imp 2183 36620
imp 36621 89
imp 36622 89
imp 2005 36623
imp 36624 89
imp 36625 89
all 36626
imp 36627 89
imp 36628 89
all 36629
imp 36630 89
imp 2246 3322
all 36632
imp 36633 89
imp 2242 36634
imp 36635 89
imp 36636 89
imp 2005 36637
imp 36638 89
imp 36639 89
all 36640
imp 36641 89
imp 36642 89
all 36643
imp 36644 89
imp 1968 36645
imp 36631 36646
all 36647
all 36648
= 3385 2192
imp 36650 89
all 36651
imp 36652 89
imp 36653 89
imp 2189 36654
imp 36655 89
imp 36656 2141
imp 36657 89
imp 36658 89
imp 499 36659
imp 36660 89
imp 36661 89
all 36662
imp 36663 89
imp 36664 89
all 36665
imp 36666 89
imp 1468 36667
all 36668
imp 36669 89
imp 2183 36670
imp 36671 89
imp 36672 89
imp 2005 36673
imp 36674 89
imp 36675 89
all 36676
imp 36677 89
imp 36678 89
all 36679
imp 36680 89
= 753 647
imp 36682 89
all 36683
imp 36684 89
imp 36685 89
imp 646 36686
imp 36687 89
imp 2246 36667
all 36689
imp 36690 89
imp 2242 36691
imp 36692 89
imp 36693 89
imp 2005 36694
imp 36695 89
imp 36696 89
all 36697
imp 36698 89
imp 36699 89
all 36700
imp 36701 89
imp 36688 36702
imp 36681 36703
all 36704
all 36705
all 36706
spec 2266 142 4850
spec 36707 127 36708
spec 36649 17 36709
spec 36617 5 36710
spec 36588 1 36711
mp 2224 36712 4850
mp 654 36713 4850
mp 2260 36550 36714
intro 36715
mp 36549 4850 36716
intro 36717
gen 36718
mp 36531 36532 36719
intro 36720
dne 36721
mp 36529 4850 36722
intro 36723
gen 36724
mp 2309 4850 36725
intro 36726
dne 36727
intro 36728
gen 36729
mp 36473 36515 36730
gen 36731
gen 36732
mp 2313 36468 36733
intro 36734
s 15215
+ 36736 1
= 36737 15867
imp 36738 89
all 36739
imp 36740 89
+ 15872 15215
= 17 36742
imp 36743 89
all 36744
imp 36745 89
imp 36746 89
imp 36741 36747
imp 36748 89
imp 36749 36535
imp 36750 89
imp 36751 89
imp 2005 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
s 25545
+ 36761 1
= 36762 15956
imp 36763 89
all 36764
imp 36765 89
+ 15961 25545
= 17 36767
imp 36768 89
all 36769
imp 36770 89
imp 36771 89
imp 36766 36772
imp 36773 89
imp 36774 36603
imp 36775 89
imp 36776 89
imp 2005 36777
imp 36778 89
imp 36779 89
all 36780
imp 36781 89
imp 36782 89
all 36783
imp 36784 89
imp 15922 19199
all 36786
all 36787
imp 36788 89
imp 36774 36789
imp 36790 89
imp 36791 89
all 36792
imp 36793 89
imp 36794 89
all 36795
imp 8505 19211
all 36797
all 36798
imp 36799 89
imp 8602 36800
imp 36801 89
imp 36802 89
all 36803
imp 36804 89
imp 36805 89
all 36806
imp 36807 89
spec 743 591 19247
spec 36808 378 36809
s 25547
+ 36811 1
= 36812 8511
imp 36813 89
all 36814
imp 36815 89
+ 8516 25547
= 17 36817
imp 36818 89
all 36819
imp 36820 89
imp 36821 89
imp 36816 36822
imp 36823 89
imp 36824 8609
imp 36825 89
imp 36826 89
imp 2005 36827
imp 36828 89
imp 36829 89
all 36830
imp 36831 89
imp 36832 89
all 36833
imp 36834 89
* 720 549
s 36836
+ 36837 1
= 36838 13059
imp 36839 89
all 36840
imp 36841 89
+ 13064 36836
= 17 36843
imp 36844 89
all 36845
imp 36846 89
imp 36847 89
imp 36842 36848
imp 36849 89
imp 27083 6992
all 36851
imp 36852 89
imp 36850 36853
imp 36854 89
imp 36855 89
imp 2005 36856
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
imp 36861 89
all 36862
imp 36863 89
= 127 36817
imp 36865 89
all 36866
imp 36867 89
imp 36868 89
imp 36816 36869
imp 36870 89
= 542 2133
imp 36872 89
all 36873
imp 36874 89
imp 36875 89
imp 2131 36876
imp 36877 89
imp 36878 89
imp 3311 36879
imp 36880 89
imp 36881 89
imp 21121 36882
imp 36883 89
imp 36884 89
all 36885
imp 36886 89
imp 36887 89
all 36888
imp 36889 89
imp 8606 36890
all 36891
imp 36892 89
imp 36871 36893
imp 36894 89
imp 36895 89
imp 20678 36896
imp 36897 89
imp 36898 89
all 36899
imp 36900 89
spec 36862 5 4850
spec 36899 1 4850
= 246 3931
imp 36904 89
all 36905
imp 36906 89
imp 36907 19416
spec 36787 0 4850
spec 36908 51 36909
spec 250 542 4850
mp 19389 36910 36911
mp 20719 36912 4850
mp 2005 4850 36913
mp 36774 4850 4850
imp 4381 89
imp 5619 35259
imp 36917 89
imp 36918 89
imp 3478 36919
imp 36920 89
imp 36921 89
all 36922
imp 36923 89
imp 36924 89
all 36925
imp 3311 35297
imp 36927 89
imp 36928 89
imp 25681 36929
imp 36930 89
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
all 36935
imp 36936 89
imp 853 36937
spec 36938 1 4850
mp 1857 36939 4850
= 184 2584
imp 36941 89
all 36942
imp 36943 89
+ 2589 17
= 542 36945
imp 36946 89
all 36947
imp 36948 89
imp 36949 89
imp 36944 36950
imp 36951 89
* 2070 394
s 36953
= 2124 36954
imp 36955 89
all 36956
imp 36957 89
* 1 36954
+ 36959 69
= 542 36960
imp 36961 89
all 36962
imp 36963 89
imp 36964 89
imp 36958 36965
imp 36966 89
imp 36967 89
imp 31935 36968
imp 36969 89
imp 36970 89
imp 36952 36971
imp 36972 89
imp 36973 89
all 36974
imp 36975 89
imp 36976 89
all 36977
imp 36978 89
= 184 31823
imp 36980 89
all 36981
imp 36982 89
+ 31828 17
= 549 36984
imp 36985 89
all 36986
imp 36987 89
imp 36988 89
imp 36983 36989
imp 36990 89
* 2227 542
s 36992
= 2124 36993
imp 36994 89
all 36995
imp 36996 89
* 1 36993
+ 36998 69
= 549 36999
imp 37000 89
all 37001
imp 37002 89
imp 37003 89
imp 36997 37004
imp 37005 89
imp 37006 89
imp 31962 37007
imp 37008 89
imp 37009 89
imp 36991 37010
imp 37011 89
imp 37012 89
all 37013
imp 37014 89
imp 37015 89
all 37016
imp 37017 89
s 163
+ 37019 1
= 37020 36954
imp 37021 89
all 37022
imp 37023 89
+ 36959 163
= 542 37025
imp 37026 89
all 37027
imp 37028 89
imp 37029 89
imp 37024 37030
imp 37031 89
imp 37032 89
imp 31935 37033
imp 37034 89
imp 37035 89
imp 3110 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
spec 37016 5 4850
spec 37039 1 4850
imp 23070 2597
imp 32540 37044
imp 13092 763
all 37046
spec 37047 17 4850
spec 37045 5 37048
mp 27412 37049 4850
mp 3478 37050 4850
mp 499 4850 37051
mp 5619 4850 4850
= 3992 5222
imp 37054 89
all 37055
imp 37056 89
= 15816 3274
imp 37058 89
all 37059
imp 37060 89
* 2070 549
s 37062
= 7 37063
imp 37064 89
all 37065
imp 37066 89
* 1 37063
+ 37068 5
= 720 37069
imp 37070 89
all 37071
imp 37072 89
imp 37073 89
imp 37067 37074
imp 37075 89
= 7 36954
imp 37077 89
all 37078
imp 37079 89
+ 36959 5
= 542 37081
imp 37082 89
all 37083
imp 37084 89
imp 37085 89
imp 37080 37086
imp 37087 89
imp 37076 37088
imp 37061 37089
spec 37047 183 4850
spec 37090 59 37091
spec 33492 753 33493
mp 21551 37093 4850
mp 37057 37092 37094
mp 35258 37095 4850
mp 2140 37053 37096
intro 37097
mp 6495 37052 37098
intro 37099
mp 6498 37043 37100
intro 37101
mp 37041 37042 37102
intro 37103
intro 37104
mp 35258 4850 4850
intro 37106
intro 37107
mp 36917 4850 37108
intro 37109
dne 37110
mp 35258 37105 37111
intro 37112
intro 37053
intro 37114
mp 36917 4850 37115
intro 37116
dne 37117
mp 5619 37113 37118
intro 37119
mp 36918 4850 4850
intro 37121
intro 37122
mp 36920 4850 37123
intro 37124
dne 37125
mp 36918 37120 37126
intro 37127
mp 3478 4850 4850
intro 37129
intro 37130
mp 36920 4850 37131
intro 37132
dne 37133
mp 3478 37128 37134
intro 37135
mp 36921 37136 4850
mp 37018 4850 37137
intro 37138
gen 37139
mp 36923 4850 37140
intro 37141
dne 37142
mp 36979 4850 37143
intro 37144
gen 37145
mp 36926 36940 37146
intro 37147
dne 37148
intro 37149
spec 225 1 4850
spec 224 549 37151
spec 281 549 27084
mp 31529 37153 4850
mp 4398 37152 37154
mp 36916 37155 4850
mp 1857 37150 37156
mp 6504 4850 37157
intro 37158
= 2124 17491
imp 37160 89
all 37161
imp 37162 89
+ 17496 69
= 542 37164
imp 37165 89
all 37166
imp 37167 89
imp 37168 89
imp 37163 37169
imp 37170 89
imp 37171 89
imp 3311 37172
imp 37173 89
imp 37174 89
imp 17698 37175
imp 37176 89
imp 37177 89
all 37178
imp 37179 89
imp 37180 89
all 37181
imp 37182 89
subst 967 1 549 4850 5788
* 3174 127
s 37185
= 3932 37186
imp 37187 89
all 37188
imp 37189 89
* 1 37186
+ 37191 720
= 142 37192
imp 37193 89
all 37194
imp 37195 89
imp 37196 89
imp 37190 37197
imp 37198 89
* 3174 2190
s 37200
= 7 37201
imp 37202 89
all 37203
imp 37204 89
* 1 37201
+ 37206 5
= 2548 37207
imp 37208 89
all 37209
imp 37210 89
imp 37211 89
imp 37205 37212
imp 37213 89
s 4857
+ 37215 1
* 13057 127
s 37217
= 37216 37218
imp 37219 89
all 37220
imp 37221 89
* 1 37218
+ 37223 4857
= 142 37224
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
imp 37222 37229
imp 37230 89
imp 37231 89
imp 37214 37232
imp 37233 89
imp 37234 89
imp 37199 37235
imp 37236 89
imp 37237 89
all 37238
imp 37239 89
= 184 23527
imp 37241 89
all 37242
imp 37243 89
+ 23532 17
= 394 37245
imp 37246 89
all 37247
imp 37248 89
imp 37249 89
imp 37244 37250
imp 37251 89
* 5222 2548
s 37253
= 7 37254
imp 37255 89
all 37256
imp 37257 89
* 1 37254
+ 37259 5
= 3263 37260
imp 37261 89
all 37262
imp 37263 89
imp 37264 89
imp 37258 37265
imp 37266 89
* 13096 142
s 37268
= 2124 37269
imp 37270 89
all 37271
imp 37272 89
* 1 37269
+ 37274 69
= 394 37275
imp 37276 89
all 37277
imp 37278 89
imp 37279 89
imp 37273 37280
imp 37281 89
imp 37282 89
imp 37267 37283
imp 37284 89
imp 37285 89
imp 37252 37286
imp 37287 89
imp 37288 89
all 37289
imp 37290 89
imp 37291 89
spec 37292 542 4850
* 3931 17
s 37294
= 874 37295
imp 37296 89
all 37297
imp 37298 89
* 1 37295
+ 37300 549
= 127 37301
imp 37302 89
all 37303
imp 37304 89
imp 37305 89
imp 37299 37306
imp 37307 89
= 1878 35142
imp 37309 89
all 37310
imp 37311 89
+ 35147 542
= 2190 37313
imp 37314 89
all 37315
imp 37316 89
imp 37317 89
imp 37312 37318
imp 37319 89
* 8509 17
s 37321
= 36812 37322
imp 37323 89
all 37324
imp 37325 89
* 1 37322
+ 37327 25547
= 127 37328
imp 37329 89
all 37330
imp 37331 89
imp 37332 89
imp 37326 37333
imp 37334 89
imp 37335 89
imp 37320 37336
imp 37337 89
imp 37338 89
imp 37308 37339
imp 37340 89
spec 37238 394 4850
* 3931 142
s 37343
= 874 37344
imp 37345 89
all 37346
imp 37347 89
* 1 37344
+ 37349 549
= 394 37350
imp 37351 89
all 37352
imp 37353 89
imp 37354 89
imp 37348 37355
imp 37356 89
* 3174 394
s 37358
= 7 37359
imp 37360 89
all 37361
imp 37362 89
* 1 37359
+ 37364 5
= 542 37365
imp 37366 89
all 37367
imp 37368 89
imp 37369 89
imp 37363 37370
imp 37371 89
= 7 37186
imp 37373 89
all 37374
imp 37375 89
+ 37191 5
= 142 37377
imp 37378 89
all 37379
imp 37380 89
imp 37381 89
imp 37376 37382
imp 37383 89
imp 37372 37384
imp 19966 37385
imp 558 777
imp 8505 37387
all 37388
spec 37389 549 4850
spec 37386 542 37390
mp 19962 37391 19986
mp 37357 37392 4850
mp 37308 4850 37393
mp 37320 4850 4850
mp 37335 37395 4850
intro 37396
mp 37338 37394 37397
intro 37398
mp 37341 37342 37399
intro 37400
mp 37240 37293 37401
intro 37402
subst 37183 549 1 37184 37403
mp 6504 4850 37404
intro 37405
mp 36916 37159 37406
intro 37407
dne 37408
intro 37409
gen 37410
mp 36602 36915 37411
intro 37412
mp 36776 36914 37413
intro 37414
mp 36779 36903 37415
intro 37416
mp 36901 36902 37417
intro 37418
intro 37419
mp 36788 4850 4850
intro 37421
intro 37422
mp 36790 4850 37423
intro 37424
dne 37425
mp 36788 37420 37426
intro 37427
intro 36915
intro 37429
mp 36790 4850 37430
intro 37431
dne 37432
mp 36774 37428 37433
intro 37434
mp 36791 37435 4850
mp 36864 4850 37436
intro 37437
gen 37438
mp 36793 4850 37439
intro 37440
dne 37441
mp 36835 4850 37442
intro 37443
gen 37444
mp 36796 36810 37445
intro 37446
dne 37447
intro 37448
mp 2212 4850 4850
intro 37450
intro 37451
mp 2214 4850 37452
intro 37453
dne 37454
mp 2212 37449 37455
intro 37456
mp 2183 4850 4850
intro 37458
intro 37459
mp 2214 4850 37460
intro 37461
dne 37462
mp 2183 37457 37463
intro 37464
mp 2215 4850 4850
intro 37466
intro 37467
mp 2217 4850 37468
intro 37469
dne 37470
mp 2215 37465 37471
intro 37472
mp 2217 4850 18795
intro 37474
dne 37475
mp 2005 37473 37476
intro 37477
mp 2218 37478 4850
mp 36785 4850 37479
intro 37480
gen 37481
mp 2220 4850 37482
intro 37483
dne 37484
mp 36760 4850 37485
intro 37486
gen 37487
mp 2223 4850 37488
intro 37489
dne 37490
intro 37491
intro 37492
gen 37493
gen 37494
gen 37495
gen 37496
gen 37497
mp 2267 36735 37498
intro 37499
= 51 492
imp 37501 89
all 37502
imp 37503 89
imp 37504 89
imp 490 37505
imp 37506 89
= 51 2133
imp 37508 89
all 37509
imp 37510 89
imp 37511 89
imp 2131 37512
imp 37513 89
imp 37514 89
imp 1943 37515
imp 37516 89
imp 37517 89
imp 37507 37518
imp 37519 89
imp 37520 89
all 37521
imp 37522 89
imp 37523 89
all 37524
imp 37525 89
imp 2108 37526
all 37527
imp 37528 89
imp 20903 37529
imp 37530 89
imp 37531 89
imp 20903 37532
imp 37533 89
imp 37534 89
all 37535
imp 37536 89
spec 2164 51 4850
* 313 51
s 37539
= 184 37540
imp 37541 89
all 37542
imp 37543 89
* 1 37540
+ 37545 17
= 51 37546
imp 37547 89
all 37548
imp 37549 89
imp 37550 89
imp 37544 37551
imp 37552 89
* 2125 51
s 37554
= 2124 37555
imp 37556 89
all 37557
imp 37558 89
* 1 37555
+ 37560 69
= 51 37561
imp 37562 89
all 37563
imp 37564 89
imp 37565 89
imp 37559 37566
imp 37567 89
imp 37568 89
imp 654 37569
imp 37570 89
imp 37571 89
imp 37553 37572
imp 37573 89
imp 37574 89
all 37575
imp 37576 89
imp 37577 89
all 37578
imp 37579 89
imp 2108 37580
all 37581
imp 37582 89
imp 20953 37583
imp 37584 89
imp 37585 89
imp 20953 37586
imp 37587 89
spec 37535 51 4850
= 959 20940
= 959 1
imp 37591 964
spec 125 959 4850
spec 37592 20940 37593
subst 37591 21001 20940 21022 21016
mp 37590 37594 37595
mp 20944 4850 37596
mp 20950 37597 21058
intro 37598
mp 20953 4850 37599
imp 112 201
imp 2009 37601
spec 33613 0 33614
spec 37602 1 37603
mp 2108 37604 4850
spec 112 1 4850
mp 112 37605 37606
mp 195 33608 37607
intro 37608
dne 37609
intro 37610
gen 37611
mp 37582 37600 37612
intro 37613
mp 37585 37600 37614
intro 37615
mp 37588 37589 37616
intro 37617
mp 37537 37538 37618
intro 37619
gen 37620
gen 37621
mp 2168 37500 37622
intro 37623
imp 2378 89
all 37625
imp 37626 89
imp 2103 37627
all 37628
imp 2352 89
all 37630
imp 37631 89
ind 2103
spec 37630 51 4850
mp 2044 37634 4850
intro 37635
mp 37632 37633 37636
imp 4153 89
all 37638
imp 37639 89
spec 37638 58 4850
* 593 127
s 37642
+ 37643 1
= 37644 2229
imp 37645 89
all 37646
imp 37647 89
+ 2234 37642
= 17 37649
imp 37650 89
all 37651
imp 37652 89
imp 37653 89
imp 37648 37654
imp 37655 89
imp 37656 89
imp 4142 37657
imp 37658 89
imp 37659 89
imp 2005 37660
imp 37661 89
imp 37662 89
all 37663
imp 37664 89
imp 37665 89
all 37666
imp 37667 89
imp 2409 37668
spec 2099 5 4850
spec 37669 1 37670
mp 2059 37671 4850
mp 2097 37641 37672
intro 37673
mp 37640 4850 37674
intro 37675
gen 37676
mp 2102 4850 37677
intro 37678
dne 37679
intro 37680
gen 37681
mp 37629 37637 37682
mp 2104 37624 37683
intro 37684
* 1877 394
s 37686
+ 37687 1
= 37688 15867
imp 37689 89
all 37690
imp 37691 89
+ 15872 37686
= 17 37693
imp 37694 89
all 37695
imp 37696 89
imp 37697 89
imp 37692 37698
imp 37699 89
imp 37700 89
imp 17909 37701
imp 37702 89
imp 37703 89
imp 2005 37704
imp 37705 89
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
all 37710
imp 37711 89
imp 37700 19203
imp 37713 89
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
all 37718
* 313 17
spec 19223 37720 19248
* 873 542
s 37722
+ 37723 1
= 37724 15956
imp 37725 89
all 37726
imp 37727 89
+ 15961 37722
= 17 37729
imp 37730 89
all 37731
imp 37732 89
imp 37733 89
imp 37728 37734
imp 37735 89
imp 37736 89
imp 17936 37737
imp 37738 89
imp 37739 89
imp 2005 37740
imp 37741 89
imp 37742 89
all 37743
imp 37744 89
imp 37745 89
all 37746
imp 37747 89
* 3931 549
s 37749
+ 37750 1
= 37751 8511
imp 37752 89
all 37753
imp 37754 89
+ 8516 37749
= 17 37756
imp 37757 89
all 37758
imp 37759 89
imp 37760 89
imp 37755 37761
imp 37762 89
imp 37763 89
imp 8566 37764
imp 37765 89
imp 37766 89
imp 2005 37767
imp 37768 89
imp 37769 89
all 37770
imp 37771 89
imp 37772 89
all 37773
imp 37774 89
= 394 2021
imp 37776 89
all 37777
imp 37778 89
imp 37779 89
imp 2019 37780
imp 37781 89
imp 17344 37782
imp 15922 37783
all 37784
all 37785
= 127 37729
imp 37787 89
all 37788
imp 37789 89
imp 37790 89
imp 37728 37791
imp 37792 89
imp 37793 89
imp 37786 37794
imp 37795 89
imp 37796 89
imp 20678 37797
imp 37798 89
imp 37799 89
all 37800
imp 37801 89
spec 37773 5 4850
spec 37800 1 4850
= 2012 19427
imp 37805 89
all 37806
imp 37807 89
+ 19432 2010
= 542 37809
imp 37810 89
all 37811
imp 37812 89
imp 37813 89
imp 37808 37814
imp 37815 89
spec 19478 58 19482
mp 19445 37817 19491
= 36182 19451
imp 37819 89
all 37820
imp 37821 89
+ 19456 8930
= 549 37823
imp 37824 89
all 37825
imp 37826 89
imp 37827 89
imp 37822 37828
imp 37829 89
imp 2123 37830
imp 4713 37831
= 2012 19549
imp 37833 89
all 37834
imp 37835 89
+ 19554 2010
= 720 37837
imp 37838 89
all 37839
imp 37840 89
imp 37841 89
imp 37836 37842
imp 37843 89
imp 729 37844
imp 4431 37845
all 37846
spec 37847 5 4850
spec 37832 1 37848
mp 3075 37849 4850
mp 3169 37850 19676
mp 37816 37818 37851
intro 37852
mp 3075 37853 19719
mp 2028 4850 37854
intro 37855
* 6 17
s 37857
+ 37858 1
= 37859 19743
imp 37860 89
all 37861
imp 37862 89
+ 19748 37857
= 394 37864
imp 37865 89
all 37866
imp 37867 89
imp 37868 89
imp 37863 37869
imp 37870 89
+ 3176 1
= 37872 19797
imp 37873 89
all 37874
imp 37875 89
+ 19802 3175
= 394 37877
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
imp 37876 37882
imp 37883 89
subst 37884 542 1 20004 4850
subst 37871 549 5 19775 37885
mp 2028 4850 37886
intro 37887
mp 19425 37856 37888
intro 37889
dne 37890
intro 37891
intro 37892
gen 37893
gen 37894
mp 17909 4850 37895
mp 37700 37896 4850
intro 37897
mp 37703 20723 37898
intro 37899
mp 37706 37804 37900
intro 37901
mp 37802 37803 37902
intro 37903
intro 37904
mp 37713 4850 20038
intro 37906
dne 37907
mp 19202 37905 37908
intro 37909
mp 37700 4850 4850
intro 37911
intro 37912
mp 37713 4850 37913
intro 37914
dne 37915
mp 37700 37910 37916
intro 37917
mp 37714 37918 4850
mp 37775 4850 37919
intro 37920
gen 37921
mp 37716 4850 37922
intro 37923
dne 37924
mp 37748 4850 37925
intro 37926
gen 37927
mp 37719 37721 37928
intro 37929
dne 37930
intro 37931
mp 2049 4850 20068
intro 37933
dne 37934
mp 709 37932 37935
intro 37936
mp 2047 4850 4850
intro 37938
intro 37939
mp 2049 4850 37940
intro 37941
dne 37942
mp 2047 37937 37943
intro 37944
mp 2050 4850 4850
intro 37946
intro 37947
mp 2052 4850 37948
intro 37949
dne 37950
mp 2050 37945 37951
intro 37952
mp 2052 4850 18795
intro 37954
dne 37955
mp 2005 37953 37956
intro 37957
mp 2053 37958 4850
mp 37712 4850 37959
intro 37960
gen 37961
mp 2055 4850 37962
intro 37963
dne 37964
mp 17906 4850 37965
intro 37966
gen 37967
mp 2058 4850 37968
intro 37969
dne 37970
intro 37971
gen 37972
gen 37973
mp 2100 37685 37974
intro 37975
= 51 2021
imp 37977 89
all 37978
imp 37979 89
imp 37980 89
imp 2019 37981
imp 37982 89
imp 20910 37983
imp 2009 37984
all 37985
all 37986
imp 37987 20930
imp 37988 89
imp 37989 89
imp 20903 37990
imp 37991 89
imp 37992 89
all 37993
imp 37994 89
spec 2042 51 4850
= 2012 20972
imp 37997 89
all 37998
imp 37999 89
+ 20977 2010
= 51 38001
imp 38002 89
all 38003
imp 38004 89
imp 38005 89
imp 38000 38006
imp 38007 89
imp 20968 38008
imp 2009 38009
all 38010
all 38011
imp 38012 20990
imp 38013 89
imp 38014 89
imp 20953 38015
imp 38016 89
spec 37993 51 4850
mp 38012 4850 20459
mp 20953 38019 21060
intro 38020
mp 38014 21061 38021
intro 38022
mp 38017 38018 38023
intro 38024
mp 37995 37996 38025
intro 38026
mp 2044 37976 38027
intro 38028
imp 4419 89
all 38030
imp 38031 89
imp 409 38032
all 38033
imp 355 3662
imp 541 38035
all 38036
all 38037
imp 38038 89
all 38039
imp 38040 89
imp 38041 89
all 38042
imp 38043 89
imp 38034 38044
= 720 1936
imp 38046 89
all 38047
imp 38048 89
imp 38049 89
imp 1934 38050
imp 38051 89
imp 38052 210
imp 38053 89
imp 38054 89
all 38055
imp 38056 89
imp 38057 89
all 38058
imp 38059 89
imp 409 38060
all 38061
= 2190 1961
imp 38063 89
all 38064
imp 38065 89
imp 38066 89
imp 1959 38067
imp 38068 89
imp 38069 210
imp 38070 89
imp 38071 89
all 38072
imp 38073 89
imp 355 38074
imp 541 38075
all 38076
all 38077
imp 38078 89
all 38079
imp 38080 89
imp 38081 89
all 38082
imp 38083 89
imp 38062 38084
all 38085
spec 1986 17 4850
spec 38086 5 38087
spec 38045 1 38088
imp 777 89
all 38090
spec 23545 1 23551
imp 22509 210
imp 38093 89
imp 38094 89
all 38095
imp 38096 89
imp 38097 89
all 38098
imp 38099 89
imp 2927 89
imp 1943 38101
imp 38102 89
imp 38103 89
all 38104
imp 38105 89
spec 38098 208 4850
imp 33604 89
imp 777 38108
imp 38109 89
spec 38104 1 4850
mp 777 4850 4850
mp 33604 38112 33625
intro 38113
mp 38110 38111 38114
intro 38115
mp 38106 38107 38116
intro 38117
mp 38100 4850 38118
intro 38119
gen 38120
mp 38091 38092 38121
intro 38122
dne 38123
intro 38124
gen 38125
mp 1953 38089 38126
gen 38127
gen 38128
gen 38129
mp 1990 38029 38130
intro 38131
imp 33479 1951
all 38133
imp 2997 1974
all 38135
all 38136
imp 38137 89
all 38138
imp 38139 89
imp 38140 89
all 38141
imp 38142 89
imp 38134 38143
imp 1984 38144
all 38145
imp 654 210
imp 38147 89
imp 38148 89
all 38149
imp 38150 89
imp 38151 89
all 38152
imp 38153 89
imp 2108 38154
all 38155
imp 2009 4420
all 38157
all 38158
imp 38159 89
all 38160
imp 38161 89
imp 38162 89
all 38163
imp 38164 89
imp 38156 38165
ind 1984
imp 20274 1948
imp 2009 38168
all 38169
all 38170
imp 38171 89
all 38172
imp 38173 89
spec 38163 0 4850
imp 20343 38151
imp 2009 38176
all 38177
all 38178
spec 38172 0 4850
mp 38179 38180 20459
intro 38181
mp 38174 38175 38182
intro 38183
intro 38184
mp 38166 38167 38185
imp 317 38032
spec 38187 1 4850
mp 33479 38188 33776
intro 38189
gen 38190
mp 1953 4850 38191
imp 2063 38035
all 38193
all 38194
imp 38195 89
all 38196
imp 38197 89
imp 38198 89
all 38199
imp 38200 89
imp 355 3585
imp 4104 38202
all 38203
all 38204
imp 38205 89
all 38206
imp 38207 89
imp 38208 89
all 38209
imp 38210 89
imp 31836 210
imp 38212 89
imp 38213 89
all 38214
imp 38215 89
imp 38216 89
all 38217
imp 1973 89
all 38219
imp 38220 89
imp 33850 38221
spec 38222 17 4850
mp 33846 38223 33856
imp 15844 7549
all 38225
all 38226
imp 38227 89
all 38228
imp 38229 89
imp 38230 89
all 38231
imp 38232 89
imp 355 5641
imp 15922 38234
all 38235
all 38236
imp 38237 89
all 38238
imp 38239 89
imp 38240 89
all 38241
imp 38242 89
imp 355 5716
imp 8505 38244
all 38245
all 38246
imp 38247 89
all 38248
imp 38249 89
imp 38250 89
all 38251
imp 38252 89
imp 17344 5641
imp 15922 38254
all 38255
all 38256
imp 38257 89
all 38258
imp 38259 89
spec 38251 5 4850
spec 38258 1 4850
imp 23760 210
imp 38263 89
imp 38264 89
all 38265
imp 38266 89
imp 1968 38267
imp 4713 38268
imp 762 5716
imp 4431 38270
all 38271
spec 38272 5 4850
spec 38269 1 38273
mp 3075 38274 4850
mp 558 38275 34090
intro 38276
mp 3075 38277 19719
mp 5578 4850 38278
intro 38279
imp 16633 89
imp 3422 38281
imp 38282 89
imp 38283 89
all 38284
imp 38285 89
imp 37267 210
imp 38287 89
imp 38288 89
all 38289
imp 38290 89
subst 38291 142 1 34165 4850
subst 38286 549 5 19775 38292
mp 5578 4850 38293
intro 38294
mp 19425 38280 38295
intro 38296
dne 38297
intro 38298
intro 38299
gen 38300
gen 38301
mp 38227 38262 38302
intro 38303
mp 38260 38261 38304
intro 38305
intro 38306
mp 33881 38307 34187
intro 38308
mp 16194 38309 34195
intro 38310
mp 33884 38311 4850
mp 38253 4850 38312
intro 38313
gen 38314
mp 33886 4850 38315
intro 38316
dne 38317
mp 38243 4850 38318
intro 38319
gen 38320
mp 33889 33941 38321
intro 38322
dne 38323
mp 38233 4850 38324
intro 38325
gen 38326
mp 38218 38224 38327
intro 38328
dne 38329
mp 38211 4850 38330
intro 38331
gen 38332
mp 1979 4850 38333
intro 38334
dne 38335
mp 38201 4850 38336
intro 38337
gen 38338
mp 1982 38192 38339
intro 38340
dne 38341
intro 38342
intro 38343
gen 38344
mp 38146 38186 38345
gen 38346
gen 38347
mp 1987 38132 38348
intro 38349
imp 1897 89
all 38351
imp 38352 89
imp 38353 89
all 38354
all 1502
imp 824 1883
imp 38357 89
imp 819 38358
imp 38359 89
imp 38360 89
imp 1871 38361
imp 38362 89
imp 38363 89
all 38364
imp 38365 89
imp 38366 89
all 38367
imp 38368 89
imp 409 38369
all 38370
imp 878 4400
imp 38372 89
imp 872 38373
imp 38374 89
imp 38375 89
imp 3930 38376
imp 38377 89
imp 38378 89
all 38379
imp 38380 89
imp 355 38381
imp 541 38382
all 38383
all 38384
imp 38385 89
all 38386
imp 38387 89
imp 38388 89
all 38389
imp 38390 89
imp 38371 38391
all 38392
imp 842 790
= 855 802
imp 38395 89
all 38396
imp 38397 89
imp 38398 89
imp 853 38399
imp 38400 89
imp 849 38401
imp 38402 89
imp 38394 38403
imp 38404 89
imp 824 879
imp 38406 89
imp 819 38407
imp 38408 89
imp 38409 89
imp 38405 38410
imp 38411 89
imp 38412 89
all 38413
imp 38414 89
imp 38415 89
all 38416
imp 38417 89
imp 409 38418
all 38419
imp 4160 844
= 4169 856
imp 38422 89
all 38423
imp 38424 89
imp 38425 89
imp 3508 38426
imp 38427 89
imp 4167 38428
imp 38429 89
imp 38421 38430
imp 38431 89
imp 878 4691
imp 38433 89
imp 872 38434
imp 38435 89
imp 38436 89
imp 38432 38437
imp 38438 89
imp 38439 89
all 38440
imp 38441 89
imp 355 38442
imp 541 38443
all 38444
all 38445
imp 38446 89
all 38447
imp 38448 89
imp 38449 89
all 38450
imp 38451 89
imp 38420 38452
all 38453
all 38454
spec 903 17 4850
spec 38455 5 38456
spec 38393 1 38457
spec 900 1 38458
imp 453 839
imp 1411 38460
imp 1406 38461
imp 1403 38462
= 394 1455
imp 1487 1883
imp 38465 89
imp 1483 38466
imp 38467 89
imp 38468 89
imp 1871 38469
imp 38470 89
imp 38471 89
all 38472
imp 38473 89
imp 38474 89
all 38475
imp 38476 89
imp 409 38477
imp 1795 38478
imp 38464 38479
imp 1787 38480
all 38481
= 542 1455
= 800 127
imp 38484 89
all 38485
imp 38486 89
imp 38487 89
imp 842 1459
= 855 1471
imp 38490 89
all 38491
imp 38492 89
imp 38493 89
imp 853 38494
imp 38495 89
imp 849 38496
imp 38497 89
imp 38489 38498
imp 38499 89
imp 1487 879
imp 38501 89
imp 1483 38502
imp 38503 89
imp 38504 89
imp 38500 38505
imp 38506 89
imp 38507 89
all 38508
imp 38509 89
imp 38510 89
all 38511
imp 38512 89
imp 409 38513
imp 38488 38514
imp 38483 38515
imp 4387 38516
all 38517
all 38518
spec 1508 127 4850
spec 38519 17 38520
spec 38482 5 38521
spec 38463 1 38522
mp 1453 38523 4850
mp 1456 38524 4850
mp 1457 38525 4850
mp 409 38526 4850
intro 38527
gen 38528
mp 38356 38459 38529
imp 713 890
all 38531
all 38532
imp 355 1468
imp 713 38534
all 38535
all 38536
imp 2382 1907
imp 2656 38538
all 38539
all 38540
all 38541
imp 38542 89
imp 38537 38543
imp 38544 89
imp 38545 89
imp 38533 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 38551 89
all 38552
imp 38553 89
imp 355 4410
imp 2382 38555
all 38556
all 38557
imp 3083 89
imp 38558 38559
imp 38560 89
imp 38561 89
all 38562
imp 38563 89
imp 38564 89
all 38565
imp 38566 89
imp 17344 889
imp 713 38568
all 38569
all 38570
imp 17344 1468
imp 713 38572
all 38573
all 38574
imp 2382 31466
imp 2656 38576
all 38577
all 38578
all 38579
imp 38580 89
imp 38575 38581
imp 38582 89
imp 38583 89
imp 38571 38584
imp 38585 89
imp 38586 89
all 38587
imp 38588 89
spec 38565 5 4850
spec 38587 1 4850
mp 1897 4850 4850
s 13821
= 549 38593
= 1858 549
imp 38595 89
all 38596
imp 38597 89
imp 38598 89
= 1 1860
imp 842 38600
* 720 591
= 855 38602
imp 38603 89
all 38604
imp 38605 89
imp 38606 89
imp 853 38607
imp 38608 89
imp 849 38609
imp 38610 89
imp 38601 38611
imp 38612 89
imp 38613 884
imp 38614 89
imp 38615 89
all 38616
imp 38617 89
imp 38618 1468
imp 1905 38619
imp 38599 38620
imp 38594 38621
imp 4793 38622
= 960 753
imp 38624 89
all 38625
imp 38626 89
= 59 2190
imp 38628 89
all 38629
imp 38630 89
imp 966 10125
imp 38631 38632
all 38633
imp 38634 89
imp 38627 38635
imp 38636 89
+ 542 542
s 38638
= 720 38639
= 854 720
imp 38641 89
all 38642
imp 38643 89
imp 38644 89
imp 4410 799
imp 2382 38646
imp 38645 38647
imp 38640 38648
imp 38637 38649
all 38650
= 960 2190
imp 38652 89
all 38653
imp 38654 89
= 59 2548
imp 38656 89
all 38657
imp 38658 89
imp 966 10279
imp 38659 38660
all 38661
imp 38662 89
imp 38655 38663
imp 38664 89
= 753 1405
= 3917 753
imp 38667 89
all 38668
imp 38669 89
imp 38670 89
imp 1487 4691
imp 38672 89
imp 1483 38673
imp 38674 89
imp 38675 89
imp 4181 38676
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
imp 38681 453
imp 770 38682
imp 38671 38683
imp 38666 38684
imp 38665 38685
all 38686
all 38687
= 960 2548
imp 38689 89
all 38690
imp 38691 89
= 59 3263
imp 38693 89
all 38694
imp 38695 89
imp 966 24449
imp 38696 38697
all 38698
imp 38699 89
imp 38692 38700
imp 38701 89
= 2190 1405
= 4168 142
imp 38704 89
all 38705
imp 38706 89
imp 38707 89
imp 4731 1459
= 4740 1471
imp 38710 89
all 38711
imp 38712 89
imp 38713 89
imp 3355 38714
imp 38715 89
imp 4738 38716
imp 38717 89
imp 38709 38718
imp 38719 89
imp 1487 4753
imp 38721 89
imp 1483 38722
imp 38723 89
imp 38724 89
imp 38720 38725
imp 38726 89
imp 38727 89
all 38728
imp 38729 89
imp 38730 453
imp 770 38731
imp 38708 38732
imp 38703 38733
imp 38702 38734
all 38735
all 38736
all 38737
spec 1518 542 4850
spec 38738 394 38739
spec 38688 142 38740
spec 38651 5 38741
spec 38623 1 38742
mp 4387 38743 4850
mp 4389 38744 4850
mp 4394 38745 4850
mp 541 38746 4850
imp 654 38618
imp 1905 38748
spec 4413 5 4850
spec 38749 1 38750
mp 541 38751 4850
mp 355 38752 4850
mp 1893 38747 38753
intro 38754
intro 38755
gen 38756
gen 38757
mp 1901 4850 38758
= 1 38602
imp 3909 38760
* 753 593
= 3918 38762
imp 38763 89
all 38764
imp 38765 89
imp 38766 89
imp 3193 38767
imp 38768 89
imp 3916 38769
imp 38770 89
imp 38761 38771
imp 38772 89
imp 38773 4405
imp 38774 89
imp 38775 89
all 38776
imp 38777 89
imp 16705 4405
imp 38779 89
imp 38780 89
all 38781
imp 38782 89
imp 38783 14941
imp 38778 38784
imp 2656 38785
imp 2758 38786
imp 38645 38787
imp 38640 38788
imp 38637 38789
+ 549 549
s 38791
= 753 38792
= 1 38762
imp 4160 38794
* 2190 1877
= 4169 38796
imp 38797 89
all 38798
imp 38799 89
imp 38800 89
imp 3508 38801
imp 38802 89
imp 4167 38803
imp 38804 89
imp 38795 38805
imp 38806 89
imp 38807 4696
imp 38808 89
imp 38809 89
all 38810
imp 38811 89
imp 4701 15006
imp 38812 38813
imp 3075 38814
imp 27250 38815
imp 38671 38816
imp 38793 38817
imp 38665 38818
all 38819
+ 720 720
s 38821
= 2190 38822
= 4168 2190
imp 38824 89
all 38825
imp 38826 89
imp 38827 89
imp 23556 818
imp 15848 4753
imp 38830 89
imp 38829 38831
imp 38832 89
imp 38833 89
imp 16978 38834
imp 38835 89
imp 38836 89
all 38837
imp 38838 89
imp 4752 38834
imp 38840 89
imp 38841 89
all 38842
imp 38843 89
imp 38844 37
imp 38839 38845
imp 3156 38846
imp 4713 38847
imp 38828 38848
imp 38823 38849
imp 38702 38850
all 38851
all 38852
= 2548 1789
imp 824 4823
imp 38855 89
imp 819 38856
imp 38857 89
imp 38858 89
imp 19522 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
imp 15937 38859
imp 38865 89
imp 38866 89
all 38867
imp 38868 89
imp 38869 37
imp 38864 38870
imp 1239 38871
imp 1799 38872
imp 7262 38873
imp 38854 38874
imp 5238 38875
all 38876
all 38877
all 38878
= 3263 1789
= 4810 394
imp 38881 89
all 38882
imp 38883 89
imp 38884 89
imp 16009 1800
= 16017 1802
imp 38887 89
all 38888
imp 38889 89
imp 38890 89
imp 5542 38891
imp 38892 89
imp 16016 38893
imp 38894 89
imp 38886 38895
imp 38896 89
= 825 3302
imp 824 38898
imp 38899 89
imp 819 38900
imp 38901 89
imp 38902 89
imp 38897 38903
imp 38904 89
imp 38905 89
all 38906
imp 38907 89
imp 16009 790
= 16017 802
imp 38910 89
all 38911
imp 38912 89
imp 38913 89
imp 5542 38914
imp 38915 89
imp 16016 38916
imp 38917 89
imp 38909 38918
imp 38919 89
imp 38920 38903
imp 38921 89
imp 38922 89
all 38923
imp 38924 89
imp 38925 37
imp 38908 38926
imp 1239 38927
imp 1799 38928
imp 38885 38929
imp 38880 38930
imp 5249 38931
all 38932
all 38933
all 38934
all 38935
spec 1830 549 4850
spec 38936 542 38937
spec 38879 394 38938
spec 38853 17 38939
spec 38820 5 38940
spec 38790 1 38941
mp 4793 38942 4850
mp 38594 38943 4850
mp 38599 38944 4850
mp 1905 38945 4850
mp 713 38946 4850
imp 2597 38778
imp 2758 38948
imp 558 4701
imp 3075 38950
all 38951
spec 38952 17 4850
spec 38949 1 38953
mp 1905 38954 4850
mp 654 38955 4850
mp 38618 38947 38956
imp 1943 38783
imp 2656 38958
spec 38952 5 4850
spec 38959 1 38960
mp 713 38961 4850
mp 777 38962 4850
mp 889 38957 38963
intro 38964
intro 38965
intro 38966
intro 38967
gen 38968
gen 38969
gen 38970
mp 1912 38759 38971
intro 38972
mp 1915 38592 38973
intro 38974
mp 1918 38591 38975
intro 38976
mp 38589 38590 38977
intro 38978
mp 38567 4850 38979
intro 38980
gen 38981
mp 38352 4850 38982
intro 38983
dne 38984
mp 38554 4850 38985
intro 38986
gen 38987
mp 38355 38530 38988
intro 38989
dne 38990
intro 38991
intro 38992
intro 38993
gen 38994
gen 38995
gen 38996
mp 1930 38350 38997
intro 38998
= 1 802
imp 1846 39000
* 549 591
= 1859 39002
imp 39003 89
all 39004
imp 39005 89
imp 39006 89
imp 1857 39007
imp 39008 89
imp 1853 39009
imp 39010 89
imp 39001 39011
imp 39012 89
imp 1875 2622
= 14369 549
imp 1882 39015
imp 39016 89
imp 39014 39017
imp 39018 89
imp 39019 89
imp 39013 39020
imp 39021 89
imp 39022 89
all 39023
= 25 542
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
imp 1875 89
= 14458 14456
= 2617 143
imp 39032 23865
= 2770 8
= 542 5
imp 39034 39035
all 39036
spec 40 142 4850
spec 39037 127 39038
spec 39033 51 39039
+ 394 51
= 39041 1
= 593 1
subst 22787 14456 14453 14461 22803
subst 22786 14453 14456 39044 22805
= 15816 720
imp 39046 89
all 39047
imp 39048 89
= 19174 720
imp 39050 89
all 39051
imp 39052 89
+ 1877 4867
+ 593 854
= 39054 39055
imp 39056 89
all 39057
imp 39058 89
imp 39059 89
all 39060
imp 39061 89
+ 873 4911
= 39063 13928
imp 39064 89
all 39065
imp 39066 89
imp 39067 89
all 39068
imp 39069 89
= 19250 753
imp 39071 89
all 39072
imp 39073 89
imp 853 39043
imp 39074 39075
imp 39070 39076
+ 127 4921
+ 17 4168
= 39078 39079
imp 39080 89
all 39081
imp 39082 89
imp 39083 89
all 39084
imp 39085 89
imp 3193 119
imp 4431 39087
imp 39086 39088
all 39089
spec 1582 549 4850
spec 39090 591 39091
spec 39077 313 39092
* 720 593
+ 39094 854
= 13890 39095
imp 39096 89
all 39097
imp 39098 89
imp 39099 89
all 39100
imp 39101 89
imp 4380 965
imp 4786 39103
all 39104
imp 38631 1342
all 39106
* 17 873
+ 39108 4911
* 17 1877
+ 39110 3917
= 39109 39111
imp 39112 89
all 39113
imp 39114 89
imp 39115 89
all 39116
imp 39117 89
+ 1877 3917
= 39063 39119
imp 39120 89
all 39121
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
imp 39118 39126
imp 39107 39127
imp 38659 1342
all 39129
* 17 3931
+ 39131 4921
+ 1326 4168
= 39132 39133
imp 39134 89
all 39135
imp 39136 89
imp 39137 89
all 39138
imp 39139 89
+ 3931 4921
+ 127 4168
= 39141 39142
imp 39143 89
all 39144
imp 39145 89
imp 39146 89
all 39147
imp 39148 89
imp 39140 39149
imp 39130 39150
all 39151
imp 38696 1342
all 39153
+ 1321 4953
+ 1326 4739
= 39155 39156
imp 39157 89
all 39158
imp 39159 89
imp 39160 89
all 39161
imp 39162 89
+ 142 4953
+ 127 4739
= 39164 39165
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 39163 39172
imp 39154 39173
all 39174
all 39175
spec 1647 549 4850
spec 39176 591 39177
spec 39152 313 39178
spec 39128 542 39179
mp 38634 4850 4850
intro 39181
intro 39182
mp 38636 4850 39183
intro 39184
dne 39185
spec 38633 1 39186
mp 4786 39187 4850
mp 966 39188 4850
subst 4786 1 720 39189 4850
mp 38644 4850 39190
intro 39191
dne 39192
intro 39193
intro 39194
gen 39195
mp 39105 39180 39196
imp 39102 119
imp 119 39102
imp 39199 89
imp 39198 39200
= 17 13861
imp 842 39202
+ 854 127
= 39204 13889
imp 39205 89
all 39206
imp 39207 89
imp 39208 89
imp 4713 39209
imp 39210 89
imp 849 39211
imp 39212 89
imp 39203 39213
imp 39214 89
= 1 39002
imp 842 39216
= 855 39094
imp 39218 89
all 39219
imp 39220 89
imp 39221 89
imp 853 39222
imp 39223 89
imp 849 39224
imp 39225 89
imp 39217 39226
imp 39227 89
+ 14802 4911
* 753 1877
+ 39230 3917
= 39229 39231
imp 39232 89
all 39233
imp 39234 89
imp 39235 89
all 39236
imp 39237 89
imp 39238 1196
imp 1196 39238
imp 39240 89
imp 39239 39241
imp 39242 89
imp 39228 39243
imp 39215 39244
imp 3909 14800
+ 3917 17
= 39247 14802
imp 39248 89
all 39249
imp 39250 89
imp 39251 89
imp 4431 39252
imp 39253 89
imp 3916 39254
imp 39255 89
imp 39246 39256
imp 39257 89
= 1 39094
imp 3909 39259
= 3918 39230
imp 39261 89
all 39262
imp 39263 89
imp 39264 89
imp 3193 39265
imp 39266 89
imp 3916 39267
imp 39268 89
imp 39260 39269
imp 39270 89
* 2190 3931
+ 39272 4921
* 2190 873
+ 39274 4168
= 39273 39275
imp 39276 89
all 39277
imp 39278 89
imp 39279 89
all 39280
imp 39281 89
imp 39282 119
imp 119 39282
imp 39284 89
imp 39283 39285
imp 39286 89
imp 39271 39287
imp 39258 39288
all 39289
= 5 14802
imp 4160 39291
+ 4168 17
= 39293 39272
imp 39294 89
all 39295
imp 39296 89
imp 39297 89
imp 3504 39298
imp 39299 89
imp 4167 39300
imp 39301 89
imp 39292 39302
imp 39303 89
imp 4160 940
= 4169 127
imp 39306 89
all 39307
imp 39308 89
imp 39309 89
imp 3508 39310
imp 39311 89
imp 4167 39312
imp 39313 89
imp 39305 39314
imp 39315 89
+ 19776 4953
+ 142 4739
= 39317 39318
imp 39319 89
all 39320
imp 39321 89
imp 39322 89
all 39323
imp 39324 89
imp 39325 119
imp 119 39325
imp 39327 89
imp 39326 39328
imp 39329 89
imp 39316 39330
imp 39304 39331
all 39332
all 39333
imp 4731 1676
+ 4739 17
= 39336 142
imp 39337 89
all 39338
imp 39339 89
imp 39340 89
imp 3516 39341
imp 39342 89
imp 4738 39343
imp 39344 89
imp 39335 39345
imp 39346 89
imp 4731 940
= 4740 127
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
imp 3355 39353
imp 39354 89
imp 4738 39355
imp 39356 89
imp 39348 39357
imp 39358 89
+ 394 5036
+ 142 4810
= 39360 39361
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
all 39366
imp 39367 89
imp 39368 119
imp 119 39368
imp 39370 89
imp 39369 39371
imp 39372 89
imp 39359 39373
imp 39347 39374
all 39375
all 39376
all 39377
spec 1721 549 4850
spec 39378 1802 39379
spec 39334 802 39380
spec 39290 5 39381
spec 39245 1 39382
mp 14755 39383 4850
mp 39013 39384 4850
mp 39199 4850 4850
intro 39386
intro 39387
mp 39201 39385 39388
intro 39389
dne 39390
= 14212 14369
= 128 8
imp 39393 1195
all 39394
spec 40 5 4850
spec 39395 1 39396
spec 38 183 39397
+ 17 313
= 39399 1
+ 5 313
= 1 39401
mp 1882 4850 4850
refl 14369
law 39404
subst 39402 14369 549 39403 39405
mp 27606 4850 4850
subst 39400 549 14369 39406 39407
mp 39392 39398 39408
mp 119 39391 39409
mp 39102 39197 39410
mp 39062 39093 39411
= 19174 1877
imp 39413 89
all 39414
imp 39415 89
= 19250 873
imp 39417 89
all 39418
imp 39419 89
= 19250 5
imp 39421 89
all 39422
imp 39423 89
imp 878 39424
imp 39420 39425
= 19278 17
imp 39427 89
all 39428
imp 39429 89
= 19278 5
imp 39431 89
all 39432
imp 39433 89
imp 123 39434
imp 39430 39435
all 39436
spec 140 2070 4850
spec 39437 593 39438
spec 39426 549 39439
= 19250 6
imp 39441 89
all 39442
imp 39443 89
imp 1882 39444
spec 190 591 4850
spec 39445 394 39446
mp 14958 39447 4850
mp 39416 39440 39448
subst 4787 549 38593 4850 10258
+ 593 394
= 39451 38593
= 1878 38639
imp 39453 89
spec 39454 394 4850
+ 1877 542
= 39456 1
+ 51 13821
= 1 38639
= 38639 1
+ 13821 51
+ 38638 51
= 39462 1
+ 51 394
+ 394 39464
+ 542 246
+ 51 2770
= 39466 39467
+ 549 8
+ 5 2658
= 39469 39470
all 39471
spec 34 394 4850
spec 39472 51 39473
spec 39468 394 39474
+ 394 39041
+ 542 51
+ 542 39477
= 39478 2770
spec 14503 51 14504
refl 39476
law 39481
subst 39479 39041 39464 39480 39482
+ 38638 1
+ 542 2770
= 39484 39485
+ 549 5
+ 39487 1
= 39488 39469
all 39489
spec 23 394 4850
spec 39490 394 39491
spec 39486 51 39492
subst 39463 39476 39465 39483 39493
subst 39463 39465 39458 39475 39494
= 1 39462
+ 13821 0
s 39497
+ 38638 0
s 39499
= 39500 208
add0 13821
law 39502
refl 39498
law 39504
subst 39501 39497 13821 39503 39505
addS 13821 0
law 39507
subst 39463 39498 38593 39506 39508
refl 39461
law 39510
subst 39496 39461 38593 39509 39511
subst 39460 39461 39458 39495 39512
refl 38593
law 39514
subst 39459 38593 39458 39513 39515
+ 39464 394
+ 51 542
+ 39518 1
= 39519 39467
spec 5349 394 5350
spec 39520 394 39521
= 39456 14502
= 1877 1
= 1 39477
= 39477 1
+ 394 0
s 39527
+ 542 0
s 39529
= 39530 208
add0 394
law 39532
refl 39528
law 39534
subst 39531 39527 394 39533 39535
addS 394 0
law 39537
subst 39526 39528 593 39536 39538
refl 39041
law 39540
subst 39525 39041 593 39539 39541
subst 39524 39041 39464 39480 39542
refl 39451
law 39544
subst 39523 593 39464 39543 39545
subst 39457 39517 39458 39522 39546
subst 39457 39458 38593 39516 39547
mp 39452 39455 39548
intro 39549
subst 878 38593 549 39450 39550
mp 27272 39449 39551
mp 39053 39412 39552
= 15816 1877
imp 39554 89
all 39555
imp 39556 89
= 19174 873
imp 39558 89
all 39559
imp 39560 89
= 19174 5
imp 39562 89
all 39563
imp 39564 89
imp 878 39565
imp 39561 39566
= 19250 17
imp 39568 89
all 39569
imp 39570 89
imp 123 39424
imp 39571 39572
all 39573
spec 140 2125 4850
spec 39574 593 39575
spec 39567 549 39576
= 19174 6
imp 39578 89
all 39579
imp 39580 89
imp 824 39581
spec 190 313 4850
spec 39582 394 39583
mp 2976 39584 4850
mp 39557 39577 39585
mp 27272 39586 39551
mp 39049 39553 39587
subst 39043 313 14456 39045 39588
spec 15589 51 15590
= 1 39041
= 39528 208
add0 142
law 39593
refl 22792
law 39595
subst 39592 22791 142 39594 39596
addS 142 0
law 39598
subst 39042 22792 591 39597 39599
refl 14458
law 39601
subst 39591 14458 591 39600 39602
subst 39043 14458 22764 39590 39603
refl 591
law 39605
subst 31904 591 22764 39604 39606
subst 39042 22764 591 39607 39590
subst 39042 591 14456 39589 39608
mp 39031 39040 39609
intro 39610
spec 588 394 14693
mp 39030 39612 4850
mp 1882 39611 39613
mp 23864 4850 39614
intro 39615
+ 593 591
s 39617
+ 39618 1
= 39619 39617
imp 39620 89
all 39621
imp 39622 89
+ 591 313
spec 196 39624 4850
= 2830 39617
imp 39626 89
all 39627
imp 39628 89
= 39619 720
imp 39630 89
all 39631
imp 39632 89
+ 1877 593
s 39634
+ 39635 1
= 39636 753
imp 39637 89
all 39638
imp 39639 89
= 39636 5
imp 39641 89
all 39642
imp 39643 89
imp 28974 39644
imp 39640 39645
+ 873 1877
s 39647
+ 39648 1
= 39649 17
imp 39650 89
all 39651
imp 39652 89
= 39649 5
imp 39654 89
all 39655
imp 39656 89
imp 123 39657
imp 39653 39658
all 39659
s 39624
spec 140 39661 4850
spec 39660 549 39662
spec 39646 39624 39663
+ 38639 1
= 39665 38639
imp 39666 89
all 39667
imp 39668 89
= 39619 38639
imp 39670 89
all 39671
imp 39672 89
= 39636 38792
imp 39674 89
all 39675
imp 39676 89
+ 38792 1
= 39678 5
imp 39679 89
all 39680
imp 39681 89
imp 39682 39644
imp 39677 39683
spec 39660 38593 39662
spec 39684 38593 39685
+ 39617 1
= 39687 38638
imp 39688 89
all 39689
imp 39690 89
+ 39634 1
= 39692 5
imp 39693 89
all 39694
imp 39695 89
= 39636 6
imp 39697 89
all 39698
imp 39699 89
imp 39696 39700
spec 190 39624 4850
spec 39701 13821 39702
= 39692 39487
imp 39704 89
all 39705
imp 39706 89
imp 824 39707
imp 14978 39708
= 874 720
imp 39710 89
all 39711
imp 39712 89
+ 873 17
+ 39714 1
+ 720 5
= 39715 39716
imp 39717 89
all 39718
imp 39719 89
imp 123 39720
imp 39713 39721
all 39722
= 3932 127
imp 39724 89
all 39725
imp 39726 89
+ 3931 17
+ 39728 1
= 39729 150
imp 39730 89
all 39731
imp 39732 89
imp 123 39733
imp 39727 39734
all 39735
all 39736
spec 159 591 4850
spec 39737 394 39738
spec 39723 313 39739
spec 39709 394 39740
mp 14958 39741 4850
mp 2976 39742 4850
mp 39691 39703 39743
mp 39673 39686 39744
+ 38593 0
= 39746 38593
spec 39667 0 4850
+ 38639 0
= 39749 1
+ 39458 0
add0 39458
law 39752
= 39749 11081
refl 39746
law 39755
subst 39754 38593 39458 39513 39756
subst 39750 39751 39458 39753 39757
subst 39750 39458 38593 39516 39758
mp 39747 39748 39759
intro 39760
mp 39669 39745 39761
subst 39644 38593 549 39450 39762
mp 39633 39664 39763
= 39624 0
imp 39765 89
= 1858 39617
imp 39767 89
all 39768
imp 39769 89
= 854 5
imp 39771 89
all 39772
imp 39773 89
imp 207 28974
imp 39774 39775
spec 982 549 4850
spec 39776 39624 39777
+ 39634 4867
+ 0 854
= 39779 39780
imp 39781 89
all 39782
imp 39783 89
imp 39784 89
all 39785
imp 39786 89
+ 17 4911
+ 0 3917
= 39788 39789
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
all 39794
imp 39795 89
imp 39796 39774
spec 1049 549 4850
spec 39797 39624 39798
* 720 39634
+ 39800 4867
* 720 0
+ 39802 854
= 39801 39803
imp 39804 89
all 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
* 17 39647
+ 39811 4911
* 17 0
+ 39813 3917
= 39812 39814
imp 39815 89
all 39816
imp 39817 89
imp 39818 89
all 39819
imp 39820 89
+ 39647 4911
= 39822 39789
imp 39823 89
all 39824
imp 39825 89
imp 39826 89
all 39827
imp 39828 89
imp 39821 39829
imp 39107 39830
+ 3931 873
* 17 39832
+ 39833 4921
= 39834 39133
imp 39835 89
all 39836
imp 39837 89
imp 39838 89
all 39839
imp 39840 89
+ 39832 4921
= 39842 39142
imp 39843 89
all 39844
imp 39845 89
imp 39846 89
all 39847
imp 39848 89
imp 39841 39849
imp 39130 39850
all 39851
spec 39176 39624 39177
spec 39852 0 39853
spec 39831 542 39854
mp 39105 39855 39196
* 753 39647
+ 39857 4911
= 39858 13928
imp 39859 89
all 39860
imp 39861 89
imp 39862 89
all 39863
imp 39864 89
* 549 0
= 1 39866
mul0 542
law 39868
refl 14035
law 39870
subst 39867 14035 0 39869 39871
+ 1802 802
* 542 39624
+ 13861 39002
= 39875 1
+ 11182 38638
+ 11262 39877
* 549 39617
= 1 39879
= 39879 1
+ 127 142
+ 51 39882
+ 51 39883
* 542 39884
+ 142 394
+ 51 39886
+ 51 39887
* 549 39888
= 39889 1
+ 11182 542
+ 11262 39891
+ 542 39892
+ 20580 549
+ 11264 39894
+ 549 39895
= 39896 1
+ 542 39891
+ 11262 39898
+ 549 39894
+ 11264 39900
+ 11264 1
= 39901 39902
+ 20580 1
+ 549 39904
+ 20580 2658
= 39905 39906
+ 720 8
+ 5 2830
= 39908 39909
all 39910
spec 34 542 4850
spec 39911 11182 39912
spec 39907 542 39913
refl 39899
law 39915
subst 39903 39898 39877 39914 39916
+ 549 39902
+ 11264 2658
= 39918 39919
spec 39911 11262 39912
spec 39920 39891 39921
subst 39897 39899 39878 39917 39922
* 542 39883
+ 14508 39924
* 549 51
* 549 39887
+ 39926 39927
= 39928 1
+ 542 39924
+ 549 39927
= 39931 2658
= 39927 1
+ 11262 11182
+ 542 39934
+ 11264 20580
+ 549 39936
= 39937 1
+ 542 11182
+ 11262 39939
+ 549 20580
+ 11264 39941
= 39942 39902
+ 1 549
= 2658 39944
spec 15 542 4850
spec 39945 11182 39946
refl 39940
law 39948
subst 39943 39939 39891 39947 39949
spec 39920 11182 39921
subst 39938 39940 39892 39950 39951
* 542 39882
+ 14508 39953
* 549 39886
+ 39926 39955
= 39956 1
+ 542 39953
+ 549 39955
= 39959 2658
= 39955 1
+ 4650 9257
+ 9122 9303
= 39963 1
+ 11262 9257
+ 11264 9303
= 39966 39902
spec 5791 142 5792
refl 39965
law 39969
subst 39967 9257 11182 39968 39970
+ 1 9303
= 39963 39972
refl 39962
law 39974
subst 39973 4650 11262 11276 39975
subst 39964 39965 39934 39971 39976
* 549 143
+ 9122 800
= 39978 39979
* 720 8
+ 4857 1858
= 39981 39982
all 39983
spec 74 542 4850
spec 39984 127 39985
spec 39980 142 39986
subst 39961 39962 39934 39977 39987
refl 39958
law 39989
subst 39960 39953 39934 39988 39990
+ 1 39955
= 39956 39992
spec 53 542 4850
refl 39954
law 39995
subst 39993 14508 542 39994 39996
subst 39957 39958 39935 39991 39997
* 549 246
+ 39926 800
= 39999 40000
spec 39984 51 39985
spec 40001 39882 40002
subst 39933 39954 39935 39998 40003
subst 39933 39935 39892 39952 40004
refl 39930
law 40006
subst 39932 39924 39892 40005 40007
+ 1 39927
= 39928 40009
refl 39925
law 40011
subst 40010 14508 542 39994 40012
subst 39929 39930 39893 40008 40013
spec 40001 39883 40002
subst 39890 39925 39893 40014 40015
subst 39890 39893 39878 39923 40016
= 39879 800
= 39617 1
+ 22764 14453
+ 39464 22764
= 40021 1
+ 142 14453
+ 51 40023
+ 394 22764
+ 51 40025
= 40026 246
= 40025 1
+ 142 127
+ 51 40029
+ 394 142
+ 51 40031
= 40032 246
spec 15589 127 15590
refl 40030
law 40035
subst 40033 40029 39882 40034 40036
+ 394 246
+ 51 2617
= 40038 40039
+ 542 8
+ 5 2770
= 40041 40042
all 40043
spec 34 142 4850
spec 40044 51 40045
spec 40040 127 40046
subst 40028 40030 39883 40037 40047
refl 40024
law 40049
subst 40027 40023 39883 40048 40050
+ 39464 1
= 40052 40039
spec 5349 142 5350
spec 40053 14453 40054
subst 40022 40024 39884 40051 40055
+ 22764 313
+ 39464 591
= 40058 40052
refl 40057
law 40060
subst 40059 313 14453 22805 40061
+ 1 591
= 39617 40063
refl 39624
law 40065
subst 40064 591 22764 39604 40066
subst 40019 40057 40020 40062 40067
subst 40019 40020 39884 40056 40068
refl 39874
law 40070
subst 40018 39624 39884 40069 40071
subst 39881 39885 39878 40017 40072
subst 39880 39874 39878 40073 40071
+ 11262 542
+ 39891 40075
+ 11264 549
+ 39894 40077
= 40078 1
+ 11262 38638
+ 11182 40080
+ 20580 39902
+ 11264 39904
= 40082 40083
+ 20615 8
+ 20615 1
+ 5 40086
= 40085 40087
all 40088
spec 34 11182 4850
spec 40089 11262 40090
spec 40084 38638 40091
+ 542 40075
+ 11182 40093
+ 549 40077
+ 20580 40095
= 40096 39904
spec 39920 542 39921
refl 40094
law 40099
subst 40097 40093 40080 40098 40100
+ 39894 1
= 40102 39906
+ 20615 5
+ 40104 1
= 40105 40085
all 40106
spec 23 11182 4850
spec 40107 542 40108
spec 40103 40075 40109
subst 40079 40094 40081 40101 40110
subst 40079 40081 39878 40092 40111
+ 39891 802
+ 39894 39002
= 40114 40102
= 39002 1
* 542 14453
* 549 22764
= 40118 1
+ 542 11262
spec 39945 11262 39946
+ 14508 4650
+ 39926 9122
= 40123 1
+ 542 4650
+ 549 9122
= 40126 2658
refl 40125
law 40128
subst 40127 4650 11262 11276 40129
+ 1 9122
= 40123 40131
refl 40122
law 40133
subst 40132 14508 542 39994 40134
subst 40124 40125 40120 40130 40135
spec 40001 127 40002
subst 40119 40122 40120 40136 40137
subst 40119 40120 40075 40121 40138
= 39002 800
refl 802
law 40141
subst 40140 313 14453 22805 40142
subst 40116 40117 40075 40139 40143
refl 40113
law 40145
subst 40115 802 40075 40144 40146
+ 1 39002
= 39875 40148
= 13861 1
* 542 22764
* 549 39464
= 40152 1
+ 14508 9257
+ 39926 9303
= 40155 1
+ 542 9257
+ 549 9303
= 40158 2658
refl 40157
law 40160
subst 40159 9257 11182 39968 40161
= 40155 39972
refl 40154
law 40164
subst 40163 14508 542 39994 40165
subst 40156 40157 39939 40162 40166
spec 40001 142 40002
subst 40153 40154 39939 40167 40168
subst 40153 39939 39891 39947 40169
= 13861 800
refl 1802
law 40172
subst 40171 591 22764 39604 40173
subst 40150 40151 39891 40170 40174
refl 39873
law 40176
subst 40149 1802 39891 40175 40177
subst 39876 40113 40076 40147 40178
subst 39876 40076 39878 40112 40179
subst 39876 39878 39874 40074 40180
+ 1541 4867
= 40182 39780
imp 40183 89
all 40184
imp 40185 89
imp 40186 89
all 40187
imp 40188 89
+ 13889 39094
+ 40190 4867
+ 1541 854
= 40191 40192
imp 40193 89
all 40194
imp 40195 89
imp 40196 89
all 40197
imp 40198 89
+ 14802 39230
+ 40200 4911
+ 40029 3917
= 40201 40202
imp 40203 89
all 40204
imp 40205 89
imp 40206 89
all 40207
imp 40208 89
+ 40029 4911
= 40210 13928
imp 40211 89
all 40212
imp 40213 89
imp 40214 89
all 40215
imp 40216 89
= 40201 13928
imp 40218 89
all 40219
imp 40220 89
imp 40221 89
all 40222
imp 40223 89
imp 40217 40224
imp 40209 40225
+ 39272 39274
+ 40227 4921
= 40228 39142
imp 40229 89
all 40230
imp 40231 89
imp 40232 89
all 40233
imp 40234 89
= 40228 39079
imp 40236 89
all 40237
imp 40238 89
imp 40239 89
all 40240
imp 40241 89
imp 39086 40242
imp 40235 40243
all 40244
+ 127 4953
+ 17 4739
= 40246 40247
imp 40248 89
all 40249
imp 40250 89
imp 40251 89
all 40252
imp 40253 89
= 39164 40247
imp 40255 89
all 40256
imp 40257 89
imp 40258 89
all 40259
imp 40260 89
imp 40254 40261
imp 39172 40262
all 40263
all 40264
spec 1082 549 4850
spec 40265 39873 40266
spec 40245 8 40267
spec 40226 0 40268
+ 39094 4867
= 40270 13900
imp 40271 89
all 40272
imp 40273 89
imp 40274 89
all 40275
imp 40276 89
+ 142 3917
= 39229 40278
imp 40279 89
all 40280
imp 40281 89
imp 40282 89
all 40283
imp 40284 89
+ 39230 4911
= 40286 13928
imp 40287 89
all 40288
imp 40289 89
imp 40290 89
all 40291
imp 40292 89
+ 148 3917
= 40201 40294
imp 40295 89
all 40296
imp 40297 89
imp 40298 89
all 40299
imp 40300 89
imp 40293 40301
imp 40285 40302
+ 394 4168
= 39273 40304
imp 40305 89
all 40306
imp 40307 89
imp 40308 89
all 40309
imp 40310 89
+ 39272 127
+ 40312 4921
+ 394 17
+ 40314 4168
= 40313 40315
imp 40316 89
all 40317
imp 40318 89
imp 40319 89
all 40320
imp 40321 89
imp 39086 40322
imp 40311 40323
all 40324
+ 19776 127
+ 40326 4953
+ 148 4739
= 40327 40328
imp 40329 89
all 40330
imp 40331 89
imp 40332 89
all 40333
imp 40334 89
imp 40254 40335
imp 39325 40336
all 40337
all 40338
+ 127 5036
+ 17 4810
= 40340 40341
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
all 40346
imp 40347 89
+ 1746 5036
+ 148 4810
= 40349 40350
imp 40351 89
all 40352
imp 40353 89
imp 40354 89
all 40355
imp 40356 89
imp 40348 40357
imp 39368 40358
all 40359
all 40360
all 40361
spec 1761 549 4850
spec 40362 1802 40363
spec 40339 5 40364
spec 40325 802 40365
spec 40303 1 40366
+ 13889 854
= 13899 40368
imp 40369 89
all 40370
imp 40371 89
imp 40372 89
all 40373
imp 40374 89
= 39788 40278
imp 40376 89
all 40377
imp 40378 89
imp 40379 89
all 40380
imp 40381 89
imp 13942 40382
+ 17 4921
= 40384 39142
imp 40385 89
all 40386
imp 40387 89
imp 40388 89
all 40389
imp 40390 89
imp 39086 40391
all 40392
spec 1106 549 4850
spec 40393 5 40394
spec 40383 1802 40395
+ 14802 3917
= 39788 40397
imp 40398 89
all 40399
imp 40400 89
imp 40401 89
all 40402
imp 40403 89
imp 14796 40404
imp 939 14814
= 942 14802
imp 40407 89
all 40408
imp 40409 89
imp 40410 89
imp 409 40411
imp 40412 89
imp 255 40413
imp 40414 89
imp 40406 40415
imp 40416 89
+ 39272 268
= 1039 40418
imp 40419 89
all 40420
imp 40421 89
imp 40422 89
all 40423
imp 40424 89
imp 40417 40425
all 40426
spec 1231 1802 4850
spec 40427 549 40428
spec 40405 5 40429
mp 14755 40430 4850
mp 40375 40396 40431
mp 13898 40367 40432
= 13968 39095
imp 40434 89
all 40435
imp 40436 89
imp 40437 89
all 40438
imp 40439 89
= 39788 13919
imp 40441 89
all 40442
imp 40443 89
imp 40444 89
all 40445
imp 40446 89
imp 13935 40447
spec 40393 1 40394
spec 40448 802 40449
= 39788 39231
imp 40451 89
all 40452
imp 40453 89
imp 40454 89
all 40455
imp 40456 89
imp 39228 40457
imp 939 39259
= 942 39230
imp 40460 89
all 40461
imp 40462 89
imp 40463 89
imp 409 40464
imp 40465 89
imp 255 40466
imp 40467 89
imp 40459 40468
imp 40469 89
+ 39274 268
= 1039 40471
imp 40472 89
all 40473
imp 40474 89
imp 40475 89
all 40476
imp 40477 89
imp 40470 40478
all 40479
spec 1231 802 4850
spec 40480 549 40481
spec 40458 1 40482
mp 39013 40483 4850
mp 40440 40450 40484
mp 40277 40433 40485
mp 40199 40269 40486
= 1 18
= 18 1
= 25 39399
mp 1875 4850 4850
subst 967 1 183 40491 5788
refl 14212
law 40493
subst 40490 183 1 40492 40494
subst 40489 14212 549 39407 40495
refl 8
law 40497
subst 40488 8 549 40496 40498
spec 1771 549 4850
subst 39796 549 8 40499 40500
mp 40189 40487 40501
subst 39796 39873 39874 40181 40502
subst 39865 0 14035 39872 40503
mp 39810 39856 40504
mp 39787 39799 40505
mp 39770 39778 40506
= 246 0
imp 40508 89
all 40509
imp 40510 89
spec 196 0 4850
= 39687 0
imp 40513 89
all 40514
imp 40515 89
= 246 39617
imp 40517 89
all 40518
imp 40519 89
= 246 39634
imp 40521 89
all 40522
imp 40523 89
imp 39696 259
imp 40524 40525
spec 33584 39624 33585
spec 40526 0 40527
= 820 39617
imp 40529 89
all 40530
imp 40531 89
= 246 593
imp 40533 89
all 40534
imp 40535 89
imp 1882 259
imp 19385 40537
spec 33584 591 33585
spec 40538 39624 40539
spec 250 142 4850
mp 40536 40540 40541
= 39624 39624
spec 40530 313 4850
mp 40543 40544 40066
intro 40545
mp 40532 40542 40546
mp 40520 40528 40547
imp 40019 39696
spec 125 39624 4850
spec 40549 0 40550
mp 39765 40551 4850
mp 40516 40548 40552
mp 40511 40512 40553
intro 40554
mp 39766 40507 40555
mp 39629 39764 40556
mp 39623 39625 40557
intro 40558
dne 40559
mp 23864 4850 40560
intro 40561
mp 39030 39616 40562
intro 40563
dne 40564
intro 40565
imp 302 453
spec 589 5 4850
spec 40567 394 40568
mp 39029 40569 4850
mp 27606 40566 40570
mp 23864 4850 40571
intro 40572
= 13 39401
mp 39028 4850 4850
subst 940 5 183 40575 8807
+ 313 5
= 40577 1
+ 51 42
= 39401 1
+ 1 14056
spec 14590 17 14592
= 39401 8
spec 11039 51 11040
= 1 14456
= 14456 1
= 22790 208
add0 17
law 40588
refl 14166
law 40590
subst 40587 14165 17 40589 40591
addS 17 0
law 40593
subst 40586 14166 183 40592 40594
refl 14162
law 40596
subst 40585 14162 183 40595 40597
subst 33079 14162 14056 40584 40598
subst 40583 183 14056 40599 39405
subst 40580 40581 40579 40582 40600
subst 39402 14369 40579 40601 39405
+ 14453 5
= 40603 1
= 14321 246
spec 11039 1 11040
refl 14384
law 40607
subst 40605 25 42 40606 40608
+ 14453 1
+ 51 128
= 40610 40611
spec 5349 17 5350
spec 40612 1 40613
subst 40604 14384 40579 40609 40614
= 40577 13
refl 184
law 40617
subst 40616 183 14056 40599 40618
subst 40578 14383 40579 40615 40619
subst 40578 40579 14369 40602 40620
subst 40574 183 5 40576 40621
subst 40489 14369 549 39403 40622
subst 40488 8 549 40623 40498
subst 39796 549 8 40624 40500
mp 40189 40487 40625
subst 39796 39873 39874 40181 40626
subst 39865 0 14035 39872 40627
mp 39810 39856 40628
mp 39787 39799 40629
mp 39770 39778 40630
mp 39766 40631 40555
mp 39629 39764 40632
mp 39623 39625 40633
intro 40634
dne 40635
intro 40636
mp 1882 40637 39613
mp 23864 4850 40638
intro 40639
subst 1196 183 1 40492 40575
mp 119 39391 40641
mp 39102 39197 40642
mp 39062 39093 40643
mp 39053 40644 39552
mp 39049 40645 39587
subst 39043 313 14456 39045 40646
subst 39042 591 14456 40647 39608
mp 39031 39040 40648
mp 23864 4850 40649
intro 40650
mp 39030 40640 40651
intro 40652
dne 40653
mp 23864 4850 40654
intro 40655
mp 39029 40573 40656
intro 40657
dne 40658
intro 40659
mp 39016 4850 4850
intro 40661
intro 40662
mp 39018 4850 40663
intro 40664
dne 40665
mp 39016 40660 40666
intro 40667
mp 39014 4850 4850
intro 40669
intro 40670
mp 39018 4850 40671
intro 40672
dne 40673
mp 39014 40668 40674
intro 40675
mp 39019 4850 4850
intro 40677
intro 40678
mp 39021 4850 40679
intro 40680
dne 40681
mp 39019 40676 40682
intro 40683
mp 39013 4850 4850
intro 40685
intro 40686
mp 39021 4850 40687
intro 40688
dne 40689
mp 39013 40684 40690
intro 40691
mp 39022 40692 4850
mp 23864 4850 40693
intro 40694
gen 40695
mp 39024 4850 40696
intro 40697
dne 40698
intro 40699
mp 827 4850 4850
intro 40701
intro 40702
mp 829 4850 40703
intro 40704
dne 40705
mp 827 40700 40706
intro 40707
mp 819 4850 4850
intro 40709
intro 40710
mp 829 4850 40711
intro 40712
dne 40713
mp 819 40708 40714
intro 40715
mp 830 4850 4850
intro 40717
intro 40718
mp 1814 4850 40719
intro 40720
dne 40721
mp 830 40716 40722
intro 40723
mp 1814 4850 14852
intro 40725
dne 40726
mp 1813 40724 40727
intro 40728
mp 1815 40729 4850
mp 14941 4850 40730
intro 40731
gen 40732
mp 1817 4850 40733
intro 40734
dne 40735
intro 40736
intro 40737
intro 40738
intro 40739
intro 40740
intro 40741
intro 40742
gen 40743
gen 40744
gen 40745
gen 40746
gen 40747
gen 40748
mp 1831 38999 40749
intro 40750
* 5 0
+ 5 40752
+ 0 59
= 40753 40754
imp 40755 89
all 40756
imp 40757 89
spec 1769 0 4850
* 1 0
+ 1 40760
+ 0 52
= 40761 40762
spec 40756 51 4850
= 40753 1
+ 0 22767
= 1 40766
= 40766 1
spec 3 1 4850
= 40766 2
spec 53 1 4850
refl 40762
law 40772
subst 40770 52 1 40771 40773
subst 40768 2 1 40769 40774
subst 40767 40762 1 40775 40773
= 40753 8
mul0 1
law 40778
refl 40761
law 40780
subst 40777 40760 0 40779 40781
subst 40765 11081 1 11087 40782
subst 40765 1 40762 40776 40783
mp 40763 40764 40784
intro 40785
mp 40758 40759 40786
intro 40787
gen 40788
mp 1772 40751 40789
intro 40790
+ 40029 1599
= 40792 1748
imp 40793 89
all 40794
imp 40795 89
imp 40796 89
all 40797
imp 40798 89
+ 40029 1469
= 1747 40800
imp 40801 89
all 40802
imp 40803 89
imp 40804 89
all 40805
imp 40806 89
+ 542 142
+ 40808 13819
+ 40031 800
= 40809 40810
imp 40811 89
all 40812
imp 40813 89
imp 40814 89
all 40815
imp 40816 89
+ 40031 13819
= 40818 13853
imp 40819 89
all 40820
imp 40821 89
imp 40822 89
all 40823
imp 40824 89
= 40809 13853
imp 40826 89
all 40827
imp 40828 89
imp 40829 89
all 40830
imp 40831 89
imp 40825 40832
imp 40817 40833
+ 549 394
+ 40835 4857
= 40836 4859
imp 40837 89
all 40838
imp 40839 89
imp 40840 89
all 40841
imp 40842 89
= 40836 13871
imp 40844 89
all 40845
imp 40846 89
imp 40847 89
all 40848
imp 40849 89
imp 13878 40850
imp 40843 40851
all 40852
spec 15277 150 15278
spec 40853 18 40854
spec 40834 25 40855
+ 542 17
+ 40857 13819
+ 40314 800
= 40858 40859
imp 40860 89
all 40861
imp 40862 89
imp 40863 89
all 40864
imp 40865 89
imp 15290 40866
+ 549 17
+ 40868 4857
+ 1541 1858
= 40869 40870
imp 40871 89
all 40872
imp 40873 89
imp 40874 89
all 40875
imp 40876 89
imp 15308 40877
all 40878
+ 148 4867
= 40880 40192
imp 40881 89
all 40882
imp 40883 89
imp 40884 89
all 40885
imp 40886 89
imp 15266 40887
all 40888
all 40889
spec 1735 142 4850
spec 40890 127 40891
spec 40879 17 40892
spec 40867 5 40893
mp 1710 40894 4850
mp 40807 40856 40895
+ 1520 13819
+ 1522 800
= 40897 40898
imp 40899 89
all 40900
imp 40901 89
imp 40902 89
all 40903
imp 40904 89
imp 15346 40905
+ 17 394
+ 40907 4857
+ 1522 1858
= 40908 40909
imp 40910 89
all 40911
imp 40912 89
imp 40913 89
all 40914
imp 40915 89
imp 4866 40916
all 40917
+ 1520 4867
+ 1522 854
= 40919 40920
imp 40921 89
all 40922
imp 40923 89
imp 40924 89
all 40925
imp 40926 89
imp 15266 40927
all 40928
all 40929
spec 1539 142 4850
spec 40930 5 40931
spec 40918 1 40932
spec 40906 17 40933
mp 1745 40934 4850
mp 40799 40896 40935
intro 40936
intro 40937
gen 40938
gen 40939
gen 40940
gen 40941
gen 40942
mp 1762 40791 40943
intro 40944
+ 1746 14019
= 40946 40800
imp 40947 89
all 40948
imp 40949 89
spec 40815 5 4850
spec 40948 1 4850
= 40946 1
+ 1052 17
+ 15420 127
= 40955 1
+ 1054 17
+ 15424 127
= 40958 1
+ 10970 1522
= 1 40792
= 40792 1
+ 1522 10970
+ 39882 3676
= 40964 1
+ 17 15486
+ 127 15513
+ 3676 128
= 40967 40968
+ 142 8
+ 5 143
= 40970 40971
all 40972
spec 34 17 4850
spec 40973 10970 40974
spec 40969 127 40975
+ 17 15522
+ 142 3676
+ 127 40978
= 40979 128
refl 40977
law 40981
subst 40980 15522 15486 15523 40982
+ 39882 1
+ 127 143
= 40984 40985
+ 142 5
+ 40987 1
= 40988 40970
all 40989
spec 23 17 4850
spec 40990 127 40991
spec 40986 10970 40992
subst 40965 40977 40966 40983 40993
subst 40965 40966 40960 40976 40994
+ 39882 1599
= 40996 40984
refl 1523
law 40998
subst 40997 1053 10970 15460 40999
+ 1 1599
= 40792 41001
spec 14103 17 14104
refl 1724
law 41004
subst 41002 1541 1522 41003 41005
subst 40962 1523 40963 41000 41006
subst 40962 40963 40960 40995 41007
subst 40961 1724 40960 41008 41005
+ 15486 17
+ 15488 127
= 41011 1
+ 10970 1541
+ 3676 40029
= 41014 15513
refl 41013
law 41016
subst 41015 1541 1522 41003 41017
+ 15488 1
+ 3676 143
= 41019 41020
+ 15724 1
+ 5396 8
= 41022 41023
all 41024
spec 23 10970 4850
spec 41025 127 41026
spec 41021 17 41027
subst 41012 41013 40960 41018 41028
= 40958 11038
refl 40957
law 41031
subst 41030 1054 15486 15528 41032
subst 40959 41010 40960 41029 41033
subst 40959 40960 1724 41009 41034
= 40955 11038
refl 40954
law 41037
subst 41036 1052 1054 4850 41038
subst 40956 40957 1724 41035 41039
+ 3779 1520
= 1 40955
+ 15542 17
+ 15544 127
= 41044 1
+ 3779 148
+ 14559 1746
= 41047 14622
spec 15589 17 15590
refl 41046
law 41050
subst 41048 148 1520 41049 41051
+ 15544 1
+ 14559 2617
= 41053 41054
+ 15771 1
= 41056 14634
all 41057
spec 23 3779 4850
spec 41058 142 41059
spec 41055 17 41060
subst 41045 41046 41041 41052 41061
subst 41036 1052 15542 15596 41038
subst 40956 41043 41041 41062 41063
subst 41042 40954 41041 41064 41038
+ 1520 3779
+ 127 394
+ 41067 14559
= 41068 1
+ 17 15542
+ 127 14622
+ 14559 128
= 41071 41072
spec 40973 3779 40974
spec 41073 142 41074
+ 17 15587
+ 394 14559
+ 127 41077
= 41078 128
refl 41076
law 41080
subst 41079 15587 15542 15591 41081
+ 41067 1
+ 127 2617
= 41083 41084
spec 40990 142 40991
spec 41085 3779 41086
subst 41069 41076 41070 41082 41087
subst 41069 41070 41041 41075 41088
+ 41067 14019
= 41090 41083
refl 1521
law 41092
subst 41091 1051 3779 14515 41093
= 40946 14519
refl 1723
law 41096
subst 41095 148 1520 41049 41097
subst 40953 1521 41066 41094 41098
subst 40953 41066 41041 41089 41099
subst 40953 41041 40954 41065 41100
subst 40953 40954 1724 41040 41101
mp 1725 40952 41102
intro 41103
mp 40950 40951 41104
intro 41105
mp 40817 4850 41106
intro 41107
gen 41108
mp 1057 4850 41109
intro 41110
dne 41111
mp 40807 4850 41112
intro 41113
gen 41114
mp 1060 4850 41115
intro 41116
dne 41117
intro 41118
gen 41119
gen 41120
gen 41121
gen 41122
mp 1736 40945 41123
intro 41124
imp 1412 89
= 15338 13853
imp 41127 89
all 41128
imp 41129 89
imp 41130 89
all 41131
imp 41132 89
imp 1468 1196
imp 1905 41134
imp 41133 41135
imp 799 119
imp 2382 41137
imp 13878 41138
all 41139
spec 1582 142 4850
spec 41140 5 41141
spec 41136 1 41142
= 1702 1738
imp 41144 89
all 41145
imp 41146 89
imp 41147 89
all 41148
imp 41149 89
+ 394 1469
= 1737 41151
imp 41152 89
all 41153
imp 41154 89
imp 41155 89
all 41156
imp 41157 89
+ 542 800
= 15338 41159
imp 41160 89
all 41161
imp 41162 89
imp 41163 89
all 41164
imp 41165 89
= 15282 13853
imp 41167 89
all 41168
imp 41169 89
imp 41170 89
all 41171
imp 41172 89
imp 41173 41133
imp 41166 41174
= 4858 13871
imp 41176 89
all 41177
imp 41178 89
imp 41179 89
all 41180
imp 41181 89
imp 13878 41182
imp 4866 41183
all 41184
spec 15277 5 15278
spec 41185 127 41186
spec 41175 1 41187
imp 1458 1447
= 1470 394
imp 41190 89
all 41191
imp 41192 89
imp 41193 89
imp 1468 41194
imp 41195 89
imp 1464 41196
imp 41197 89
imp 41189 41198
imp 41199 89
= 13845 41159
imp 41201 89
all 41202
imp 41203 89
imp 41204 89
all 41205
imp 41206 89
imp 41200 41207
imp 939 1397
= 942 542
imp 41210 89
all 41211
imp 41212 89
imp 41213 89
imp 409 41214
imp 41215 89
imp 255 41216
imp 41217 89
imp 41209 41218
imp 41219 89
+ 549 268
= 1039 41221
imp 41222 89
all 41223
imp 41224 89
imp 41225 89
all 41226
imp 41227 89
imp 41220 41228
all 41229
spec 1231 127 4850
spec 41230 142 41231
spec 41208 5 41232
mp 1689 41233 4850
mp 41158 41188 41234
= 15424 1738
imp 41236 89
all 41237
imp 41238 89
imp 41239 89
all 41240
imp 41241 89
+ 394 13819
= 41243 13853
imp 41244 89
all 41245
imp 41246 89
imp 41247 89
all 41248
imp 41249 89
imp 41250 41173
imp 15290 41251
= 15301 13871
imp 41253 89
all 41254
imp 41255 89
imp 41256 89
all 41257
imp 41258 89
imp 13878 41259
imp 15308 41260
all 41261
spec 15277 127 15278
spec 41262 17 41263
spec 41252 1 41264
mp 1710 41265 4850
+ 17 1599
= 41267 1703
imp 41268 89
all 41269
imp 41270 89
imp 41271 89
all 41272
imp 41273 89
+ 127 13819
= 41275 13853
imp 41276 89
all 41277
imp 41278 89
imp 41279 89
all 41280
imp 41281 89
= 13845 15339
imp 41283 89
all 41284
imp 41285 89
imp 41286 89
all 41287
imp 41288 89
imp 41282 41289
all 13967
spec 1106 142 4850
spec 41291 1 41292
spec 41290 17 41293
imp 1458 920
= 1470 142
imp 41296 89
all 41297
imp 41298 89
imp 41299 89
imp 1468 41300
imp 41301 89
imp 1464 41302
imp 41303 89
imp 41295 41304
imp 41305 89
= 13845 15283
imp 41307 89
all 41308
imp 41309 89
imp 41310 89
all 41311
imp 41312 89
imp 41306 41313
imp 939 1447
= 942 394
imp 41316 89
all 41317
imp 41318 89
imp 41319 89
imp 409 41320
imp 41321 89
imp 255 41322
imp 41323 89
imp 41315 41324
imp 41325 89
+ 542 268
= 1039 41327
imp 41328 89
all 41329
imp 41330 89
imp 41331 89
all 41332
imp 41333 89
imp 41326 41334
all 41335
spec 1231 17 4850
spec 41336 142 41337
spec 41314 1 41338
mp 1701 41339 4850
mp 41274 41294 41340
mp 41242 41266 41341
mp 41150 41235 41342
mp 1745 41143 41343
mp 1686 4850 4850
intro 41345
intro 41346
mp 1688 4850 41347
intro 41348
dne 41349
= 0 142
imp 41351 89
= 2 394
imp 41353 89
all 41354
imp 41355 89
spec 15105 142 15106
spec 112 142 4850
mp 41356 41357 41358
subst 206 0 142 4850 15111
mp 1412 4850 41360
intro 41361
mp 41352 41359 41362
mp 1419 41350 41363
mp 541 4850 4850
intro 41365
intro 41366
mp 1684 41364 41367
intro 41368
dne 41369
mp 541 41344 41370
mp 1698 4850 4850
intro 41372
intro 41373
mp 1700 4850 41374
intro 41375
dne 41376
mp 1419 41377 41363
mp 1189 4850 4850
intro 41379
intro 41380
mp 1696 41378 41381
intro 41382
dne 41383
mp 1189 41371 41384
mp 119 4850 41385
intro 41386
mp 1690 4850 4850
intro 41388
intro 41389
mp 1700 4850 41390
intro 41391
dne 41392
mp 1412 41393 4850
subst 967 1 17 41394 5788
+ 394 1659
+ 142 48
= 41396 41397
imp 41398 89
all 41399
imp 41400 89
imp 41401 89
all 41402
imp 41403 89
imp 41404 14941
imp 14941 41404
imp 41406 89
imp 41405 41407
+ 542 1659
= 41409 1661
imp 41410 89
all 41411
imp 41412 89
imp 41413 89
all 41414
imp 41415 89
imp 41416 14969
imp 14969 41416
imp 41418 89
imp 41417 41419
imp 41420 89
spec 1674 127 4850
spec 41421 17 41422
mp 41405 4850 4850
intro 41424
intro 41425
mp 41408 41423 41426
intro 41427
dne 41428
+ 542 69
+ 394 70
= 41430 41431
imp 41432 89
all 41433
imp 41434 89
imp 41435 89
all 41436
imp 41437 89
subst 41438 142 0 4850 4850
mp 41404 41429 41439
subst 14969 17 1 41395 41440
mp 1677 4850 4850
intro 41442
intro 41443
mp 1688 4850 41444
intro 41445
dne 41446
mp 1412 41447 4850
subst 1196 127 1 41441 41448
mp 119 4850 41449
intro 41450
mp 41126 41387 41451
intro 41452
dne 41453
intro 41454
mp 1711 4850 41455
= 1737 1703
imp 41457 89
all 41458
imp 41459 89
imp 41460 89
all 41461
imp 41462 89
+ 127 1469
= 1702 41464
imp 41465 89
all 41466
imp 41467 89
imp 41468 89
all 41469
imp 41470 89
+ 142 800
= 15282 41472
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
all 41477
imp 41478 89
imp 41133 41173
imp 41479 41480
spec 41262 5 41263
spec 41481 17 41482
= 13845 41472
imp 41484 89
all 41485
imp 41486 89
imp 41487 89
all 41488
imp 41489 89
imp 41133 41490
spec 41291 5 41292
spec 41491 127 41492
mp 41158 41493 41234
mp 41471 41483 41494
subst 41313 1 5 33651 41340
mp 41463 41495 41496
intro 41497
mp 1712 41456 41498
intro 41499
intro 41500
intro 41501
gen 41502
gen 41503
gen 41504
gen 41505
gen 41506
mp 1722 41125 41507
intro 41508
* 0 17
+ 142 41510
= 41511 1
= 1660 1
= 1660 128
refl 1661
law 41515
subst 41514 48 0 36453 41516
subst 41513 14165 17 40589 41517
subst 41512 1661 17 41518 4850
= 1 41511
= 41511 143
spec 49 5 4850
refl 1660
law 41523
subst 41521 1659 0 41522 41524
subst 41512 22789 127 22795 41525
subst 41520 1660 127 41526 41524
subst 14969 1660 17 41519 41527
mp 14941 4850 41528
intro 41529
gen 41530
mp 1664 4850 41531
intro 41532
dne 41533
mp 37 4850 41534
intro 41535
gen 41536
mp 1667 4850 41537
intro 41538
dne 41539
intro 41540
mp 1669 4850 41541
+ 142 1659
= 41543 1661
imp 41544 89
all 41545
imp 41546 89
imp 41547 89
all 41548
imp 41549 89
+ 17 1659
= 41551 1661
imp 41552 89
all 41553
imp 41554 89
imp 41555 89
all 41556
imp 41557 89
spec 1657 0 4850
spec 41558 5 41559
subst 41550 5 1 4850 41560
intro 41561
mp 1670 41542 41562
intro 41563
gen 41564
gen 41565
mp 1675 41509 41566
intro 41567
+ 5 39813
+ 5 70
= 41569 41570
imp 41571 89
all 41572
imp 41573 89
spec 1654 0 4850
+ 1 40752
= 41576 41576
spec 41572 0 4850
refl 41576
law 41579
mp 41577 41578 41580
intro 41581
mp 41574 41575 41582
intro 41583
gen 41584
gen 41585
mp 1658 41568 41586
intro 41587
= 1053 69
imp 41589 89
all 41590
imp 41591 89
imp 41592 35889
all 41593
+ 11262 13819
+ 1598 800
= 41595 41596
imp 41597 89
all 41598
imp 41599 89
imp 41600 89
all 41601
imp 41602 89
= 800 163
imp 41604 89
all 41605
imp 41606 89
imp 41607 979
all 41608
imp 41609 41438
imp 41603 41610
all 41611
+ 14633 4857
+ 1601 1858
= 41613 41614
imp 41615 89
all 41616
imp 41617 89
imp 41618 89
all 41619
imp 41620 89
= 1858 163
imp 41622 89
all 41623
imp 41624 89
imp 41625 979
all 41626
+ 549 69
= 41628 1617
imp 41629 89
all 41630
imp 41631 89
imp 41632 89
all 41633
imp 41634 89
imp 41627 41635
imp 41621 41636
all 41637
all 41638
+ 1598 4867
+ 1601 854
= 41640 41641
imp 41642 89
all 41643
imp 41644 89
imp 41645 89
all 41646
imp 41647 89
= 854 163
imp 41649 89
all 41650
imp 41651 89
imp 41652 979
all 41653
imp 41654 1624
imp 41648 41655
all 41656
all 41657
all 41658
spec 1630 127 4850
spec 41659 17 41660
spec 41639 5 41661
spec 41612 1 41662
spec 1626 127 41663
mp 1642 41664 4850
= 1053 15553
imp 41666 89
all 41667
imp 41668 89
imp 41669 35889
imp 35889 41669
imp 41671 89
imp 41670 41672
imp 1306 1365
all 41674
imp 1330 298
imp 298 1330
imp 41677 89
imp 41676 41678
imp 41679 89
imp 1383 41680
spec 1379 1 4850
spec 1378 5 41682
spec 41681 142 41683
mp 41675 41684 4850
mp 41670 4850 4850
intro 41686
intro 41687
mp 41673 41685 41688
intro 41689
dne 41690
subst 35895 59 64 29371 4850
mp 41669 41691 41692
intro 41693
gen 41694
mp 41594 41665 41695
intro 41696
intro 41697
gen 41698
gen 41699
gen 41700
gen 41701
mp 1648 41588 41702
intro 41703
imp 147 89
+ 142 69
= 41706 41431
imp 41707 89
all 41708
imp 41709 89
imp 41710 89
all 41711
imp 41712 89
+ 394 163
= 41714 1649
imp 41715 89
all 41716
imp 41717 89
imp 41718 89
all 41719
imp 41720 89
+ 394 268
= 1039 41722
imp 41723 89
all 41724
imp 41725 89
imp 41726 89
all 41727
imp 41728 89
imp 41721 41729
spec 1106 1 4850
spec 1105 17 41731
spec 41730 127 41732
= 128 142
imp 41734 89
all 41735
imp 22919 89
imp 41737 817
spec 221 127 4850
spec 41738 17 41739
mp 41705 41740 4850
= 41714 41327
imp 41742 89
all 41743
imp 41744 89
imp 41745 89
all 41746
imp 41747 89
imp 41748 979
imp 979 41748
imp 41750 89
imp 41749 41751
+ 542 1084
+ 549 1086
= 41753 41754
imp 41755 89
all 41756
imp 41757 89
imp 41758 89
all 41759
imp 41760 89
imp 41761 1028
imp 1028 41761
imp 41763 89
imp 41762 41764
imp 41765 89
imp 22886 41766
+ 549 1051
= 41768 1054
imp 41769 89
all 41770
imp 41771 89
imp 41772 89
all 41773
imp 41774 89
imp 41775 1587
imp 1587 41775
imp 41777 89
imp 41776 41778
imp 41779 89
imp 22916 41780
all 41781
= 15424 41464
imp 41783 89
all 41784
imp 41785 89
imp 41786 89
all 41787
imp 41788 89
imp 41789 35889
imp 35889 41789
imp 41791 89
imp 41790 41792
imp 41793 89
imp 120 41794
all 41795
all 41796
spec 1596 5 4850
spec 41797 127 41798
spec 41782 142 41799
spec 41767 1 41800
mp 41734 41801 4850
mp 41750 4850 4850
intro 41803
intro 41804
mp 41752 41802 41805
intro 41806
dne 41807
= 800 1084
imp 41809 89
all 41810
imp 41811 89
imp 41812 1028
spec 41813 1 4850
+ 15396 13819
+ 11182 800
= 41815 41816
imp 41817 89
all 41818
imp 41819 89
imp 41820 89
all 41821
imp 41822 89
imp 41823 1613
imp 1613 41823
imp 41825 89
imp 41824 41826
+ 1326 70
= 41828 1321
= 15434 1598
+ 26952 4857
+ 20580 1858
= 41831 41832
imp 41833 89
all 41834
imp 41835 89
imp 41836 89
all 41837
imp 41838 89
= 800 5
imp 41840 89
all 41841
imp 41842 89
imp 41839 41843
imp 41843 41839
imp 41845 89
imp 41844 41846
imp 41847 89
imp 41830 41848
+ 15396 1
= 41850 5
* 542 549
+ 41852 4867
= 41853 13891
imp 41854 89
all 41855
imp 41856 89
imp 41857 89
all 41858
imp 41859 89
= 1858 5
imp 41861 89
all 41862
imp 41863 89
imp 41860 41864
imp 41864 41860
imp 41866 89
imp 41865 41867
imp 41868 89
imp 41851 41869
all 41870
imp 13926 39774
imp 39774 13926
imp 41873 89
imp 41872 41874
imp 41875 89
imp 120 41876
all 41877
all 41878
spec 1596 394 4850
spec 41879 1326 41880
spec 41871 1321 41881
spec 41849 70 41882
+ 1601 163
= 41884 1
* 17 128
* 127 40987
= 41887 268
refl 41886
law 41889
subst 41888 128 142 4850 41890
+ 10954 1326
= 1 41887
= 41887 1
* 17 11038
+ 5 142
* 127 41896
= 41897 1
+ 70 1326
+ 163 1601
= 41900 15435
refl 41899
law 41902
subst 41901 70 10954 11051 41903
spec 11068 1 11069
spec 22779 127 41905
subst 41898 41899 41892 41904 41906
spec 14103 1 14104
subst 41888 128 11038 41908 41890
subst 41894 41895 41892 41907 41909
subst 41893 41886 41892 41910 41890
+ 1326 10954
spec 15436 10954 15437
= 41884 15434
refl 41828
law 41915
subst 41914 70 10954 11051 41916
subst 41885 41912 41892 41913 41917
subst 41885 41892 41886 41911 41918
subst 41885 41886 1321 41891 41919
mp 41829 41883 41920
mp 41824 4850 4850
intro 41922
intro 41923
mp 41827 41921 41924
intro 41925
dne 41926
+ 20580 4857
= 41928 13871
imp 41929 89
all 41930
imp 41931 89
imp 41932 89
all 41933
imp 41934 89
= 13959 41832
imp 41936 89
all 41937
imp 41938 89
imp 41939 89
all 41940
imp 41941 89
imp 41935 41942
spec 13977 1321 13978
spec 41943 1326 41944
mp 15404 41945 4850
mp 41823 41927 41946
mp 1613 41814 41947
mp 979 41808 41948
mp 41748 4850 41949
intro 41950
gen 41951
mp 41736 41741 41952
intro 41953
dne 41954
mp 41713 41733 41955
mp 1624 4850 41956
intro 41957
+ 542 163
= 41959 41722
imp 41960 89
all 41961
imp 41962 89
imp 41963 89
all 41964
imp 41965 89
imp 41966 979
imp 979 41966
imp 41968 89
imp 41967 41969
+ 549 1084
+ 542 1086
= 41971 41972
imp 41973 89
all 41974
imp 41975 89
imp 41976 89
all 41977
imp 41978 89
imp 41979 1028
imp 1028 41979
imp 41981 89
imp 41980 41982
imp 41983 89
imp 33135 41984
+ 720 1051
= 41986 1054
imp 41987 89
all 41988
imp 41989 89
imp 41990 89
all 41991
imp 41992 89
imp 41993 1587
imp 1587 41993
imp 41995 89
imp 41994 41996
imp 41997 89
imp 22926 41998
all 41999
spec 41797 142 41798
spec 42000 127 42001
spec 41985 1 42002
mp 144 42003 4850
mp 41968 4850 4850
intro 42005
intro 42006
mp 41970 42004 42007
intro 42008
dne 42009
imp 15404 1613
imp 1613 15404
imp 42012 89
imp 42011 42013
+ 1321 70
= 42015 1326
= 11111 1601
+ 26952 1858
= 41928 42018
imp 42019 89
all 42020
imp 42021 89
imp 42022 89
all 42023
imp 42024 89
imp 42025 41843
imp 41843 42025
imp 42027 89
imp 42026 42028
imp 42029 89
imp 42017 42030
+ 11182 1
= 42032 5
+ 20615 4867
= 42034 13891
imp 42035 89
all 42036
imp 42037 89
imp 42038 89
all 42039
imp 42040 89
imp 42041 41864
imp 41864 42041
imp 42043 89
imp 42042 42044
imp 42045 89
imp 42033 42046
all 42047
spec 41879 1321 41880
spec 42048 1326 42049
spec 42031 70 42050
+ 1598 163
= 42052 1
* 17 143
* 127 505
= 42055 268
refl 42054
law 42057
subst 42056 143 127 4850 42058
+ 10954 1321
= 1 42055
= 42055 1
* 17 14102
+ 5 394
* 127 42064
= 42065 1
+ 70 1321
+ 163 1598
= 42068 11112
refl 42067
law 42070
subst 42069 70 10954 11051 42071
spec 22779 142 41905
subst 42066 42067 42060 42072 42073
spec 15589 1 15590
subst 42056 143 14102 42075 42058
subst 42062 42063 42060 42074 42076
subst 42061 42054 42060 42077 42058
+ 1321 10954
spec 11113 10954 11114
= 42052 11111
refl 42015
law 42082
subst 42081 70 10954 11051 42083
subst 42053 42079 42060 42080 42084
subst 42053 42060 42054 42078 42085
subst 42053 42054 1326 42059 42086
mp 42016 42051 42087
mp 42011 4850 4850
intro 42089
intro 42090
mp 42014 42088 42091
intro 42092
dne 42093
mp 15404 42094 4850
mp 1613 41814 42095
mp 979 42010 42096
mp 41966 4850 42097
intro 42098
gen 42099
mp 146 4850 42100
intro 42101
dne 42102
mp 1624 4850 42103
intro 42104
mp 41705 41958 42105
intro 42106
dne 42107
intro 42108
intro 42109
gen 42110
gen 42111
gen 42112
gen 42113
gen 42114
mp 1631 41704 42115
intro 42116
+ 148 1053
= 1052 42118
imp 42119 89
all 42120
imp 42121 89
imp 42122 89
all 42123
imp 42124 89
imp 42125 1587
imp 1587 42125
imp 42127 89
imp 42126 42128
+ 40314 1469
= 1702 42130
imp 42131 89
all 42132
imp 42133 89
imp 42134 89
all 42135
imp 42136 89
imp 42137 35889
imp 35889 42137
imp 42139 89
imp 42138 42140
imp 42141 89
+ 1541 800
= 41275 42143
imp 42144 89
all 42145
imp 42146 89
imp 42147 89
all 42148
imp 42149 89
imp 42150 35895
imp 35895 42150
imp 42152 89
imp 42151 42153
imp 42154 89
all 42155
spec 1556 127 4850
spec 42156 17 42157
spec 42142 1 42158
mp 42126 4850 4850
intro 42160
intro 42161
mp 42129 42159 42162
intro 42163
dne 42164
= 1 150
refl 25
law 42167
subst 42166 25 5 4850 42168
subst 41150 5 25 42169 4850
mp 42125 42165 42170
intro 42171
mp 1588 4850 42172
mp 42127 4850 4850
intro 42174
intro 42175
mp 42129 42159 42176
intro 42177
dne 42178
mp 1587 42179 4850
subst 41150 25 5 4850 42180
intro 42181
mp 1589 42173 42182
intro 42183
intro 42184
gen 42185
gen 42186
gen 42187
gen 42188
mp 1597 42117 42189
intro 42190
= 695 41896
imp 42192 89
all 42193
imp 42194 89
imp 42195 136
imp 1077 42196
= 184 42064
imp 42198 89
all 42199
imp 42200 89
imp 42201 123
imp 1745 42202
all 42203
spec 1576 17 4850
spec 42204 5 42205
spec 42197 1 42206
mp 1094 42207 4850
= 128 1568
imp 42209 89
all 42210
imp 42211 89
spec 33321 42 33322
mp 770 42213 4850
spec 42210 1 4850
mp 14159 42215 40606
intro 42216
mp 42212 42214 42217
mp 1572 42208 42218
mp 123 36401 42219
= 7 1522
imp 42221 89
all 42222
imp 42223 89
= 184 41896
imp 42225 89
all 42226
imp 42227 89
imp 42228 123
imp 1070 42229
spec 42204 1 42205
spec 42230 5 42231
+ 17 1051
+ 142 1053
= 42233 42234
imp 42235 89
all 42236
imp 42237 89
imp 42238 89
all 42239
imp 42240 89
imp 1077 42241
= 41267 41464
imp 42243 89
all 42244
imp 42245 89
imp 42246 89
all 42247
imp 42248 89
imp 1745 42249
all 42250
spec 1106 17 4850
spec 42251 5 42252
spec 42242 1 42253
mp 1094 42254 4850
mp 1103 42232 42255
= 128 1522
imp 42257 89
all 42258
imp 42259 89
spec 33610 14557 33615
mp 453 42261 4850
= 18 14557
spec 42258 5 4850
spec 11039 5 11040
mp 42263 42264 42265
intro 42266
mp 42260 42262 42267
mp 42224 42256 42268
mp 219 42220 42269
intro 42270
intro 42271
intro 42272
gen 42273
gen 42274
gen 42275
mp 1583 42191 42276
intro 42277
+ 1568 1
= 42279 17
imp 42280 89
all 42281
imp 42282 89
= 695 1520
imp 42284 89
all 42285
imp 42286 89
+ 1520 1
= 42288 5
imp 42289 89
all 42290
imp 42291 89
imp 42292 2886
imp 42287 42293
spec 17578 42 17579
spec 42294 5 42295
mp 1572 42296 4850
imp 201 42292
imp 1070 42298
+ 40907 1
= 42300 5
imp 42301 89
all 42302
imp 42303 89
imp 201 42304
imp 1745 42305
all 42306
spec 1566 17 4850
spec 42307 1 42308
spec 42299 5 42309
mp 1103 42310 42255
spec 40567 1 40568
mp 215 42312 4850
mp 409 42311 42313
mp 42283 42297 42314
mp 20436 20437 42315
intro 42316
dne 42317
intro 42318
intro 42319
gen 42320
gen 42321
gen 42322
mp 1577 42278 42323
intro 42324
imp 2886 136
imp 33328 42326
imp 123 665
imp 2947 42328
all 42329
spec 140 5 4850
spec 42330 6 42331
spec 42327 1 42332
mp 33772 42333 33775
mp 201 42334 4850
= 40984 17
imp 42336 89
all 42337
imp 42338 89
= 174 17
imp 42340 89
all 42341
imp 42342 89
= 40984 150
imp 42344 89
all 42345
imp 42346 89
+ 39886 1
= 42348 148
imp 42349 89
all 42350
imp 42351 89
= 149 5
imp 42353 89
all 42354
imp 42355 89
= 42348 5
imp 42357 89
all 42358
imp 42359 89
imp 42356 42360
imp 42352 42361
+ 394 542
+ 42363 1
= 42364 17
imp 42365 89
all 42366
imp 42367 89
= 42364 5
imp 42369 89
all 42370
imp 42371 89
imp 123 42372
imp 42368 42373
all 42374
spec 140 1522 4850
spec 42375 25 42376
spec 42362 5 42377
= 128 127
imp 42379 89
all 42380
imp 42381 89
= 143 142
imp 42383 89
all 42384
imp 42385 89
= 42348 40987
imp 42387 89
all 42388
imp 42389 89
imp 22919 42390
imp 42386 42391
+ 40314 1
= 42393 505
imp 42394 89
all 42395
imp 42396 89
imp 123 42397
imp 21357 42398
all 42399
+ 40857 1
= 42401 150
imp 42402 89
all 42403
imp 42404 89
imp 123 42405
imp 2774 42406
all 42407
all 42408
spec 159 17 4850
spec 42409 17 42410
spec 42400 127 42411
spec 42392 1 42412
spec 107 17 4850
mp 42382 42413 42414
spec 36078 1 36079
mp 1587 42416 42171
mp 207 42417 4850
mp 665 42415 42418
mp 42347 42378 42419
= 150 1
imp 42421 42356
spec 125 25 4850
spec 42422 5 42423
mp 120 42424 4850
mp 42343 42420 42425
intro 42426
spec 33260 5 33261
mp 33303 42428 4850
= 22789 1
= 22789 128
refl 14165
law 42432
subst 42431 0 1 36435 42433
subst 42430 25 5 4850 42434
= 1 22789
subst 42436 14165 17 40589 42433
subst 17310 14165 5 42435 42437
mp 37 42429 42438
intro 42439
mp 207 42427 42440
mp 42339 4850 42441
intro 42442
gen 42443
mp 122 42335 42444
intro 42445
dne 42446
intro 42447
intro 42448
gen 42449
gen 42450
gen 42451
mp 1567 42325 42452
intro 42453
+ 0 1086
= 1095 42455
imp 42456 89
all 42457
imp 42458 89
imp 42459 89
all 42460
imp 42461 89
+ 0 1053
= 42233 42463
imp 42464 89
all 42465
imp 42466 89
imp 42467 89
all 42468
imp 42469 89
imp 42470 1587
spec 1049 17 4850
spec 42471 1 42472
+ 1541 1084
+ 22789 1086
= 42474 42475
imp 42476 89
all 42477
imp 42478 89
imp 42479 89
all 42480
imp 42481 89
+ 1522 1051
+ 14165 1053
= 42483 42484
imp 42485 89
all 42486
imp 42487 89
imp 42488 89
all 42489
imp 42490 89
= 1062 42463
imp 42492 89
all 42493
imp 42494 89
imp 42495 89
all 42496
imp 42497 89
imp 42491 42498
+ 1520 1599
+ 1522 1469
= 42500 42501
imp 42502 89
all 42503
imp 42504 89
imp 42505 89
all 42506
imp 42507 89
imp 42508 41789
all 42509
imp 40905 15346
all 42511
all 42512
spec 1534 17 4850
spec 42513 1 42514
spec 42510 0 42515
spec 42499 5 42516
+ 40029 1051
= 42518 1063
imp 42519 89
all 42520
imp 42521 89
imp 42522 89
all 42523
imp 42524 89
= 1 14165
refl 11083
law 42527
subst 42526 11083 5 14169 42528
spec 42242 8 42253
mp 1549 42530 4850
subst 42241 8 8 40498 42531
subst 42525 5 11083 42529 42532
mp 42482 42517 42533
mp 42462 42473 42534
intro 42535
mp 1550 4850 42536
= 42474 1096
imp 42538 89
all 42539
imp 42540 89
imp 42541 89
all 42542
imp 42543 89
+ 40029 1053
= 42233 42545
imp 42546 89
all 42547
imp 42548 89
imp 42549 89
all 42550
imp 42551 89
imp 42525 42552
spec 42251 8 42252
spec 42553 5 42554
+ 22791 1053
= 42233 42556
imp 42557 89
all 42558
imp 42559 89
imp 42560 89
all 42561
imp 42562 89
imp 42498 42491
imp 41789 42508
all 42565
all 40906
all 42567
spec 1539 17 4850
spec 42568 1 42569
spec 42566 0 42570
spec 42564 5 42571
imp 1587 42470
spec 1119 17 4850
spec 42573 1 42574
mp 1028 42575 4850
mp 42462 42572 42576
subst 42563 8 8 40498 42577
subst 42525 11083 5 14169 42578
mp 42544 42555 42579
intro 42580
mp 1551 42537 42581
intro 42582
gen 42583
gen 42584
gen 42585
mp 1557 42454 42586
intro 42587
+ 41067 1599
+ 39882 1469
= 42589 42590
imp 42591 89
all 42592
imp 42593 89
imp 42594 89
all 42595
imp 42596 89
+ 142 542
+ 42598 13819
+ 39886 800
= 42599 42600
imp 42601 89
all 42602
imp 42603 89
imp 42604 89
all 42605
imp 42606 89
= 41090 42590
imp 42608 89
all 42609
imp 42610 89
spec 42605 5 4850
spec 42609 1 4850
= 41090 1
+ 17 1052
+ 127 15420
= 42616 1
+ 17 1054
+ 127 15424
= 42619 1
= 1 40996
= 40996 1
subst 42622 40963 40960 40995 41000
subst 42621 1523 40960 42623 40999
= 42619 128
refl 42618
law 42626
subst 42625 1054 15486 15528 42627
subst 42620 40966 40960 40976 42628
subst 42620 40960 1523 42624 42629
= 42616 128
refl 42615
law 42632
subst 42631 1052 1054 4850 42633
subst 42617 42618 1523 42630 42634
= 1 42616
subst 42631 1052 15542 15596 42633
subst 42617 41070 41041 41075 42637
subst 42636 42615 41041 42638 42633
subst 42614 41066 41041 41089 41094
subst 42614 41041 42615 42639 42640
subst 42614 42615 1523 42635 42641
mp 1524 42613 42642
intro 42643
mp 42611 42612 42644
intro 42645
mp 42607 4850 42646
intro 42647
gen 42648
mp 1057 4850 42649
intro 42650
dne 42651
mp 42597 4850 42652
intro 42653
gen 42654
mp 1060 4850 42655
intro 42656
dne 42657
intro 42658
gen 42659
gen 42660
gen 42661
gen 42662
mp 1540 42588 42663
intro 42664
= 15420 1703
imp 42666 89
all 42667
imp 42668 89
spec 15288 5 4850
spec 42667 1 4850
= 42615 42618
+ 1 15420
+ 1 15424
= 42673 42674
= 15420 15424
imp 42675 42676
+ 542 14199
+ 1 42678
= 42679 13
= 42678 5
imp 42680 42681
all 42682
spec 46 1052 4850
spec 42683 1054 42684
spec 42677 17 42685
= 1 42619
subst 42687 42618 40960 42629 42627
subst 42622 40960 42618 42688 42623
subst 42614 1523 42618 42689 4850
= 1 41090
subst 42691 1521 41041 42640 41093
subst 42617 41041 1521 42692 42638
subst 42617 1521 42618 42690 42693
mp 42672 42686 42694
mp 1055 42671 42695
intro 42696
mp 42669 42670 42697
intro 42698
mp 15290 4850 42699
intro 42700
gen 42701
mp 1526 4850 42702
intro 42703
dne 42704
mp 1710 4850 42705
intro 42706
gen 42707
mp 1529 4850 42708
intro 42709
dne 42710
intro 42711
gen 42712
gen 42713
gen 42714
gen 42715
mp 1535 42665 42716
intro 42717
+ 183 591
+ 42719 1
+ 142 591
= 42720 42721
imp 42722 89
all 42723
imp 42724 89
+ 40577 1
= 42726 505
imp 42727 89
all 42728
imp 42729 89
imp 42730 1179
+ 591 5
+ 42732 1
= 42733 18
imp 42734 89
all 42735
imp 42736 89
imp 42737 17575
all 42738
spec 181 6 4850
spec 42739 127 42740
spec 42731 313 42741
+ 14212 1
= 42743 42721
imp 42744 89
all 42745
imp 42746 89
= 42720 14212
imp 42748 89
all 42749
imp 42750 89
+ 313 593
+ 42752 1
= 42753 39399
imp 42754 89
all 42755
imp 42756 89
+ 39399 1
= 42758 5
imp 42759 89
all 42760
imp 42761 89
= 42753 5
imp 42763 89
all 42764
imp 42765 89
imp 42762 42766
imp 42757 42767
+ 127 313
+ 591 1877
+ 42770 1
= 42771 17
imp 42772 89
all 42773
imp 42774 89
= 42771 5
imp 42776 89
all 42777
imp 42778 89
imp 123 42779
imp 42775 42780
all 42781
+ 6 313
spec 140 42783 4850
spec 42782 825 42784
spec 42768 42769 42785
+ 591 183
+ 42787 1
= 42788 14212
imp 42789 89
all 42790
imp 42791 89
= 42720 42787
imp 42793 89
all 42794
imp 42795 89
+ 593 313
= 42753 42797
imp 42798 89
all 42799
imp 42800 89
+ 42797 1
= 42802 5
imp 42803 89
all 42804
imp 42805 89
imp 42806 42766
imp 42801 42807
+ 313 6
spec 42782 42809 42784
spec 42808 825 42810
= 42783 42809
= 42719 1
imp 42813 42766
spec 125 42783 4850
spec 42814 42809 42815
+ 51 14291
= 1 42787
= 42787 1
+ 14453 5345
+ 22764 14056
= 42821 1
+ 51 14315
+ 51 14317
= 42824 246
refl 42823
law 42826
subst 42825 14315 14291 14329 42827
+ 22764 1
= 42829 14310
spec 5349 127 5350
spec 42830 5345 42831
subst 42822 42823 42817 42828 42832
+ 14453 6
+ 22764 183
= 42835 42829
refl 42834
law 42837
subst 42836 6 5345 14179 42838
= 42787 14369
refl 42809
law 42841
subst 42840 313 14453 22805 42842
subst 42819 42834 42820 42839 42843
subst 42819 42820 42817 42833 42844
subst 42818 42809 42817 42845 42842
+ 5345 14453
+ 14056 22764
= 42848 1
+ 5 14453
+ 51 42850
+ 17 22764
+ 51 42852
= 42853 246
+ 17 246
= 42855 14384
+ 127 8
+ 5 128
= 42857 42858
all 42859
spec 34 5 4850
spec 42860 51 42861
spec 42856 127 42862
refl 42851
law 42864
subst 42854 42850 14291 42863 42865
spec 14385 14453 14386
subst 42849 42851 42817 42866 42867
+ 5345 313
+ 14056 591
= 42870 14383
refl 42869
law 42872
subst 42871 313 14453 22805 42873
= 42719 40063
refl 42783
law 42876
subst 42875 6 5345 14179 42877
subst 42813 42869 42847 42874 42878
subst 42813 42847 42817 42868 42879
subst 42813 42817 42809 42846 42880
mp 42812 42816 42881
mp 42796 42811 42882
= 42743 14212
imp 42884 89
all 42885
imp 42886 89
= 42802 39399
imp 42888 89
all 42889
imp 42890 89
imp 42762 42806
imp 42891 42892
+ 1877 591
+ 42894 1
= 42895 17
imp 42896 89
all 42897
imp 42898 89
= 42895 5
imp 42900 89
all 42901
imp 42902 89
imp 123 42903
imp 42899 42904
all 42905
spec 140 42809 4850
spec 42906 825 42907
spec 42893 825 42908
= 184 183
imp 42910 89
all 42911
imp 42912 89
= 42802 18
imp 42914 89
all 42915
imp 42916 89
imp 2886 42917
imp 14711 42918
+ 1877 17
+ 42920 1
= 42921 150
imp 42922 89
all 42923
imp 42924 89
imp 123 42925
imp 14715 42926
all 42927
= 39715 150
imp 42929 89
all 42930
imp 42931 89
imp 123 42932
imp 33109 42933
all 42934
all 42935
spec 159 313 4850
spec 42936 1 42937
spec 42928 6 42938
spec 42919 6 42939
mp 1487 42940 14695
spec 107 6 4850
mp 42913 42941 42942
mp 42792 42909 42943
= 825 825
imp 14587 42762
spec 125 825 4850
spec 42946 825 42947
mp 42945 42948 14596
mp 42887 42944 42949
mp 42792 42883 42950
mp 42751 42786 42951
= 825 42769
spec 42946 42769 42947
= 542 1
= 1 42721
= 42721 1
= 42721 143
refl 42769
law 42959
subst 42958 313 14453 22805 42960
subst 42957 14454 14377 14455 42961
subst 42956 42769 14377 42962 42960
subst 14449 14377 42769 42963 14485
subst 42955 1789 42769 42964 4850
subst 14587 394 42769 42965 14546
mp 42953 42954 42966
mp 42747 42952 42967
mp 42725 42742 42968
intro 42969
mp 1487 42970 14695
mp 1239 4850 42971
intro 42972
subst 817 1 6 14871 4850
mp 1239 4850 42974
intro 42975
mp 13844 42973 42976
intro 42977
dne 42978
intro 42979
mp 1489 42980 14887
intro 42981
mp 1483 42982 14895
intro 42983
mp 1492 42984 14903
intro 42985
mp 1482 42986 14910
intro 42987
mp 1495 42988 4850
mp 1239 4850 42989
intro 42990
gen 42991
mp 1497 4850 42992
intro 42993
dne 42994
intro 42995
intro 42996
intro 42997
intro 42998
intro 42999
gen 43000
gen 43001
gen 43002
gen 43003
gen 43004
mp 1519 42718 43005
intro 43006
imp 1432 89
all 43008
imp 939 1459
= 942 1471
imp 43011 89
all 43012
imp 43013 89
imp 43014 89
imp 409 43015
imp 43016 89
imp 255 43017
imp 43018 89
imp 43010 43019
imp 43020 89
imp 43021 89
all 43022
imp 43023 89
spec 957 235 4850
spec 43024 127 43025
imp 1818 89
all 43027
imp 43028 89
imp 294 89
mp 1429 4850 4850
intro 43031
intro 43032
mp 1431 4850 43033
intro 43034
dne 43035
spec 974 142 4850
mp 1403 43037 4850
mp 1419 43036 43038
mp 1427 43039 41381
intro 43040
dne 43041
imp 14767 1888
imp 43043 89
imp 43044 89
all 43045
imp 43046 89
imp 43047 89
all 43048
imp 43049 89
spec 43048 1 4850
= 5 1421
imp 1458 43052
+ 1469 17
= 43054 1471
imp 43055 89
all 43056
imp 43057 89
imp 43058 89
imp 713 43059
imp 43060 89
imp 1464 43061
imp 43062 89
imp 43053 43063
imp 43064 89
= 25 142
imp 43066 89
all 43067
imp 43068 89
imp 43069 209
+ 5 208
= 43071 394
imp 17575 43072
imp 43073 89
imp 43070 43074
imp 43075 89
imp 43076 89
imp 43065 43077
imp 43078 89
spec 1816 5 4850
mp 43065 4850 4850
mp 43069 4850 4850
intro 43082
dne 43083
intro 43084
mp 43070 4850 43085
+ 17 6
= 43087 1
+ 183 5
= 1 43089
= 43089 1
+ 14056 5
= 43092 1
+ 51 18
= 43094 246
spec 14159 1 14160
refl 5347
law 43097
subst 43095 8 13 43096 43098
spec 14385 1 14386
subst 43093 5347 14555 43099 43100
= 43089 13
refl 7
law 43103
subst 43102 6 5345 14179 43104
subst 43091 5346 14555 43101 43105
subst 43090 7 14555 43106 43104
+ 17 5345
= 43108 1
spec 42856 1 42862
subst 43109 5347 14555 43099 43110
= 43087 25
refl 43071
law 43113
subst 43112 208 246 11097 43114
subst 43088 14589 14555 43111 43115
subst 43088 14555 7 43107 43116
subst 43088 7 394 4850 43117
intro 43118
mp 43073 43086 43119
intro 43120
mp 43076 43081 43121
intro 43122
mp 43079 43080 43123
intro 43124
mp 1818 43051 43125
intro 43126
mp 43050 4850 43127
intro 43128
gen 43129
mp 1188 43042 43130
intro 43131
dne 43132
mp 43029 4850 43133
intro 43134
spec 15105 1 15106
mp 112 43136 37606
imp 1482 207
imp 1799 43138
imp 1795 43139
imp 1790 43140
imp 1787 43141
= 1 14218
imp 788 43143
= 801 1847
imp 43145 89
all 43146
imp 43147 89
imp 43148 89
imp 799 43149
imp 43150 89
imp 795 43151
imp 43152 89
imp 43144 43153
imp 43154 89
imp 43155 207
imp 541 43156
imp 4394 43157
imp 4389 43158
imp 4387 43159
all 43160
= 549 1405
* 542 6
= 1 43163
imp 1846 43164
= 1859 843
imp 43166 89
all 43167
imp 43168 89
imp 43169 89
imp 1857 43170
imp 43171 89
imp 1853 43172
imp 43173 89
imp 43165 43174
imp 43175 89
imp 43176 207
imp 770 43177
imp 38599 43178
imp 43162 43179
imp 4793 43180
all 43181
all 43182
= 720 1405
= 854 142
imp 43185 89
all 43186
imp 43187 89
imp 43188 89
imp 842 1414
= 855 1421
imp 43191 89
all 43192
imp 43193 89
imp 43194 89
imp 853 43195
imp 43196 89
imp 849 43197
imp 43198 89
imp 43190 43199
imp 43200 89
imp 43201 207
imp 770 43202
imp 43189 43203
imp 43184 43204
imp 38637 43205
all 43206
all 43207
all 43208
spec 1441 142 4850
spec 43209 127 43210
spec 43183 17 43211
spec 43161 5 43212
spec 43142 1 43213
mp 1403 43214 4850
mp 1406 43215 4850
mp 1411 43216 4850
mp 770 43217 4850
mp 1432 43218 4850
subst 206 0 1 4850 15111
mp 206 43219 43220
intro 43221
mp 15103 43137 43222
mp 259 33571 43223
mp 43070 4850 20026
= 820 127
imp 43226 89
all 43227
imp 43228 89
imp 136 824
imp 43229 43230
spec 27609 5 27610
spec 43231 127 43232
mp 17575 43233 4850
mp 43069 43234 4850
mp 27595 27596 43235
intro 43236
dne 43237
intro 43238
mp 43073 43225 43239
intro 43240
mp 43076 43081 43241
intro 43242
mp 43079 43080 43243
intro 43244
mp 1818 43051 43245
intro 43246
mp 43050 4850 43247
intro 43248
gen 43249
mp 211 43224 43250
intro 43251
dne 43252
mp 43029 4850 43253
intro 43254
mp 43030 43135 43255
intro 43256
dne 43257
mp 43029 4850 43258
intro 43259
gen 43260
mp 43009 43026 43261
intro 43262
dne 43263
intro 43264
intro 43265
intro 43266
intro 43267
gen 43268
gen 43269
gen 43270
gen 43271
mp 1509 43007 43272
intro 43273
= 1053 183
imp 43275 89
all 43276
imp 43277 89
= 19441 183
imp 43279 89
all 43280
imp 43281 89
spec 196 6 4850
= 2617 183
imp 43284 89
all 43285
imp 43286 89
= 19441 394
imp 43288 89
all 43289
imp 43290 89
= 3992 542
imp 43292 89
all 43293
imp 43294 89
imp 22929 33244
imp 43295 43296
= 15816 17
imp 43298 89
all 43299
imp 43300 89
= 15816 5
imp 43302 89
all 43303
imp 43304 89
imp 123 43305
imp 43301 43306
all 43307
spec 140 3727 4850
spec 43308 142 43309
spec 43297 6 43310
= 19441 313
imp 43312 89
all 43313
imp 43314 89
= 3992 591
imp 43316 89
all 43317
imp 43318 89
imp 1487 33244
imp 43319 43320
spec 43308 183 43309
spec 43321 142 43322
spec 19488 17 19489
mp 770 43324 4850
mp 43315 43323 43325
subst 1397 142 1405 4850 8793
+ 183 17
= 43328 1405
= 695 1789
imp 43330 89
spec 43331 17 4850
+ 313 127
= 43333 1
+ 51 1404
= 1 1789
= 1789 1
+ 1404 51
= 14450 1
+ 17 14056
+ 127 246
= 43341 40611
spec 40973 51 40974
spec 43342 17 43343
+ 17 14162
= 14457 128
refl 43345
law 43347
subst 43346 14162 14056 40584 43348
+ 1788 1
+ 127 128
= 43350 43351
spec 40990 17 40991
spec 43352 51 43353
subst 43339 43345 43340 43349 43354
subst 43339 43340 43335 43344 43355
= 1 14450
+ 1404 0
s 43358
= 14470 208
add0 1404
law 43361
refl 43359
law 43363
subst 43360 43358 1404 43362 43364
addS 1404 0
law 43366
subst 43339 43359 1405 43365 43367
refl 43338
law 43369
subst 43357 43338 1405 43368 43370
subst 43337 43338 43335 43356 43371
refl 1405
law 43373
subst 43336 1405 43335 43372 43374
+ 14056 17
spec 40612 17 40613
= 43333 11038
refl 43328
law 43379
subst 43378 183 14056 40599 43380
subst 43334 43376 43335 43377 43381
subst 43334 43335 1405 43375 43382
mp 43329 43332 43383
intro 43384
subst 1487 1405 142 43327 43385
mp 1179 43326 43386
mp 43291 43311 43387
imp 2929 89
imp 207 22929
imp 35895 43390
spec 982 142 4850
spec 43391 6 43392
mp 43278 43393 4850
= 0 6
imp 259 15103
spec 204 0 4850
spec 43396 6 43397
spec 250 5 4850
mp 33575 43398 43399
subst 2622 6 0 4850 17231
mp 43395 43400 43401
intro 43402
mp 43389 43394 43403
mp 43287 43388 43404
mp 43282 43283 43405
intro 43406
= 1053 1421
imp 43408 89
all 43409
imp 43410 89
imp 43411 43278
imp 43278 43411
imp 43413 89
imp 43412 43414
imp 398 965
imp 1306 43416
all 43417
imp 1306 965
imp 298 43419
all 43420
= 59 1471
imp 43422 89
all 43423
imp 43424 89
= 59 313
imp 43426 89
all 43427
imp 43428 89
imp 43425 43429
imp 43429 43425
imp 43431 89
imp 43430 43432
imp 43433 89
imp 43421 43434
imp 1780 965
imp 298 43436
all 43437
= 59 14019
imp 43439 89
all 43440
imp 43441 89
imp 43442 298
imp 298 43442
imp 43444 89
imp 43443 43445
imp 43446 89
imp 43438 43447
all 43448
spec 1391 127 4850
spec 43449 6 43450
spec 43435 142 43451
mp 1784 4850 4850
intro 43453
intro 43454
mp 1786 4850 43455
intro 43456
dne 43457
spec 1783 1 43458
mp 1306 43459 4850
mp 966 43460 4850
subst 1306 1 394 43461 4850
mp 1794 4850 43462
intro 43463
dne 43464
intro 43465
intro 43466
gen 43467
mp 43418 43452 43468
mp 43412 4850 4850
intro 43470
intro 43471
mp 43415 43469 43472
intro 43473
dne 43474
+ 0 1469
= 4339 43476
imp 43477 89
all 43478
imp 43479 89
imp 43480 89
all 43481
imp 43482 89
+ 0 800
= 13845 43484
imp 43485 89
all 43486
imp 43487 89
imp 43488 89
all 43489
imp 43490 89
imp 43491 35895
spec 1049 142 4850
spec 43492 1413 43493
+ 1471 1469
= 41267 43495
imp 43496 89
all 43497
imp 43498 89
imp 43499 89
all 43500
imp 43501 89
spec 41290 1413 41293
imp 1482 13958
imp 939 1800
= 942 1802
imp 43506 89
all 43507
imp 43508 89
imp 43509 89
imp 409 43510
imp 43511 89
imp 255 43512
imp 43513 89
imp 43505 43514
imp 43515 89
+ 13861 268
= 1039 43517
imp 43518 89
all 43519
imp 43520 89
imp 43521 89
all 43522
imp 43523 89
imp 43516 43524
all 43525
spec 1231 1413 4850
spec 43526 142 43527
spec 43504 1 43528
mp 1432 43529 4850
mp 43502 43503 43530
subst 13860 1 0 4850 43531
mp 43483 43494 43532
mp 43411 43475 43533
mp 43278 43407 43534
intro 43535
intro 43536
intro 43537
intro 43538
intro 43539
intro 43540
gen 43541
gen 43542
gen 43543
gen 43544
gen 43545
mp 1442 43274 43546
intro 43547
imp 298 43416
all 43549
= 59 1601
imp 43551 89
all 43552
imp 43553 89
imp 43554 446
imp 446 43554
imp 43556 89
imp 43555 43557
imp 43558 89
imp 43550 43559
= 59 161
imp 43561 89
all 43562
imp 43563 89
imp 43564 527
imp 527 43564
imp 43566 89
imp 43565 43567
imp 43568 89
imp 1367 43569
all 43570
spec 1379 5 4850
spec 43571 17 43572
spec 43560 1 43573
mp 1383 43574 4850
mp 41676 4850 4850
intro 43576
intro 43577
mp 41679 43575 43578
intro 43579
dne 43580
subst 979 69 15553 15565 4850
mp 1330 43581 43582
intro 43583
mp 1384 4850 43584
= 1 378
refl 69
law 43587
subst 43586 69 15553 15565 43588
= 70 127
imp 43590 89
all 43591
imp 43592 89
= 70 163
imp 43594 89
all 43595
imp 43596 89
imp 43593 43597
spec 279 1 4850
spec 278 5 43599
spec 43598 17 43600
mp 298 43601 4850
subst 979 15553 69 43589 43602
intro 43603
mp 1385 43585 43604
intro 43605
intro 43606
gen 43607
gen 43608
gen 43609
mp 1392 43548 43610
intro 43611
= 59 163
imp 43613 89
all 43614
imp 43615 89
imp 446 1352
imp 298 43617
all 43618
imp 43619 89
imp 1348 43620
imp 43621 89
imp 43622 89
imp 97 43623
imp 43624 89
= 55 127
imp 43626 89
all 43627
imp 43628 89
imp 527 1352
imp 446 43630
all 43631
imp 43632 89
imp 43629 43633
imp 43634 89
imp 43635 89
imp 1348 43636
imp 43637 89
= 59 1180
imp 43639 89
all 43640
imp 43641 89
= 59 14106
imp 43643 89
all 43644
imp 43645 89
imp 43642 43646
imp 43564 43647
imp 43638 43648
= 55 142
imp 43650 89
all 43651
imp 43652 89
imp 398 1352
imp 527 43654
all 43655
imp 43656 89
imp 43653 43657
imp 43658 89
imp 43659 89
imp 43629 43660
imp 43661 89
= 59 8874
imp 43663 89
all 43664
imp 43665 89
imp 1325 43666
imp 1330 43667
imp 43662 43668
all 43669
imp 1306 527
imp 398 43671
all 43672
imp 43673 89
imp 1298 43674
imp 43675 89
imp 43676 89
imp 1302 43677
imp 43678 89
imp 1320 1330
imp 1325 43680
imp 43679 43681
all 43682
all 43683
spec 1337 1 4850
spec 1336 5 43685
spec 43684 51 43686
spec 43670 17 43687
spec 43649 1 43688
spec 1363 1 4850
spec 1362 5 43690
mp 1367 43691 4850
mp 43625 43689 43692
= 10954 70
spec 43614 17 4850
= 1 163
refl 70
law 43697
subst 43696 70 10954 11051 43698
mp 43694 43695 43699
intro 43700
mp 43616 43693 43701
mp 1371 43702 4850
subst 979 8874 17 11057 43703
intro 43704
mp 1372 4850 43705
= 70 142
imp 43707 89
all 43708
imp 43709 89
= 70 1084
imp 43711 89
all 43712
imp 43713 89
imp 43710 43714
spec 278 17 43599
spec 43715 5 43716
mp 446 43717 4850
intro 43718
mp 1373 43706 43719
intro 43720
intro 43721
gen 43722
gen 43723
gen 43724
mp 1380 43612 43725
intro 43726
spec 97 5 4850
mp 1348 4850 43728
mp 97 4850 36391
spec 1340 1 4850
spec 1339 51 43731
imp 527 1365
spec 43733 1 4850
mp 446 43734 4850
mp 298 43735 4850
mp 965 43732 43736
intro 43737
intro 43738
gen 43739
mp 1355 43730 43740
intro 43741
mp 1358 43729 43742
intro 43743
intro 43744
gen 43745
gen 43746
mp 1364 43727 43747
intro 43748
spec 92 5 4850
subst 1028 5 1 4850 43750
intro 43751
gen 43752
gen 43753
mp 1341 43749 43754
intro 43755
= 59 11262
imp 43757 89
all 43758
imp 43759 89
= 59 1598
imp 43761 89
all 43762
imp 43763 89
= 59 11264
imp 43765 89
all 43766
imp 43767 89
= 59 11182
imp 43769 89
all 43770
imp 43771 89
imp 43772 298
imp 43768 43773
all 43774
imp 43775 89
imp 43764 43776
imp 43777 89
imp 43778 89
imp 43760 43779
imp 43780 89
imp 43781 89
all 43782
= 59 11510
imp 43784 89
all 43785
imp 43786 89
imp 43787 999
all 43788
imp 43789 89
imp 298 43790
imp 43791 89
imp 43792 89
imp 43768 43793
imp 43794 89
imp 43795 89
all 43796
imp 43797 89
spec 1273 20911 4850
spec 43798 4132 43799
= 70 1601
imp 43801 89
all 43802
imp 43803 89
= 268 1598
imp 43805 89
all 43806
imp 43807 89
= 268 11262
imp 43809 89
all 43810
imp 43811 89
mp 43778 4850 4850
intro 43813
intro 43814
mp 43780 4850 43815
intro 43816
dne 43817
mp 43775 4850 4850
intro 43819
intro 43820
mp 43777 43818 43821
intro 43822
dne 43823
spec 43774 17 43824
= 1316 1316
spec 43810 394 4850
refl 1316
law 43828
mp 43826 43827 43829
intro 43830
mp 43812 43825 43831
= 1321 1321
spec 43806 142 4850
refl 1321
law 43835
mp 43833 43834 43836
intro 43837
mp 43808 43832 43838
= 268 15396
imp 43840 89
all 43841
imp 43842 89
= 70 15396
imp 43844 89
all 43845
imp 43846 89
imp 1028 1587
imp 1111 43848
= 1053 17
imp 43850 89
all 43851
imp 43852 89
imp 979 35889
imp 43853 43854
all 43855
spec 1278 17 4850
spec 43856 5 43857
spec 43849 1601 43858
= 268 11182
imp 43860 89
all 43861
imp 43862 89
= 268 11264
imp 43864 89
all 43865
imp 43866 89
= 59 20580
imp 43868 89
all 43869
imp 43870 89
imp 43871 446
imp 43787 43872
= 70 11182
imp 43874 89
all 43875
imp 43876 89
all 43873
imp 43878 89
imp 43877 43879
= 70 11264
imp 43881 89
all 43882
imp 43883 89
imp 43880 89
imp 43885 89
imp 43884 43886
mp 43885 4850 4850
intro 43888
intro 43889
mp 43887 4850 43890
intro 43891
dne 43892
mp 43878 4850 4850
intro 43894
intro 43895
mp 43880 43893 43896
intro 43897
dne 43898
spec 43873 17 43899
mp 43867 43900 4850
mp 43863 43901 4850
mp 272 43859 43902
= 59 26952
imp 43904 89
all 43905
imp 43906 89
* 8811 1
= 43908 1051
imp 43909 89
all 43910
imp 43911 89
imp 979 43912
= 15626 1599
imp 43914 89
all 43915
imp 43916 89
imp 979 43917
all 43918
spec 1287 127 4850
spec 43919 1 43920
spec 43913 142 43921
imp 1780 1306
imp 4380 43923
= 1053 542
imp 43925 89
all 43926
imp 43927 89
all 43924
imp 43929 89
imp 43928 43930
= 1053 549
imp 43932 89
all 43933
imp 43934 89
imp 43931 89
imp 43936 89
imp 43935 43937
mp 43936 4850 4850
intro 43939
intro 43940
mp 43938 4850 43941
intro 43942
dne 43943
mp 43929 4850 4850
intro 43945
intro 43946
mp 43931 43944 43947
intro 43948
dne 43949
spec 43924 1 43950
= 11146 11264
imp 43952 89
all 43953
imp 43954 89
imp 1233 89
imp 43912 979
imp 41126 43957
imp 1458 89
imp 43917 979
imp 43959 43960
all 43961
spec 1293 127 4850
spec 43962 1 43963
spec 43958 542 43964
mp 43956 43965 4850
= 1 1084
refl 268
law 43968
subst 43967 268 5 4850 43969
mp 43884 4850 4850
intro 43971
intro 43972
mp 43887 4850 43973
intro 43974
dne 43975
subst 43787 5 268 43970 43976
mp 43955 43966 43977
mp 1780 43951 43978
= 11146 11182
imp 43980 89
all 43981
imp 43982 89
spec 43958 394 43964
mp 43956 43984 4850
mp 43877 4850 4850
intro 43986
intro 43987
mp 43880 43893 43988
intro 43989
dne 43990
subst 43871 5 268 43970 43991
mp 43983 43985 43992
mp 1306 43979 43993
mp 398 43922 43994
subst 43907 268 5 4850 43995
mp 43847 43903 43996
mp 43843 4850 43997
intro 43998
gen 43999
mp 1027 43839 44000
intro 44001
dne 44002
mp 43804 4850 44003
intro 44004
gen 44005
mp 43783 43800 44006
intro 44007
dne 44008
mp 1330 4850 44009
intro 44010
= 1 1326
= 4072 0
spec 49 17 4850
subst 44013 0 5 36416 44014
refl 15553
law 44016
subst 44012 15553 0 44015 44017
spec 102 1 4850
subst 979 0 15553 44018 44019
mp 1330 4850 44020
intro 44021
mp 36397 44011 44022
intro 44023
dne 44024
intro 44025
intro 44026
intro 44027
gen 44028
gen 44029
gen 44030
gen 44031
gen 44032
mp 1338 43756 44033
intro 44034
spec 270 1 4850
imp 17352 89
all 44037
spec 213 127 4850
mp 43956 44039 4850
= 163 17
* 163 208
= 44042 235
* 127 208
= 10945 44044
= 161 127
imp 44045 44046
* 4303 208
= 44048 236
= 4303 5
imp 44049 44050
all 44051
spec 244 163 4850
spec 44052 17 44053
spec 44047 1 44054
* 161 1
= 44056 268
* 161 394
= 44058 1
* 1180 5
* 15215 17
= 44061 1
subst 44062 161 1321 10973 4850
* 5 1601
= 1 44061
* 1601 5
* 15396 17
= 44067 1
* 127 20911
* 142 1316
= 44070 1
* 4132 142
= 11117 11156
spec 15558 127 15559
spec 44073 142 44074
* 163 142
= 44058 10970
refl 44076
law 44078
subst 44077 163 4132 14113 44079
= 1 44058
* 142 70
= 44056 44082
spec 11268 5 11269
spec 44083 142 44084
subst 44081 44076 44069 44085 44079
subst 44071 44076 44072 44080 44086
subst 44071 44072 44064 44075 44087
* 127 1084
* 142 8811
= 44090 1086
spec 10971 5 10972
refl 44089
law 44093
subst 44091 1084 20911 44092 44094
* 15396 1
* 142 1053
= 44096 44097
spec 11268 142 11269
spec 44098 5 44099
subst 44068 44089 44069 44095 44100
subst 44068 44069 44064 44088 44101
= 44061 10954
spec 10971 127 10972
refl 44060
law 44105
subst 44103 1180 1601 44104 44106
subst 44062 44066 44064 44102 44107
subst 44065 44060 44064 44108 44106
subst 44059 44072 44064 44075 44080
subst 44059 44064 44060 44109 44110
subst 44059 44060 1321 44063 44111
subst 44057 142 208 4850 44112
mp 44043 44055 44113
mp 44041 4850 44114
intro 44115
gen 44116
mp 44038 44040 44117
intro 44118
dne 44119
mp 976 44036 44120
intro 44121
mp 272 4850 44122
intro 44123
gen 44124
mp 1283 4850 44125
intro 44126
dne 44127
intro 44128
intro 44129
gen 44130
gen 44131
gen 44132
mp 1294 44035 44133
intro 44134
* 1180 1
= 44136 161
imp 44137 89
all 44138
imp 44139 89
spec 44138 1 4850
= 44060 1
* 142 163
= 44143 1086
refl 15570
law 44145
subst 44144 70 5 4850 44146
* 1 1326
= 1 44143
= 44143 1
* 127 10954
* 142 4132
= 44152 1
* 1 378
* 5 1180
= 44155 59
refl 44154
law 44157
subst 44156 378 1326 15691 44158
* 4072 17
* 20911 1
* 5 1086
= 44161 44162
spec 85 127 10991
spec 44163 17 44164
* 268 17
* 1084 127
= 44167 4072
spec 14111 1 14112
refl 44166
law 44170
subst 44168 268 4072 44169 44171
= 1 44167
spec 11268 1 11269
spec 11148 17 44174
subst 44173 44166 44151 44175 44171
subst 44153 44166 44160 44172 44176
subst 44153 44160 44154 44165 44177
subst 44153 44154 44148 44159 44178
subst 44144 70 10954 11051 44146
subst 44150 44151 44148 44179 44180
subst 44149 15570 44148 44181 44146
= 44066 1
* 17 4072
= 44069 1
* 10954 127
spec 11133 127 11134
* 70 127
= 44076 10986
refl 44188
law 44190
subst 44189 70 10954 11051 44191
= 1 44076
spec 11145 127 11151
subst 44193 44188 44184 44194 44191
subst 44185 44188 44186 44192 44195
subst 44185 44186 44148 44187 44196
= 44089 268
refl 15556
law 44199
subst 44198 268 4072 44169 44200
* 1601 1
* 127 1086
= 44202 44203
spec 11149 127 11150
spec 44204 1 44205
subst 44183 15556 44184 44201 44206
subst 44183 44184 44148 44197 44207
= 44060 64
refl 1280
law 44210
subst 44209 378 1326 15691 44211
subst 44142 15555 44148 44208 44212
subst 44142 44148 15570 44182 44213
subst 44142 15570 163 44147 44214
mp 1281 44141 44215
intro 44216
mp 44140 4850 44217
intro 44218
gen 44219
mp 978 4850 44220
intro 44221
dne 44222
intro 44223
gen 44224
gen 44225
gen 44226
mp 1288 44135 44227
intro 44228
= 1053 127
imp 44230 89
all 44231
imp 44232 89
= 11147 17
spec 44231 59 4850
= 15412 1
* 8811 5
= 44237 1
= 44237 64
refl 11146
law 44240
subst 44239 1084 127 4850 44241
subst 44238 268 17 4850 44242
= 1 44237
= 43908 15414
spec 11008 5 11009
spec 44245 1 44246
subst 44244 11146 11147 44247 44241
subst 44236 11146 17 44243 44248
mp 44234 44235 44249
intro 44250
mp 44233 4850 44251
intro 44252
gen 44253
mp 271 4850 44254
intro 44255
dne 44256
mp 35883 4850 44257
intro 44258
gen 44259
mp 271 4850 44260
intro 44261
dne 44262
intro 44263
intro 44264
gen 44265
gen 44266
gen 44267
mp 1279 44229 44268
intro 44269
= 25 17
imp 44271 89
all 44272
imp 44273 89
imp 398 999
all 44275
imp 44276 89
imp 298 44277
imp 44278 89
imp 44279 89
imp 527 44280
imp 44281 89
imp 44282 89
all 44283
imp 44284 89
imp 42382 44285
imp 43069 1268
all 44287
spec 1271 5 4850
spec 44288 5 44289
spec 44286 1 44290
spec 107 5 4850
mp 44274 44291 44292
gen 44293
gen 44294
mp 1274 44270 44295
intro 44296
= 25 313
imp 44298 89
all 44299
imp 44300 89
imp 44301 1268
all 44302
all 44303
imp 1271 44304
all 44305
imp 35944 1268
all 44307
all 44308
ind 1271
imp 446 989
all 44311
imp 44312 89
imp 92 44313
imp 44314 89
imp 44315 89
imp 298 44316
imp 44317 89
spec 1266 1 4850
= 70 17
imp 44320 89
all 44321
imp 44322 89
imp 446 446
imp 298 44324
all 44325
imp 44326 89
imp 44323 44327
imp 44328 89
imp 44329 89
imp 979 44330
imp 44331 89
spec 987 5 4850
mp 35944 44333 4850
subst 940 5 0 44334 8807
spec 997 1 4850
subst 44332 0 5 44335 44336
mp 44318 44319 44337
intro 44338
intro 44339
gen 44340
gen 44341
mp 44309 44310 44342
imp 919 967
= 922 17
imp 44345 89
all 44346
imp 44347 89
imp 44348 89
imp 453 44349
imp 44350 89
imp 523 44351
imp 44352 89
imp 44344 44353
imp 44354 89
imp 44355 89
all 44356
spec 957 1 4850
spec 956 5 44358
imp 1259 89
all 44360
imp 44361 89
imp 1137 89
all 44363
imp 14707 1268
imp 39028 1268
all 44366
spec 44367 1 4850
spec 44365 17 44368
spec 281 127 27084
= 128 591
imp 44371 89
all 44372
imp 44373 89
spec 33610 313 33615
mp 44352 4850 4850
intro 44376
intro 44377
mp 44354 4850 44378
intro 44379
dne 44380
mp 523 44381 15164
mp 453 4850 4850
intro 44383
intro 44384
mp 44350 44382 44385
intro 44386
dne 44387
mp 453 44375 44388
mp 44374 44389 4850
mp 33850 44370 44390
mp 393 44369 44391
imp 1306 1121
all 44393
imp 44394 89
imp 527 44395
imp 44396 89
imp 44397 89
imp 398 44398
imp 44399 89
imp 44400 89
all 44401
imp 44402 89
spec 44401 1 4850
imp 1412 2899
+ 1053 127
= 44406 142
imp 44407 89
all 44408
imp 44409 89
imp 44410 89
imp 1179 44411
imp 44412 89
imp 1419 44413
imp 44414 89
imp 44405 44415
imp 44416 89
imp 1306 298
imp 527 44418
all 44419
imp 44420 89
imp 398 44421
imp 44422 89
imp 44423 89
imp 446 44424
imp 44425 89
imp 44426 44400
imp 44417 44427
imp 1458 15085
= 43054 394
imp 44430 89
all 44431
imp 44432 89
imp 44433 89
imp 713 44434
imp 44435 89
imp 1464 44436
imp 44437 89
imp 44429 44438
imp 44439 89
imp 1780 298
imp 446 44441
all 44442
imp 44443 89
imp 1306 44444
imp 44445 89
imp 44446 89
imp 298 44447
imp 44448 89
imp 1780 44418
all 44450
imp 44451 89
imp 398 44452
imp 44453 89
imp 44454 89
imp 1306 44455
imp 44456 89
imp 44449 44457
imp 44440 44458
all 44459
imp 788 1234
= 14730 127
imp 44462 89
all 44463
imp 44464 89
imp 44465 89
imp 2382 44466
imp 44467 89
imp 795 44468
imp 44469 89
imp 44461 44470
imp 44471 89
imp 4380 298
imp 446 44473
all 44474
imp 44475 89
imp 1780 44476
imp 44477 89
imp 44478 89
imp 298 44479
imp 44480 89
imp 4380 1008
all 44482
imp 44483 89
imp 446 44484
imp 44485 89
imp 44486 89
imp 1780 44487
imp 44488 89
imp 44481 44489
imp 44472 44490
all 44491
all 44492
spec 1264 127 4850
spec 44493 17 44494
spec 44460 5 44495
spec 44428 1 44496
mp 1251 44497 4850
mp 1137 44498 4850
mp 1259 44404 44499
intro 44500
mp 44403 4850 44501
intro 44502
gen 44503
mp 44364 44392 44504
intro 44505
dne 44506
mp 44362 4850 44507
intro 44508
gen 44509
mp 44357 44359 44510
intro 44511
dne 44512
mp 1268 4850 44513
intro 44514
subst 44332 0 5 36416 44336
mp 44318 44319 44516
intro 44517
mp 1268 4850 44518
intro 44519
mp 36397 44515 44520
intro 44521
dne 44522
intro 44523
gen 44524
gen 44525
intro 44526
gen 44527
mp 44306 44343 44528
mp 1272 44297 44529
intro 44530
imp 398 44418
all 44532
imp 44533 89
imp 398 44534
imp 44535 89
imp 44536 89
imp 527 44537
imp 44538 89
imp 44539 44400
imp 1306 999
all 44541
imp 44542 89
imp 298 44543
imp 44544 89
imp 44545 89
imp 398 44546
imp 44547 89
imp 446 44418
all 44549
imp 44550 89
imp 398 44551
imp 44552 89
imp 44553 89
imp 298 44554
imp 44555 89
imp 44548 44556
all 44557
spec 1019 17 4850
spec 44558 127 44559
spec 44540 1 44560
= 1062 42234
imp 44562 89
all 44563
imp 44564 89
imp 44565 89
all 44566
imp 44567 89
= 15424 41151
imp 44569 89
all 44570
imp 44571 89
imp 44572 89
all 44573
imp 44574 89
imp 44426 44539
imp 44575 44576
= 41243 15339
imp 44578 89
all 44579
imp 44580 89
imp 44581 89
all 44582
imp 44583 89
imp 398 44441
all 44585
imp 44586 89
imp 1306 44587
imp 44588 89
imp 44589 89
imp 527 44590
imp 44591 89
imp 44592 44449
imp 44584 44593
all 44594
+ 142 4857
= 44596 4859
imp 44597 89
all 44598
imp 44599 89
imp 44600 89
all 44601
imp 44602 89
imp 527 44473
all 44604
imp 44605 89
imp 1780 44606
imp 44607 89
imp 44608 89
imp 446 44609
imp 44610 89
imp 44611 44481
imp 44603 44612
all 44613
all 44614
spec 1142 127 4850
spec 44615 5 44616
spec 44595 17 44617
spec 44577 1 44618
imp 1412 920
= 1420 142
imp 44621 89
all 44622
imp 44623 89
imp 44624 89
imp 1189 44625
imp 44626 89
imp 1419 44627
imp 44628 89
imp 44620 44629
imp 44630 89
= 41267 41151
imp 44632 89
all 44633
imp 44634 89
imp 44635 89
all 44636
imp 44637 89
imp 44631 44638
spec 41336 127 41337
spec 44639 5 44640
mp 1251 44641 4850
mp 44568 44619 44642
mp 1137 44643 4850
mp 1129 44561 44644
intro 44645
intro 44646
gen 44647
gen 44648
gen 44649
gen 44650
mp 1265 44531 44651
intro 44652
imp 919 206
+ 163 1
= 44655 142
imp 44656 89
imp 1148 44657
imp 44658 89
imp 44659 89
all 44660
imp 44661 89
imp 523 44662
imp 44663 89
imp 44654 44664
imp 44665 89
imp 44666 89
all 44667
= 905 394
imp 44669 89
imp 453 44670
imp 44671 89
imp 44672 89
all 44673
imp 44674 89
imp 255 44675
imp 44676 89
imp 1166 44677
imp 44678 89
imp 44679 89
all 44680
imp 44681 89
spec 1174 17 4850
spec 44682 5 44683
+ 394 1086
= 1085 44685
imp 44686 89
all 44687
imp 44688 89
imp 44689 89
all 44690
imp 44691 89
spec 44690 1 4850
+ 127 39813
= 41570 44694
spec 1223 0 4850
= 1039 1
+ 163 17
= 44698 1
* 127 0
+ 142 44700
= 1 44701
= 44701 1
= 44701 143
mul0 17
law 44705
refl 44694
law 44707
subst 44704 39813 0 44706 44708
subst 44703 22789 127 22795 44709
subst 44702 44694 127 44710 44708
imp 1233 939
= 162 394
imp 44713 89
imp 1189 44714
imp 44715 89
imp 44716 89
all 44717
imp 44718 89
imp 389 44719
imp 44720 89
imp 44712 44721
imp 44722 89
imp 1233 1447
+ 1086 5
= 44725 394
imp 44726 89
all 44727
imp 44728 89
imp 44729 89
imp 1148 44730
imp 44731 89
imp 389 44732
imp 44733 89
imp 44724 44734
imp 44735 89
imp 44736 44656
imp 44723 44737
imp 1412 939
+ 8811 1
= 44740 542
imp 44741 89
imp 1468 44742
imp 44743 89
imp 44744 89
all 44745
imp 44746 89
imp 1419 44747
imp 44748 89
imp 44739 44749
imp 44750 89
imp 1412 1397
= 1420 542
imp 44753 89
all 44754
imp 44755 89
imp 44756 89
imp 1189 44757
imp 44758 89
imp 1419 44759
imp 44760 89
imp 44752 44761
imp 44762 89
imp 44763 1191
imp 44751 44764
all 44765
= 1149 549
imp 44767 89
imp 1148 44768
imp 44769 89
imp 44770 89
all 44771
imp 44772 89
imp 523 44773
imp 44774 89
imp 1144 44775
imp 44776 89
imp 919 1781
= 922 549
imp 44779 89
all 44780
imp 44781 89
imp 44782 89
imp 453 44783
imp 44784 89
imp 523 44785
imp 44786 89
imp 44778 44787
imp 44788 89
= 905 542
imp 44789 44790
imp 44777 44791
all 44792
all 44793
spec 1219 127 4850
spec 44794 17 44795
spec 44766 1 44796
spec 44738 5 44797
mp 44666 44798 4850
mp 4332 44799 4850
subst 44699 127 44694 44711 44800
+ 10954 5
= 1 44698
= 44698 42
refl 942
law 44805
subst 44804 70 10954 11051 44806
subst 44803 942 44802 44807 44806
+ 5 10954
spec 14159 10954 14160
= 1039 25
refl 41570
law 44812
subst 44811 70 10954 11051 44813
subst 44697 44809 44802 44810 44814
subst 44697 44802 942 44808 44815
subst 44697 942 44694 44801 44816
mp 44695 44696 44817
intro 44818
mp 1225 44693 44819
intro 44820
mp 44692 4850 44821
intro 44822
gen 44823
mp 44668 44684 44824
intro 44825
dne 44826
intro 44827
gen 44828
gen 44829
gen 44830
mp 1232 44653 44831
intro 44832
imp 1233 919
+ 1180 1
= 44835 394
imp 44836 89
imp 1189 44837
imp 44838 89
imp 44839 89
all 44840
imp 44841 89
imp 389 44842
imp 44843 89
imp 44834 44844
imp 44845 89
imp 44736 1153
imp 44846 44847
imp 389 44848
imp 44763 1194
imp 44751 44850
imp 1419 44851
all 44852
imp 44790 89
imp 453 44854
imp 44855 89
imp 44789 44856
imp 44777 44857
imp 523 44858
all 44859
all 44860
spec 1213 127 4850
spec 44861 17 44862
spec 44853 5 44863
spec 44849 1 44864
mp 523 44865 15164
mp 1160 44866 4850
mp 933 44867 4850
mp 906 4850 4850
intro 44869
intro 44870
mp 908 44868 44871
intro 44872
dne 44873
mp 906 4850 44874
intro 44875
= 475 1
= 475 13
= 378 1
= 378 10954
subst 44880 17 0 4850 43588
subst 44879 1659 0 41522 44881
refl 905
law 44883
subst 44878 69 0 44882 44884
subst 44877 2 1 40769 44885
subst 44877 1 127 15175 44886
mp 906 4850 44887
intro 44888
mp 1289 44876 44889
intro 44890
dne 44891
intro 44892
intro 44893
gen 44894
gen 44895
gen 44896
gen 44897
mp 1220 44833 44898
intro 44899
mp 1157 4850 4850
intro 44901
intro 44902
mp 1159 4850 44903
intro 44904
dne 44905
mp 523 44906 4850
= 475 142
imp 44908 89
imp 1239 44909
imp 44910 89
+ 15215 1
= 44912 542
imp 44913 89
imp 1468 44914
imp 44915 89
imp 1234 89
imp 17310 44917
+ 1180 5
= 44919 394
imp 44920 89
imp 541 44921
imp 44922 89
+ 15215 17
= 44924 542
imp 44925 89
imp 1905 44926
imp 44927 89
imp 14968 15008
imp 44928 44929
+ 25545 127
= 44931 549
imp 44932 89
imp 2758 44933
imp 44934 89
imp 32561 33259
imp 44936 89
imp 14988 44937
imp 44935 44938
all 44939
+ 25547 17
= 44941 720
imp 44942 89
imp 2828 44943
imp 44944 89
imp 39035 1197
imp 44946 89
imp 15005 44947
imp 44945 44948
all 44949
all 44950
spec 15028 127 15044
spec 44951 5 44952
spec 44940 1 44953
spec 44930 17 44954
mp 44923 44955 4850
mp 14943 44956 4850
mp 1234 4850 4850
intro 44958
intro 44959
mp 44918 44957 44960
intro 44961
dne 44962
subst 44916 5 17 44963 4850
intro 44964
mp 14943 44965 15060
mp 1185 4850 44966
intro 44967
gen 44968
mp 14936 4850 44969
intro 44970
dne 44971
intro 44972
mp 14937 44973 15074
intro 44974
mp 1239 44975 15082
intro 44976
mp 389 15095 4850
mp 14940 44977 44978
intro 44979
mp 1150 4850 4850
intro 44981
intro 44982
mp 1152 4850 44983
intro 44984
dne 44985
mp 1150 44980 44986
intro 44987
mp 1148 4850 4850
intro 44989
intro 44990
mp 1152 4850 44991
intro 44992
dne 44993
mp 1148 44988 44994
intro 44995
mp 1153 44996 4850
mp 44911 4850 44997
intro 44998
gen 44999
mp 1155 44907 45000
intro 45001
dne 45002
intro 45003
intro 45004
intro 45005
gen 45006
gen 45007
gen 45008
gen 45009
mp 1214 44900 45010
intro 45011
= 394 208
imp 45013 89
all 45014
spec 367 142 4850
= 246 591
imp 45017 89
all 45018
imp 45019 89
imp 1487 259
imp 45020 45021
spec 33584 183 33585
spec 45022 142 45023
spec 33588 17 33589
mp 15157 45025 15159
mp 33579 45024 45026
intro 15058
intro 45028
mp 1184 4850 45029
intro 45030
dne 45031
mp 1179 45027 45032
mp 1419 45016 45033
= 142 17
imp 1195 89
imp 45035 45036
imp 45037 89
* 208 142
+ 45039 127
= 45040 542
imp 45041 89
imp 32667 45042
imp 45043 89
* 208 17
+ 45045 5
= 45046 542
imp 45047 89
imp 188 45048
imp 45049 89
imp 1875 14989
imp 22929 45051
spec 229 142 4850
spec 45052 17 45053
* 6 127
+ 45055 17
= 45056 549
+ 58 142
= 45058 549
imp 45059 393
imp 45057 45060
imp 33197 45061
+ 2010 127
= 45063 720
+ 2410 394
= 45065 720
imp 45066 219
imp 45064 45067
imp 33227 45068
all 45069
= 820 591
imp 45071 89
all 45072
imp 45073 89
+ 8930 142
= 45075 753
= 617 753
imp 45077 219
imp 45076 45078
imp 45074 45079
all 45080
all 45081
= 599 2190
= 602 2190
imp 45084 219
imp 45083 45085
imp 597 45086
all 45087
all 45088
all 45089
= 599 2548
= 602 2548
imp 45092 219
imp 45091 45093
imp 597 45094
all 45095
all 45096
all 45097
all 45098
spec 611 542 4850
spec 45099 1 45100
spec 45090 5 45101
spec 45082 127 45102
spec 45070 17 45103
spec 45062 142 45104
mp 188 45105 4850
mp 45047 45106 4850
mp 45041 45107 4850
mp 2621 45054 45108
= 820 183
imp 45110 89
all 45111
imp 45112 89
+ 34695 142
= 45114 549
+ 58 17
= 45116 549
imp 45117 1875
imp 45115 45118
imp 45113 45119
= 1878 313
imp 45121 89
all 45122
imp 45123 89
+ 2010 394
= 45125 720
+ 2410 127
= 45127 720
imp 45128 219
imp 45126 45129
imp 45124 45130
all 45131
= 874 591
imp 45133 89
all 45134
imp 45135 89
+ 8930 542
= 45137 753
imp 45138 45078
imp 45136 45139
all 45140
all 45141
spec 45090 127 45101
spec 45142 5 45143
spec 45132 142 45144
spec 45120 17 45145
mp 32667 45146 4850
mp 45041 45147 4850
mp 45047 45148 4850
mp 31518 45109 45149
mp 45035 4850 45150
+ 45039 5
= 45040 45152
= 14102 42
imp 45154 45035
= 15588 13
imp 45156 32561
all 45157
spec 46 127 4850
spec 45158 5 45159
spec 45155 45039 45160
= 45114 1
= 45056 45116
subst 1397 142 17 45150 8793
refl 45046
law 45165
subst 45163 17 142 45164 45166
= 1 45056
subst 45168 45046 542 4850 45166
subst 19883 45046 45152 45167 45169
subst 45162 542 45152 45170 4850
mp 45153 45161 45171
mp 1195 45151 45172
intro 45173
intro 45174
mp 45047 4850 4850
intro 45176
intro 45177
mp 45049 4850 45178
intro 45179
dne 45180
mp 45047 45175 45181
intro 45182
mp 188 4850 4850
intro 45184
intro 45185
mp 45049 4850 45186
intro 45187
dne 45188
mp 188 45183 45189
intro 45190
+ 4072 17
= 45192 549
imp 45193 89
imp 2886 45194
imp 45195 89
subst 45196 394 208 4850 4850
mp 45050 45191 45197
intro 45198
mp 45041 4850 4850
intro 45200
intro 45201
mp 45043 4850 45202
intro 45203
dne 45204
mp 45041 45199 45205
intro 45206
mp 32667 4850 4850
intro 45208
intro 45209
mp 45043 4850 45210
intro 45211
dne 45212
mp 32667 45207 45213
intro 45214
+ 10970 142
= 45216 549
imp 45217 89
imp 824 45218
imp 45219 89
subst 45220 394 208 4850 4850
mp 45044 45215 45221
mp 45038 4850 45222
intro 45223
gen 45224
mp 45015 45034 45225
intro 45226
dne 45227
intro 45228
intro 45229
gen 45230
gen 45231
gen 45232
gen 45233
gen 45234
gen 45235
mp 1207 45012 45236
intro 45237
= 905 142
imp 45239 89
imp 453 45240
imp 45241 89
imp 45242 89
all 45243
imp 45244 89
imp 45245 89
all 45246
imp 45247 89
imp 259 45248
spec 917 5 4850
spec 45249 1 45250
mp 206 4850 43220
intro 45252
mp 15103 43137 45253
mp 259 45251 45254
imp 44668 89
imp 1233 206
imp 1194 89
all 45258
imp 45259 89
imp 389 45260
imp 45261 89
imp 45257 45262
imp 45263 89
imp 45264 89
all 45265
imp 45266 89
spec 45265 5 4850
imp 1153 44846
imp 1194 44751
all 45270
imp 44856 44777
all 45272
all 45273
spec 1164 127 4850
spec 45274 17 45275
spec 45271 5 45276
spec 45269 1 45277
mp 909 45278 4850
mp 1160 45268 45279
intro 45280
mp 45267 4850 45281
intro 45282
gen 45283
mp 911 4850 45284
intro 45285
dne 45286
mp 45256 4850 45287
intro 45288
gen 45289
mp 914 45255 45290
intro 45291
dne 45292
mp 1173 4850 45293
intro 45294
= 0 0
imp 206 45296
+ 40752 1
= 45298 17
imp 45299 89
imp 409 45300
imp 45301 89
imp 45302 89
all 45303
imp 45304 89
imp 259 45305
imp 45306 89
imp 45297 45307
imp 45308 89
spec 1171 0 4850
intro 15111
mp 45297 4850 45311
spec 43396 1 43397
mp 259 45313 4850
mp 15102 45314 36435
intro 45315
dne 45316
intro 45317
mp 45306 45312 45318
intro 45319
mp 45309 45310 45320
intro 45321
mp 1173 4850 45322
intro 45323
mp 207 45295 45324
intro 45325
dne 45326
gen 45327
gen 45328
mp 1175 45238 45329
intro 45330
spec 43396 17 43397
imp 201 259
imp 33575 45333
spec 33584 208 33585
spec 45334 17 45335
spec 33588 1 33589
mp 112 45337 37606
mp 250 45336 45338
mp 908 4850 44385
intro 45340
dne 45341
mp 453 45339 45342
mp 523 45332 45343
subst 920 17 0 4850 9049
mp 15152 45344 45345
intro 45346
dne 45347
intro 45348
mp 1144 4850 45349
spec 1154 1 4850
mp 909 45351 4850
intro 45352
intro 45353
mp 1157 45350 45354
intro 45355
intro 45356
gen 45357
gen 45358
gen 45359
gen 45360
mp 1165 45331 45361
intro 45362
+ 127 69
= 45364 1764
imp 45365 89
all 45366
imp 45367 89
imp 45368 89
all 45369
imp 45370 89
spec 1049 1 4850
spec 1048 5 45372
= 41706 1764
imp 45374 89
all 45375
imp 45376 89
imp 45377 89
all 45378
imp 45379 89
= 45364 1617
imp 45381 89
all 45382
imp 45383 89
imp 45384 89
all 45385
imp 45386 89
+ 142 163
= 45388 41722
imp 45389 89
all 45390
imp 45391 89
imp 45392 89
all 45393
imp 45394 89
= 45388 1649
imp 45396 89
all 45397
imp 45398 89
imp 45399 89
all 45400
imp 45401 89
imp 41721 45402
imp 45395 45403
+ 394 1084
= 45405 1096
imp 45406 89
all 45407
imp 45408 89
imp 45409 89
all 45410
imp 45411 89
= 45405 1087
imp 45413 89
all 45414
imp 45415 89
imp 45416 89
all 45417
imp 45418 89
imp 1094 45419
imp 45412 45420
all 45421
spec 1082 1 4850
spec 1081 5 45423
spec 45422 17 45424
spec 45404 0 45425
+ 127 70
= 41706 45427
imp 45428 89
all 45429
imp 45430 89
imp 45431 89
all 45432
imp 45433 89
spec 41730 5 41732
= 70 394
imp 45436 89
all 45437
imp 45438 89
imp 41150 41721
imp 45439 45440
= 268 542
imp 45442 89
all 45443
imp 45444 89
imp 41282 1094
imp 45445 45446
all 45447
spec 1116 1 4850
spec 1115 127 45449
spec 45448 17 45450
spec 45441 5 45451
mp 1126 4850 4850
intro 45453
intro 45454
mp 1128 4850 45455
intro 45456
dne 45457
mp 527 4850 4850
intro 45459
intro 45460
mp 1125 45458 45461
intro 45462
dne 45463
mp 527 45452 45464
mp 1061 45465 4850
mp 45434 45435 45466
mp 45387 45426 45467
spec 1119 1 4850
spec 1118 17 45469
mp 446 4850 4850
intro 45471
intro 45472
mp 1128 4850 45473
intro 45474
dne 45475
mp 446 45470 45476
mp 45380 45468 45477
mp 45371 45373 45478
mp 298 4850 45479
mp 527 4850 45464
imp 1306 446
imp 398 45482
all 45483
imp 45484 89
imp 45439 45485
imp 45486 89
imp 45487 89
imp 43710 45488
mp 45487 4850 4850
intro 45490
intro 45491
mp 45489 4850 45492
intro 45493
dne 45494
mp 45484 4850 4850
intro 45496
intro 45497
mp 45486 45495 45498
intro 45499
dne 45500
spec 45483 1 45501
= 1616 1764
imp 45503 89
all 45504
imp 45505 89
imp 45506 89
all 45507
imp 45508 89
spec 1048 127 45372
= 41959 1649
imp 45511 89
all 45512
imp 45513 89
imp 45514 89
all 45515
imp 45516 89
imp 41721 45517
imp 41966 45518
= 41971 1096
imp 45520 89
all 45521
imp 45522 89
imp 45523 89
all 45524
imp 45525 89
= 41971 1087
imp 45527 89
all 45528
imp 45529 89
imp 45530 89
all 45531
imp 45532 89
imp 1094 45533
imp 45526 45534
all 45535
spec 1081 127 45423
spec 45536 17 45537
spec 45519 0 45538
= 70 542
imp 45540 89
all 45541
imp 45542 89
imp 41250 41721
imp 45543 45544
= 268 549
imp 45546 89
all 45547
imp 45548 89
imp 13878 1094
imp 45549 45550
all 45551
spec 1115 142 45449
spec 45552 17 45553
spec 45545 127 45554
mp 398 45555 4850
imp 41173 41207
spec 41291 127 41292
spec 45557 17 45558
mp 1710 45559 4850
mp 44575 45556 45560
mp 41713 41733 45561
mp 1624 45539 45562
mp 446 45470 4850
mp 45380 45563 45564
mp 45509 45510 45565
mp 527 45502 45566
mp 398 45567 4850
intro 45568
intro 45569
gen 45570
mp 1131 45481 45571
intro 45572
mp 1134 45480 45573
intro 45574
intro 45575
intro 45576
gen 45577
gen 45578
gen 45579
gen 45580
mp 1143 45363 45581
intro 45582
= 1085 42455
imp 45584 89
all 45585
imp 45586 89
imp 45587 89
all 45588
imp 45589 89
+ 17 44700
= 45591 1040
imp 45592 89
all 45593
imp 45594 89
spec 45588 0 4850
= 41569 1764
spec 45593 1 4850
= 45591 1
= 163 1
+ 0 163
= 1 45601
= 45601 1
+ 0 10954
spec 3 10954 4850
= 45601 2
refl 1764
law 45607
subst 45606 70 10954 11051 45608
subst 45603 45604 10954 45605 45609
subst 45602 1764 10954 45610 45608
subst 45600 10954 1764 45611 11051
subst 43696 70 5 4850 43698
subst 1196 70 1764 45612 45613
= 45591 25
refl 41569
law 45616
subst 45615 39813 0 44706 45617
subst 45599 11083 5 14169 45618
subst 45599 5 1764 45614 45619
mp 45597 45598 45620
intro 45621
mp 45595 45596 45622
intro 45623
mp 45590 4850 45624
intro 45625
gen 45626
mp 978 4850 45627
intro 45628
dne 45629
intro 45630
gen 45631
gen 45632
mp 1120 45583 45633
intro 45634
= 41243 41472
imp 45636 89
all 45637
imp 45638 89
imp 45639 89
all 45640
imp 45641 89
+ 542 4857
+ 394 1858
= 45643 45644
imp 45645 89
all 45646
imp 45647 89
imp 45648 89
all 45649
imp 45650 89
* 549 378
+ 394 45652
= 45653 41472
imp 45654 89
all 45655
imp 45656 89
spec 45649 69 4850
* 542 69
+ 142 45659
+ 127 15627
= 45660 45661
spec 45655 70 4850
= 45653 1
* 14019 5
+ 142 45665
* 14199 17
+ 394 45667
= 45668 1
+ 127 15626
* 14199 5
+ 142 45671
= 45672 1
* 1 14559
+ 45674 127
* 549 163
+ 142 45676
= 1 45677
= 45677 1
+ 127 45674
spec 14103 45674 14104
= 45677 143
= 45676 1
* 542 10954
* 549 4132
= 45685 1
* 1 14019
* 5 14199
= 45688 59
spec 5791 17 5792
refl 45687
law 45691
subst 45689 14019 14559 45690 45692
* 14512 17
spec 29351 17 29352
* 1469 17
* 13819 127
= 45697 4072
refl 45696
law 45699
subst 45698 1469 14512 29357 45700
= 1 45697
spec 15467 17 29362
subst 45702 45696 45684 45703 45700
subst 45686 45696 45694 45701 45704
subst 45686 45694 45687 45695 45705
subst 45686 45687 45674 45693 45706
= 45676 800
refl 15627
law 45709
subst 45708 70 10954 11051 45710
subst 45683 45684 45674 45707 45711
refl 45661
law 45713
subst 45682 15627 45674 45712 45714
subst 45679 45680 45675 45681 45715
subst 45678 45661 45675 45716 45714
= 45672 143
= 45671 1
* 14633 5
= 45720 1
* 17 14512
* 127 3810
= 45723 1
* 10954 542
spec 11133 542 11134
* 70 542
* 163 549
= 45728 5790
refl 45727
law 45730
subst 45729 70 10954 11051 45731
= 1 45728
spec 11145 542 11151
subst 45733 45727 45722 45734 45731
subst 45724 45727 45725 45732 45735
subst 45724 45725 45674 45726 45736
* 127 13819
= 45738 268
refl 15615
law 45740
subst 45739 1469 14512 29357 45741
* 127 800
= 15773 45743
spec 11149 542 11150
spec 45744 1 45745
subst 45721 15615 45722 45742 45746
subst 45721 45722 45674 45737 45747
= 45671 64
refl 15626
law 45750
subst 45749 14019 14559 45690 45751
subst 45719 15614 45674 45748 45752
refl 45670
law 45754
subst 45718 15626 45674 45753 45755
subst 45673 45680 45675 45681 45756
subst 45673 45675 45661 45717 45757
+ 142 64
= 15424 45759
= 1 14199
refl 14019
law 45762
subst 45761 14019 394 4850 45763
subst 45760 394 14019 45764 15526
subst 15521 45670 45661 45758 45765
subst 15586 1054 45661 45766 4850
+ 394 10954
= 45668 45768
refl 45666
law 45770
subst 45769 14019 394 4850 45771
subst 45669 1052 45661 45767 45772
* 5 14559
+ 45774 142
= 1 45668
+ 142 45774
spec 15589 45774 15590
= 45668 2617
= 45667 1
* 14559 5
* 14633 17
= 45782 1
* 17 3676
* 127 5396
= 45785 1
* 15553 542
spec 15557 542 15560
* 69 542
* 378 549
= 45790 5790
refl 45789
law 45792
subst 45791 69 15553 15565 45793
= 1 45790
spec 15571 542 15572
subst 45795 45789 45784 45796 45793
subst 45786 45789 45787 45794 45797
subst 45786 45787 45774 45788 45798
* 17 1599
* 127 11796
= 45801 268
refl 45800
law 45803
subst 45802 1599 3676 5793 45804
spec 45744 5 45745
subst 45783 45800 45784 45805 45806
subst 45783 45784 45774 45799 45807
= 45667 10954
refl 45665
law 45810
subst 45809 14019 14559 45690 45811
subst 45780 45781 45774 45808 45812
subst 45779 45665 45774 45813 45771
subst 45669 45777 45775 45778 45814
subst 45776 45666 45775 45815 45771
= 45653 2617
= 45652 1
* 542 15553
* 549 1326
= 45820 1
* 5 14019
* 17 14199
= 45823 70
refl 45822
law 45825
subst 45824 14019 14559 45690 45826
* 3676 17
spec 29406 17 29407
* 1599 17
* 11796 127
= 45831 4072
refl 45830
law 45833
subst 45832 1599 3676 5793 45834
= 1 45831
* 549 70
= 29109 45837
spec 11287 5 11288
spec 45838 17 45839
subst 45836 45830 45819 45840 45834
subst 45821 45830 45828 45835 45841
subst 45821 45828 45822 45829 45842
subst 45821 45822 45774 45827 45843
= 45652 800
refl 45659
law 45846
subst 45845 69 15553 15565 45847
subst 45818 45819 45774 45844 45848
refl 45660
law 45850
subst 45817 45659 45774 45849 45851
subst 45664 45777 45775 45778 45852
subst 45664 45775 45666 45816 45853
subst 45664 45666 45661 45773 45854
mp 45662 45663 45855
intro 45856
mp 45657 45658 45857
intro 45858
mp 45651 4850 45859
intro 45860
gen 45861
mp 1057 4850 45862
intro 45863
dne 45864
mp 45642 4850 45865
intro 45866
gen 45867
mp 1060 4850 45868
intro 45869
dne 45870
mp 41789 4850 45871
intro 45872
gen 45873
mp 1110 4850 45874
intro 45875
dne 45876
intro 45877
intro 45878
gen 45879
gen 45880
gen 45881
gen 45882
mp 1117 45635 45883
intro 45884
spec 44573 1 4850
= 1087 1085
spec 44563 5 4850
+ 142 8811
= 1 45889
refl 1085
law 45891
subst 45890 1085 1087 4850 45892
mp 45887 45888 45893
intro 45894
mp 44565 45886 45895
intro 45896
mp 44575 4850 45897
intro 45898
gen 45899
mp 1090 4850 45900
intro 45901
dne 45902
mp 44568 4850 45903
intro 45904
gen 45905
mp 1093 4850 45906
intro 45907
dne 45908
intro 45909
gen 45910
gen 45911
gen 45912
mp 1107 45885 45913
intro 45914
= 15301 45644
imp 45916 89
all 45917
imp 45918 89
imp 45919 89
all 45920
imp 45921 89
+ 720 4867
+ 542 854
= 45923 45924
imp 45925 89
all 45926
imp 45927 89
imp 45928 89
all 45929
imp 45930 89
* 720 148
+ 549 45932
= 45933 45644
imp 45934 89
all 45935
imp 45936 89
spec 45929 150 4850
* 549 150
+ 542 45939
* 549 25
+ 142 45941
= 45940 45942
spec 45935 25 4850
= 45933 1
+ 42678 13819
* 720 142
+ 549 45947
+ 45948 11916
= 45949 1
+ 394 11796
+ 45951 13819
+ 542 15013
+ 45953 11916
= 45954 1
+ 41243 11796
+ 542 11916
+ 45957 15013
= 45958 1
+ 41472 11796
+ 4858 15013
= 45961 1
+ 5396 142
+ 5790 45963
* 720 150
+ 394 45965
= 1 45966
= 45966 1
+ 5790 5396
+ 142 45969
+ 4042 5048
+ 394 45971
= 45972 1
+ 142 5396
+ 5790 45974
+ 394 5048
+ 4042 45976
+ 4042 1
= 45977 45978
spec 15589 5396 15590
refl 45975
law 45981
subst 45979 45974 45963 45980 45982
+ 394 45978
+ 4042 2617
= 45984 45985
spec 40044 5790 40045
spec 45986 5396 45987
subst 45973 45975 45964 45983 45988
= 45966 2617
= 45965 1
* 549 42
* 720 1568
= 45993 1
+ 800 11796
+ 4857 15013
= 45996 1
+ 5790 11796
+ 4042 15013
= 45999 45978
= 1858 20736
spec 66 549 4850
spec 46001 17 46002
refl 45998
law 46004
subst 46000 11796 5396 46003 46005
+ 1 15013
= 45996 46007
spec 46001 1 46002
refl 45995
law 46010
subst 46008 800 5790 46009 46011
subst 45997 45998 45969 46006 46012
* 753 8
+ 4867 854
= 46014 46015
all 46016
spec 74 549 4850
spec 46017 1 46018
spec 39983 17 46019
subst 45994 45995 45969 46013 46020
= 45965 1858
refl 45941
law 46023
subst 46022 25 42 40606 46024
subst 45991 45992 45969 46021 46025
refl 45942
law 46027
subst 45990 45941 45969 46026 46028
subst 45968 45970 45964 45989 46029
subst 45967 45942 45964 46030 46028
+ 5790 142
+ 46032 5396
+ 4042 394
+ 46034 5048
= 46035 1
+ 46034 1
= 46037 45985
+ 5071 5
+ 46039 1
+ 5071 8
= 46040 46041
all 46042
spec 23 5790 4850
spec 46043 142 46044
spec 46038 5396 46045
subst 46036 45975 45964 45983 46046
+ 46032 11796
+ 46034 15013
= 46049 46037
refl 46048
law 46051
subst 46050 11796 5396 46003 46052
= 45961 46007
= 4858 1
+ 142 5790
spec 15589 5790 15590
= 4858 2617
refl 41472
law 46059
subst 46058 800 5790 46009 46060
subst 46055 46056 46032 46057 46061
refl 45960
law 46063
subst 46054 41472 46032 46062 46064
subst 45962 46048 46033 46053 46065
subst 45962 46033 45964 46047 46066
subst 45962 45964 45942 46031 46067
= 45958 46007
refl 45956
law 46070
subst 46069 41243 41472 4850 46071
subst 45959 45960 45942 46068 46072
+ 5396 394
+ 3810 46074
= 1 45958
+ 3810 394
+ 46077 5396
* 17 720
+ 46079 542
+ 46080 5048
= 46081 1
+ 394 5396
+ 3810 46083
+ 542 5048
+ 46079 46085
+ 46079 1
= 46086 46087
spec 14503 5396 14504
refl 46084
law 46090
subst 46088 46083 46074 46089 46091
+ 46080 1
+ 46079 2770
= 46093 46094
* 127 753
+ 46096 5
+ 46097 1
+ 46096 8
= 46098 46099
all 46100
spec 23 3810 4850
spec 46101 394 46102
spec 46095 5396 46103
subst 46082 46084 46075 46092 46104
+ 46077 11796
+ 46080 15013
= 46107 46093
refl 46106
law 46109
subst 46108 11796 5396 46003 46110
= 45957 1
+ 394 3810
spec 14503 3810 14504
= 45957 2770
spec 46001 5 46002
refl 41243
law 46117
subst 46115 13819 3810 46116 46118
subst 46112 46113 46077 46114 46119
subst 46069 41243 46077 46120 46071
subst 45959 46106 46078 46111 46121
subst 45959 46078 46075 46105 46122
subst 46076 45956 46075 46123 46071
+ 46074 3810
+ 5048 542
+ 46126 46079
= 46127 1
+ 5396 46077
+ 5048 46087
+ 5048 1
+ 46079 46131
= 46130 46132
* 142 753
+ 46134 8
+ 46134 1
+ 5 46136
= 46135 46137
all 46138
spec 34 5396 4850
spec 46139 3810 46140
spec 46133 394 46141
+ 5396 46113
+ 542 46079
+ 5048 46144
= 46145 46131
refl 46143
law 46147
subst 46146 46113 46077 46114 46148
+ 46126 1
+ 5048 2770
= 46150 46151
+ 46134 5
+ 46153 1
= 46154 46135
all 46155
spec 23 5396 4850
spec 46156 394 46157
spec 46152 3810 46158
subst 46128 46143 46129 46149 46159
subst 46128 46129 46075 46142 46160
+ 46074 13819
+ 46126 11916
= 46163 46150
refl 46162
law 46165
subst 46164 13819 3810 46116 46166
+ 1 11916
= 45954 46168
= 45953 1
= 45953 2770
refl 45951
law 46172
subst 46171 11796 5396 46003 46173
subst 46170 46083 46074 46089 46174
refl 45952
law 46176
subst 46169 45951 46074 46175 46177
subst 45955 46162 46125 46167 46178
subst 45955 46125 46075 46161 46179
subst 45955 46075 45956 46124 46180
subst 45955 45956 45942 46073 46181
= 45949 46168
refl 45946
law 46184
subst 46183 42678 45951 4850 46185
subst 45950 45952 45942 46182 46186
+ 14633 542
+ 3810 46188
= 1 45949
+ 46188 3810
* 142 720
+ 46192 549
+ 46193 46079
= 46194 1
+ 3810 542
+ 14633 46196
+ 46192 46087
+ 46192 1
+ 46079 46199
= 46198 46200
* 394 753
+ 46202 8
+ 46202 1
+ 5 46204
= 46203 46205
all 46206
spec 34 14633 4850
spec 46207 3810 46208
spec 46201 542 46209
+ 542 3810
+ 14633 46211
+ 549 46079
+ 46192 46213
= 46214 46199
spec 39945 3810 39946
refl 46212
law 46217
subst 46215 46211 46196 46216 46218
+ 46193 1
+ 46192 2658
= 46220 46221
+ 46202 5
+ 46223 1
= 46224 46203
all 46225
spec 23 14633 4850
spec 46226 542 46227
spec 46222 3810 46228
subst 46195 46212 46197 46219 46229
subst 46195 46197 46189 46210 46230
+ 46188 13819
+ 46193 11916
= 46233 46220
refl 46232
law 46235
subst 46234 13819 3810 46116 46236
= 45948 1
+ 542 14633
spec 39945 14633 39946
= 45948 2658
spec 46001 127 46002
refl 42678
law 46243
subst 46241 14199 14633 46242 46244
subst 46238 46239 46188 46240 46245
subst 46183 42678 46188 46246 46185
subst 45950 46232 46191 46237 46247
subst 45950 46191 46189 46231 46248
subst 46190 45946 46189 46249 46185
+ 3810 14633
+ 542 46251
+ 46079 46192
+ 549 46253
= 46254 1
+ 3810 46239
+ 549 46192
+ 46079 46257
= 46258 46087
refl 46256
law 46260
subst 46259 46239 46188 46240 46261
+ 549 46087
+ 46079 2658
= 46263 46264
spec 39911 3810 39912
spec 46265 14633 46266
subst 46255 46256 46189 46262 46267
= 45933 2658
= 45932 1
* 549 1568
* 720 1520
= 46272 1
+ 13819 14199
+ 11916 45947
= 46275 1
+ 3810 14199
+ 46079 45947
= 46278 46087
refl 46277
law 46280
subst 46279 14199 14633 46242 46281
+ 1 45947
= 46275 46283
refl 46274
law 46285
subst 46284 13819 3810 46116 46286
subst 46276 46277 46251 46282 46287
* 720 25
+ 11916 1858
= 46289 46290
spec 46017 5 46018
spec 46291 127 46292
subst 46273 46274 46251 46288 46293
= 45932 1858
refl 45939
law 46296
subst 46295 150 1568 14324 46297
subst 46270 46271 46251 46294 46298
refl 45940
law 46300
subst 46269 45939 46251 46299 46301
subst 45945 46252 46189 46268 46302
subst 45945 46189 45946 46250 46303
subst 45945 45946 45942 46187 46304
mp 45943 45944 46305
intro 46306
mp 45937 45938 46307
intro 46308
mp 45931 4850 46309
intro 46310
gen 46311
mp 45638 4850 46312
intro 46313
dne 46314
mp 45922 4850 46315
intro 46316
gen 46317
mp 45641 4850 46318
intro 46319
dne 46320
mp 41479 4850 46321
intro 46322
gen 46323
mp 1057 4850 46324
intro 46325
dne 46326
mp 41471 4850 46327
intro 46328
gen 46329
mp 1060 4850 46330
intro 46331
dne 46332
intro 46333
intro 46334
gen 46335
gen 46336
gen 46337
gen 46338
mp 1083 45915 46339
intro 46340
+ 127 161
= 1086 46342
imp 46343 89
all 46344
imp 46345 89
= 1086 161
imp 46347 89
all 46348
imp 46349 89
= 1053 40987
imp 46351 89
all 46352
imp 46353 89
imp 46354 1410
imp 35889 46355
= 1469 18
imp 46357 89
all 46358
imp 46359 89
= 1469 17
imp 46361 89
all 46362
imp 46363 89
imp 46360 46364
imp 35895 46365
all 46366
spec 1037 127 4850
spec 46367 17 46368
spec 46356 163 46369
= 163 163
spec 46348 5 4850
refl 163
law 46373
mp 46371 46372 46374
intro 46375
mp 46350 46370 46376
= 268 1039
spec 46344 1 4850
= 1084 1
= 1 46342
refl 1039
law 46382
subst 46381 1039 1040 4850 46383
+ 0 1084
= 1 46385
= 46385 1
+ 0 4072
spec 3 4072 4850
= 46385 2
refl 1040
law 46391
subst 46390 268 4072 44169 46392
subst 46387 46388 4072 46389 46393
subst 46386 1040 4072 46394 46392
subst 46380 4072 1040 46395 44169
subst 46380 1040 1039 46384 46396
mp 46378 46379 46397
intro 46398
mp 46346 46377 46399
mp 1111 4850 46400
intro 46401
gen 46402
mp 1043 4850 46403
intro 46404
dne 46405
mp 272 4850 46406
intro 46407
gen 46408
mp 1046 4850 46409
intro 46410
dne 46411
intro 46412
gen 46413
gen 46414
mp 1050 46341 46415
intro 46416
= 268 14557
imp 46418 89
all 46419
imp 46420 89
= 1086 18
imp 46422 89
all 46423
imp 46424 89
imp 46425 1587
imp 35883 46426
= 1053 18
imp 46428 89
all 46429
imp 46430 89
imp 46431 35889
imp 43853 46432
all 46433
spec 1032 17 4850
spec 46434 1 46435
spec 46427 5 46436
mp 1028 46437 4850
subst 1587 8 13 43096 4850
mp 46421 46438 46439
intro 46440
intro 46441
gen 46442
gen 46443
gen 46444
mp 1038 46417 46445
intro 46446
= 1086 1541
imp 46448 89
all 46449
+ 40029 1
= 46451 142
imp 46452 89
all 46453
imp 46454 89
spec 102 142 4850
subst 35895 0 17 45345 46456
intro 46457
= 128 0
imp 46459 89
all 46460
imp 46461 89
spec 987 17 4850
+ 0 142
= 40984 46464
imp 46465 89
all 46466
imp 46467 89
+ 0 5
= 40988 46469
imp 46470 89
all 46471
imp 46472 89
imp 46473 27743
= 14336 18
imp 46475 89
all 46476
imp 46477 89
imp 46478 31084
all 46479
spec 181 17 4850
spec 46480 0 46481
spec 46474 127 46482
= 46451 46464
imp 46484 89
all 46485
imp 46486 89
= 40984 40029
imp 46488 89
all 46489
imp 46490 89
= 42348 40031
imp 46492 89
all 46493
imp 46494 89
+ 40031 1
= 46496 5
imp 46497 89
all 46498
imp 46499 89
imp 46500 42360
imp 46495 46501
+ 0 127
spec 42375 1541 42376
spec 46502 46503 46504
= 1522 1541
= 39882 1
imp 46507 42360
spec 125 1522 4850
spec 46508 1541 46509
= 1 40029
refl 1541
law 46512
subst 46511 1541 1522 41003 46513
mp 46506 46510 46514
mp 46491 46505 46515
= 143 46464
imp 46517 89
all 46518
imp 46519 89
= 46496 394
imp 46521 89
all 46522
imp 46523 89
imp 22919 46500
imp 46524 46525
+ 542 394
+ 46527 1
= 46528 17
imp 46529 89
all 46530
imp 46531 89
= 46528 5
imp 46533 89
all 46534
imp 46535 89
imp 123 46536
imp 46532 46537
all 46538
spec 140 1541 4850
spec 46539 127 46540
spec 46526 46503 46541
mp 46455 46542 4850
= 127 46503
imp 14969 22919
spec 125 127 4850
spec 46545 46503 46546
= 1 46464
spec 3 127 4850
refl 46503
law 46550
subst 46548 46503 127 46549 46551
mp 46544 46547 46552
mp 46520 46543 46553
mp 46487 46516 46554
mp 46468 46483 46555
mp 46462 46463 46556
mp 919 46458 46557
intro 46558
= 14964 142
imp 46560 89
all 46561
imp 46562 89
= 46451 1051
imp 46564 89
all 46565
imp 46566 89
= 46496 14019
imp 46568 89
all 46569
imp 46570 89
+ 14019 1
= 46572 5
imp 46573 89
all 46574
imp 46575 89
imp 46576 46500
imp 46571 46577
spec 46539 1086 46540
spec 46578 127 46579
= 1541 1086
= 40029 1
imp 46582 46500
spec 125 1541 4850
spec 46583 1086 46584
= 1 1051
refl 1086
law 46587
subst 46586 1086 1541 4850 46588
mp 46581 46585 46589
mp 46567 46580 46590
= 44740 142
imp 46592 89
all 46593
imp 46594 89
= 14964 8811
imp 46596 89
all 46597
imp 46598 89
= 46572 4650
imp 46600 89
all 46601
imp 46602 89
+ 4650 1
= 46604 5
imp 46605 89
all 46606
imp 46607 89
imp 46608 46576
imp 46603 46609
+ 14199 1
= 46611 17
imp 46612 89
all 46613
imp 46614 89
= 46611 5
imp 46616 89
all 46617
imp 46618 89
imp 123 46619
imp 46615 46620
all 46621
spec 140 1086 4850
spec 46622 1084 46623
spec 46610 127 46624
= 46572 1599
imp 46626 89
all 46627
imp 46628 89
imp 123 46629
imp 21361 46630
= 2658 549
imp 46632 89
all 46633
imp 46634 89
+ 11796 1
= 46636 13819
imp 46637 89
all 46638
imp 46639 89
imp 123 46640
imp 46635 46641
all 46642
+ 11916 1
= 46644 163
imp 46645 89
all 46646
imp 46647 89
imp 123 46648
imp 2834 46649
all 46650
all 46651
spec 172 142 4850
spec 46652 142 46653
spec 46643 1 46654
spec 46631 5 46655
mp 21357 46656 21450
imp 302 294
spec 221 5 4850
spec 46658 1 46659
mp 215 46660 4850
mp 219 46657 46661
mp 46599 46625 46662
= 1084 127
= 8811 1
imp 46665 46608
spec 125 1084 4850
spec 46666 127 46667
mp 46664 46668 4850
mp 46595 46663 46669
mp 46563 46591 46670
mp 46455 46559 46671
mp 44233 4850 46672
intro 46673
= 1469 142
imp 46675 89
all 46676
imp 46677 89
spec 46676 1 4850
= 42234 40029
= 41001 14102
= 1599 142
imp 46681 46682
+ 1 11796
= 46684 13
= 11796 5
imp 46685 46686
all 46687
spec 46 1053 4850
spec 46688 127 46689
spec 46683 142 46690
= 1702 1
+ 8811 1053
+ 4650 1599
= 46694 1
* 394 25
* 542 150
= 46697 1
= 46697 1469
refl 46696
law 46700
subst 46699 25 5 4850 46701
subst 46698 1051 40029 4850 46702
= 1 46697
* 542 128
+ 4650 1469
= 46705 46706
spec 14532 17 14533
spec 46707 1 46708
subst 46704 46696 46693 46709 46701
subst 46695 46696 40029 46703 46710
= 1702 41001
= 1 4650
refl 8811
law 46714
subst 46713 8811 142 4850 46715
refl 42234
law 46717
subst 46712 142 8811 46716 46718
subst 46692 46693 40029 46711 46719
mp 46680 46691 46720
mp 44230 46679 46721
intro 46722
mp 46678 4850 46723
intro 46724
gen 46725
mp 122 4850 46726
intro 46727
dne 46728
mp 44233 4850 46729
intro 46730
mp 215 46674 46731
intro 46732
dne 46733
mp 44233 4850 46734
intro 46735
gen 46736
mp 46450 4850 46737
intro 46738
dne 46739
mp 35883 4850 46740
intro 46741
gen 46742
mp 271 4850 46743
intro 46744
dne 46745
intro 46746
intro 46747
gen 46748
gen 46749
gen 46750
mp 1033 46447 46751
intro 46752
mp 1004 4850 4850
intro 46754
intro 46755
mp 1006 4850 46756
intro 46757
dne 46758
mp 298 4850 4850
intro 46760
intro 46761
mp 1003 46759 46762
intro 46763
dne 46764
mp 298 4850 46765
mp 1006 4850 45473
intro 46767
dne 46768
mp 446 4850 46769
imp 527 446
imp 398 46771
all 46772
imp 46773 89
imp 43593 46774
imp 46775 89
imp 46776 89
imp 43710 46777
mp 46776 4850 4850
intro 46779
intro 46780
mp 46778 4850 46781
intro 46782
dne 46783
mp 46773 4850 4850
intro 46785
intro 46786
mp 46775 46784 46787
intro 46788
dne 46789
spec 46772 1 46790
mp 527 46791 4850
mp 446 46792 4850
intro 46793
intro 46794
gen 46795
mp 1010 46770 46796
intro 46797
mp 1013 46766 46798
intro 46799
intro 46800
gen 46801
gen 46802
gen 46803
mp 1020 46753 46804
intro 46805
mp 102 4850 44019
spec 92 1 4850
mp 92 4850 46808
intro 20026
gen 46810
mp 991 46809 46811
intro 46812
mp 994 46807 46813
intro 46814
gen 46815
mp 998 46806 46816
intro 46817
spec 229 1 4850
spec 228 0 46819
mp 986 46820 4850
mp 112 46821 37606
intro 46822
gen 46823
mp 988 46818 46824
intro 46825
= 44655 17
imp 46827 89
all 46828
imp 46829 89
= 128 163
imp 46831 89
all 46832
imp 46833 89
= 143 161
imp 46835 89
all 46836
imp 46837 89
= 162 5
imp 46839 89
all 46840
imp 46841 89
imp 46842 665
imp 46838 46843
spec 33333 70 33334
spec 46844 5 46845
= 143 1084
imp 46847 89
all 46848
imp 46849 89
imp 259 46850
spec 289 17 4850
spec 46851 1 46852
mp 259 46853 45254
mp 46834 46846 46854
imp 45600 46842
spec 125 70 4850
spec 46856 5 46857
mp 976 46858 4850
mp 46830 46855 46859
intro 46860
= 163 268
subst 46862 1 0 4850 43698
subst 45600 39813 0 44706 46863
subst 1196 70 0 46864 45613
mp 939 4850 46865
intro 46866
mp 207 46861 46867
mp 132 4850 46868
intro 46869
gen 46870
mp 978 4850 46871
intro 46872
dne 46873
intro 46874
intro 46875
gen 46876
gen 46877
mp 983 46826 46878
intro 46879
= 246 959
imp 46881 89
all 46882
imp 46883 89
imp 964 259
imp 46884 46885
spec 33584 959 33585
spec 46886 1 46887
spec 117 51 4850
mp 46884 46888 46889
mp 964 46890 36375
intro 46891
gen 46892
mp 975 46880 46893
intro 46894
imp 933 89
all 46896
imp 46897 89
imp 44736 89
all 46899
imp 46900 89
spec 46899 1 4850
imp 1153 44736
imp 1194 44763
all 46904
imp 44856 44789
all 46906
all 46907
spec 937 127 4850
spec 46908 17 46909
spec 46905 5 46910
spec 46903 1 46911
mp 909 46912 4850
mp 933 46902 46913
intro 46914
mp 46901 4850 46915
intro 46916
gen 46917
mp 911 4850 46918
intro 46919
dne 46920
mp 46898 4850 46921
intro 46922
gen 46923
mp 914 45255 46924
intro 46925
dne 46926
mp 956 4850 46927
intro 46928
imp 206 29781
+ 59 17
= 46931 17
imp 46932 89
all 46933
imp 46934 89
imp 46935 89
imp 201 46936
imp 46937 89
imp 259 46938
imp 46939 89
imp 46930 46940
imp 46941 89
spec 954 5 4850
mp 46930 4850 29818
mp 46939 46944 45318
intro 46945
mp 46942 46943 46946
intro 46947
mp 956 4850 46948
intro 46949
mp 207 46929 46950
intro 46951
dne 46952
gen 46953
gen 46954
mp 958 46895 46955
intro 46956
mp 921 4850 45349
mp 453 4850 45342
spec 924 5 4850
mp 908 4850 44871
intro 46961
dne 46962
mp 906 46960 46963
intro 46964
mp 926 46959 46965
intro 46966
intro 46967
mp 930 46958 46968
intro 46969
intro 46970
gen 46971
gen 46972
gen 46973
gen 46974
mp 938 46957 46975
intro 46976
mp 259 33571 4850
imp 44662 89
all 46979
imp 46980 89
imp 44675 89
all 46982
imp 46983 89
+ 2410 5
= 46985 142
imp 46986 89
all 46987
imp 46988 89
imp 46989 89
imp 33479 46990
imp 46991 89
imp 46992 89
all 46993
spec 330 1 4850
spec 329 17 46995
+ 8930 1
= 46997 394
imp 46998 89
imp 33850 46999
imp 47000 89
imp 47001 89
all 47002
imp 47003 89
imp 47004 89
all 47005
imp 47006 89
+ 598 1
= 47008 542
imp 47009 89
imp 2512 47010
imp 47011 89
imp 47012 89
all 47013
imp 47014 89
imp 47015 89
all 47016
imp 47017 89
spec 47016 1 4850
imp 616 46987
imp 47020 89
spec 47002 5 4850
mp 616 4850 4850
mp 46986 47023 4850
intro 47024
mp 47021 47022 47025
intro 47026
mp 47004 47019 47027
intro 47028
mp 47018 4850 47029
intro 47030
gen 47031
mp 46988 4850 47032
intro 47033
dne 47034
intro 47035
mp 46989 4850 4850
intro 47037
intro 47038
mp 46991 4850 47039
intro 47040
dne 47041
mp 46989 47036 47042
intro 47043
mp 33479 4850 4850
intro 47045
intro 47046
mp 46991 4850 47047
intro 47048
dne 47049
mp 33479 47044 47050
intro 47051
mp 46992 47052 4850
mp 47007 4850 47053
intro 47054
gen 47055
mp 46994 46996 47056
intro 47057
dne 47058
subst 46984 208 5 10269 47059
mp 46981 4850 47060
intro 47061
gen 47062
mp 211 46978 47063
intro 47064
dne 47065
intro 47066
gen 47067
gen 47068
mp 918 46977 47069
intro 47070
imp 33479 839
all 47072
imp 2997 890
all 47074
all 47075
imp 47076 89
all 47077
imp 47078 89
imp 47079 89
all 47080
imp 47081 89
imp 47073 47082
imp 900 47083
all 47084
imp 2108 1501
all 47086
imp 2009 1894
all 47088
all 47089
imp 47090 89
all 47091
imp 47092 89
imp 47093 89
all 47094
imp 47095 89
imp 47087 47096
ind 900
imp 20274 836
imp 2009 47099
all 47100
all 47101
imp 47102 89
all 47103
imp 47104 89
spec 47094 0 4850
imp 20343 1498
imp 2009 47107
all 47108
all 47109
spec 47103 0 4850
mp 47110 47111 20459
intro 47112
mp 47105 47106 47113
intro 47114
intro 47115
mp 47097 47098 47116
imp 1893 89
all 47118
imp 47119 89
imp 317 47120
spec 47121 1 4850
mp 33479 47122 33776
intro 47123
gen 47124
mp 841 4850 47125
imp 2063 38555
all 47127
all 47128
imp 47129 89
all 47130
imp 47131 89
imp 47132 89
all 47133
imp 47134 89
imp 4104 4702
all 47136
all 47137
imp 47138 89
all 47139
imp 47140 89
imp 47141 89
all 47142
imp 47143 89
imp 889 89
all 47145
imp 47146 89
imp 33850 47147
spec 47148 17 4850
mp 33846 47149 33856
imp 355 38844
imp 15844 47151
all 47152
all 47153
imp 47154 89
all 47155
imp 47156 89
imp 47157 89
all 47158
imp 47159 89
= 8 2548
imp 47161 89
all 47162
imp 47163 89
imp 47164 818
imp 5261 4823
imp 47166 89
imp 47165 47167
imp 47168 89
imp 47169 89
imp 15937 47170
imp 47171 89
imp 47172 89
all 47173
imp 47174 89
imp 355 47175
imp 15922 47176
all 47177
all 47178
imp 47179 89
all 47180
imp 47181 89
imp 47182 89
all 47183
imp 47184 89
= 8 3263
imp 47186 89
all 47187
imp 47188 89
imp 47189 818
imp 16033 38898
imp 47191 89
imp 47190 47192
imp 47193 89
imp 47194 89
imp 16029 47195
imp 47196 89
imp 47197 89
all 47198
imp 47199 89
imp 355 47200
imp 8505 47201
all 47202
all 47203
imp 47204 89
all 47205
imp 47206 89
imp 47207 89
all 47208
imp 47209 89
imp 17344 47175
imp 15922 47211
all 47212
all 47213
imp 47214 89
all 47215
imp 47216 89
spec 47208 5 4850
spec 47215 1 4850
imp 19522 47170
imp 47220 89
imp 47221 89
all 47222
imp 47223 89
imp 1968 47224
imp 4713 47225
imp 762 47200
imp 4431 47227
all 47228
spec 47229 5 4850
spec 47226 1 47230
mp 3075 47231 4850
mp 558 47232 34090
intro 47233
mp 3075 47234 19719
mp 38844 4850 47235
intro 47236
imp 47164 2622
= 14369 3263
imp 5261 47239
imp 47240 89
imp 47238 47241
imp 47242 89
imp 47243 89
imp 19736 47244
imp 47245 89
imp 47246 89
all 47247
imp 47248 89
imp 19790 47170
imp 47250 89
imp 47251 89
all 47252
imp 47253 89
subst 47254 142 1 34165 4850
subst 47249 549 5 19775 47255
mp 38844 4850 47256
intro 47257
mp 19425 47237 47258
intro 47259
dne 47260
intro 47261
intro 47262
gen 47263
gen 47264
mp 47154 47219 47265
intro 47266
mp 47217 47218 47267
intro 47268
intro 47269
mp 33881 47270 34187
intro 47271
mp 16194 47272 34195
intro 47273
mp 33884 47274 4850
mp 47210 4850 47275
intro 47276
gen 47277
mp 33886 4850 47278
intro 47279
dne 47280
mp 47185 4850 47281
intro 47282
gen 47283
mp 33889 33941 47284
intro 47285
dne 47286
mp 47160 4850 47287
intro 47288
gen 47289
mp 43049 47150 47290
intro 47291
dne 47292
mp 47144 4850 47293
intro 47294
gen 47295
mp 895 4850 47296
intro 47297
dne 47298
mp 47135 4850 47299
intro 47300
gen 47301
mp 898 47126 47302
intro 47303
dne 47304
intro 47305
intro 47306
gen 47307
mp 47085 47117 47308
gen 47309
gen 47310
gen 47311
mp 904 47071 47312
intro 47313
imp 1968 89
all 47315
spec 23075 5 23088
= 184 3085
imp 47318 89
all 47319
imp 47320 89
+ 3090 17
= 549 47322
imp 47323 89
all 47324
imp 47325 89
imp 47326 89
imp 47321 47327
imp 47328 89
imp 22509 119
imp 47329 47330
= 184 22549
imp 47332 89
all 47333
imp 47334 89
+ 22554 17
= 720 47336
imp 47337 89
all 47338
imp 47339 89
imp 47340 89
imp 47335 47341
imp 47342 89
imp 22562 119
imp 47343 47344
all 47345
imp 2282 119
imp 31346 47347
all 47348
all 47349
= 2190 492
imp 47351 89
all 47352
imp 47353 89
imp 47354 89
imp 490 47355
imp 47356 89
= 2190 647
imp 47358 89
all 47359
imp 47360 89
imp 47361 89
imp 646 47362
imp 47363 89
imp 47364 119
imp 47357 47365
all 47366
all 47367
all 47368
spec 660 394 4850
spec 47369 142 47370
spec 47350 17 47371
spec 47346 1 47372
spec 47331 5 47373
imp 22614 22509
imp 14949 47375
imp 713 19597
all 47377
spec 47378 17 4850
spec 47376 1 47379
mp 1799 47380 4850
mp 1968 47381 4850
mp 1943 47374 47382
mp 17698 47383 4850
subst 22614 1 5 47384 4850
mp 25681 4850 47385
intro 47386
gen 47387
mp 47316 47317 47388
intro 47389
dne 47390
intro 47391
intro 47392
intro 47393
gen 47394
gen 47395
gen 47396
gen 47397
gen 47398
gen 47399
gen 47400
mp 787 47314 47401
intro 47402
imp 393 298
imp 259 47404
all 47405
= 42393 5
imp 47407 89
all 47408
imp 47409 89
imp 47410 89
imp 47406 47411
imp 47412 89
imp 47413 89
imp 259 47414
imp 47415 89
imp 47416 89
all 47417
+ 542 127
+ 47419 1
= 47420 5
imp 47421 89
all 47422
imp 47423 89
imp 47424 89
imp 301 47425
imp 47426 89
imp 47427 89
imp 259 47428
imp 47429 89
imp 47430 89
all 47431
imp 47432 89
spec 311 128 4850
spec 47433 5 47434
imp 2382 33902
all 47436
all 47437
imp 47438 89
imp 2183 47439
imp 47440 89
imp 47441 89
all 47442
imp 47443 89
imp 47444 89
all 47445
imp 47446 89
imp 729 680
imp 713 47448
all 47449
all 47450
imp 47451 89
all 47452
imp 817 298
imp 259 47454
all 47455
imp 762 680
imp 2382 47457
all 47458
all 47459
imp 47460 89
all 47461
imp 47462 89
imp 22929 47463
imp 47456 47464
imp 259 47465
imp 3020 680
imp 541 47467
all 47468
all 47469
imp 47470 89
all 47471
imp 47472 89
imp 27600 47473
imp 301 47474
imp 259 47475
all 47476
= 2548 551
imp 47478 89
all 47479
imp 47480 89
imp 47481 89
imp 548 47482
imp 47483 89
imp 47484 680
imp 541 47485
all 47486
all 47487
imp 47488 89
all 47489
imp 47490 89
imp 17569 47491
imp 301 47492
imp 259 47493
all 47494
all 47495
spec 693 142 4850
spec 47496 127 47497
spec 47477 17 47498
spec 47466 1 47499
mp 259 47500 4850
mp 47406 47501 4850
= 2617 40314
imp 47503 89
all 47504
imp 47505 89
= 2770 47419
imp 47507 89
all 47508
imp 47509 89
imp 47424 22929
imp 47510 47511
imp 123 27600
imp 31155 47513
all 47514
spec 140 142 4850
spec 47515 40987 47516
spec 47512 1 47517
= 40987 40987
spec 47504 5 4850
refl 40987
law 47521
mp 47519 47520 47522
intro 47523
mp 47506 47518 47524
mp 47410 47525 4850
mp 22919 47502 47526
imp 3020 355
imp 3075 47528
all 47529
all 47530
imp 47531 89
imp 4584 47532
imp 47533 89
imp 47534 89
all 47535
imp 47536 89
imp 47537 89
all 47538
imp 47539 89
= 592 37643
imp 47541 89
all 47542
imp 47543 89
* 1 37643
+ 47545 142
= 5 47546
imp 47547 89
all 47548
imp 47549 89
imp 47550 89
imp 47544 47551
imp 47552 89
= 142 3162
imp 47554 89
all 47555
imp 47556 89
imp 47557 89
imp 3160 47558
imp 47559 89
= 127 3162
imp 47561 89
all 47562
imp 47563 89
imp 47564 89
imp 3160 47565
imp 47566 89
imp 47560 47567
imp 2382 47568
all 47569
all 47570
imp 47571 89
imp 47553 47572
imp 47573 89
imp 47574 89
all 47575
imp 817 446
imp 259 47577
all 47578
imp 1875 527
imp 259 47580
all 47581
* 1877 142
s 47583
= 184 47584
imp 47585 89
all 47586
imp 47587 89
* 1 47584
+ 47589 17
= 5 47590
imp 47591 89
all 47592
imp 47593 89
imp 47594 89
imp 47588 47595
imp 47596 89
= 394 551
imp 47598 89
all 47599
imp 47600 89
imp 47601 89
imp 548 47602
imp 47603 89
imp 47604 565
imp 3075 47605
all 47606
all 47607
imp 47608 89
imp 47597 47609
imp 47610 89
imp 47611 89
all 47612
imp 47613 89
imp 294 47614
imp 47582 47615
imp 523 47616
imp 294 398
imp 259 47618
all 47619
= 5 17691
imp 47621 89
all 47622
imp 47623 89
imp 47624 89
imp 17690 47625
imp 47626 89
= 542 722
imp 47628 89
all 47629
imp 47630 89
imp 47631 89
imp 719 47632
imp 47633 89
= 127 722
imp 47635 89
all 47636
imp 47637 89
imp 47638 89
imp 719 47639
imp 47640 89
imp 47634 47641
imp 541 47642
all 47643
all 47644
imp 47645 89
imp 47627 47646
imp 47647 89
imp 47648 89
all 47649
imp 47650 89
imp 393 47651
imp 47620 47652
imp 389 47653
all 47654
spec 581 1 4850
spec 580 5 47656
spec 47655 127 47657
spec 47617 17 47658
mp 255 47659 4850
mp 47579 47660 4850
= 47420 17
imp 47662 89
all 47663
imp 47664 89
= 128 47419
imp 47666 89
all 47667
imp 47668 89
+ 549 142
= 143 47670
imp 47671 89
all 47672
imp 47673 89
+ 47670 1
= 47675 5
imp 47676 89
all 47677
imp 47678 89
imp 47679 665
imp 47674 47680
spec 33333 40314 33334
spec 47681 5 47682
= 40907 40314
spec 47667 394 4850
spec 11039 394 11040
mp 47684 47685 47686
intro 47687
mp 47669 47683 47688
mp 47665 47689 4850
mp 132 47661 47690
imp 2824 355
imp 3156 47692
all 47693
all 47694
imp 47695 89
imp 21330 47696
imp 47697 89
imp 47698 89
all 47699
imp 47700 89
imp 47701 89
all 47702
imp 47703 89
spec 47702 1 4850
imp 762 47567
imp 2382 47706
all 47707
all 47708
imp 47709 89
imp 47553 47710
imp 47711 89
spec 47535 17 4850
mp 47553 4850 4850
= 394 2116
imp 47715 89
all 47716
imp 47717 89
imp 47718 89
imp 2114 47719
imp 47720 89
= 142 2116
imp 47722 89
all 47723
imp 47724 89
imp 47725 89
imp 2114 47726
imp 47727 89
imp 47721 47728
imp 2828 47729
= 394 722
imp 47731 89
all 47732
imp 47733 89
imp 47734 89
imp 719 47735
imp 47736 89
imp 47634 47737
imp 3156 47738
all 47739
spec 47740 5 4850
spec 47730 1 47741
mp 2382 47742 4850
imp 2199 47721
imp 2828 47744
imp 2824 47634
imp 3156 47746
all 47747
spec 47748 5 4850
spec 47745 1 47749
mp 2382 47750 4850
mp 762 47751 4850
mp 47560 47743 47752
intro 47753
intro 47754
gen 47755
gen 47756
mp 47709 47714 47757
intro 47758
mp 47712 47713 47759
intro 47760
mp 47537 47705 47761
intro 47762
intro 47763
mp 47571 4850 4850
intro 47765
intro 47766
mp 47573 4850 47767
intro 47768
dne 47769
mp 47571 47764 47770
intro 47771
intro 47714
intro 47773
mp 47573 4850 47774
intro 47775
dne 47776
mp 47553 47772 47777
intro 47778
mp 47574 47779 4850
mp 47704 4850 47780
intro 47781
gen 47782
mp 47576 47691 47783
intro 47784
dne 47785
mp 47540 4850 47786
intro 47787
gen 47788
mp 47453 47527 47789
intro 47790
dne 47791
intro 47792
mp 47410 4850 4850
intro 47794
intro 47795
mp 47412 4850 47796
intro 47797
dne 47798
mp 47410 47793 47799
intro 47800
mp 47406 4850 4850
intro 47802
intro 47803
mp 47412 4850 47804
intro 47805
dne 47806
mp 47406 47801 47807
intro 47808
mp 47413 4850 4850
intro 47810
intro 47811
mp 47415 4850 47812
intro 47813
dne 47814
mp 47413 47809 47815
intro 47816
mp 259 4850 4850
intro 47818
intro 47819
mp 47415 4850 47820
intro 47821
dne 47822
mp 259 47817 47823
intro 47824
mp 47416 47825 4850
mp 47447 4850 47826
intro 47827
gen 47828
mp 47418 47435 47829
intro 47830
dne 47831
gen 47832
gen 47833
gen 47834
gen 47835
mp 746 47403 47836
intro 47837
imp 729 47567
imp 1239 47839
all 47840
all 47841
imp 47842 89
all 47843
imp 47844 89
imp 294 47845
all 47846
spec 47846 5 4850
mp 44274 47848 44292
intro 47849
= 184 591
imp 47851 89
all 47852
imp 47853 89
imp 47854 47839
all 47855
all 47856
imp 47857 89
all 47858
imp 47859 89
imp 453 47860
imp 47846 47861
all 47862
imp 2009 681
all 47864
all 47865
imp 47866 89
all 47867
imp 47868 89
imp 20441 47869
ind 47846
imp 3169 20274
imp 2009 47872
all 47873
all 47874
spec 47867 0 4850
mp 47875 47876 20459
intro 47877
intro 47878
mp 47870 47871 47879
mp 294 4850 4850
imp 762 565
imp 2997 47882
all 47883
all 47884
imp 47885 89
all 47886
imp 47887 89
imp 2123 89
all 47889
spec 34395 5 34408
imp 3020 47641
imp 2063 47892
all 47893
all 47894
imp 47895 89
all 47896
imp 47897 89
= 5 36945
imp 47899 89
all 47900
imp 47901 89
imp 47902 89
imp 36944 47903
imp 47904 89
imp 47737 47641
imp 713 47906
all 47907
all 47908
imp 47909 89
imp 47905 47910
imp 47911 89
imp 47912 89
all 47913
imp 817 1306
imp 259 47915
all 47916
= 5 36984
imp 47918 89
all 47919
imp 47920 89
imp 47921 89
imp 36983 47922
imp 47923 89
= 542 755
imp 47925 89
all 47926
imp 47927 89
imp 47928 89
imp 752 47929
imp 47930 89
= 127 755
imp 47932 89
all 47933
imp 47934 89
imp 47935 89
imp 752 47936
imp 47937 89
imp 47931 47938
imp 2382 47939
all 47940
all 47941
imp 47942 89
imp 47924 47943
imp 47944 89
imp 47945 89
all 47946
imp 47947 89
imp 817 47948
imp 47917 47949
imp 1419 47950
imp 294 1780
imp 259 47952
all 47953
= 5 25674
imp 47955 89
all 47956
imp 47957 89
imp 47958 89
imp 25673 47959
imp 47960 89
= 549 3013
imp 47962 89
all 47963
imp 47964 89
imp 47965 89
imp 3011 47966
imp 47967 89
= 127 3013
imp 47969 89
all 47970
imp 47971 89
imp 47972 89
imp 3011 47973
imp 47974 89
imp 47968 47975
imp 541 47976
all 47977
all 47978
imp 47979 89
imp 47961 47980
imp 47981 89
imp 47982 89
all 47983
imp 47984 89
imp 1875 47985
imp 47954 47986
imp 1464 47987
all 47988
imp 31650 565
imp 541 47990
all 47991
all 47992
imp 47993 89
imp 537 47994
imp 47995 89
imp 47996 89
all 47997
imp 47998 89
imp 294 47999
imp 530 48000
imp 523 48001
all 48002
all 48003
spec 581 5 4850
spec 48004 127 48005
spec 47989 17 48006
spec 47951 1 48007
mp 389 48008 4850
imp 871 1306
imp 259 48010
spec 48011 1 4850
mp 259 48012 4850
= 143 542
imp 48014 89
all 48015
imp 48016 89
imp 22919 123
imp 14707 48018
spec 140 1 4850
spec 139 127 48020
spec 48019 394 48021
mp 393 48022 4850
mp 48017 48023 4850
mp 1875 48013 48024
intro 48025
intro 48026
gen 48027
mp 401 48009 48028
imp 17569 123
imp 19705 48030
spec 139 542 48020
spec 48031 127 48032
imp 23070 4398
imp 762 4689
all 48035
imp 23082 23556
all 48037
all 48038
spec 586 542 4850
spec 48039 394 48040
spec 48036 17 48041
spec 48034 1 48042
mp 2123 48043 4850
mp 871 48033 48044
mp 2763 48045 4850
mp 393 48029 48046
imp 2824 47938
imp 4104 48048
all 48049
all 48050
imp 48051 89
all 48052
imp 48053 89
spec 48052 1 4850
imp 27273 89
= 542 2275
imp 48057 89
all 48058
imp 48059 89
imp 48060 89
imp 2273 48061
imp 48062 89
= 142 2275
imp 48064 89
all 48065
imp 48066 89
imp 48067 89
imp 2273 48068
imp 48069 89
imp 48063 48070
imp 2656 48071
= 394 3013
imp 48073 89
all 48074
imp 48075 89
imp 48076 89
imp 3011 48077
imp 48078 89
imp 47968 48079
imp 3075 48080
all 48081
spec 48082 5 4850
spec 48072 1 48083
mp 713 48084 4850
imp 2557 48063
imp 2656 48086
imp 3422 47968
imp 3075 48088
all 48089
spec 48090 5 4850
spec 48087 1 48091
mp 713 48092 4850
mp 3020 48093 4850
mp 47737 48085 48094
intro 48095
spec 19707 394 19708
spec 19714 394 19715
mp 2063 48098 4850
mp 39028 48097 48099
mp 48056 48100 4850
mp 713 48096 48101
mp 47641 4850 48102
intro 48103
= 142 2674
imp 48105 89
all 48106
imp 48107 89
imp 48108 89
imp 2672 48109
imp 48110 89
subst 940 5 394 4850 8807
= 7 27485
imp 48113 89
all 48114
imp 48115 89
+ 27490 5
= 2190 48117
imp 48118 89
all 48119
imp 48120 89
imp 48121 89
imp 48116 48122
imp 48123 89
= 142 35109
imp 48125 89
all 48126
imp 48127 89
imp 48128 89
imp 35107 48129
imp 48130 89
= 592 27485
imp 48132 89
all 48133
imp 48134 89
+ 27490 142
= 2190 48136
imp 48137 89
all 48138
imp 48139 89
imp 48140 89
imp 48135 48141
imp 48142 89
= 820 27514
imp 48144 89
all 48145
imp 48146 89
+ 27519 394
= 2548 48148
imp 48149 89
all 48150
imp 48151 89
imp 48152 89
imp 48147 48153
imp 48154 89
= 7 27514
imp 48156 89
all 48157
imp 48158 89
+ 27519 5
= 2548 48160
imp 48161 89
all 48162
imp 48163 89
imp 48164 89
imp 48159 48165
imp 48166 89
imp 48167 14969
imp 48155 48168
= 184 28353
imp 48170 89
all 48171
imp 48172 89
+ 28358 17
= 3263 48174
imp 48175 89
all 48176
imp 48177 89
imp 48178 89
imp 48173 48179
imp 48180 89
= 7 28353
imp 48182 89
all 48183
imp 48184 89
+ 28358 5
= 3263 48186
imp 48187 89
all 48188
imp 48189 89
imp 48190 89
imp 48185 48191
imp 48192 89
imp 48193 119
imp 48181 48194
all 48195
spec 28030 394 28051
spec 48196 127 48197
spec 48169 1 48198
mp 48143 48199 4850
mp 48124 48200 4850
subst 48131 127 1 48201 4850
intro 48202
subst 1781 394 5 48112 28302
subst 34318 5 394 48204 4850
mp 48124 48203 48205
subst 48111 394 5 48112 48206
mp 47641 4850 48207
intro 48208
mp 48056 48104 48209
intro 48210
dne 48211
intro 48212
intro 48213
gen 48214
gen 48215
mp 47895 48055 48216
intro 48217
intro 48218
mp 47909 4850 4850
intro 48220
intro 48221
mp 47911 4850 48222
intro 48223
dne 48224
mp 47909 48219 48225
intro 48226
mp 47905 4850 4850
intro 48228
intro 48229
mp 47911 4850 48230
intro 48231
dne 48232
mp 47905 48227 48233
intro 48234
mp 47912 48235 4850
mp 48054 4850 48236
intro 48237
gen 48238
mp 47914 48047 48239
intro 48240
dne 48241
mp 47898 4850 48242
intro 48243
gen 48244
mp 47890 47891 48245
intro 48246
dne 48247
mp 47888 4850 48248
intro 48249
gen 48250
mp 47844 47881 48251
intro 48252
dne 48253
intro 48254
imp 201 123
imp 33772 48256
spec 139 208 48020
spec 48257 17 48258
mp 117 48259 33522
mp 453 48260 4850
mp 294 48255 48261
intro 48262
intro 48263
gen 48264
mp 47863 47880 48265
mp 47847 47850 48266
intro 48267
intro 48268
intro 48269
gen 48270
gen 48271
gen 48272
gen 48273
mp 694 47838 48274
intro 48275
+ 500 5
= 48277 394
imp 48278 89
all 48279
imp 48280 89
imp 48281 89
imp 646 48282
imp 48283 89
+ 500 17
= 48285 394
imp 48286 89
all 48287
imp 48288 89
imp 48289 89
imp 490 48290
imp 48291 89
* 2584 1
+ 48293 127
= 48294 542
imp 48295 89
all 48296
imp 48297 89
imp 48298 89
imp 3102 48299
imp 48300 89
+ 48293 5
= 48302 542
imp 48303 89
all 48304
imp 48305 89
imp 48306 89
imp 2588 48307
imp 48308 89
imp 48309 1196
imp 48301 48310
* 31823 1
+ 48312 17
= 48313 549
imp 48314 89
all 48315
imp 48316 89
imp 48317 89
imp 36983 48318
imp 48319 89
+ 48312 5
= 48321 549
imp 48322 89
all 48323
imp 48324 89
imp 48325 89
imp 31827 48326
imp 48327 89
imp 48328 119
imp 48320 48329
all 48330
= 617 720
imp 48332 89
all 48333
imp 48334 89
imp 48335 89
imp 616 48336
imp 48337 89
= 319 720
imp 48339 89
all 48340
imp 48341 89
imp 48342 89
imp 317 48343
imp 48344 89
imp 48345 119
imp 48338 48346
all 48347
all 48348
spec 636 142 4850
spec 48349 332 48350
spec 48331 5 48351
spec 48311 1 48352
imp 2597 48309
* 544 1
+ 48355 5
= 48356 549
imp 48357 89
all 48358
imp 48359 89
imp 48360 89
imp 548 48361
imp 48362 89
imp 558 48363
all 48364
= 720 348
imp 48366 89
all 48367
imp 48368 89
imp 48369 89
imp 337 48370
imp 48371 89
= 339 720
imp 48373 89
all 48374
imp 48375 89
imp 48376 89
imp 337 48377
imp 48378 89
imp 48372 48379
all 48380
all 48381
spec 641 142 4850
spec 48382 127 48383
spec 48365 17 48384
spec 48354 5 48385
mp 499 48386 4850
mp 48292 48353 48387
spec 48354 1 48385
mp 654 48389 4850
mp 48284 48388 48390
intro 48391
intro 48392
gen 48393
gen 48394
gen 48395
gen 48396
gen 48397
mp 661 48276 48398
intro 48399
mp 337 4850 4850
intro 48401
intro 48402
mp 354 4850 48403
intro 48404
dne 48405
mp 337 4850 48406
mp 352 4850 4850
intro 48408
intro 48409
mp 354 4850 48410
intro 48411
dne 48412
spec 48287 1 4850
* 458 5
+ 48415 17
= 48416 1
subst 1397 142 348 4850 8793
= 48416 42
= 500 491
spec 66 333 4850
spec 48420 1 48421
refl 339
law 48423
subst 48419 338 347 48422 48424
subst 48417 348 142 48418 48425
mp 340 48414 48426
intro 48427
mp 48289 4850 48428
intro 48429
gen 48430
mp 351 48413 48431
intro 48432
dne 48433
mp 343 48407 48434
intro 48435
intro 48436
gen 48437
gen 48438
gen 48439
gen 48440
mp 642 48400 48441
intro 48442
imp 603 89
all 48444
+ 598 17
= 599 48446
= 14102 11038
imp 48448 23864
spec 45158 17 45159
spec 48449 598 48450
+ 17321 142
= 48452 1
+ 35756 127
+ 17321 127
= 48454 48455
= 592 1877
imp 48457 89
all 48458
imp 48459 89
+ 2169 127
= 48461 542
+ 35756 142
= 48463 542
imp 48464 219
imp 48462 48465
imp 48460 48466
+ 2527 142
= 48468 549
* 1877 1
+ 48470 394
= 48471 549
imp 48472 219
imp 48469 48473
imp 27333 48474
all 48475
+ 16647 394
= 48477 720
* 873 1
+ 48479 17
= 48480 720
imp 48481 219
imp 48478 48482
imp 27337 48483
all 48484
all 48485
= 592 3174
imp 48487 89
all 48488
imp 48489 89
+ 4452 127
= 48491 753
* 3931 1
+ 48493 17
= 48494 753
imp 48495 219
imp 48492 48496
imp 48490 48497
all 48498
all 48499
all 48500
all 45090
spec 611 394 4850
spec 48502 142 48503
spec 48501 17 48504
spec 48486 127 48505
spec 48476 1 48506
spec 48467 5 48507
mp 3448 48508 4850
mp 603 48509 4850
mp 600 48510 4850
mp 123 36401 48511
= 48452 542
= 48454 542
imp 48514 294
imp 48513 48515
imp 31194 48516
+ 2527 394
= 48518 549
+ 48470 142
= 48520 549
imp 48521 219
imp 48519 48522
imp 31202 48523
all 48524
= 874 3931
imp 48526 89
all 48527
imp 48528 89
+ 16647 542
= 48530 720
imp 48531 48482
imp 48529 48532
all 48533
all 48534
spec 48501 127 48504
spec 48535 17 48536
spec 48525 5 48537
spec 48517 1 48538
mp 597 48539 4850
mp 600 48540 4850
mp 603 48541 4850
mp 219 48512 48542
subst 940 5 1 48543 8807
subst 967 1 5 48544 5788
refl 48446
law 48546
subst 48456 5 1 48545 48547
= 1 48461
refl 602
law 48550
subst 48549 602 394 4850 48551
subst 42955 602 48446 48548 48552
subst 48453 394 48446 48553 4850
mp 48447 48451 48554
mp 14941 4850 48555
intro 48556
gen 48557
mp 48445 4850 48558
intro 48559
dne 48560
mp 37 4850 48561
intro 48562
gen 48563
mp 620 4850 48564
intro 48565
dne 48566
intro 48567
mp 628 4850 4850
intro 48569
intro 48570
mp 630 4850 48571
intro 48572
dne 48573
mp 628 48568 48574
intro 48575
mp 317 4850 4850
intro 48577
intro 48578
mp 630 4850 48579
intro 48580
dne 48581
mp 317 48576 48582
intro 48583
mp 631 48584 4850
intro 48585
mp 621 4850 4850
intro 48587
intro 48588
mp 623 4850 48589
intro 48590
dne 48591
mp 621 48586 48592
intro 48593
intro 47023
intro 48595
mp 623 4850 48596
intro 48597
dne 48598
mp 616 48594 48599
intro 48600
mp 624 48601 4850
intro 48602
intro 48603
gen 48604
gen 48605
gen 48606
gen 48607
mp 637 48443 48608
intro 48609
s 48452
+ 48611 1
= 48612 48452
imp 48613 89
all 48614
imp 48615 89
spec 196 599 4850
+ 48461 1
= 48618 48452
imp 48619 89
all 48620
imp 48621 89
= 48612 48461
imp 48623 89
all 48624
imp 48625 89
+ 17752 394
s 48627
+ 48628 1
* 1877 17
+ 48630 142
= 48629 48631
imp 48632 89
all 48633
imp 48634 89
+ 48631 1
= 48636 5
imp 48637 89
all 48638
imp 48639 89
= 48629 5
imp 48641 89
all 48642
imp 48643 89
imp 48640 48644
imp 48635 48645
* 873 142
+ 48647 542
s 48648
+ 48649 1
= 48650 17
imp 48651 89
all 48652
imp 48653 89
= 48650 5
imp 48655 89
all 48656
imp 48657 89
imp 123 48658
imp 48654 48659
all 48660
s 599
spec 140 48662 4850
spec 48661 602 48663
spec 48646 599 48664
+ 17321 593
+ 48666 1
= 48667 48461
imp 48668 89
all 48669
imp 48670 89
= 48612 48666
imp 48672 89
all 48673
imp 48674 89
+ 17752 1877
= 48629 48676
imp 48677 89
all 48678
imp 48679 89
+ 48676 1
= 48681 5
imp 48682 89
all 48683
imp 48684 89
imp 48685 48644
imp 48680 48686
+ 598 591
spec 48661 48688 48663
spec 48687 602 48689
+ 17321 591
+ 48691 1
= 48692 48666
imp 48693 89
all 48694
imp 48695 89
= 48612 48691
imp 48697 89
all 48698
imp 48699 89
+ 17752 593
= 48629 48701
imp 48702 89
all 48703
imp 48704 89
+ 48701 1
= 48706 5
imp 48707 89
all 48708
imp 48709 89
imp 48710 48644
imp 48705 48711
+ 598 313
spec 48661 48713 48663
spec 48712 48688 48714
= 48662 48713
= 48611 1
imp 48717 48644
spec 125 48662 4850
spec 48718 48713 48719
= 1 48691
addS 598 127
law 48722
refl 48713
law 48724
subst 48721 48713 48662 48723 48725
mp 48716 48720 48726
mp 48700 48715 48727
+ 17321 1
= 48729 17321
imp 48730 89
all 48731
imp 48732 89
+ 17752 1
= 48734 17752
imp 48735 89
all 48736
imp 48737 89
+ 17752 5
= 48706 48739
imp 48740 89
all 48741
imp 48742 89
imp 824 48743
imp 48738 48744
+ 48647 1
= 48746 48647
imp 48747 89
all 48748
imp 48749 89
+ 48647 17
+ 48751 1
+ 48647 5
= 48752 48753
imp 48754 89
all 48755
imp 48756 89
imp 123 48757
imp 48750 48758
all 48759
+ 19944 1
= 48761 127
imp 48762 89
all 48763
imp 48764 89
+ 19944 17
+ 48766 1
= 48767 150
imp 48768 89
all 48769
imp 48770 89
imp 123 48771
imp 48765 48772
all 48773
all 48774
spec 159 598 4850
spec 48775 598 48776
spec 48760 313 48777
spec 48745 591 48778
spec 107 598 4850
mp 48733 48779 48780
mp 597 48781 4850
mp 48696 48728 48782
mp 48675 48690 48783
+ 2169 1
= 48785 48461
imp 48786 89
all 48787
imp 48788 89
= 48667 2169
imp 48790 89
all 48791
imp 48792 89
= 48681 48630
imp 48794 89
all 48795
imp 48796 89
+ 48630 1
= 48798 5
imp 48799 89
all 48800
imp 48801 89
imp 48802 48685
imp 48797 48803
+ 48647 873
+ 48805 1
= 48806 17
imp 48807 89
all 48808
imp 48809 89
= 48806 5
imp 48811 89
all 48812
imp 48813 89
imp 123 48814
imp 48810 48815
all 48816
spec 140 48688 4850
spec 48817 601 48818
spec 48804 602 48819
* 593 183
+ 48821 1
= 48822 2169
imp 48823 89
all 48824
imp 48825 89
= 48667 48821
imp 48827 89
all 48828
imp 48829 89
* 1877 313
= 48681 48831
imp 48832 89
all 48833
imp 48834 89
+ 48831 1
= 48836 5
imp 48837 89
all 48838
imp 48839 89
imp 48840 48685
imp 48835 48841
* 591 6
spec 48817 48843 48818
spec 48842 601 48844
= 48688 48843
= 48666 1
imp 48847 48685
spec 125 48688 4850
spec 48848 48843 48849
= 1 48821
mulS 591 5
law 48852
refl 48843
law 48854
subst 48851 48843 48688 48853 48855
mp 48846 48850 48856
mp 48830 48845 48857
= 48836 2527
imp 48859 89
all 48860
imp 48861 89
imp 2886 48862
imp 17751 48863
= 874 873
imp 48865 89
all 48866
imp 48867 89
* 873 17
+ 48869 1
= 48870 16647
imp 48871 89
all 48872
imp 48873 89
imp 123 48874
imp 48868 48875
all 48876
+ 37294 1
= 48878 163
imp 48879 89
all 48880
imp 48881 89
imp 123 48882
imp 39727 48883
all 48884
all 48885
spec 172 591 4850
spec 48886 591 48887
spec 48877 6 48888
spec 48864 1 48889
mp 17747 48890 17790
mp 201 48891 4850
mp 48826 48858 48892
mp 48793 48820 48893
= 602 602
spec 48787 17 4850
mp 48895 48896 48551
intro 48897
mp 48789 48894 48898
mp 48671 48784 48899
mp 48626 48665 48900
= 602 599
= 48461 1
imp 48903 48640
spec 125 602 4850
spec 48904 599 48905
= 1 48452
refl 599
law 48908
subst 48907 599 394 4850 48909
subst 48903 394 599 48910 4850
mp 48902 48906 48911
mp 48622 48901 48912
mp 48616 48617 48913
intro 48914
mp 201 48915 34672
intro 48916
dne 48917
intro 48918
intro 48919
intro 48920
gen 48921
gen 48922
gen 48923
gen 48924
gen 48925
gen 48926
mp 612 48610 48927
intro 48928
spec 224 5 37151
mp 219 48930 46661
imp 1196 136
spec 125 5 4850
spec 48932 1 48933
subst 967 1 5 4850 5788
mp 119 48934 48935
mp 123 4850 48936
intro 48937
mp 2867 48931 48938
intro 48939
gen 48940
gen 48941
mp 590 48929 48942
intro 48943
+ 5 347
= 48945 142
spec 14705 347 4850
* 5 458
+ 17 48948
= 48949 1
spec 14159 347 14160
subst 48950 348 142 48418 48951
mp 48946 48947 48952
intro 48953
mp 14707 4850 48954
intro 48955
gen 48956
mp 351 48413 48957
intro 48958
dne 48959
intro 48960
gen 48961
gen 48962
gen 48963
gen 48964
mp 587 48944 48965
intro 48966
* 34696 1
* 2584 17
s 48969
= 48968 48970
imp 48971 89
all 48972
imp 48973 89
imp 1148 48974
all 48975
imp 48976 89
all 48977
imp 219 398
imp 259 48979
all 48980
* 2628 1
* 2110 17
s 48983
= 48982 48984
imp 48985 89
all 48986
imp 48987 89
imp 453 48988
all 48989
imp 48990 89
all 48991
imp 48992 89
imp 48981 48993
imp 389 48994
spec 472 17 4850
spec 48995 5 48996
mp 523 48997 4850
mp 530 48998 4850
= 5 3103
imp 49000 89
all 49001
imp 49002 89
imp 49003 89
imp 3102 49004
imp 49005 89
imp 729 47641
imp 713 49007
all 49008
all 49009
imp 49010 89
imp 49006 49011
imp 49012 89
imp 49013 89
all 49014
imp 49015 89
s 48415
* 457 394
+ 49018 17
* 49017 49019
+ 394 49020
= 49021 492
imp 49022 89
all 49023
imp 49024 89
imp 49025 89
imp 490 49026
imp 49027 89
* 31823 127
s 49029
* 31822 549
+ 49031 142
* 49030 49032
+ 549 49033
= 49034 551
imp 49035 89
all 49036
imp 49037 89
imp 49038 89
imp 548 49039
imp 49040 89
imp 558 49041
imp 541 49042
all 49043
all 49044
imp 49045 89
imp 49028 49046
imp 49047 89
s 338
* 332 142
+ 49050 5
* 49049 49051
+ 142 49052
spec 49014 49053 4850
= 25 457
imp 49055 89
all 49056
imp 49057 89
imp 136 19713
spec 190 5 4850
spec 49059 332 49060
= 143 457
imp 49062 89
all 49063
imp 49064 89
imp 22919 136
imp 31518 49066
spec 42330 127 42331
spec 49067 332 49068
mp 43069 49069 4850
+ 11414 1
= 49071 457
imp 49072 89
all 49073
imp 49074 89
= 143 11414
imp 49076 89
all 49077
imp 49078 89
= 2617 28074
imp 49080 89
all 49081
imp 49082 89
+ 28074 1
= 49084 5
imp 49085 89
all 49086
imp 49087 89
imp 49088 22919
imp 49083 49089
spec 22932 11412 22933
spec 49090 332 49091
= 127 11412
spec 46545 11412 46546
= 1 11414
refl 11412
law 49096
subst 49095 11412 127 11429 49097
mp 49093 49094 49098
mp 49079 49092 49099
= 49084 598
imp 49101 89
all 49102
imp 49103 89
imp 22919 49104
imp 45020 49105
+ 8795 1
= 49107 2169
imp 49108 89
all 49109
imp 49110 89
imp 123 49111
imp 40536 49112
all 49113
= 49107 163
imp 49115 89
all 49116
imp 49117 89
imp 123 49118
imp 523 49119
all 49120
all 49121
spec 172 51 4850
spec 49122 183 49123
spec 49114 127 49124
spec 49106 127 49125
spec 250 17 4850
mp 33579 49126 49127
spec 107 127 4850
mp 42386 49128 49129
mp 49075 49100 49130
mp 49065 49070 49131
mp 49058 49061 49132
mp 490 4850 49133
* 1 49051
+ 49135 142
* 49136 333
+ 49137 5
= 49053 49138
spec 49023 49136 4850
s 500
* 49141 49019
+ 394 49142
* 1 49019
+ 49144 394
* 49145 458
+ 49146 17
= 49143 49147
s 48293
* 2583 542
+ 49150 5
* 49149 49151
+ 542 49152
* 1 49151
+ 49154 542
* 49155 2584
+ 49156 5
= 49153 49157
all 49158
s 48312
* 31822 17
+ 49161 5
* 49160 49162
+ 17 49163
* 1 49162
+ 49165 17
* 49166 31823
+ 49167 5
= 49164 49168
all 49169
all 49170
spec 485 332 4850
spec 49171 142 49172
spec 49159 5 49173
spec 49148 1 49174
mp 49139 49140 49175
intro 49176
mp 49025 49134 49177
intro 49178
mp 49028 4850 49179
= 48355 49033
imp 49181 89
all 49182
imp 49183 89
* 1955 1
= 49185 5
imp 49186 89
all 49187
imp 49188 89
= 39716 25674
imp 49190 89
all 49191
imp 49192 89
imp 49193 89
imp 25673 49194
imp 49195 89
imp 49189 49196
imp 25681 49197
+ 49150 127
* 48970 49199
= 184 2959
imp 49201 89
all 49202
imp 49203 89
+ 2964 17
= 753 49205
imp 49206 89
all 49207
imp 49208 89
imp 49209 89
imp 49204 49210
imp 49211 89
* 2959 1
= 49213 5
imp 49214 89
all 49215
imp 49216 89
+ 753 5
= 49218 49205
imp 49219 89
all 49220
imp 49221 89
imp 49222 89
imp 49204 49223
imp 49224 89
imp 49217 49225
imp 49212 49226
all 49227
* 2185 1
= 49229 5
imp 49230 89
all 49231
imp 49232 89
+ 2190 5
= 49234 3598
imp 49235 89
all 49236
imp 49237 89
imp 49238 89
imp 3597 49239
imp 49240 89
imp 49233 49241
imp 3605 49242
all 49243
all 49244
= 2548 492
imp 49246 89
all 49247
imp 49248 89
imp 49249 89
imp 490 49250
imp 49251 89
= 5311 492
imp 49253 89
all 49254
imp 49255 89
imp 49256 89
imp 490 49257
imp 49258 89
imp 504 49259
imp 49252 49260
all 49261
all 49262
all 49263
spec 518 542 4850
spec 49264 394 49265
spec 49245 5 49266
spec 49228 1 49267
spec 49198 49200 49268
mp 558 49269 4850
= 48355 49030
imp 49271 89
all 49272
imp 49273 89
* 35024 142
s 49275
= 49185 49276
imp 49277 89
all 49278
imp 49279 89
* 49276 5
= 49185 49281
imp 49282 89
all 49283
imp 49284 89
imp 49280 49285
= 49213 17
imp 49287 89
all 49288
imp 49289 89
= 49213 69
imp 49291 89
all 49292
imp 49293 89
imp 49290 49294
all 49295
spec 279 34696 4850
spec 49296 48970 49297
spec 49286 49199 49298
* 34240 1
= 49300 49276
imp 49301 89
all 49302
imp 49303 89
imp 1468 49304
spec 49305 5 4850
mp 541 49306 4850
mp 49274 49299 49307
mp 49184 49270 49308
intro 49309
intro 49310
gen 49311
gen 49312
mp 49045 49180 49313
intro 49314
mp 49048 49054 49315
intro 49316
mp 49016 4850 49317
intro 49318
gen 49319
mp 48978 48999 49320
intro 49321
dne 49322
intro 49323
intro 49324
intro 49325
gen 49326
gen 49327
gen 49328
gen 49329
mp 582 48967 49330
intro 49331
mp 490 4850 4850
intro 49333
intro 49334
mp 498 4850 49335
intro 49336
dne 49337
mp 490 4850 49338
mp 496 4850 4850
intro 49340
intro 49341
mp 498 4850 49342
intro 49343
dne 49344
= 40857 3103
imp 49346 89
all 49347
imp 49348 89
= 48293 17
imp 49350 89
all 49351
+ 549 127
+ 31828 142
= 49353 49354
imp 49355 89
all 49356
imp 49357 89
* 8 2584
+ 49359 127
= 40857 49360
spec 49356 8 4850
* 18 31823
+ 49363 142
= 11038 49364
* 5 2584
+ 49366 127
refl 542
law 49368
subst 4381 542 49367 4850 49369
* 17 31823
+ 49371 142
+ 49372 1
= 49373 49364
* 31823 5
= 1 49375
refl 48293
law 49377
subst 49376 48293 17 4850 49378
subst 920 17 48293 49379 9049
+ 49372 49375
= 49381 1
* 1 15396
* 5 15396
+ 3779 127
+ 49384 49385
+ 5 49386
+ 10970 49387
+ 49383 49388
+ 1 49389
= 1 49364
= 49364 1
+ 49384 3779
+ 5 49393
+ 10970 49394
+ 49383 49395
+ 1 49396
+ 49397 127
* 5 26952
* 17 26952
+ 49400 14559
+ 17 49401
+ 3676 49402
+ 49399 49403
+ 5 49404
+ 49405 142
= 49406 1
+ 49396 127
+ 1 49408
+ 49404 142
+ 5 49410
= 49411 8
= 49410 1
+ 49395 127
+ 49383 49414
+ 49403 142
+ 49399 49416
+ 49399 1
= 49417 49418
= 49416 1
+ 49394 127
+ 10970 49421
+ 49402 142
+ 3676 49423
= 49424 15513
= 49423 1
+ 49393 127
+ 5 49427
+ 49401 142
+ 17 49429
= 49430 25
+ 49401 1
+ 49400 14622
= 49432 49433
* 127 41852
+ 49435 5
+ 49436 1
+ 49435 8
= 49437 49438
all 49439
spec 23 49384 4850
spec 49440 3779 49441
spec 49434 127 49442
refl 49428
law 49444
subst 49431 49427 49386 49443 49445
+ 49402 1
+ 17 49432
= 49447 49448
= 174 42857
all 49450
spec 23 5 4850
spec 49451 49393 49452
spec 49449 127 49453
subst 49426 49428 49387 49446 49454
refl 49422
law 49456
subst 49425 49421 49387 49455 49457
+ 49403 1
+ 3676 49447
= 49459 49460
spec 41025 49394 41026
spec 49461 127 49462
subst 49420 49422 49388 49458 49463
refl 49415
law 49465
subst 49419 49414 49388 49464 49466
+ 49404 1
+ 49399 49459
= 49468 49469
* 17 41852
+ 49471 5
+ 49472 1
+ 49471 8
= 49473 49474
all 49475
spec 23 49383 4850
spec 49476 49395 49477
spec 49470 127 49478
subst 49413 49415 49389 49467 49479
refl 49409
law 49481
subst 49412 49408 49389 49480 49482
+ 49405 1
+ 5 49468
= 49484 49485
spec 22 49396 14569
spec 49486 127 49487
subst 49407 49409 49390 49483 49488
= 49364 14102
= 49363 1
+ 15396 394
+ 51 49492
* 13 49493
+ 26952 542
+ 51 49495
* 14557 49496
= 49497 1
+ 49383 10970
+ 1 49499
+ 49500 49394
+ 49399 3676
+ 5 49502
+ 49503 49402
= 49504 1
+ 49499 49394
+ 1 49506
+ 49502 49402
+ 5 49508
= 49509 8
+ 49502 1
+ 49399 15513
= 49511 49512
spec 49476 10970 49477
spec 49513 49394 49514
refl 49507
law 49516
subst 49510 49506 49396 49515 49517
+ 49503 1
+ 5 49511
= 49519 49520
spec 22 49499 14569
spec 49521 49394 49522
subst 49505 49507 49397 49518 49523
* 1 49493
* 5 49493
+ 49525 49526
* 5 49496
* 17 49496
+ 49528 49529
= 49530 1
+ 49500 49526
+ 49503 49529
= 49533 49519
= 49529 1
* 5 49492
+ 22767 49536
* 17 49495
+ 8874 49538
= 49539 1
+ 5 49536
+ 17 49538
= 49542 25
+ 26952 1
* 17 49544
+ 49400 70
= 49545 49546
spec 22780 15396 22781
spec 49547 394 49548
refl 49541
law 49550
subst 49543 49536 49393 49549 49551
+ 1 49538
= 49539 49553
refl 49537
law 49555
subst 49554 22767 5 22772 49556
subst 49540 49541 49394 49552 49557
spec 22776 49492 22782
subst 49535 49537 49394 49558 49559
refl 49532
law 49561
subst 49534 49526 49394 49560 49562
+ 1 49529
= 49530 49564
= 49528 1
* 1 49492
+ 52 49567
* 5 49495
+ 22767 49569
= 49570 1
+ 1 49567
+ 5 49569
= 49573 8
* 5 49544
+ 49399 59
= 49575 49576
spec 74 1 4850
spec 73 15396 49578
spec 49577 394 49579
refl 49572
law 49581
subst 49574 49567 49499 49580 49582
+ 1 49569
= 49570 49584
refl 49568
law 49586
subst 49585 52 1 40771 49587
subst 49571 49572 49500 49583 49588
* 5 246
+ 22767 59
= 49590 49591
spec 73 51 49578
spec 49592 49492 49593
subst 49566 49568 49500 49589 49594
refl 49527
law 49596
subst 49565 49525 49500 49595 49597
subst 49531 49532 49501 49563 49598
* 14557 1
+ 59 70
= 49600 49601
spec 80 1 4850
spec 79 5 49603
spec 49602 49493 49604
subst 49498 49527 49501 49599 49605
subst 49498 49501 49397 49524 49606
* 13 2584
* 14557 31823
= 49609 49600
= 31823 1
+ 49492 51
+ 49495 51
= 49613 1
+ 15396 39464
+ 26952 246
+ 51 49544
= 49616 49617
+ 41852 8
+ 41852 1
+ 5 49620
= 49619 49621
all 49622
spec 34 15396 4850
spec 49623 51 49624
spec 49618 394 49625
+ 15396 39041
+ 26952 39477
= 49628 49544
refl 49627
law 49630
subst 49629 39041 39464 39480 49631
+ 49495 1
+ 26952 2770
= 49633 49634
+ 41852 5
+ 49636 1
= 49637 49619
all 49638
spec 23 15396 4850
spec 49639 394 49640
spec 49635 51 49641
subst 49614 49627 49615 49632 49642
subst 49614 49615 49493 49626 49643
s 49492
= 1 49613
+ 49492 0
s 49647
+ 49495 0
s 49649
= 49650 208
add0 49492
law 49652
refl 49648
law 49654
subst 49651 49647 49492 49653 49655
addS 49492 0
law 49657
subst 49614 49648 49645 49656 49658
refl 49612
law 49660
subst 49646 49612 49645 49659 49661
= 31823 208
= 31822 1
* 22764 394
* 39464 542
= 49666 1
+ 394 15396
spec 14503 15396 14504
+ 28074 15396
* 51 542
+ 49671 26952
+ 1 26952
= 49672 49673
spec 56 394 4850
refl 49670
law 49676
subst 49674 28074 394 49675 49677
* 39464 1
+ 55 1053
= 49679 49680
spec 11440 142 11441
spec 49681 394 49682
subst 49667 49670 49668 49678 49683
subst 49667 49668 49492 49669 49684
= 31822 14512
refl 2583
law 49687
subst 49686 591 22764 39604 49688
subst 49664 49665 49492 49685 49689
refl 2584
law 49691
subst 49663 2583 49492 49690 49692
subst 49611 49645 49612 49662 49693
subst 49611 49612 49493 49644 49694
refl 49608
law 49696
subst 49610 2584 49493 49695 49697
= 49363 31828
refl 49359
law 49700
subst 49699 8 13 43096 49701
subst 49491 49608 49494 49698 49702
subst 49491 49494 49397 49607 49703
refl 49360
law 49705
subst 49490 49359 49397 49704 49706
subst 49392 49398 49390 49489 49707
subst 49391 49360 49390 49708 49706
+ 49387 49500
+ 14559 142
+ 49400 49711
+ 17 49712
+ 49713 49503
= 49714 1
+ 10970 49386
+ 49383 49716
+ 1 49717
+ 5 49718
+ 3676 49712
+ 49399 49720
+ 5 49721
+ 17 49722
= 49723 1
+ 5 49717
+ 1 49725
+ 17 49721
+ 5 49727
= 49728 8
= 49727 1
+ 5 49716
+ 49383 49731
+ 17 49720
+ 49399 49733
= 49734 49418
+ 17 15513
+ 3676 25
= 49736 49737
spec 42860 10970 42861
spec 49738 49386 49739
refl 49732
law 49741
subst 49735 49731 49388 49740 49742
+ 17 49418
+ 49399 25
= 49744 49745
spec 42860 49383 42861
spec 49746 49716 49747
subst 49730 49732 49389 49743 49748
refl 49726
law 49750
subst 49729 49725 49389 49749 49751
spec 42860 1 42861
spec 32 49717 49753
subst 49724 49726 49390 49752 49754
+ 49386 49500
+ 5 49756
+ 49712 49503
+ 17 49758
= 49759 25
= 49758 1
+ 10970 49385
+ 49383 49762
+ 1 49763
+ 49384 49764
+ 3676 49711
+ 49399 49766
+ 5 49767
+ 49400 49768
= 49769 1
+ 49384 49763
+ 1 49771
+ 49400 49767
+ 5 49773
= 49774 8
= 49773 1
+ 49384 49762
+ 49383 49777
+ 49400 49766
+ 49399 49779
= 49780 49418
+ 49400 15513
+ 49400 1
+ 3676 49783
= 49782 49784
+ 49435 1
+ 5 49786
= 49438 49787
all 49788
spec 34 49384 4850
spec 49789 10970 49790
spec 49785 49385 49791
refl 49778
law 49793
subst 49781 49777 49716 49792 49794
+ 49400 49418
+ 49399 49783
= 49796 49797
spec 49789 49383 49790
spec 49798 49762 49799
subst 49776 49778 49717 49795 49800
refl 49772
law 49802
subst 49775 49771 49717 49801 49803
+ 49400 8
+ 5 49783
= 49805 49806
spec 49789 1 49790
spec 49807 49763 49808
subst 49770 49772 49718 49804 49809
+ 49385 49500
+ 49384 49811
+ 49711 49503
+ 49400 49813
= 49814 49783
= 49813 1
+ 49383 15486
+ 1 49817
+ 3779 49818
+ 49399 15488
+ 5 49820
+ 14559 49821
= 49822 1
+ 3779 49817
+ 1 49824
+ 14559 49820
+ 5 49826
= 49827 8
= 49826 1
+ 3779 15486
+ 49383 49830
+ 14559 15488
+ 49399 49832
= 49833 49418
+ 14559 15513
+ 3676 14622
= 49835 49836
spec 14638 10970 14639
spec 49837 127 49838
refl 49831
law 49840
subst 49834 49830 49762 49839 49841
+ 14559 49418
+ 49399 14622
= 49843 49844
spec 14638 49383 14639
spec 49845 15486 49846
subst 49829 49831 49763 49842 49847
refl 49825
law 49849
subst 49828 49824 49763 49848 49850
+ 14559 8
= 49852 14647
spec 14638 1 14639
spec 49853 49817 49854
subst 49823 49825 49764 49851 49855
+ 127 49500
+ 3779 49857
+ 142 49503
+ 14559 49859
= 49860 14622
= 49859 1
+ 127 49499
+ 1 49863
+ 142 49502
+ 5 49865
= 49866 8
= 49865 1
+ 49383 15522
+ 49399 40978
= 49870 49418
refl 49869
law 49872
subst 49871 15522 15486 15523 49873
+ 142 49418
+ 49399 143
= 49875 49876
spec 14075 49383 14076
spec 49877 10970 49878
subst 49868 49869 49817 49874 49879
refl 49864
law 49881
subst 49867 49863 49817 49880 49882
spec 14075 1 14076
spec 40972 49499 49884
subst 49862 49864 49818 49883 49885
refl 49858
law 49887
subst 49861 49857 49818 49886 49888
+ 49711 1
+ 14559 143
= 49890 49891
spec 41058 127 41059
spec 49892 49500 49893
subst 49816 49858 49819 49889 49894
subst 49816 49819 49764 49856 49895
refl 49812
law 49897
subst 49815 49811 49764 49896 49898
+ 49712 1
+ 49400 49890
= 49900 49901
spec 49440 49385 49441
spec 49902 49500 49903
subst 49761 49812 49765 49899 49904
subst 49761 49765 49718 49810 49905
refl 49757
law 49907
subst 49760 49756 49718 49906 49908
+ 49713 1
+ 17 49900
= 49910 49911
spec 49451 49386 49452
spec 49912 49500 49913
subst 49715 49757 49719 49909 49914
subst 49715 49719 49390 49755 49915
+ 49387 48293
+ 49713 49375
= 49918 49910
= 49375 1
* 49493 1
* 49496 5
= 49922 1
* 49492 1
+ 55 49924
* 49495 5
+ 1991 49926
= 49927 1
+ 1 49924
+ 5 49926
= 49930 8
= 49926 1
+ 44096 1053
* 26952 5
+ 49934 1599
= 49935 1
+ 49383 1053
+ 49399 1599
= 49938 49418
refl 49937
law 49940
subst 49939 1053 10970 15460 49941
= 49935 41001
= 49934 1
* 142 10970
* 394 3676
= 49946 1
* 10986 394
spec 10990 394 10992
* 1086 394
* 1051 542
= 49951 14512
refl 49950
law 49953
subst 49952 1086 10986 10997 49954
= 1 49951
spec 11004 394 11010
subst 49956 49950 49945 49957 49954
subst 49947 49950 49948 49955 49958
subst 49947 49948 49383 49949 49959
* 394 1599
= 49961 1053
refl 44097
law 49963
subst 49962 1053 10970 15460 49964
* 26952 1
* 394 1469
= 49966 49967
spec 11008 394 11009
spec 49968 1 49969
subst 49944 44097 49945 49965 49970
subst 49944 49945 49383 49960 49971
refl 49933
law 49973
subst 49943 44096 49383 49972 49974
subst 49936 49937 49499 49942 49975
* 49495 1
+ 49966 1469
= 49977 49978
* 49636 1
* 41852 1
+ 49981 59
= 49980 49982
all 49983
spec 80 15396 4850
spec 49984 394 49985
spec 49979 1 49986
subst 49932 49933 49499 49976 49987
refl 49929
law 49989
subst 49931 49924 49499 49988 49990
+ 1 49926
= 49927 49992
spec 56 1 4850
refl 49925
law 49995
subst 49993 55 1 49994 49996
subst 49928 49929 49500 49991 49997
* 49496 1
+ 55 49977
= 49999 50000
spec 11440 49492 11441
spec 50001 1 50002
subst 49923 49925 49500 49998 50003
= 49375 64
subst 50005 2584 49493 49695 49378
subst 49920 49921 49500 50004 50006
refl 49917
law 50008
subst 49919 48293 49500 50007 50009
+ 1 49375
= 49381 50011
= 49372 1
= 49372 14102
= 49371 1
= 49371 70
refl 49366
law 50017
subst 50016 2584 49493 49695 50018
subst 50015 49526 49394 49560 50019
refl 49367
law 50021
subst 50014 49366 49394 50020 50022
subst 50013 49421 49387 49455 50023
+ 49367 48293
refl 50025
law 50026
subst 50012 49367 49387 50024 50027
subst 49382 49917 49710 50010 50028
subst 49382 49710 49390 49916 50029
subst 49382 49390 49360 49709 50030
subst 49374 48293 17 49380 50031
subst 49365 49367 542 49370 50032
mp 49361 49362 50033
intro 50034
mp 49358 4850 50035
intro 50036
gen 50037
mp 49352 4850 50038
intro 50039
dne 50040
mp 49349 4850 50041
intro 50042
gen 50043
mp 495 49345 50044
intro 50045
dne 50046
mp 509 49339 50047
intro 50048
intro 50049
intro 50050
gen 50051
gen 50052
gen 50053
gen 50054
gen 50055
mp 519 49332 50056
intro 50057
* 696 1181
+ 127 50059
= 50060 1
* 1 4132
* 127 127
* 17 50063
* 1 50064
+ 17 1326
+ 5 50066
+ 50065 50067
+ 44148 50068
+ 50062 50069
+ 64 50070
* 5 1181
+ 50072 127
* 50073 591
+ 50074 17
= 1 50075
= 50075 1
+ 50065 50066
+ 44148 50078
+ 50062 50079
+ 64 50080
+ 50081 5
* 5 1321
* 142 142
* 127 50084
* 5 50085
+ 127 1601
+ 50086 50087
+ 44064 50088
+ 50083 50089
+ 15553 50090
+ 50091 17
= 50092 1
+ 50080 5
+ 64 50094
+ 50090 17
+ 15553 50096
+ 15553 1
= 50097 50098
= 50096 1
+ 50079 5
+ 50062 50101
+ 50089 17
+ 50083 50103
+ 50083 1
= 50104 50105
= 50103 1
+ 50078 5
+ 44148 50108
+ 50088 17
+ 44064 50110
+ 44064 1
= 50111 50112
= 50110 1
+ 50066 5
+ 50065 50115
+ 50087 17
+ 50086 50117
+ 50086 1
= 50118 50119
= 50117 1
+ 5 1326
+ 17 50122
+ 127 25
+ 17 128
= 50124 50125
spec 40973 5 40974
spec 50126 1326 50127
+ 1326 5
+ 17 50129
+ 1601 17
+ 127 50131
= 50132 128
spec 15436 5 15437
refl 50130
law 50135
subst 50133 50129 50122 50134 50136
+ 50087 1
+ 127 15434
= 50138 50139
spec 40990 1326 40991
spec 50140 5 50141
subst 50121 50130 50123 50137 50142
subst 50121 50123 50067 50128 50143
refl 50116
law 50145
subst 50120 50115 50067 50144 50146
+ 50088 1
+ 50086 50138
= 50148 50149
* 394 394
* 142 50151
* 17 50152
+ 50153 5
+ 50154 1
+ 50153 8
= 50155 50156
all 50157
spec 23 50065 4850
spec 50158 50066 50159
spec 50150 5 50160
subst 50114 50116 50068 50147 50161
refl 50109
law 50163
subst 50113 50108 50068 50162 50164
+ 50089 1
+ 44064 50148
= 50166 50167
* 17 15396
+ 50169 5
+ 50170 1
+ 50169 8
= 50171 50172
all 50173
spec 23 44148 4850
spec 50174 50078 50175
spec 50168 5 50176
subst 50107 50109 50069 50165 50177
refl 50102
law 50179
subst 50106 50101 50069 50178 50180
+ 50090 1
+ 50083 50166
= 50182 50183
* 17 1598
+ 50185 5
+ 50186 1
+ 50185 8
= 50187 50188
all 50189
spec 23 50062 4850
spec 50190 50079 50191
spec 50184 5 50192
subst 50100 50102 50070 50181 50193
refl 50095
law 50195
subst 50099 50094 50070 50194 50196
+ 50091 1
+ 15553 50182
= 50198 50199
+ 50129 1
+ 1326 8
= 50201 50202
all 50203
spec 23 64 4850
spec 50204 50080 50205
spec 50200 5 50206
subst 50093 50095 50071 50197 50207
= 50075 42
= 50074 1
+ 44148 17
+ 64 50211
* 50212 14453
+ 44064 127
+ 15553 50214
* 50215 22764
= 50216 1
+ 64 50062
+ 50218 50079
+ 15553 50083
+ 50220 1
+ 15553 50105
= 50221 50222
spec 50204 50062 50205
spec 50223 50079 50224
* 64 14453
* 50211 14453
+ 50226 50227
* 15553 22764
* 50214 22764
+ 50229 50230
= 50231 1
+ 50218 50227
+ 50220 50230
= 50234 50221
= 50230 1
+ 44148 50065
+ 50237 50066
+ 44064 50086
+ 50239 1
+ 44064 50119
= 50240 50241
spec 50174 50065 50175
spec 50242 50066 50243
* 44148 14453
* 17 14453
+ 50245 50246
* 44064 22764
* 127 22764
+ 50248 50249
= 50250 1
+ 50237 50246
+ 50239 50249
= 50253 50240
= 50249 1
+ 8874 1326
+ 11043 1601
= 50257 15435
refl 50256
law 50259
subst 50258 8874 17 11057 50260
spec 11064 127 11070
subst 50255 50256 50066 50261 50262
refl 50252
law 50264
subst 50254 50246 50066 50263 50265
+ 1 50249
= 50250 50267
= 50248 1
* 44148 51
* 44148 127
+ 50270 50271
* 44064 51
* 44064 142
+ 50273 50274
= 50275 1
+ 44148 50271
+ 44064 50274
= 50278 50112
= 50274 1
* 1326 127
* 1 50281
* 1601 142
* 5 50283
= 50284 59
spec 44204 127 44205
refl 50282
law 50287
subst 50285 50281 50064 50286 50288
* 44064 1
* 5 44202
= 50290 50291
spec 85 1326 10991
spec 50292 127 50293
subst 50280 50282 50065 50289 50294
refl 50277
law 50296
subst 50279 50271 50065 50295 50297
+ 1 50274
= 50275 50299
spec 53 44148 4850
refl 50272
law 50302
subst 50300 50270 44148 50301 50303
subst 50276 50277 50237 50298 50304
* 44064 246
+ 50273 50290
= 50306 50307
* 50169 8
* 50169 5
* 50169 1
+ 50310 50311
= 50309 50312
all 50313
spec 74 44148 4850
spec 50314 51 50315
spec 50308 127 50316
subst 50269 50272 50237 50305 50317
refl 50247
law 50319
subst 50268 50245 50237 50318 50320
subst 50251 50252 50238 50266 50321
* 50214 1
+ 50290 268
= 50323 50324
* 50170 1
+ 50311 59
= 50326 50327
all 50328
spec 80 44148 4850
spec 50329 17 50330
spec 50325 14453 50331
subst 50236 50247 50238 50322 50332
subst 50236 50238 50079 50244 50333
refl 50233
law 50335
subst 50235 50227 50079 50334 50336
+ 1 50230
= 50231 50338
= 50229 1
* 64 51
* 64 127
+ 50341 50342
* 15553 51
* 15553 142
+ 50344 50345
= 50346 1
+ 64 50342
+ 15553 50345
= 50349 50098
spec 29385 127 29386
refl 50348
law 50352
subst 50350 50342 50062 50351 50353
+ 1 50345
= 50346 50355
spec 53 64 4850
refl 50343
law 50358
subst 50356 50341 64 50357 50359
subst 50347 50348 50218 50354 50360
* 15553 246
+ 50344 29383
= 50362 50363
* 1326 8
* 1326 5
+ 50366 15555
= 50365 50367
all 50368
spec 74 64 4850
spec 50369 51 50370
spec 50364 127 50371
subst 50340 50343 50218 50361 50372
refl 50228
law 50374
subst 50339 50226 50218 50373 50375
subst 50232 50233 50219 50337 50376
* 50215 1
+ 29383 50323
= 50378 50379
* 50129 1
+ 15555 59
= 50381 50382
all 50383
spec 80 64 4850
spec 50384 50211 50385
spec 50380 14453 50386
subst 50217 50228 50219 50377 50387
subst 50217 50219 50081 50225 50388
* 50212 313
* 50215 591
= 50391 50378
refl 50390
law 50393
subst 50392 313 14453 22805 50394
* 1 591
= 50074 50396
= 50073 1
+ 64 44148
+ 50399 17
+ 15553 44064
+ 50401 1
+ 15553 50112
= 50402 50403
spec 50204 44148 50205
spec 50404 17 50405
= 50073 11038
= 50072 1
* 1 50122
* 5 25
+ 15553 59
= 50410 50411
spec 73 5 49578
spec 50412 1326 50413
= 50072 59
= 1181 1
= 1181 42
refl 475
law 50418
subst 50417 378 1326 15691 50419
subst 50416 50129 50122 50134 50420
refl 478
law 50422
subst 50415 475 50122 50421 50423
subst 50408 50409 50399 50414 50424
refl 479
law 50426
subst 50407 478 50399 50425 50427
subst 50398 50400 50212 50406 50428
refl 480
law 50430
subst 50397 479 50212 50429 50431
subst 50210 50390 50213 50395 50432
subst 50210 50213 50081 50389 50433
refl 481
law 50435
subst 50209 480 50081 50434 50436
subst 50077 50082 50071 50208 50437
subst 50076 481 50071 50438 50436
+ 50065 50122
+ 44148 50440
+ 50062 50441
+ 64 50442
+ 17 50443
+ 17 1601
+ 50086 50445
+ 44064 50446
+ 50083 50447
+ 15553 50448
+ 127 50449
= 50450 1
+ 17 50442
+ 64 50452
+ 127 50448
+ 15553 50454
= 50455 50098
= 50454 1
+ 17 50441
+ 50062 50458
+ 127 50447
+ 50083 50460
= 50461 50105
= 50460 1
+ 17 50440
+ 44148 50464
+ 127 50446
+ 44064 50466
= 50467 50112
= 50466 1
+ 50065 50123
+ 127 50445
+ 50086 50471
= 50472 50119
refl 50470
law 50474
subst 50473 50123 50067 50128 50475
+ 127 50119
+ 50086 128
= 50477 50478
spec 40973 50065 40974
spec 50479 50122 50480
subst 50469 50470 50068 50476 50481
refl 50465
law 50483
subst 50468 50464 50068 50482 50484
+ 127 50112
+ 44064 128
= 50486 50487
spec 40973 44148 40974
spec 50488 50440 50489
subst 50463 50465 50069 50485 50490
refl 50459
law 50492
subst 50462 50458 50069 50491 50493
+ 127 50105
+ 50083 128
= 50495 50496
spec 40973 50062 40974
spec 50497 50441 50498
subst 50457 50459 50070 50494 50499
refl 50453
law 50501
subst 50456 50452 50070 50500 50502
+ 127 50098
+ 15553 128
= 50504 50505
spec 40973 64 40974
spec 50506 50442 50507
subst 50451 50453 50071 50503 50508
= 50060 128
= 50059 1
+ 1 4072
+ 51 50512
* 50513 50122
+ 5 20911
+ 51 50515
* 50516 50445
= 50517 1
+ 50062 50237
+ 64 50519
+ 50122 50520
+ 50083 50239
+ 15553 50522
+ 50445 50523
= 50524 1
+ 50065 1326
+ 44148 50526
+ 50062 50527
+ 64 50528
+ 5 50529
+ 50086 1601
+ 44064 50531
+ 50083 50532
+ 15553 50533
+ 17 50534
= 50535 1
+ 5 50528
+ 64 50537
+ 17 50533
+ 15553 50539
= 50540 50098
= 50539 1
+ 5 50527
+ 50062 50543
+ 17 50532
+ 50083 50545
= 50546 50105
= 50545 1
+ 5 50526
+ 44148 50549
+ 17 50531
+ 44064 50551
= 50552 50112
+ 17 50119
+ 50086 25
= 50554 50555
spec 42860 50065 42861
spec 50556 1326 50557
refl 50550
law 50559
subst 50553 50549 50440 50558 50560
+ 17 50112
+ 44064 25
= 50562 50563
spec 42860 44148 42861
spec 50564 50526 50565
subst 50548 50550 50441 50561 50566
refl 50544
law 50568
subst 50547 50543 50441 50567 50569
+ 17 50105
+ 50083 25
= 50571 50572
spec 42860 50062 42861
spec 50573 50527 50574
subst 50542 50544 50442 50570 50575
refl 50538
law 50577
subst 50541 50537 50442 50576 50578
+ 17 50098
+ 15553 25
= 50580 50581
spec 42860 64 42861
spec 50582 50528 50583
subst 50536 50538 50443 50579 50584
+ 1326 50520
+ 5 50586
+ 1601 50523
+ 17 50588
= 50589 25
= 50588 1
+ 1326 50519
+ 64 50592
+ 1601 50522
+ 15553 50594
= 50595 50098
= 50594 1
+ 1326 50237
+ 50062 50598
+ 1601 50239
+ 50083 50600
= 50601 50105
= 50600 1
+ 1326 50065
+ 44148 50604
+ 1601 50086
+ 44064 50606
= 50607 50112
spec 15436 50065 15437
refl 50605
law 50610
subst 50608 50604 50526 50609 50611
+ 1601 50112
+ 44064 15434
= 50613 50614
+ 15396 8
+ 5 41850
= 50616 50617
all 50618
spec 34 1326 4850
spec 50619 44148 50620
spec 50615 50065 50621
subst 50603 50605 50527 50612 50622
refl 50599
law 50624
subst 50602 50598 50527 50623 50625
+ 1601 50105
+ 50083 15434
= 50627 50628
spec 50619 50062 50620
spec 50629 50237 50630
subst 50597 50599 50528 50626 50631
refl 50593
law 50633
subst 50596 50592 50528 50632 50634
+ 1601 50098
+ 15553 15434
= 50636 50637
spec 50619 64 50620
spec 50638 50519 50639
subst 50591 50593 50529 50635 50640
refl 50587
law 50642
subst 50590 50586 50529 50641 50643
+ 50445 1
+ 17 15434
= 50645 50646
spec 49451 1326 49452
spec 50647 50520 50648
subst 50525 50587 50530 50644 50649
subst 50525 50530 50443 50585 50650
* 51 50122
* 50512 50122
+ 50652 50653
* 51 50445
* 50515 50445
+ 50655 50656
= 50657 1
+ 50122 50653
+ 50445 50656
= 50660 50645
= 50656 1
+ 50062 50065
+ 50399 50663
+ 50083 50086
+ 50401 50665
= 50666 1
+ 44148 50663
+ 64 50668
+ 44064 50665
+ 15553 50670
= 50671 50098
+ 44064 50105
+ 50083 50112
= 50673 50674
+ 50169 1
+ 5 50676
= 50172 50677
all 50678
spec 34 44148 4850
spec 50679 50062 50680
spec 50675 50065 50681
refl 50669
law 50683
subst 50672 50668 50519 50682 50684
spec 50404 50663 50405
subst 50667 50669 50520 50685 50686
* 4072 50122
+ 50409 50688
* 5 50445
* 20911 50445
+ 50690 50691
= 50692 1
+ 50399 50688
+ 50401 50691
= 50695 50402
= 50691 1
* 4072 5
* 4072 1326
+ 50698 50699
* 20911 17
* 20911 1601
+ 50701 50702
= 50703 1
+ 50062 50699
+ 50083 50702
= 50706 50105
= 50702 1
* 127 1326
* 1 50709
* 142 1601
* 5 50711
= 50712 59
= 50711 1
* 378 127
* 1180 142
= 50716 10986
refl 50715
law 50718
subst 50717 378 1326 15691 50719
= 1 50716
* 142 268
= 44136 50722
spec 11268 17 11269
spec 50723 127 50724
subst 50721 50715 50709 50725 50719
subst 50714 50715 50281 50720 50726
subst 50714 50281 50064 50286 50727
refl 50710
law 50729
subst 50713 50709 50064 50728 50730
spec 44163 1326 44164
subst 50708 50710 50065 50731 50732
refl 50705
law 50734
subst 50707 50699 50065 50733 50735
+ 1 50702
= 50703 50737
= 50701 1
* 1 163
* 5 161
= 50741 59
refl 50740
law 50743
subst 50742 163 4132 14113 50744
spec 44163 5 44164
subst 50739 50740 50062 50745 50746
refl 50700
law 50748
subst 50738 50698 50062 50747 50749
subst 50704 50705 50663 50736 50750
* 20911 25
+ 50701 44161
= 50752 50753
* 1316 8
* 1316 5
* 1316 1
+ 50756 50757
= 50755 50758
all 50759
spec 74 4072 4850
spec 50760 5 50761
spec 50754 1326 50762
subst 50697 50700 50663 50751 50763
refl 50694
law 50765
subst 50696 50688 50663 50764 50766
+ 1 50691
= 50692 50768
refl 50689
law 50770
subst 50769 50409 50399 50414 50771
subst 50693 50694 50664 50767 50772
* 50515 1
+ 59 44161
= 50774 50775
spec 79 4072 49603
spec 50776 50122 50777
subst 50662 50689 50664 50773 50778
subst 50662 50664 50520 50687 50779
refl 50659
law 50781
subst 50661 50653 50520 50780 50782
+ 1 50656
= 50657 50784
= 50655 1
* 51 1326
+ 1991 50787
* 51 1601
+ 8795 50789
= 50790 1
+ 5 50787
+ 17 50789
= 50793 25
spec 56 1326 4850
refl 50792
law 50796
subst 50794 50787 1326 50795 50797
+ 1 50789
= 50790 50799
refl 50788
law 50801
subst 50800 1991 5 14408 50802
subst 50791 50792 50122 50798 50803
* 51 25
+ 8795 55
= 50805 50806
spec 14425 5 14426
spec 50807 1326 50808
subst 50786 50788 50122 50804 50809
refl 50654
law 50811
subst 50785 50652 50122 50810 50812
subst 50658 50659 50521 50783 50813
* 50516 1
+ 55 50774
= 50815 50816
spec 11440 50512 11441
spec 50817 50122 50818
subst 50518 50654 50521 50814 50819
subst 50518 50521 50443 50651 50820
* 50513 475
* 50516 1181
= 50823 50815
refl 50822
law 50825
subst 50824 475 50122 50421 50826
* 1 1181
= 50059 50828
= 696 1
+ 50512 51
+ 50515 51
= 50832 1
+ 51 4072
+ 1 50834
spec 14590 4072 14592
+ 4072 51
+ 1 50837
+ 20911 51
+ 5 50839
= 50840 8
+ 20911 1
+ 1 20911
= 50842 50843
spec 15 4072 4850
spec 50844 51 50845
refl 50838
law 50847
subst 50841 50837 50834 50846 50848
+ 50515 1
+ 5 50842
= 50850 50851
spec 22 4072 14569
spec 50852 51 50853
subst 50833 50838 50835 50849 50854
subst 50833 50835 50513 50836 50855
s 50512
= 1 50832
+ 50512 0
s 50859
+ 50515 0
s 50861
= 50862 208
add0 50512
law 50864
refl 50860
law 50866
subst 50863 50859 50512 50865 50867
addS 50512 0
law 50869
subst 50833 50860 50857 50868 50870
refl 50831
law 50872
subst 50858 50831 50857 50871 50873
= 696 208
= 598 1
* 14453 1
* 22764 5
= 50878 1
+ 55 268
+ 1991 1084
= 50881 1
+ 1 268
+ 5 1084
= 50884 8
refl 50883
law 50886
subst 50885 268 4072 44169 50887
+ 1 1084
= 50881 50889
refl 50880
law 50891
subst 50890 55 1 49994 50892
subst 50882 50883 50512 50888 50893
spec 22830 1 22831
subst 50879 50880 50512 50894 50895
= 598 64
refl 318
law 50898
subst 50897 313 14453 22805 50899
subst 50876 50877 50512 50896 50900
refl 474
law 50902
subst 50875 318 50512 50901 50903
subst 50830 50857 50831 50874 50904
subst 50830 50831 50513 50856 50905
refl 476
law 50907
subst 50829 474 50513 50906 50908
subst 50511 50822 50514 50827 50909
subst 50511 50514 50443 50821 50910
refl 477
law 50912
subst 50510 476 50443 50911 50913
subst 50061 50444 50071 50509 50914
subst 50061 50071 481 50439 50915
gen 50916
gen 50917
gen 50918
gen 50919
mp 486 50058 50920
intro 50921
imp 453 48974
all 50923
imp 50924 89
all 50925
imp 50926 89
imp 219 50927
all 50928
spec 50928 1 4850
spec 107 1 4850
mp 107 50930 50931
intro 50932
imp 317 48974
all 50934
imp 50935 89
all 50936
imp 50937 89
imp 409 50938
imp 50928 50939
all 50940
imp 2108 464
all 50942
imp 50943 89
all 50944
imp 50945 89
imp 112 50946
ind 50928
s 45055
* 50949 1
* 333 0
s 50951
= 50950 50952
imp 50953 89
all 50954
imp 50955 89
imp 2108 50956
all 50957
spec 50944 0 4850
mp 50958 50959 37612
intro 50960
intro 50961
mp 50947 50948 50962
spec 48257 5 48258
mp 117 50964 33522
mp 409 50965 4850
mp 219 4850 50966
* 31823 17
s 50968
= 48982 50969
imp 50970 89
all 50971
imp 50972 89
imp 33850 50973
all 50974
imp 50975 89
all 50976
imp 50977 89
* 414 5
= 50979 49149
imp 50980 89
all 50981
imp 50982 89
imp 50983 89
all 50984
* 544 5
= 50986 49160
imp 50987 89
all 50988
imp 50989 89
imp 50990 89
all 50991
imp 50992 89
imp 1148 50993
imp 42386 50994
imp 47917 50995
imp 1419 50996
imp 1875 1780
imp 259 50998
all 50999
* 715 5
s 49185
= 51001 51002
imp 51003 89
all 51004
imp 51005 89
imp 51006 89
all 51007
imp 51008 89
imp 409 51009
imp 14707 51010
imp 51000 51011
imp 1464 51012
all 51013
imp 393 4380
imp 259 51015
all 51016
* 748 5
* 2269 1
s 51019
= 51018 51020
imp 51021 89
all 51022
imp 51023 89
imp 51024 89
all 51025
imp 51026 89
imp 409 51027
imp 405 51028
imp 51017 51029
imp 795 51030
all 51031
all 51032
spec 430 127 4850
spec 51033 17 51034
spec 51014 17 51035
spec 50997 5 51036
mp 389 51037 4850
mp 401 51038 4850
mp 42382 51039 42414
mp 770 51040 4850
* 35024 17
s 51042
= 49300 51043
imp 51044 89
all 51045
imp 51046 89
imp 2512 51047
all 51048
imp 51049 89
all 51050
imp 51051 89
* 2668 1
* 35103 17
s 51054
= 51053 51055
imp 51056 89
all 51057
imp 51058 89
imp 2246 51059
all 51060
imp 51061 89
all 51062
imp 51063 89
* 142 51043
+ 51065 17
* 35024 51066
s 51067
= 49300 51068
imp 51069 89
all 51070
imp 51071 89
imp 2512 51072
all 51073
* 17 49149
+ 51075 1
spec 51062 51076 4850
* 748 1
= 51078 5
imp 51079 89
all 51080
imp 51081 89
s 49375
* 49030 51083
* 127 51083
+ 51085 5
* 31823 51086
s 51087
= 1 51068
* 35024 1
s 51090
* 142 51091
+ 51092 1
* 35024 51093
s 51094
* 49276 51091
= 51095 51096
* 35103 1
s 51098
* 5 51099
+ 51100 1
* 35103 51101
s 51102
* 35103 5
s 51104
* 51105 51099
= 51103 51106
all 51107
spec 441 31823 4850
spec 51108 127 51109
spec 51097 5 51110
refl 51088
law 51112
subst 51089 51088 51084 51111 51113
* 49276 51043
= 49300 51115
imp 51116 89
all 51117
imp 51118 89
* 35103 394
s 51120
= 51078 51121
imp 51122 89
all 51123
imp 51124 89
* 51121 5
= 51078 51126
imp 51127 89
all 51128
imp 51129 89
imp 51125 51130
= 49229 17
imp 51132 89
all 51133
imp 51134 89
= 49229 69
imp 51136 89
all 51137
imp 51138 89
imp 51135 51139
all 51140
* 208 542
s 51142
spec 279 51143 4850
spec 51141 49030 51144
spec 51131 51083 51145
= 51053 51121
imp 51147 89
all 51148
imp 51149 89
imp 1468 51150
spec 51151 1 4850
spec 224 142 37151
spec 281 142 27084
mp 2512 51154 4850
mp 817 51153 51155
mp 31132 51156 4850
mp 1189 51152 51157
mp 49304 51146 51158
mp 51119 4850 51159
intro 51160
* 35103 127
s 51162
* 51121 51163
= 51053 51164
imp 51165 89
all 51166
imp 51167 89
subst 967 1 142 4850 5788
* 31204 1
= 51170 5
imp 51171 89
all 51172
imp 51173 89
* 51083 49030
= 1 51115
* 49276 1
* 1 49276
= 51177 51178
spec 66 49030 4850
spec 51179 51083 51180
refl 51084
law 51182
subst 51176 51084 51175 51181 51183
* 22549 1
= 51185 51043
imp 51186 89
all 51187
imp 51188 89
= 51170 51163
imp 51190 89
all 51191
imp 51192 89
* 51163 5
= 51170 51194
imp 51195 89
all 51196
imp 51197 89
imp 51193 51198
* 873 753
s 51200
* 51201 1
= 51202 17
imp 51203 89
all 51204
imp 51205 89
= 51202 69
imp 51207 89
all 51208
imp 51209 89
imp 51206 51210
all 51211
spec 279 3085 4850
spec 51212 51083 51213
spec 51199 49030 51214
* 3085 17
= 51216 51083
spec 51187 17 4850
mp 51217 51218 4850
intro 51219
mp 51189 51215 51220
subst 51174 51175 51084 51184 51221
subst 51168 142 1 51169 51222
mp 51119 4850 51223
intro 51224
mp 31132 51161 51225
intro 51226
dne 51227
subst 51082 51084 51088 51114 51228
intro 51229
gen 51230
mp 51074 51077 51231
intro 51232
mp 51064 4850 51233
intro 51234
gen 51235
mp 50982 4850 51236
intro 51237
dne 51238
mp 51052 4850 51239
intro 51240
gen 51241
mp 50985 51041 51242
intro 51243
dne 51244
mp 50978 4850 51245
intro 51246
gen 51247
mp 50926 50967 51248
intro 51249
dne 51250
intro 51251
intro 51252
gen 51253
mp 50941 50963 51254
mp 50929 50933 51255
intro 51256
intro 51257
gen 51258
gen 51259
mp 473 50922 51260
intro 51261
* 17 37019
+ 51263 5
* 127 51264
s 51265
= 51266 1
* 17 17
* 5 51268
* 1 51269
+ 10954 15553
+ 51270 51271
+ 51 51272
s 378
* 51274 37019
= 1 51275
= 51275 1
+ 51 15553
+ 51 10954
* 51278 51279
+ 51 1326
+ 51 4132
* 51281 51282
= 51283 1
+ 51270 15553
+ 51279 51285
* 5 50064
+ 51287 1326
+ 51282 51288
= 51289 1
+ 10954 51285
+ 51 51291
+ 4132 51288
+ 51 51293
= 51294 246
+ 51287 1
+ 4132 51296
+ 51287 11020
= 51297 51298
+ 1321 8
+ 5 14067
= 51300 51301
all 51302
spec 34 10954 4850
spec 51303 51270 51304
spec 51299 15553 51305
refl 51292
law 51307
subst 51295 51291 51272 51306 51308
+ 51282 1
+ 51 11020
= 51310 51311
spec 5349 10954 5350
spec 51312 51285 51313
subst 51290 51292 51273 51309 51314
* 51 51279
* 15553 51279
+ 51316 51317
* 51 51282
* 1326 51282
+ 51319 51320
= 51321 1
+ 51279 51317
+ 51282 51320
= 51324 51310
= 51320 1
+ 15553 51270
+ 1326 1
+ 1 1326
= 51328 51329
spec 15 15553 4850
spec 51330 51270 51331
* 15553 10954
+ 50344 51333
* 1326 51
* 1326 4132
+ 51335 51336
= 51337 1
+ 15553 51333
+ 1326 51336
= 51340 51328
= 51336 1
* 1 51268
* 5 51343
* 5 50063
* 17 51345
= 51346 1
* 64 51268
spec 29385 51268 29386
* 59 51268
* 69 50063
* 1 50063
= 51351 51352
refl 51350
law 51354
subst 51353 59 64 29371 51355
= 1 51351
spec 84 51268 29395
subst 51357 51350 51344 51358 51355
subst 51347 51350 51348 51356 51359
subst 51347 51348 51270 51349 51360
* 17 10954
* 5 51362
* 127 4132
* 17 51364
= 51365 70
= 51364 1
* 10954 17
spec 11133 17 11134
* 70 17
* 163 127
= 51371 4072
refl 51370
law 51373
subst 51372 70 10954 11051 51374
= 1 51371
spec 11145 17 11151
subst 51376 51370 51362 51377 51374
subst 51367 51370 51368 51375 51378
subst 51367 51368 51343 51369 51379
refl 51363
law 51381
subst 51366 51362 51343 51380 51382
spec 15557 10954 15560
subst 51342 51363 51344 51383 51384
subst 51342 51344 51270 51361 51385
refl 51339
law 51387
subst 51341 51333 51270 51386 51388
+ 1 51336
= 51337 51390
spec 53 15553 4850
refl 51334
law 51393
subst 51391 50344 15553 51392 51394
subst 51338 51339 51327 51389 51395
* 1326 246
+ 51335 15555
= 51397 51398
* 1601 8
+ 44066 44202
= 51400 51401
all 51402
spec 74 15553 4850
spec 51403 51 51404
spec 51399 10954 51405
subst 51326 51334 51327 51396 51406
subst 51326 51327 51285 51332 51407
refl 51323
law 51409
subst 51325 51317 51285 51408 51410
+ 1 51320
= 51321 51412
= 51319 1
* 51 10954
+ 8809 51415
* 51 4132
+ 8809 51417
= 51418 1
+ 51 51415
+ 51 51417
= 51421 246
spec 56 10954 4850
refl 51420
law 51424
subst 51422 51415 10954 51423 51425
+ 1 51417
= 51418 51427
refl 51416
law 51429
subst 51428 8809 51 14414 51430
subst 51419 51420 51279 51426 51431
spec 14421 10954 14427
subst 51414 51416 51279 51432 51433
refl 51318
law 51435
subst 51413 51316 51279 51434 51436
subst 51322 51323 51286 51411 51437
* 51281 1
+ 55 15555
= 51439 51440
spec 11440 15553 11441
spec 51441 51279 51442
subst 51284 51318 51286 51438 51443
subst 51284 51286 51273 51315 51444
* 51278 432
* 51281 37019
= 51447 51439
= 37019 1
+ 10954 51
+ 1 4132
= 11020 51451
spec 15 10954 4850
spec 51452 51 51453
s 10954
+ 4132 51
= 1 51456
= 51456 1
+ 10954 0
s 51459
+ 4132 0
s 51461
= 51462 208
add0 10954
law 51464
refl 51460
law 51466
subst 51463 51459 10954 51465 51467
addS 10954 0
law 51469
subst 51458 51460 51455 51468 51470
refl 51450
law 51472
subst 51457 51450 51455 51471 51473
= 37019 208
refl 432
law 51476
subst 51475 70 10954 11051 51477
subst 51449 51455 51450 51474 51478
subst 51449 51450 51279 51454 51479
refl 51446
law 51481
subst 51448 432 51279 51480 51482
* 1 37019
= 51275 51484
= 51274 1
+ 15553 51
spec 51330 51 51331
s 15553
+ 1326 51
= 1 51490
= 51490 1
+ 15553 0
s 51493
+ 1326 0
s 51495
= 51496 208
add0 15553
law 51498
refl 51494
law 51500
subst 51497 51493 15553 51499 51501
addS 15553 0
law 51503
subst 51492 51494 51489 51502 51504
refl 51487
law 51506
subst 51491 51487 51489 51505 51507
= 51274 208
refl 437
law 51510
subst 51509 69 15553 15565 51511
subst 51486 51489 51487 51508 51512
subst 51486 51487 51278 51488 51513
refl 438
law 51515
subst 51485 437 51278 51514 51516
subst 51277 51446 51280 51483 51517
subst 51277 51280 51273 51445 51518
subst 51276 438 51273 51519 51516
+ 51272 51
+ 4132 1326
+ 51287 51522
+ 51523 51
= 51524 1
+ 51 51271
+ 51270 51526
+ 51287 246
+ 51 51296
= 51528 51529
* 17 50085
+ 51531 8
+ 51531 1
+ 5 51533
= 51532 51534
all 51535
spec 34 51270 4850
spec 51536 51 51537
spec 51530 51271 51538
+ 51271 51
+ 51270 51540
+ 51522 51
+ 51287 51542
= 51543 51296
= 51542 1
+ 10954 51278
+ 4132 246
= 51547 51311
spec 51303 51 51304
spec 51548 15553 51549
+ 10954 51487
+ 4132 51490
= 51552 11020
refl 51551
law 51554
subst 51553 51487 51278 51488 51555
+ 51522 1
+ 4132 51328
= 51557 51558
+ 1321 5
+ 51560 1
= 51561 51300
all 51562
spec 23 10954 4850
spec 51563 15553 51564
spec 51559 51 51565
subst 51545 51551 51546 51556 51566
subst 51545 51546 51526 51550 51567
refl 51541
law 51569
subst 51544 51540 51526 51568 51570
+ 51523 1
+ 51287 51557
= 51572 51573
+ 51531 5
+ 51575 1
= 51576 51532
all 51577
spec 23 51270 4850
spec 51578 51271 51579
spec 51574 51 51580
subst 51525 51541 51527 51571 51581
subst 51525 51527 51273 51539 51582
s 51272
= 1 51524
+ 51272 0
s 51586
+ 51523 0
s 51588
= 51589 208
add0 51272
law 51591
refl 51587
law 51593
subst 51590 51586 51272 51592 51594
addS 51272 0
law 51596
subst 51525 51587 51584 51595 51597
refl 51521
law 51599
subst 51585 51521 51584 51598 51600
= 51266 208
= 51265 1
* 1 15553
+ 51604 5
+ 1 51605
* 17 51606
* 5 1326
+ 51608 17
+ 5 51609
* 127 51610
= 51611 1
* 17 51605
+ 70 51613
* 127 51609
+ 163 51615
= 51616 1
+ 10954 51613
+ 4132 51615
= 51619 11020
= 51615 1
* 17 51604
+ 51622 69
* 127 51608
+ 51624 378
= 51625 1
+ 51270 69
+ 51287 378
= 51628 51296
refl 51627
law 51630
subst 51629 69 15553 15565 51631
+ 1 378
= 51625 51633
= 51624 1
* 17 15553
* 1 51636
* 5 50709
= 51638 59
= 50709 1
* 15553 17
spec 15557 17 15560
* 69 17
= 50715 4072
refl 51643
law 51645
subst 51644 69 15553 15565 51646
= 1 50715
spec 15571 17 15572
subst 51648 51643 51636 51649 51646
subst 51640 51643 51641 51647 51650
subst 51640 51641 51269 51642 51651
refl 51637
law 51653
subst 51639 51636 51269 51652 51654
* 10954 15553
spec 11133 15553 11134
* 70 15553
* 163 1326
= 51659 44148
refl 51658
law 51661
subst 51660 70 10954 11051 51662
= 1 51659
spec 11145 15553 11151
subst 51664 51658 51622 51665 51662
subst 51635 51658 51656 51663 51666
subst 51635 51656 51637 51657 51667
subst 51635 51637 51270 51655 51668
refl 51623
law 51670
subst 51634 51622 51270 51669 51671
subst 51626 51627 51285 51632 51672
+ 51608 1
* 127 51674
+ 51624 268
= 51675 51676
spec 11068 51604 11069
spec 51677 5 51678
subst 51621 51623 51285 51673 51679
refl 51618
law 51681
subst 51620 51613 51285 51680 51682
+ 1 51615
= 51616 51684
refl 51614
law 51686
subst 51685 70 10954 11051 51687
subst 51617 51618 51291 51683 51688
spec 22779 51605 41905
subst 51612 51614 51291 51689 51690
subst 51612 51291 51272 51306 51691
= 51265 268
= 51264 1
+ 51605 1
+ 51609 5
= 51696 1
+ 51604 13
+ 51608 8
+ 5 51674
= 51699 51700
* 17 1601
+ 51702 8
+ 51702 1
+ 5 51704
= 51703 51705
all 51706
spec 34 51604 4850
spec 51707 1 51708
spec 51701 5 51709
+ 51604 8
+ 51608 18
= 51712 51674
refl 51711
law 51714
subst 51713 8 13 43096 51715
+ 51609 1
+ 51608 25
= 51717 51718
+ 51702 5
+ 51720 1
= 51721 51703
all 51722
spec 23 51604 4850
spec 51723 5 51724
spec 51719 1 51725
subst 51697 51711 51698 51716 51726
subst 51697 51698 51606 51710 51727
= 51264 13
= 51263 1
* 5 51279
* 17 51282
= 51732 1
+ 5 51604
spec 14159 51604 14160
* 5 10954
+ 22767 51736
* 17 4132
+ 8874 51738
= 51739 1
+ 5 51736
+ 17 51738
= 51742 25
= 51738 1
* 64 17
spec 29385 17 29386
* 59 17
* 69 127
= 51748 4072
refl 51747
law 51750
subst 51749 59 64 29371 51751
= 1 51748
spec 84 17 29395
subst 51753 51747 51736 51754 51751
subst 51744 51747 51745 51752 51755
subst 51744 51745 51604 51746 51756
refl 51741
law 51758
subst 51743 51736 51604 51757 51759
+ 1 51738
= 51739 51761
refl 51737
law 51763
subst 51762 22767 5 22772 51764
subst 51740 51741 51734 51760 51765
spec 22776 10954 22782
subst 51733 51737 51734 51766 51767
subst 51733 51734 51605 51735 51768
= 51263 70
refl 433
law 51771
subst 51770 432 51279 51480 51772
subst 51730 51731 51605 51769 51773
refl 434
law 51775
subst 51729 433 51605 51774 51776
subst 51694 51695 51606 51728 51777
refl 435
law 51779
subst 51693 434 51606 51778 51780
subst 51603 51607 51272 51692 51781
refl 436
law 51783
subst 51602 435 51272 51782 51784
subst 51267 51584 51521 51601 51785
subst 51267 51521 51273 51583 51786
subst 51267 51273 438 51520 51787
gen 51788
gen 51789
gen 51790
mp 442 51262 51791
intro 51792
* 2110 5
* 3085 1
s 51795
= 51794 51796
imp 51797 89
all 51798
imp 51799 89
imp 51800 89
all 51801
imp 51802 89
= 58 394
imp 51804 89
all 51805
spec 47916 208 4850
spec 250 1 4850
mp 250 51807 51808
imp 41736 89
spec 33610 127 33615
+ 208 5
= 51812 17
spec 451 5 4850
+ 6 17
= 51815 1
+ 246 5
spec 5349 1 5350
spec 5348 5 51818
= 51815 42
refl 51812
law 51821
subst 51820 208 246 11097 51822
subst 51816 51817 14555 51819 51823
subst 51816 14555 7 43107 51824
subst 51816 7 17 4850 51825
mp 51813 51814 51826
intro 51827
mp 453 51811 51828
mp 51810 51829 4850
mp 1148 51809 51830
* 3249 5
s 51185
= 51832 51833
imp 51834 89
all 51835
imp 51836 89
imp 51837 89
all 51838
imp 51839 89
* 2110 1
* 2109 2109
* 2109 51842
s 51843
= 51841 51844
imp 51845 89
all 51846
= 246 2109
imp 51848 89
all 51849
imp 51850 89
spec 376 410 4850
= 246 598
imp 51853 89
all 51854
imp 51855 89
imp 259 51856
imp 45020 51857
spec 266 183 4850
spec 51858 394 51859
mp 33579 51860 49127
mp 1464 51861 4850
mp 51851 51852 51862
* 23091 5
s 51170
= 51864 51865
imp 51866 89
all 51867
imp 51868 89
imp 51869 89
all 51870
imp 51871 89
* 591 3248
* 22753 51873
+ 51874 5
* 3249 51875
= 51876 51833
imp 51877 89
all 51878
imp 51879 89
* 313 2109
* 8930 51881
+ 51882 1
spec 51870 51883 4850
* 2110 51883
* 3085 51882
s 51886
= 51885 51887
spec 51878 51882 4850
= 51876 1
* 2110 51882
+ 51891 51841
* 3249 51874
+ 51893 51832
= 51894 1
+ 51891 51844
* 3248 3248
* 3248 51897
s 51898
+ 51893 51899
= 51900 1
* 543 51882
s 51902
+ 51891 51903
* 1954 51874
s 51905
+ 51893 51906
= 51907 1
+ 2110 543
* 51909 51882
s 51910
+ 3249 1954
* 51912 51874
s 51913
* 1 51874
s 51915
= 51914 51916
= 1 22549
= 22549 1
+ 313 183
* 51920 542
s 51921
* 39624 549
s 51923
= 51924 1
+ 2109 543
s 51926
= 1 51912
+ 3249 1
+ 3248 1
s 51930
= 51929 51931
spec 11 2109 4850
spec 51932 543 51933
refl 51909
law 51935
subst 51928 51909 51927 51934 51936
= 51924 208
* 39624 1
+ 601 318
= 51939 51940
+ 593 5
* 51942 1
+ 35756 59
= 51943 51944
all 51945
spec 80 313 4850
spec 51946 183 51947
spec 51941 542 51948
refl 51922
law 51950
subst 51938 51921 51926 51949 51951
subst 51925 51927 51909 51937 51952
s 5790
= 22549 51954
+ 313 17
s 51956
= 1 39624
addS 313 17
law 51959
refl 51920
law 51961
subst 51958 51920 51957 51960 51962
= 593 208
+ 591 127
= 1 51965
refl 51956
law 51967
subst 51966 51956 142 4850 51968
subst 51964 142 51956 51969 39606
subst 39043 51957 51920 51963 51970
refl 3085
law 51972
subst 51955 591 51920 51971 51973
subst 51919 51922 51909 51953 51974
subst 51918 3085 51909 51975 51973
refl 51911
law 51977
subst 51917 51909 3085 51976 51978
+ 51891 51902
s 51980
+ 51893 51905
s 51982
= 51983 208
= 1 51913
* 51912 1
* 3249 1
* 1954 1
+ 51987 51988
= 51986 51989
+ 23091 5
* 51991 1
* 23091 1
+ 51993 59
= 51992 51994
all 51995
spec 80 2110 4850
spec 51996 543 51997
spec 51990 51882 51998
refl 51910
law 52000
subst 51985 51910 51980 51999 52001
refl 51981
law 52003
subst 51984 51980 51910 52002 52004
addS 51891 51902
law 52006
subst 51908 51981 51911 52005 52007
subst 51908 51911 51887 51979 52008
+ 51893 208
= 51900 52010
= 1 51905
= 51905 1
* 183 8930
* 542 51881
* 52014 52015
* 549 51873
* 1 52017
= 52018 51898
* 313 22753
= 1 52020
= 52020 1
* 313 2010
* 591 37720
= 52024 601
refl 52023
law 52026
subst 52025 2010 542 4850 52027
+ 51608 4132
+ 15553 52029
+ 5 52030
= 1 52024
= 52024 1
+ 5 15553
* 14453 52034
* 22764 50066
= 52036 1
+ 52034 52029
+ 50066 1
+ 17 51328
= 52039 52040
spec 49451 15553 49452
spec 52041 52029 52042
* 51 52034
* 127 52034
+ 52044 52045
* 51 50066
* 142 50066
+ 52047 52048
= 52049 1
+ 52034 52045
+ 50066 52048
= 52052 52039
= 52048 1
+ 4132 51608
= 14067 22770
spec 15 4132 4850
spec 52056 51608 52057
* 127 15553
+ 163 52059
* 142 1326
+ 161 52061
= 52062 1
+ 4132 52059
+ 1321 52061
= 52065 14067
= 52061 1
* 5 378
* 17 1180
= 52069 70
refl 52068
law 52071
subst 52070 378 1326 15691 52072
* 4132 17
spec 44073 17 44074
* 163 17
* 161 127
= 52077 4072
refl 52076
law 52079
subst 52078 163 4132 14113 52080
= 1 52077
spec 44083 17 44084
subst 52082 52076 52059 52083 52080
subst 52067 52076 52074 52081 52084
subst 52067 52074 52068 52075 52085
subst 52067 52068 51608 52073 52086
refl 52064
law 52088
subst 52066 52059 51608 52087 52089
+ 1 52061
= 52062 52091
refl 52060
law 52093
subst 52092 163 4132 14113 52094
subst 52063 52064 52055 52090 52095
* 142 25
+ 161 1086
= 52097 52098
spec 14130 5 14131
spec 52099 15553 52100
subst 52054 52060 52055 52096 52101
subst 52054 52055 52029 52058 52102
refl 52051
law 52104
subst 52053 52045 52029 52103 52105
+ 1 52048
= 52049 52107
= 52047 1
* 51 15553
+ 1991 52110
+ 8795 50787
= 52112 1
+ 5 52110
+ 17 50787
= 52115 25
spec 56 15553 4850
refl 52114
law 52118
subst 52116 52110 15553 52117 52119
+ 1 50787
= 52112 52121
refl 52111
law 52123
subst 52122 1991 5 14408 52124
subst 52113 52114 52034 52120 52125
spec 50807 15553 50808
subst 52109 52111 52034 52126 52127
refl 52046
law 52129
subst 52108 52044 52034 52128 52130
subst 52050 52051 52038 52106 52131
spec 22830 52034 22831
subst 52037 52046 52038 52132 52133
subst 52037 52038 52031 52043 52134
* 14453 2010
* 22764 37720
= 52137 22828
= 37720 1
* 14056 5
* 14453 17
= 52141 1
+ 1991 69
+ 8795 378
= 52144 1
+ 5 69
+ 17 378
= 52147 25
refl 52146
law 52149
subst 52148 69 15553 15565 52150
= 52144 51633
refl 52143
law 52153
subst 52152 1991 5 14408 52154
subst 52145 52146 52034 52151 52155
= 50877 50880
spec 11440 17 11441
spec 52157 5 52158
subst 52142 52143 52034 52156 52159
= 37720 10954
refl 2010
law 52162
subst 52161 183 14056 40599 52163
subst 52139 52140 52034 52160 52164
refl 52136
law 52166
subst 52138 2010 52034 52165 52167
* 1 37720
= 52024 52169
subst 52170 313 14453 22805 52027
subst 52033 52136 52035 52168 52171
subst 52033 52035 52031 52135 52172
subst 52032 52023 52031 52173 52027
* 14056 22758
+ 17 1321
* 14453 52176
= 52177 1
+ 15553 51608
+ 22758 52179
+ 1326 51702
+ 52176 52181
= 52182 1
+ 4132 52179
+ 5 52184
+ 1321 52181
+ 17 52186
= 52187 25
= 52186 1
+ 15553 52055
+ 1321 51702
+ 1326 52191
= 52192 51328
refl 52190
law 52194
subst 52193 52055 52029 52058 52195
+ 1321 51328
+ 1326 14067
= 52197 52198
spec 14248 15553 14249
spec 52199 51608 52200
subst 52189 52190 52030 52196 52201
refl 52185
law 52203
subst 52188 52184 52030 52202 52204
+ 52176 1
= 52206 14244
spec 49451 4132 49452
spec 52207 52179 52208
subst 52183 52185 52031 52205 52209
* 51 22758
* 17 22758
+ 52211 52212
* 51 52176
* 127 52176
+ 52214 52215
= 52216 1
+ 22758 52212
+ 52176 52215
= 52219 52206
= 52215 1
+ 69 51738
* 127 1321
+ 378 52223
= 52224 1
+ 15553 51738
+ 1326 52223
= 52227 51328
= 52223 1
* 15553 127
spec 15557 127 15560
* 378 142
= 52232 10986
refl 51748
law 52234
subst 52233 69 15553 15565 52235
= 1 52232
spec 15571 127 15572
subst 52237 51748 51738 52238 52235
subst 52229 51748 52230 52236 52239
subst 52229 52230 51608 52231 52240
refl 52226
law 52242
subst 52228 51738 51608 52241 52243
+ 1 52223
= 52224 52245
refl 52222
law 52247
subst 52246 69 15553 15565 52248
subst 52225 52226 52179 52244 52249
* 127 25
+ 378 268
= 52251 52252
spec 11068 5 11069
spec 52253 4132 52254
subst 52221 52222 52179 52250 52255
refl 52218
law 52257
subst 52220 52212 52179 52256 52258
+ 1 52215
= 52216 52260
= 52214 1
+ 1991 51417
* 51 1321
+ 8795 52264
= 52265 1
+ 5 51417
+ 17 52264
= 52268 25
spec 56 4132 4850
refl 52267
law 52271
subst 52269 51417 4132 52270 52272
+ 1 52264
= 52265 52274
refl 52263
law 52276
subst 52275 1991 5 14408 52277
subst 52266 52267 22758 52273 52278
spec 50807 4132 50808
subst 52262 52263 22758 52279 52280
refl 52213
law 52282
subst 52261 52211 22758 52281 52283
subst 52217 52218 52180 52259 52284
spec 52157 22758 52158
subst 52178 52213 52180 52285 52286
subst 52178 52180 52031 52210 52287
* 14056 8930
* 14453 22753
= 52290 50877
refl 52289
law 52292
subst 52291 8930 22758 22838 52293
* 1 22753
= 52020 52295
refl 52014
law 52297
subst 52296 183 14056 40599 52298
subst 52022 52289 52175 52294 52299
subst 52022 52175 52031 52288 52300
subst 52022 52031 52023 52174 52301
subst 52022 52023 2109 52028 52302
subst 52021 52014 2109 52303 52298
* 3248 1
= 52305 51898
= 1 52017
= 52017 1
* 802 2109
* 39002 3248
* 1 3248
= 52310 52311
spec 5791 313 5792
refl 52309
law 52314
subst 52312 802 2109 52313 52315
= 1 52310
* 39002 1
* 549 601
= 52318 52319
spec 11287 313 11288
spec 52320 2109 52321
subst 52317 52309 52015 52322 52315
subst 52308 52309 51842 52316 52323
refl 52015
law 52325
subst 52307 52015 51842 52324 52326
refl 51843
law 52328
subst 52306 51842 52015 52327 52329
subst 52019 2109 52014 52304 52330
* 22753 1
* 1954 52332
* 52020 800
= 52333 52334
* 2958 59
* 598 1858
= 52336 52337
all 52338
* 17321 59
* 2169 70
= 52340 52341
all 52342
all 52343
spec 384 183 4850
spec 52344 542 52345
spec 52339 8930 52346
spec 52335 51881 52347
subst 52013 52016 51843 52331 52348
refl 51902
law 52350
subst 52012 51902 51843 52349 52351
refl 51896
law 52353
subst 52011 51843 51902 52352 52354
subst 51901 51904 51887 52009 52355
+ 51893 1
= 51894 52357
refl 51892
law 52359
subst 52358 51841 51844 4850 52360
subst 51895 51896 51887 52356 52361
+ 51874 1
* 3249 52363
+ 51893 51987
= 52364 52365
* 23091 8
+ 51864 51993
= 52367 52368
all 52369
spec 74 2110 4850
spec 52370 51882 52371
spec 52366 1 52372
subst 51890 51892 51887 52362 52373
mp 51888 51889 52374
intro 52375
mp 51880 51884 52376
intro 52377
mp 51872 4850 52378
intro 52379
gen 52380
mp 51847 51863 52381
intro 52382
dne 52383
mp 51840 4850 52384
intro 52385
gen 52386
mp 51806 51831 52387
intro 52388
dne 52389
mp 51803 4850 52390
intro 52391
gen 52392
mp 408 4850 52393
intro 52394
dne 52395
intro 52396
intro 52397
intro 52398
intro 52399
gen 52400
gen 52401
gen 52402
gen 52403
mp 431 51793 52404
intro 52405
* 1180 69
= 52407 1
* 127 83
* 127 69
* 142 52410
= 52411 1
* 127 29384
* 161 163
= 1 52414
spec 44083 70 44084
refl 380
law 52417
subst 52415 380 52413 52416 52418
= 52411 1086
= 52410 1
* 17 163
= 1 52422
= 52422 1
= 52422 70
refl 29384
law 52426
subst 52425 70 10954 11051 52427
subst 52424 51736 51604 51757 52428
subst 52423 29384 51604 52429 52427
* 17 64
= 52059 1
* 1 69
= 52068 59
refl 52433
law 52435
subst 52434 69 15553 15565 52436
* 10954 5
spec 11133 5 11134
* 70 5
= 52076 10954
refl 52440
law 52442
subst 52441 70 10954 11051 52443
= 1 52076
spec 11145 5 11151
subst 52445 52440 52431 52446 52443
subst 52432 52440 52438 52444 52447
subst 52432 52438 52433 52439 52448
subst 52432 52433 51604 52437 52449
= 52410 268
refl 83
law 52452
subst 52451 59 64 29371 52453
subst 52421 52431 51604 52450 52454
subst 52421 51604 29384 52430 52455
refl 52409
law 52457
subst 52420 83 29384 52456 52458
subst 52412 52413 380 52419 52459
spec 50723 59 50724
subst 52408 52409 380 52460 52461
gen 52462
gen 52463
gen 52464
gen 52465
mp 385 52406 52466
intro 52467
* 17 51268
s 52469
= 2410 52470
imp 52471 89
all 52472
imp 52473 89
s 59
* 6 52475
= 52476 371
spec 52472 52475 4850
s 64
* 208 52479
* 1 1
* 1 52481
s 52482
= 52480 52483
* 6 5
s 52485
* 3727 52486
= 52487 1
+ 52481 52482
+ 52481 52489
+ 52481 52490
+ 1 52491
+ 1 52492
+ 1 52493
+ 51 52494
+ 51 52495
* 208 208
* 208 52497
s 52498
* 6 6
* 6 52500
s 52501
= 1 52502
= 52502 1
+ 52495 51
+ 369 370
+ 369 52506
+ 369 52507
+ 5 52508
+ 5 52509
+ 5 52510
+ 51 52511
+ 52512 51
= 52513 1
+ 52494 51
+ 51 52515
+ 52511 51
+ 51 52517
= 52518 246
= 52517 1
+ 51 52493
+ 1 52521
spec 14590 52493 14592
+ 52493 51
+ 1 52524
+ 52510 51
+ 5 52526
= 52527 8
= 52526 1
+ 51 52492
+ 1 52530
spec 14590 52492 14592
+ 52492 51
+ 1 52533
+ 52509 51
+ 5 52535
= 52536 8
= 52535 1
+ 51 52491
+ 1 52539
spec 14590 52491 14592
+ 52491 51
+ 1 52542
+ 52508 51
+ 5 52544
= 52545 8
= 52544 1
+ 51 52490
+ 52481 52548
+ 369 246
+ 369 1
+ 51 52551
= 52550 52552
+ 51268 8
+ 51268 1
+ 5 52555
= 52554 52556
all 52557
spec 34 52481 4850
spec 52558 51 52559
spec 52553 52490 52560
+ 52490 51
+ 52481 52562
+ 52507 51
+ 369 52564
= 52565 52551
= 52564 1
+ 51 52489
+ 52481 52568
spec 52553 52489 52560
+ 52489 51
+ 52481 52571
+ 52506 51
+ 369 52573
= 52574 52551
= 52573 1
+ 51 52482
+ 52481 52577
spec 52553 52482 52560
+ 52482 51
+ 52481 52580
+ 370 51
+ 369 52582
= 52583 52551
+ 370 1
+ 1 370
= 52585 52586
spec 15 52482 4850
spec 52587 51 52588
refl 52581
law 52590
subst 52584 52580 52577 52589 52591
+ 52506 1
+ 369 52585
= 52593 52594
+ 51268 5
+ 52596 1
= 52597 52554
all 52598
spec 23 52481 4850
spec 52599 52482 52600
spec 52595 51 52601
subst 52576 52581 52578 52592 52602
subst 52576 52578 52568 52579 52603
refl 52572
law 52605
subst 52575 52571 52568 52604 52606
+ 52507 1
+ 369 52593
= 52608 52609
spec 52599 52489 52600
spec 52610 51 52611
subst 52567 52572 52569 52607 52612
subst 52567 52569 52548 52570 52613
refl 52563
law 52615
subst 52566 52562 52548 52614 52616
+ 52508 1
+ 369 52608
= 52618 52619
spec 52599 52490 52600
spec 52620 51 52621
subst 52547 52563 52549 52617 52622
subst 52547 52549 52539 52561 52623
refl 52543
law 52625
subst 52546 52542 52539 52624 52626
+ 52509 1
+ 5 52618
= 52628 52629
spec 22 52491 14569
spec 52630 51 52631
subst 52538 52543 52540 52627 52632
subst 52538 52540 52530 52541 52633
refl 52534
law 52635
subst 52537 52533 52530 52634 52636
+ 52510 1
+ 5 52628
= 52638 52639
spec 22 52492 14569
spec 52640 51 52641
subst 52529 52534 52531 52637 52642
subst 52529 52531 52521 52532 52643
refl 52525
law 52645
subst 52528 52524 52521 52644 52646
+ 52511 1
+ 5 52638
= 52648 52649
spec 22 52493 14569
spec 52650 51 52651
subst 52520 52525 52522 52647 52652
subst 52520 52522 52495 52523 52653
refl 52516
law 52655
subst 52519 52515 52495 52654 52656
+ 52512 1
+ 51 52648
= 52658 52659
spec 5349 52494 5350
spec 52660 51 52661
subst 52514 52516 52496 52657 52662
s 52495
= 1 52513
+ 52495 0
s 52666
+ 52512 0
s 52668
= 52669 208
add0 52495
law 52671
refl 52667
law 52673
subst 52670 52666 52495 52672 52674
addS 52495 0
law 52676
subst 52514 52667 52664 52675 52677
refl 52505
law 52679
subst 52665 52505 52664 52678 52680
= 52502 208
= 52501 1
+ 1 52481
+ 1 52684
+ 51 52685
* 246 52686
+ 5 369
+ 5 52688
+ 51 52689
* 5345 52690
= 52691 1
+ 1 52490
+ 52686 52693
+ 5 52507
+ 52690 52695
= 52696 1
+ 52685 52693
+ 51 52698
+ 52689 52695
+ 51 52700
= 52701 246
= 52700 1
+ 52684 52693
+ 1 52704
+ 52688 52695
+ 5 52706
= 52707 8
= 52706 1
+ 52481 52693
+ 1 52710
+ 369 52695
+ 5 52712
= 52713 8
+ 369 8
+ 5 52551
= 52715 52716
spec 52558 1 52559
spec 52717 52490 52718
refl 52711
law 52720
subst 52714 52710 52492 52719 52721
+ 52688 1
= 52723 52716
spec 22 52481 14569
spec 52724 52693 52725
subst 52709 52711 52493 52722 52726
refl 52705
law 52728
subst 52708 52704 52493 52727 52729
+ 52689 1
+ 5 52723
= 52731 52732
spec 22 52684 14569
spec 52733 52693 52734
subst 52703 52705 52494 52730 52735
refl 52699
law 52737
subst 52702 52698 52494 52736 52738
+ 52690 1
+ 51 52731
= 52740 52741
spec 5349 52685 5350
spec 52742 52693 52743
subst 52697 52699 52495 52739 52744
* 51 52686
* 1 52686
+ 52746 52747
* 51 52690
* 5 52690
+ 52749 52750
= 52751 1
+ 52686 52747
+ 52690 52750
= 52754 52740
= 52750 1
* 1 52685
+ 52 52757
* 5 52689
+ 22767 52759
= 52760 1
+ 1 52757
+ 5 52759
= 52763 8
= 52759 1
* 1 52684
+ 52481 52766
* 5 52688
+ 369 52768
= 52769 52551
* 5 8
+ 369 59
= 52771 52772
spec 73 1 49578
spec 52773 52481 52774
refl 52767
law 52776
subst 52770 52766 52489 52775 52777
spec 52773 52684 52774
subst 52765 52767 52490 52778 52779
refl 52762
law 52781
subst 52764 52757 52490 52780 52782
+ 1 52759
= 52760 52784
refl 52758
law 52786
subst 52785 52 1 40771 52787
subst 52761 52762 52693 52783 52788
spec 49592 52685 49593
subst 52756 52758 52693 52789 52790
refl 52753
law 52792
subst 52755 52747 52693 52791 52793
+ 1 52750
= 52751 52795
= 52749 1
* 51 52685
+ 8809 52798
* 51 52689
+ 8809 52800
= 52801 1
+ 51 52798
+ 51 52800
= 52804 246
= 52800 1
* 51 52684
+ 55 52807
* 51 52688
+ 1991 52809
= 52810 1
+ 1 52807
+ 5 52809
= 52813 8
= 52809 1
* 51 52481
+ 55 52816
* 51 369
+ 1991 52818
= 52819 1
+ 1 52816
+ 5 52818
= 52822 8
spec 56 52481 4850
refl 52821
law 52825
subst 52823 52816 52481 52824 52826
+ 1 52818
= 52819 52828
refl 52817
law 52830
subst 52829 55 1 49994 52831
subst 52820 52821 52684 52827 52832
spec 14425 1 14426
spec 14424 52481 52834
subst 52815 52817 52684 52833 52835
refl 52812
law 52837
subst 52814 52807 52684 52836 52838
+ 1 52809
= 52810 52840
refl 52808
law 52842
subst 52841 55 1 49994 52843
subst 52811 52812 52685 52839 52844
spec 14424 52684 52834
subst 52806 52808 52685 52845 52846
refl 52803
law 52848
subst 52805 52798 52685 52847 52849
+ 1 52800
= 52801 52851
refl 52799
law 52853
subst 52852 8809 51 14414 52854
subst 52802 52803 52686 52850 52855
spec 14421 52685 14427
subst 52797 52799 52686 52856 52857
refl 52748
law 52859
subst 52796 52746 52686 52858 52860
subst 52752 52753 52694 52794 52861
spec 11440 1 11441
spec 11439 52686 52863
subst 52692 52748 52694 52862 52864
subst 52692 52694 52495 52745 52865
* 246 52497
* 5345 52500
= 52868 11437
= 52500 1
* 246 246
* 5345 5345
= 52872 1
+ 246 52684
spec 5348 52684 51818
* 1 246
+ 14419 52876
* 5 5345
+ 14388 52878
= 52879 1
+ 246 52876
+ 5345 52878
= 52882 5346
= 52878 1
+ 52 52481
+ 22767 369
+ 1 369
= 52886 52887
refl 52885
law 52889
subst 52888 52 1 40771 52890
spec 49592 1 49593
subst 52884 52885 52684 52891 52892
refl 52881
law 52894
subst 52883 52876 52684 52893 52895
+ 1 52878
= 52879 52897
= 14388 1
= 14402 1
+ 51 55
= 14405 246
refl 52901
law 52903
subst 52902 55 1 49994 52904
+ 1 1991
= 14402 52906
refl 14420
law 52908
subst 52907 8809 51 14414 52909
subst 52900 52901 246 52905 52910
spec 14421 1 14427
subst 52899 14420 246 52911 52912
refl 52877
law 52914
subst 52898 14419 246 52913 52915
subst 52880 52881 52874 52896 52916
spec 11439 246 52863
subst 52873 52877 52874 52917 52918
subst 52873 52874 52686 52875 52919
* 246 208
* 5345 6
= 52922 11437
refl 52921
law 52924
subst 52923 208 246 11097 52925
= 52500 11200
refl 52497
law 52928
subst 52927 208 246 11097 52929
subst 52870 52921 52871 52926 52930
subst 52870 52871 52686 52920 52931
refl 52867
law 52933
subst 52869 52497 52686 52932 52934
* 1 52500
= 52501 52936
refl 52498
law 52938
subst 52937 208 246 11097 52939
subst 52683 52867 52687 52935 52940
subst 52683 52687 52495 52866 52941
refl 52499
law 52943
subst 52682 52498 52495 52942 52944
subst 52504 52664 52505 52681 52945
subst 52504 52505 52496 52663 52946
subst 52503 52499 52496 52947 52944
+ 51 246
+ 51 52684
* 52949 52950
+ 51 5345
+ 51 52688
* 52952 52953
= 52954 1
+ 1 52693
+ 51 52956
+ 52950 52957
+ 5 52695
+ 51 52959
+ 52953 52960
= 52961 1
+ 52684 52957
+ 51 52963
+ 52688 52960
+ 51 52965
= 52966 246
= 52965 1
+ 52481 52957
+ 1 52969
+ 369 52960
+ 5 52971
= 52972 8
= 52971 1
+ 52481 52956
+ 51 52975
+ 369 52959
+ 51 52977
= 52978 246
= 52977 1
spec 52717 52693 52718
subst 52980 52711 52493 52722 52981
refl 52976
law 52983
subst 52979 52975 52493 52982 52984
spec 52553 52956 52560
subst 52974 52976 52521 52985 52986
refl 52970
law 52988
subst 52973 52969 52521 52987 52989
spec 52724 52957 52725
subst 52968 52970 52522 52990 52991
subst 52968 52522 52495 52523 52992
refl 52964
law 52994
subst 52967 52963 52495 52993 52995
+ 52953 1
+ 51 52723
= 52997 52998
spec 5349 52684 5350
spec 52999 52957 53000
subst 52962 52964 52496 52996 53001
* 51 52950
* 246 52950
+ 53003 53004
* 51 52953
* 5345 52953
+ 53006 53007
= 53008 1
+ 52950 53004
+ 52953 53007
= 53011 52997
= 53007 1
+ 1 52489
+ 52950 53014
+ 5 52506
+ 52953 53016
= 53017 1
+ 52684 53014
+ 51 53019
+ 52688 53016
+ 51 53021
= 53022 246
= 53021 1
+ 52481 53014
+ 1 53025
+ 369 53016
+ 5 53027
= 53028 8
spec 52717 52489 52718
refl 53026
law 53031
subst 53029 53025 52693 53030 53032
spec 52724 53014 52725
subst 53024 53026 52956 53033 53034
refl 53020
law 53036
subst 53023 53019 52956 53035 53037
spec 52999 53014 53000
subst 53018 53020 52957 53038 53039
* 1 52950
+ 53003 53041
* 5 52953
+ 53006 53043
= 53044 1
+ 52950 53041
+ 52953 53043
= 53047 52997
= 53043 1
+ 52 52766
+ 22767 52768
= 53051 1
+ 1 52766
+ 5 52768
= 53054 8
refl 53053
law 53056
subst 53055 52766 52489 52775 53057
+ 1 52768
= 53051 53059
refl 53050
law 53061
subst 53060 52 1 40771 53062
subst 53052 53053 53014 53058 53063
spec 49592 52684 49593
subst 53049 53050 53014 53064 53065
refl 53046
law 53067
subst 53048 53041 53014 53066 53068
+ 1 53043
= 53044 53070
= 53006 1
+ 8809 52807
+ 8809 52809
= 53074 1
+ 51 52807
+ 51 52809
= 53077 246
refl 53076
law 53079
subst 53078 52807 52684 52836 53080
= 53074 52840
refl 53073
law 53083
subst 53082 8809 51 14414 53084
subst 53075 53076 52950 53081 53085
spec 14421 52684 14427
subst 53072 53073 52950 53086 53087
refl 53042
law 53089
subst 53071 53003 52950 53088 53090
subst 53045 53046 53015 53069 53091
spec 11439 52950 52863
subst 53013 53042 53015 53092 53093
subst 53013 53015 52957 53040 53094
refl 53010
law 53096
subst 53012 53004 52957 53095 53097
+ 1 53007
= 53008 53099
refl 53005
law 53101
subst 53100 53003 52950 53088 53102
subst 53009 53010 52958 53098 53103
* 52952 1
+ 55 11437
= 53105 53106
spec 11440 246 11441
spec 53107 52950 53108
subst 52955 53005 52958 53104 53109
subst 52955 52958 52496 53002 53110
* 208 1
s 53112
* 52949 53113
* 52952 52486
= 53115 53105
= 52486 1
+ 52684 51
+ 52688 51
= 53119 1
+ 51 52481
+ 1 53121
spec 14590 52481 14592
+ 52481 51
+ 1 53124
+ 369 51
+ 5 53126
= 53127 8
= 52551 52887
spec 15 52481 4850
spec 53129 51 53130
refl 53125
law 53132
subst 53128 53124 53121 53131 53133
spec 52724 51 52725
subst 53120 53125 53122 53134 53135
subst 53120 53122 52950 53123 53136
s 52684
= 1 53119
+ 52684 0
s 53140
+ 52688 0
s 53142
= 53143 208
add0 52684
law 53145
refl 53141
law 53147
subst 53144 53140 52684 53146 53148
addS 52684 0
law 53150
subst 53120 53141 53138 53149 53151
refl 53118
law 53153
subst 53139 53118 53138 53152 53154
= 52486 208
= 52485 1
* 246 1
* 5345 5
= 53159 1
+ 55 52481
+ 1991 369
= 53162 52887
refl 53161
law 53164
subst 53163 55 1 49994 53165
spec 11439 1 52863
subst 53160 53161 52684 53166 53167
= 52485 64
refl 53112
law 53170
subst 53169 208 246 11097 53171
subst 53157 53158 52684 53168 53172
refl 53113
law 53174
subst 53156 53112 52684 53173 53175
subst 53117 53138 53118 53155 53176
subst 53117 53118 52950 53137 53177
refl 53114
law 53179
subst 53116 53113 52950 53178 53180
* 1 52486
= 52487 53182
s 208
= 3727 1
+ 246 51
+ 5345 51
= 53187 1
+ 51 11075
+ 51 11078
= 53190 246
refl 53189
law 53192
subst 53191 11075 246 11077 53193
spec 5348 51 51818
subst 53188 53189 52949 53194 53195
s 246
= 1 53187
+ 246 0
s 53199
+ 5345 0
s 53201
= 53202 208
add0 246
law 53204
refl 53200
law 53206
subst 53203 53199 246 53205 53207
addS 246 0
law 53209
subst 53188 53200 53197 53208 53210
refl 53186
law 53212
subst 53198 53186 53197 53211 53213
= 3727 208
refl 53184
law 53216
subst 53215 208 246 11097 53217
subst 53185 53197 53186 53214 53218
subst 53185 53186 52949 53196 53219
* 53184 53113
refl 53221
law 53222
subst 53183 53184 52949 53220 53223
subst 52488 53114 52951 53181 53224
subst 52488 52951 52496 53111 53225
subst 52488 52496 52499 52948 53226
subst 52484 208 5 10269 53227
mp 52477 52478 53228
intro 53229
mp 52474 4850 53230
intro 53231
gen 53232
mp 211 46978 53233
intro 53234
dne 53235
intro 53236
gen 53237
mp 377 52468 53238
intro 53239
spec 213 1 4850
mp 207 53241 45316
intro 53242
gen 53243
mp 368 53240 53244
intro 53245
imp 346 89
all 53247
= 48277 17
imp 53249 89
all 53250
imp 53251 89
imp 53252 89
imp 646 53253
imp 53254 89
imp 53255 89
all 53256
imp 53257 89
* 208 5
spec 330 53259 4850
spec 53258 17 53260
imp 36531 89
spec 36530 1 4850
imp 48284 654
* 411 1
+ 53265 5
= 53266 542
imp 53267 89
all 53268
imp 53269 89
imp 53270 89
imp 3160 53271
imp 53272 89
imp 53273 3169
all 53274
= 339 549
imp 53276 89
all 53277
imp 53278 89
imp 53279 89
imp 337 53280
imp 53281 89
imp 53282 7321
all 53283
all 53284
spec 359 127 4850
spec 53285 17 53286
spec 53275 5 53287
spec 53264 1 53288
mp 346 53289 4850
mp 355 53263 53290
intro 53291
mp 53262 4850 53292
intro 53293
gen 53294
mp 53248 53261 53295
intro 53296
dne 53297
gen 53298
gen 53299
gen 53300
mp 366 53246 53301
intro 53302
mp 345 4850 48403
intro 53304
dne 53305
mp 337 4850 53306
mp 343 4850 4850
intro 53308
intro 53309
mp 345 4850 53310
intro 53311
dne 53312
spec 494 1 4850
= 1 48416
subst 53315 339 142 4850 48424
subst 14989 339 348 48425 53316
mp 349 53314 53317
intro 53318
mp 496 4850 53319
intro 53320
gen 53321
mp 342 53313 53322
intro 53323
dne 53324
mp 352 53307 53325
intro 53326
intro 53327
gen 53328
gen 53329
gen 53330
gen 53331
mp 360 53303 53332
intro 53333
= 319 183
imp 53335 89
all 53336
imp 53337 89
imp 53338 89
imp 317 53339
imp 53340 89
imp 53341 89
all 53342
imp 53343 89
imp 329 53344
all 53345
= 46985 0
imp 53347 89
all 53348
imp 53349 89
imp 53350 89
imp 33479 53351
imp 53352 89
imp 53353 89
all 53354
imp 53355 89
ind 329
+ 58 0
= 53358 0
imp 53359 89
all 53360
imp 53361 89
imp 53362 89
imp 250 53363
imp 53364 89
spec 53354 0 4850
mp 250 4850 51808
* 208 0
+ 53368 0
= 53369 0
spec 53360 0 4850
* 6 0
+ 53372 0
= 53373 1
mul0 208
law 53375
add0 53368
law 53377
subst 53374 53368 0 53376 53378
mp 53370 53371 53379
intro 53380
mp 53362 53367 53381
intro 53382
mp 53365 53366 53383
intro 53384
mp 53356 53357 53385
+ 601 5
= 53387 313
imp 53388 89
all 53389
imp 53390 89
imp 53391 89
imp 33850 53392
imp 53393 89
imp 53394 89
all 53395
imp 53396 89
mp 323 4850 4850
intro 53398
intro 53399
mp 325 4850 53400
intro 53401
dne 53402
+ 35756 5
= 53404 591
imp 53405 89
all 53406
imp 53407 89
imp 53408 89
imp 2512 53409
imp 53410 89
imp 53411 89
all 53412
imp 53413 89
= 6 313
imp 53415 89
= 19441 591
imp 53417 89
all 53418
imp 53419 89
+ 601 183
= 53421 313
imp 53422 89
all 53423
imp 53424 89
imp 53425 89
imp 53420 53426
imp 53427 89
spec 53412 6 4850
imp 14158 89
imp 53430 33244
imp 2886 53431
spec 225 6 4850
spec 53432 313 53433
mp 47854 53434 4850
mp 53416 53435 4850
mp 53420 4850 53436
+ 318 6
= 53438 183
spec 53423 1 4850
+ 598 183
= 53441 1
s 319
s 48446
= 53444 208
refl 53443
law 53446
subst 53445 319 17 4850 53447
addS 318 5
law 53449
subst 53442 53443 183 53448 53450
mp 53439 53440 53451
intro 53452
mp 53425 53437 53453
intro 53454
mp 53428 53429 53455
intro 53456
mp 53414 4850 53457
intro 53458
+ 601 0
= 53460 313
imp 53461 89
all 53462
imp 53463 89
imp 53464 89
imp 45020 53465
imp 53466 89
spec 53412 0 4850
spec 250 127 4850
mp 45020 4850 53469
* 313 208
+ 53471 0
= 53472 183
spec 53462 208 4850
+ 48843 0
= 53475 1
+ 318 313
= 48688 1
+ 64 1
+ 64 183
= 53479 53480
subst 2622 6 313 4850 17231
subst 22943 313 6 53482 23109
+ 58 6
refl 53484
law 53485
subst 53481 6 313 53483 53486
subst 53478 53438 183 53451 53487
mulS 313 1
law 53489
add0 53471
law 53491
subst 53476 53471 53477 53490 53492
subst 53476 53477 183 53488 53493
mp 53473 53474 53494
intro 53495
mp 53464 53470 53496
intro 53497
mp 53467 53468 53498
intro 53499
mp 53414 4850 53500
intro 53501
mp 53416 53459 53502
intro 53503
dne 53504
mp 53414 4850 53505
intro 53506
gen 53507
mp 322 53403 53508
intro 53509
dne 53510
intro 53511
mp 325 4850 48579
intro 53513
dne 53514
mp 317 53512 53515
mp 53397 4850 53516
intro 53517
gen 53518
mp 328 4850 53519
intro 53520
dne 53521
intro 53522
gen 53523
mp 53346 53386 53524
gen 53525
mp 331 53334 53526
intro 53527
= 8 313
imp 53529 89
all 53530
imp 53531 89
imp 53532 298
imp 259 53533
all 53534
imp 53535 302
imp 53536 89
imp 53537 89
imp 259 53538
imp 53539 89
imp 53540 89
all 53541
imp 53542 89
imp 310 53543
all 53544
imp 986 298
imp 259 53546
all 53547
imp 53548 215
imp 53549 89
imp 53550 89
imp 259 53551
imp 53552 89
imp 53553 89
all 53554
imp 53555 89
ind 310
= 59 183
imp 53558 89
all 53559
imp 53560 89
imp 986 53561
imp 259 53562
all 53563
imp 117 89
imp 53564 53565
imp 53566 89
imp 53567 89
imp 250 53568
imp 53569 89
spec 53554 208 4850
spec 33584 1 33585
spec 33583 0 53572
mp 259 53573 4850
mp 986 53574 4850
mp 40511 40512 53575
intro 53576
dne 53577
intro 53578
intro 53579
gen 53580
mp 53564 4850 53581
mp 117 53582 33522
intro 53583
mp 53567 53367 53584
intro 53585
mp 53570 53571 53586
intro 53587
mp 53556 53557 53588
= 8 591
imp 53590 89
all 53591
imp 53592 89
imp 53593 298
imp 259 53594
all 53595
imp 665 89
imp 53596 53597
imp 53598 89
imp 53599 89
imp 259 53600
imp 53601 89
imp 53602 89
all 53603
imp 53604 89
* 5 183
= 246 53606
imp 53607 89
all 53608
imp 53609 89
* 17 313
= 59 53611
imp 53612 89
all 53613
imp 53614 89
imp 53532 53615
imp 259 53616
all 53617
= 128 53606
imp 53619 89
all 53620
imp 53621 89
imp 53622 89
imp 53618 53623
imp 53624 89
imp 53625 89
imp 53610 53626
imp 53627 89
spec 53603 11200 4850
spec 266 1 4850
spec 265 6 53630
mp 259 53631 4850
mp 33575 53632 43399
mp 53610 4850 53633
imp 2622 89
spec 43598 183 43600
imp 393 446
imp 259 53637
spec 53638 1 4850
mp 259 53639 4850
spec 281 17 27084
spec 224 183 37151
mp 53532 53642 4850
mp 53635 53643 4850
mp 317 53641 53644
mp 294 53640 53645
mp 298 53636 53646
mp 53615 4850 53647
intro 53648
= 64 53606
spec 53613 5 4850
= 10954 53611
subst 967 1 183 4850 5788
* 1 313
= 318 53654
spec 66 183 4850
spec 53655 5 53656
subst 53652 183 1 53653 53657
mp 53650 53651 53658
intro 53659
mp 53615 4850 53660
intro 53661
mp 53635 53649 53662
intro 53663
dne 53664
intro 53665
intro 53666
gen 53667
mp 53618 4850 53668
= 8 53606
imp 53670 89
all 53671
imp 53672 89
spec 33333 1 33334
spec 42329 11200 53674
mp 136 53675 4850
spec 289 1 4850
spec 288 6 53677
mp 33575 53678 43399
mp 53673 53676 53679
mp 53622 53669 53680
intro 53681
mp 53625 53634 53682
intro 53683
mp 53628 53629 53684
intro 53685
intro 53686
mp 136 4850 4850
intro 53688
intro 53689
mp 303 4850 53690
intro 53691
dne 53692
mp 136 53687 53693
intro 53694
mp 301 4850 4850
intro 53696
intro 53697
mp 303 4850 53698
intro 53699
dne 53700
mp 301 53695 53701
intro 53702
mp 304 4850 4850
intro 53704
intro 53705
mp 306 4850 53706
intro 53707
dne 53708
mp 304 53703 53709
intro 53710
mp 306 4850 47820
intro 53712
dne 53713
mp 259 53711 53714
intro 53715
mp 307 53716 4850
mp 53605 4850 53717
intro 53718
gen 53719
mp 309 4850 53720
intro 53721
dne 53722
intro 53723
gen 53724
mp 53545 53589 53725
gen 53726
mp 312 53528 53727
intro 53728
+ 8874 1
= 53730 69
imp 53731 89
all 53732
imp 53733 89
= 25 8874
imp 53735 89
all 53736
imp 53737 89
= 128 11043
imp 53739 89
all 53740
imp 53741 89
+ 11043 1
= 53743 5
imp 53744 89
all 53745
imp 53746 89
imp 53747 136
imp 53742 53748
spec 42330 22767 42331
spec 53749 59 53750
= 5 22767
spec 48932 22767 48933
= 1 8874
refl 22767
law 53755
subst 53754 22767 5 22772 53756
mp 53752 53753 53757
mp 53738 53751 53758
= 53743 163
imp 53760 89
all 53761
imp 53762 89
imp 259 53763
imp 42382 53764
= 162 1084
imp 53766 89
all 53767
imp 53768 89
imp 123 53769
imp 42386 53770
all 53771
= 44740 163
imp 53773 89
all 53774
imp 53775 89
imp 123 53776
imp 2621 53777
all 53778
all 53779
spec 172 5 4850
spec 53780 5 53781
spec 53772 51 53782
spec 53765 1 53783
mp 44274 53784 44292
mp 259 53785 4850
mp 53734 53759 53786
intro 53787
gen 53788
gen 53789
mp 290 53729 53790
intro 53791
+ 14162 1
= 53793 11078
imp 53794 89
all 53795
imp 53796 89
= 40988 18
imp 53798 89
all 53799
imp 53800 89
imp 53801 2947
all 53802
spec 181 5 4850
spec 53803 1 53804
spec 179 51 53805
= 184 11078
imp 53807 89
all 53808
imp 53809 89
= 53793 183
imp 53811 89
all 53812
imp 53813 89
+ 14456 1
= 53815 313
imp 53816 89
all 53817
imp 53818 89
= 53815 5
imp 53820 89
all 53821
imp 53822 89
imp 2886 53823
imp 53819 53824
+ 14458 1
= 53826 17
imp 53827 89
all 53828
imp 53829 89
= 53826 5
imp 53831 89
all 53832
imp 53833 89
imp 123 53834
imp 53830 53835
all 53836
spec 140 11078 4850
spec 53837 6 53838
spec 53825 11075 53839
= 11078 6
imp 14164 53823
spec 125 11078 4850
spec 53842 6 53843
subst 2622 6 5345 14179 17231
subst 14164 5345 6 53845 14161
mp 53841 53844 53846
mp 53814 53840 53847
= 7 11078
imp 53849 89
all 53850
imp 53851 89
imp 201 2886
imp 33197 53853
spec 17578 208 17579
spec 53854 11075 53855
mp 188 53856 4850
= 208 11075
imp 2931 201
spec 125 208 4850
spec 53859 11075 53860
subst 11079 11075 246 11077 11095
subst 2931 246 11075 53862 11097
mp 53858 53861 53863
mp 53852 53857 53864
mp 53810 53848 53865
mp 53797 53806 53866
intro 53867
gen 53868
gen 53869
mp 283 53792 53870
intro 53871
= 1086 378
imp 53873 89
all 53874
imp 53875 89
* 127 64
= 53877 69
spec 53874 64 4850
* 142 15553
= 53880 1
* 268 5
* 1084 17
= 53883 10954
refl 53882
law 53885
subst 53884 268 17 4850 53886
= 1 53883
spec 11148 5 44174
subst 53888 53882 53877 53889 53886
subst 53881 53882 69 53887 53890
mp 53878 53879 53891
intro 53892
mp 53876 4850 53893
intro 53894
gen 53895
mp 271 4850 53896
intro 53897
dne 53898
intro 53899
gen 53900
gen 53901
gen 53902
mp 280 53872 53903
intro 53904
+ 8809 1
= 53906 69
imp 53907 89
all 53908
imp 53909 89
= 246 8809
imp 53911 89
all 53912
imp 53913 89
= 53906 5
imp 53915 89
all 53916
imp 53917 89
imp 53918 259
imp 53914 53919
spec 33584 8809 33585
spec 53920 59 53921
= 51 8809
imp 36365 259
spec 125 51 4850
spec 53924 8809 53925
= 1 8809
subst 53927 8809 51 14414 9059
mp 53923 53926 53928
mp 53914 53922 53929
= 53906 163
imp 53931 89
all 53932
imp 53933 89
imp 259 53934
imp 523 53935
= 49107 1084
imp 53937 89
all 53938
imp 53939 89
imp 123 53940
imp 389 53941
all 53942
spec 49122 5 49123
spec 53943 51 53944
spec 53936 1 53945
mp 255 53946 4850
mp 259 53947 4850
mp 53910 53930 53948
intro 53949
intro 53950
gen 53951
gen 53952
mp 267 53905 53953
intro 53954
gen 45338
mp 251 53955 53956
intro 53957
imp 132 89
= 236 235
= 235 44044
imp 53961 2899
imp 51810 53962
= 44044 236
imp 53964 1195
imp 2947 53965
all 53966
spec 241 5 4850
spec 53967 17 53968
spec 53963 1 53969
imp 53597 393
spec 221 17 4850
spec 53971 5 53972
mp 53959 53973 4850
mp 405 53970 53974
subst 1414 235 236 4850 11099
mp 53960 53975 53976
subst 940 5 17 53977 8807
mp 37 4850 53978
intro 53979
= 44044 235
imp 53981 14941
imp 147 53982
* 142 208
= 53984 236
imp 53985 15006
imp 31084 53986
all 53987
spec 241 17 4850
spec 53988 5 53989
spec 53983 1 53990
mp 132 53991 4850
mp 237 53992 4850
mp 37 4850 53993
intro 53994
mp 53959 53980 53995
intro 53996
dne 53997
intro 53998
gen 53999
gen 54000
gen 54001
mp 245 53958 54002
intro 54003
= 11200 0
= 142 143
= 1 22791
refl 22789
law 54008
subst 54007 22789 127 22795 54009
subst 54006 0 1 36435 54010
subst 14969 128 17 4850 54011
intro 54012
= 53479 0
= 50098 0
imp 54015 206
spec 233 64 4850
spec 54016 1 54017
+ 15553 5
= 54019 1
= 1 53606
mulS 1 5
law 54022
refl 11200
law 54024
subst 54021 11200 53479 54023 54025
subst 54020 11200 0 4850 54026
mp 54014 54018 54027
mp 206 54013 54028
intro 54029
+ 1413 11200
+ 1413 0
= 54031 54032
+ 1 53606
= 54034 11081
= 53606 0
imp 54035 54036
+ 1 53611
= 54038 13
= 53611 5
imp 54039 54040
all 54041
spec 46 11200 4850
spec 54042 0 54043
spec 54037 1413 54044
+ 1421 53606
= 54046 1
* 128 6
* 40987 183
= 54049 1
* 17 6
* 127 183
= 54052 1
+ 1421 0
= 1 54054
add0 1413
law 54056
refl 54032
law 54058
subst 54055 54032 1413 54057 54059
refl 1413
law 54061
subst 1459 1413 54051 4850 54062
subst 54053 1413 54032 54060 54063
= 54049 14447
refl 54048
law 54066
subst 54065 128 17 4850 54067
subst 54050 54051 54032 54064 54068
+ 64 10957
+ 1 54070
= 1 54049
* 11038 5345
* 41896 14056
= 54074 1
+ 1 64
+ 54076 10957
+ 52034 1
+ 5 50098
= 54078 54079
spec 22 64 14569
spec 54080 10957 54081
* 1 5345
+ 54083 11035
* 5 14056
+ 54085 14094
= 54086 1
+ 54076 11035
+ 52034 14094
= 54089 54078
refl 54088
law 54091
subst 54090 11035 10957 14135 54092
= 54086 14139
= 54085 1
+ 52 64
+ 22767 15553
+ 1 15553
= 54097 54098
refl 54096
law 54100
subst 54099 52 1 40771 54101
spec 49592 5 49593
subst 54095 54096 54076 54102 54103
refl 54084
law 54105
subst 54094 54083 54076 54104 54106
subst 54087 54088 54077 54093 54107
* 41896 1
+ 59 1086
= 54109 54110
spec 79 127 49603
spec 54111 5345 54112
subst 54075 54084 54077 54108 54113
subst 54075 54077 54071 54082 54114
* 11038 6
* 41896 183
= 54117 54109
refl 54116
law 54119
subst 54118 6 5345 14179 54120
subst 54065 128 11038 41908 54067
subst 54050 54116 54073 54121 54122
subst 54050 54073 54071 54115 54123
subst 54072 54048 54071 54124 54067
+ 10957 54076
+ 14060 52034
= 54127 1
+ 64 127
+ 1 54129
+ 4132 54130
+ 15553 142
+ 5 54132
+ 1321 54133
= 54134 1
+ 4132 54129
+ 1 54136
+ 1321 54132
+ 5 54138
= 54139 8
+ 1321 50098
+ 15553 14067
= 54141 54142
spec 14248 64 14249
spec 54143 127 54144
refl 54137
law 54146
subst 54140 54136 54070 54145 54147
spec 14248 1 14249
spec 51302 54129 54149
subst 54135 54137 54071 54148 54150
+ 127 54076
+ 4132 54152
+ 142 52034
+ 1321 54154
= 54155 14067
= 54154 1
+ 127 64
+ 1 54158
+ 142 15553
+ 5 54160
= 54161 8
spec 14103 64 14104
refl 54159
law 54164
subst 54162 54158 54129 54163 54165
spec 40972 64 49884
subst 54157 54159 54130 54166 54167
refl 54153
law 54169
subst 54156 54152 54130 54168 54170
spec 14083 54076 14090
subst 54128 54153 54131 54171 54172
subst 54128 54131 54071 54151 54173
+ 10957 11200
+ 14060 53606
= 54176 14082
= 53606 1
= 53606 59
subst 54179 6 5345 14179 54025
subst 54178 54083 54076 54104 54180
refl 54175
law 54182
subst 54177 11200 54076 54181 54183
= 54046 54034
= 1421 1
= 1421 1086
subst 54187 6 5345 14179 54062
subst 54186 11035 10957 14135 54188
refl 54031
law 54190
subst 54185 1413 10957 54189 54191
subst 54047 54175 54126 54184 54192
subst 54047 54126 54071 54174 54193
subst 54047 54071 54048 54125 54194
subst 54047 54048 54032 54069 54195
mp 54033 54045 54196
mp 54005 54030 54197
mp 14941 4850 54198
intro 54199
gen 54200
mp 131 4850 54201
intro 54202
dne 54203
intro 54204
intro 54205
gen 54206
gen 54207
gen 54208
mp 242 54004 54209
intro 54210
= 43071 0
= 208 0
imp 54212 54213
imp 232 54214
all 54215
= 11081 0
imp 54217 45296
ind 232
mp 54218 54219 45311
= 9 0
nz 8
law 54222
s 18
= 54224 1
= 1 43087
addS 5 1
law 54227
subst 54226 43071 9 54228 43114
subst 54225 43071 0 4850 54229
mp 54221 54223 54230
intro 54231
dne 54232
intro 54233
intro 54234
gen 54235
mp 54216 54220 54236
gen 54237
mp 234 54211 54238
intro 54239
spec 17578 1 17579
spec 33612 5 54241
mp 123 33646 4850
mp 202 54243 4850
mp 201 54242 54244
mp 219 54245 4850
mp 20436 20437 54246
intro 54247
dne 54248
intro 54249
intro 54250
gen 54251
gen 54252
mp 230 54240 54253
intro 54254
mp 207 53241 4850
spec 2902 1 4850
= 42732 1
= 1 148
refl 150
law 54260
subst 54259 150 17 4850 54261
subst 920 17 150 54262 9049
= 42732 143
+ 51 11038
+ 127 208
+ 142 6
= 1 54267
= 54267 1
+ 142 5345
= 54270 1
+ 51 40987
= 54272 246
refl 40611
law 54274
subst 54273 128 11038 41908 54275
spec 14311 1 14312
subst 54271 40611 54265 54276 54277
= 54267 143
refl 54266
law 54280
subst 54279 208 246 11097 54281
subst 54269 43341 54265 54278 54282
subst 54268 54266 54265 54283 54281
+ 22764 5
= 54285 1
spec 42830 1 42831
subst 54286 40611 54265 54276 54287
= 42732 13
refl 695
law 54290
subst 54289 313 14453 22805 54291
subst 54258 40610 54265 54288 54292
subst 54258 54265 54266 54284 54293
subst 54264 208 5 10269 54294
subst 54258 150 17 54263 54295
mp 33300 54257 54296
intro 54297
mp 2904 4850 54298
intro 54299
gen 54300
mp 211 54256 54301
intro 54302
dne 54303
mp 33303 4850 54304
intro 54305
= 127 128
subst 54307 0 1 36435 42437
subst 17310 25 5 4850 54308
mp 37 4850 54309
intro 54310
dne 54311
mp 33303 4850 54312
intro 54313
mp 207 54306 54314
intro 54315
dne 54316
mp 33303 4850 54317
intro 54318
gen 54319
mp 122 4850 54320
intro 54321
dne 54322
intro 54323
intro 54324
gen 54325
gen 54326
mp 226 54255 54327
intro 54328
= 8 183
imp 54330 89
all 54331
imp 54332 89
imp 2703 54333
all 54334
imp 221 54335
all 54336
imp 112 89
imp 54338 986
all 54339
ind 221
mp 112 4850 37606
intro 54342
dne 54343
intro 54344
gen 54345
mp 54340 54341 54346
spec 190 1 4850
spec 189 17 54348
spec 53971 1 4850
spec 33277 1 33278
mp 136 54351 4850
subst 1487 208 5 10269 54352
mp 33303 4850 54353
intro 54354
mp 302 54350 54355
mp 294 54349 54356
subst 53593 208 5 10269 54357
mp 44301 4850 54358
intro 54359
gen 54360
mp 211 54256 54361
intro 54362
dne 54363
mp 54333 4850 54364
intro 54365
spec 112 6 4850
subst 53532 0 1 36435 54367
mp 54333 4850 54368
intro 54369
mp 207 54366 54370
intro 54371
dne 54372
intro 54373
gen 54374
intro 54375
gen 54376
mp 54337 54347 54377
mp 222 54329 54378
intro 54379
imp 54213 89
all 38101
imp 54382 89
imp 54381 54383
imp 213 54384
all 54385
imp 45296 89
= 0 208
imp 54388 89
all 54389
imp 54390 89
imp 54387 54391
ind 213
mp 45296 4850 15111
intro 54394
dne 54395
intro 54396
mp 54392 54393 54397
spec 38101 1 4850
mp 33604 54399 33625
intro 54400
intro 54401
intro 54402
gen 54403
mp 54386 54398 54404
mp 214 54380 54405
intro 54406
mp 201 54242 4850
spec 125 1 4850
spec 124 5 54409
mp 967 54410 33651
mp 219 54408 54411
mp 20436 20437 54412
intro 54413
intro 54414
gen 54415
gen 54416
mp 205 54407 54417
intro 54418
nz 1
law 54420
= 43071 11083
= 825 11081
imp 54423 2929
= 14369 13
= 183 5
imp 54425 54426
all 54427
spec 46 208 4850
spec 54428 0 54429
spec 54424 5 54430
subst 43091 5 11083 42529 4850
subst 43088 7 11083 54432 43117
mp 54422 54431 54433
mp 54213 54421 54434
mp 89 4850 54435
intro 54436
gen 54437
mp 194 4850 54438
intro 54439
dne 54440
intro 54441
gen 54442
mp 197 54419 54443
intro 54444
spec 33195 1 4850
= 40577 208
subst 940 5 25 42169 8807
s 25
s 150
= 1 54450
= 54450 1
+ 42 51
+ 1568 51
= 54454 1
+ 1 14162
+ 5 14456
= 54457 8
refl 54456
law 54459
subst 54458 14162 14056 40584 54460
= 42279 42858
spec 22 17 14569
spec 54462 51 54463
subst 54455 54456 40581 54461 54464
subst 54455 40581 40579 40582 54465
s 42
= 1 54454
+ 42 0
s 54469
+ 1568 0
s 54471
= 54472 208
add0 42
law 54474
refl 54470
law 54476
subst 54473 54469 42 54475 54477
addS 42 0
law 54479
subst 54455 54470 54467 54478 54480
refl 54453
law 54482
subst 54468 54453 54467 54481 54483
= 54450 208
refl 54449
law 54486
subst 54485 25 42 40606 54487
subst 54452 54467 54453 54484 54488
subst 54452 54453 40579 54466 54489
subst 54451 54449 40579 54490 54487
subst 40578 40579 54449 54491 40620
subst 54447 25 5 54448 54492
mp 185 54446 54493
intro 54494
mp 33197 4850 54495
intro 54496
gen 54497
mp 122 4850 54498
intro 54499
dne 54500
intro 54501
gen 54502
gen 54503
mp 191 54445 54504
intro 54505
spec 145 1 4850
+ 128 5
= 54508 18
= 40988 128
= 40987 127
imp 54510 54511
= 42393 8
= 40314 5
imp 54513 54514
all 54515
spec 40 128 4850
spec 54516 17 54517
spec 54512 5 54518
+ 40987 17
= 54520 1
+ 1 1568
+ 148 5
= 1 54523
= 54523 1
+ 1520 5
= 54526 1
+ 5 11038
spec 32 127 49753
+ 17 40987
= 54530 25
refl 42858
law 54532
subst 54531 128 11038 41908 54533
= 42288 14302
spec 49451 127 49452
spec 54535 1 54536
subst 54527 42858 54528 54534 54537
subst 54527 54528 54522 54529 54538
= 54523 13
refl 174
law 54541
subst 54540 150 1568 14324 54542
subst 54525 42279 54522 54539 54543
subst 54524 174 54522 54544 54542
+ 11038 5
+ 41896 17
= 54547 1
+ 1 150
+ 5 148
= 54550 8
refl 54549
law 54552
subst 54551 150 1568 14324 54553
+ 41896 1
= 54555 40971
spec 22 127 14569
spec 54556 5 54557
subst 54548 54549 54522 54554 54558
= 54520 42
refl 54508
law 54561
subst 54560 128 11038 41908 54562
subst 54521 54546 54522 54559 54563
subst 54521 54522 174 54545 54564
subst 54521 174 18 4850 54565
mp 54509 54519 54566
mp 129 54507 54567
intro 54568
mp 147 4850 54569
intro 54570
gen 54571
mp 177 4850 54572
intro 54573
dne 54574
intro 54575
gen 54576
gen 54577
gen 54578
mp 182 54506 54579
intro 54580
+ 4303 1
= 54582 161
imp 54583 89
all 54584
imp 54585 89
+ 9257 1
= 54587 4303
imp 54588 89
all 54589
imp 54590 89
+ 4132 1086
+ 4303 54592
= 54593 161
spec 54589 54592 4850
+ 1321 64
+ 9257 54596
= 54597 4072
= 1 40857
refl 505
law 54600
subst 54599 505 142 4850 54601
subst 1397 142 505 54602 8793
* 40857 5
+ 1321 54604
+ 9257 54605
* 40857 1
= 54606 54607
= 1 40987
refl 128
law 54610
subst 54609 128 17 4850 54611
subst 920 17 128 54612 9049
= 54606 1
+ 4132 1598
+ 10970 54615
+ 64 54616
* 505 128
* 40857 40987
= 1 54619
= 54619 1
* 42064 11038
+ 17 542
* 54623 41896
= 54624 1
+ 64 4132
+ 10970 1598
+ 54626 54627
+ 15553 1321
+ 3676 11182
+ 54629 54630
= 54631 1
+ 4132 54627
+ 64 54633
+ 1321 54630
+ 15553 54635
= 54636 50098
+ 1321 15513
+ 3676 14067
= 54638 54639
spec 14248 10970 14249
spec 54640 1598 54641
refl 54634
law 54643
subst 54637 54633 54616 54642 54644
+ 54629 1
= 54646 54142
spec 50204 4132 50205
spec 54647 54627 54648
subst 54632 54634 54617 54645 54649
* 5 11038
* 394 11038
+ 54651 54652
* 17 41896
* 542 41896
+ 54654 54655
= 54656 1
+ 54626 54652
+ 54629 54655
= 54659 54646
= 54655 1
+ 1053 4303
+ 1599 9257
= 54663 1
+ 10970 4303
+ 3676 9257
= 54666 15513
spec 14513 127 14514
refl 54665
law 54669
subst 54667 4303 1598 54668 54670
+ 1 9257
= 54663 54672
refl 54662
law 54674
subst 54673 1053 10970 15460 54675
subst 54664 54665 54627 54671 54676
spec 14532 1 14533
spec 11026 127 54678
subst 54661 54662 54627 54677 54679
refl 54658
law 54681
subst 54660 54652 54627 54680 54682
+ 1 54655
= 54656 54684
= 54654 1
+ 59 4132
+ 69 1321
= 54688 22770
refl 54687
law 54690
subst 54689 59 64 29371 54691
spec 22780 1 22781
spec 72 127 54693
subst 54686 54687 54626 54692 54694
refl 54653
law 54696
subst 54685 54651 54626 54695 54697
subst 54657 54658 54628 54683 54698
* 54623 1
+ 70 1469
= 54700 54701
* 150 1
+ 268 59
= 54703 54704
all 54705
spec 80 5 4850
spec 54706 394 54707
spec 54702 11038 54708
subst 54625 54653 54628 54699 54709
subst 54625 54628 54617 54650 54710
* 42064 128
* 54623 40987
= 54713 54700
refl 54712
law 54715
subst 54714 128 11038 41908 54716
* 1 40987
= 54619 54718
spec 14503 5 14504
refl 54618
law 54721
subst 54719 505 42064 54720 54722
subst 54621 54712 54622 54717 54723
subst 54621 54622 54617 54711 54724
subst 54620 54618 54617 54725 54722
+ 10970 4132
+ 64 54727
+ 1598 54728
+ 3676 1321
+ 15553 54730
+ 11182 54731
= 54732 1
+ 1598 54727
+ 64 54734
+ 11182 54730
+ 15553 54736
= 54737 50098
= 54736 1
+ 1598 4132
+ 10970 54740
+ 11182 1321
+ 3676 54742
= 54743 15513
+ 1 11182
= 42032 54745
spec 15 1598 4850
spec 54746 4132 54747
refl 54741
law 54749
subst 54744 54740 54615 54748 54750
+ 11182 15513
+ 3676 42032
= 54752 54753
+ 20580 8
+ 5 39904
= 54755 54756
all 54757
spec 34 1598 4850
spec 54758 10970 54759
spec 54754 4132 54760
subst 54739 54741 54616 54751 54761
refl 54735
law 54763
subst 54738 54734 54616 54762 54764
+ 11182 50098
+ 15553 42032
= 54766 54767
spec 54758 64 54759
spec 54768 54727 54769
subst 54733 54735 54617 54765 54770
+ 4132 14148
+ 1598 54772
+ 11182 54605
= 54774 42032
= 54605 1
+ 64 10970
+ 4132 54777
+ 15553 3676
+ 1321 54779
= 54780 1
+ 4132 10970
+ 64 54782
+ 1321 3676
+ 15553 54784
= 54785 50098
spec 52056 10970 52057
refl 54783
law 54788
subst 54786 54782 54727 54787 54789
spec 54143 10970 54144
subst 54781 54783 54728 54790 54791
= 54605 14067
= 54604 1
* 42064 1
* 54623 5
= 54796 1
+ 59 1053
+ 69 1599
= 54799 1
+ 64 1053
+ 15553 1599
= 54802 50098
refl 54801
law 54804
subst 54803 1053 10970 15460 54805
= 54799 41001
refl 54798
law 54808
subst 54807 59 64 29371 54809
subst 54800 54801 54777 54806 54810
spec 54702 1 54708
subst 54797 54798 54777 54811 54812
= 54604 64
refl 14148
law 54815
subst 54814 505 42064 54720 54816
subst 54794 54795 54777 54813 54817
refl 54772
law 54819
subst 54793 14148 54777 54818 54820
subst 54776 54778 54728 54792 54821
refl 54773
law 54823
subst 54775 54772 54728 54822 54824
+ 1 54605
= 54606 54826
+ 4303 54772
refl 54828
law 54829
subst 54827 4303 1598 54668 54830
subst 54614 54773 54729 54825 54831
subst 54614 54729 54617 54771 54832
subst 54614 54617 54618 54726 54833
subst 54608 128 17 54613 54834
subst 54598 505 142 54603 54835
mp 54594 54595 54836
intro 54837
mp 54591 4850 54838
intro 54839
gen 54840
mp 131 4850 54841
intro 54842
dne 54843
mp 54586 4850 54844
intro 54845
gen 54846
mp 146 4850 54847
intro 54848
dne 54849
intro 54850
intro 54851
gen 54852
gen 54853
gen 54854
gen 54855
mp 173 54581 54856
intro 54857
+ 1746 1
= 54859 148
imp 54860 89
all 54861
imp 54862 89
+ 40808 1
= 54864 1746
imp 54865 89
all 54866
imp 54867 89
+ 1746 8
= 54869 148
spec 54866 8 4850
+ 40808 18
= 54872 11038
= 54872 42401
= 54872 1
+ 5 41067
+ 1 54876
+ 505 128
+ 40857 40987
= 1 54879
= 54879 1
+ 42064 11038
+ 54623 41896
= 54883 1
+ 1 41067
+ 5 54885
spec 32 41067 49753
+ 394 11038
+ 5 54888
+ 542 41896
+ 17 54890
= 54891 25
= 54890 1
+ 1 1746
+ 5 40808
= 54895 8
spec 14503 127 14504
refl 54894
law 54898
subst 54896 1746 41067 54897 54899
spec 39472 1 39473
spec 40043 127 54901
subst 54893 54894 54885 54900 54902
refl 54889
law 54904
subst 54892 54888 54885 54903 54905
+ 54623 1
+ 17 2770
= 54907 54908
spec 49451 394 49452
spec 54909 11038 54910
subst 54884 54889 54886 54906 54911
subst 54884 54886 54877 54887 54912
+ 42064 128
+ 54623 40987
= 54915 54907
refl 54914
law 54917
subst 54916 128 11038 41908 54918
+ 1 40987
= 54879 54920
refl 54878
law 54922
subst 54921 505 42064 54720 54923
subst 54881 54914 54882 54919 54924
subst 54881 54882 54877 54913 54925
subst 54880 54878 54877 54926 54923
+ 41067 13
+ 42598 14557
= 54929 1
+ 1 42064
+ 127 54931
+ 5 54623
+ 142 54933
= 54934 1
+ 127 42064
+ 1 54936
+ 142 54623
+ 5 54938
= 54939 8
spec 14303 394 14304
refl 54937
law 54942
subst 54940 54936 54876 54941 54943
spec 40972 42064 49884
subst 54935 54937 54877 54944 54945
+ 394 13
+ 127 54947
+ 542 14557
+ 142 54949
= 54950 143
= 54949 1
+ 1 505
+ 5 40857
= 54954 8
refl 54953
law 54956
subst 54955 505 42064 54720 54957
spec 40043 5 54901
subst 54952 54953 54931 54958 54959
refl 54948
law 54961
subst 54951 54947 54931 54960 54962
+ 42598 1
+ 142 2770
= 54964 54965
spec 14338 394 14339
spec 54966 13 54967
subst 54930 54948 54932 54963 54968
subst 54930 54932 54877 54946 54969
+ 41067 8
+ 42598 18
= 54972 54964
refl 54971
law 54974
subst 54973 8 13 43096 54975
+ 1 18
= 54872 54977
refl 54869
law 54979
subst 54978 1746 41067 54897 54980
subst 54875 54971 54928 54976 54981
subst 54875 54928 54877 54970 54982
subst 54875 54877 54878 54927 54983
subst 54874 128 17 54613 54984
subst 54873 505 142 54603 54985
mp 54870 54871 54986
intro 54987
mp 54868 4850 54988
intro 54989
gen 54990
mp 131 4850 54991
intro 54992
dne 54993
mp 54863 4850 54994
intro 54995
gen 54996
mp 146 4850 54997
intro 54998
dne 54999
intro 55000
intro 55001
gen 55002
gen 55003
gen 55004
gen 55005
mp 160 54858 55006
intro 55007
= 40970 17
spec 2619 8 4850
+ 394 18
= 55011 1
= 55011 13
= 1 40314
subst 55014 40987 127 4850 47522
subst 1447 127 40987 55015 27589
+ 1 41896
+ 40314 5
= 1 55018
= 55018 1
+ 40907 5
= 55021 1
+ 5 14102
spec 32 142 49753
+ 17 505
= 55025 25
refl 40971
law 55027
subst 55026 143 14102 42075 55028
+ 17 2617
= 42300 55030
spec 49451 142 49452
spec 55031 1 55032
subst 55022 40971 55023 55029 55033
subst 55022 55023 55017 55024 55034
= 55018 13
spec 15589 5 15590
refl 40988
law 55038
subst 55036 40987 41896 55037 55039
subst 55020 54555 55017 55035 55040
subst 55019 40988 55017 55041 55039
+ 142 13
+ 394 14557
= 55044 1
+ 5 40314
= 55046 8
refl 54920
law 55048
subst 55047 40987 41896 55037 55049
spec 40044 1 40045
spec 14074 5 55051
subst 55045 54920 55017 55050 55052
= 55011 2617
refl 40970
law 55055
subst 55054 8 13 43096 55056
subst 55012 55043 55017 55053 55057
subst 55012 55017 40988 55042 55058
subst 55013 40987 127 55016 55059
subst 55012 128 17 54613 55060
mp 55009 55010 55061
intro 55062
mp 2621 4850 55063
intro 55064
gen 55065
mp 131 4850 55066
intro 55067
dne 55068
mp 2947 4850 55069
intro 55070
gen 55071
mp 131 4850 55072
intro 55073
dne 55074
intro 55075
intro 55076
gen 55077
gen 55078
gen 55079
mp 141 55008 55080
intro 55081
= 11083 1
spec 121 0 4850
= 14165 1
subst 55085 5 1 4850 14169
mp 55083 55084 55086
intro 55087
intro 55088
gen 55089
gen 55090
mp 126 55082 55091
intro 55092
= 11075 208
spec 115 51 4850
subst 818 208 246 11097 33625
subst 11080 246 208 55096 11077
mp 55094 55095 55097
intro 55098
gen 55099
mp 118 55093 55100
intro 55101
spec 110 1 4850
mp 3 55103 40769
intro 55104
gen 55105
mp 113 55102 55106
intro 55107
= 11081 1
spec 105 0 4850
mp 55109 55110 11087
intro 55111
gen 55112
mp 108 55108 55113
intro 55114
= 40760 0
spec 100 0 4850
mp 55116 55117 40779
intro 55118
gen 55119
mp 103 55115 55120
intro 55121
spec 95 1 4850
mp 56 55123 49994
intro 55124
gen 55125
mp 98 55122 55126
intro 55127
spec 90 51 4850
mp 53 55129 40771
intro 55130
gen 55131
mp 93 55128 55132
intro 55133
* 69 208
* 17 236
= 55135 55136
imp 84 55137
all 55138
* 59 0
* 5 40760
= 55140 55141
ind 84
* 69 0
= 55144 1
= 39813 70
= 1 40752
refl 40760
law 55148
subst 55147 40760 0 40779 55149
refl 40752
law 55151
subst 55146 0 40760 55150 55152
= 1 39813
mul0 5
law 55155
subst 55154 40752 0 55156 55152
subst 15102 40752 55141 55153 55157
mul0 59
law 55159
subst 55145 0 55141 55158 55160
mp 55142 55143 55161
* 378 6
= 55163 1
+ 82 69
* 378 5
+ 55166 378
= 55167 1
+ 83 69
+ 52410 378
= 55170 1
+ 59 5
* 17 55172
+ 69 17
* 127 55174
= 55175 268
= 1 54051
mulS 5 1
law 55178
refl 236
law 55180
subst 55177 236 55172 55179 55181
refl 55173
law 55183
subst 55176 55172 236 55182 55184
= 1 55175
* 127 905
+ 52410 268
= 55187 55188
spec 11068 59 11069
spec 55189 5 55190
subst 55186 55173 55169 55191 55184
subst 55171 55173 55136 55185 55192
= 55167 51633
refl 55165
law 55195
subst 55194 82 83 4850 55196
subst 55168 55169 55136 55193 55197
mulS 69 1
law 55199
subst 55164 55165 55136 55198 55200
intro 55201
gen 55202
mp 55139 55162 55203
gen 55204
gen 55205
mp 87 55134 55206
intro 55207
* 1541 5
= 55209 1
* 1 18
* 5 1541
= 55212 1
+ 10954 64
+ 4132 15553
= 55215 1
+ 70 64
+ 163 15553
= 55218 44655
spec 66 1 4850
spec 65 5 55220
refl 55217
law 55222
subst 55219 64 59 55221 55223
= 55215 54098
spec 65 17 55220
refl 55214
law 55227
subst 55225 10954 70 55226 55228
subst 55216 55217 77 55224 55229
* 5 128
+ 4132 59
= 55231 55232
spec 73 17 49578
spec 55233 5 55234
subst 55213 55214 77 55230 55235
* 1541 1
* 1 1541
= 55237 55238
spec 66 18 4850
spec 55239 1 55240
subst 55210 55211 77 55236 55241
gen 55242
gen 55243
gen 55244
mp 81 55208 55245
intro 55246
* 17 43071
+ 69 235
= 55248 55249
imp 72 55250
all 55251
* 5 11081
+ 59 40752
= 55253 55254
ind 72
* 17 11083
= 55257 1
= 69 1
+ 59 0
+ 69 0
= 55261 905
refl 55260
law 55263
subst 55262 0 40752 55157 55264
= 1 55261
add0 59
law 55267
subst 55266 55260 59 55268 55264
subst 55259 55260 55254 55265 55269
= 55257 70
refl 55253
law 55272
subst 55271 11081 1 11087 55273
subst 55258 59 55254 55270 55274
mp 55255 55256 55275
* 127 43087
= 55277 1
* 17 9
* 127 54224
= 55280 1
+ 68 17
* 127 18
+ 55283 127
= 55284 1
+ 71 17
+ 378 163
+ 55287 127
= 55288 1
+ 70 17
+ 69 55290
+ 163 127
+ 378 55292
= 55293 1149
mulS 17 1
law 55295
subst 1414 235 55290 55296 11099
refl 55291
law 55298
subst 55294 55290 235 55297 55299
+ 55287 1
+ 378 44655
= 55301 55302
+ 44919 1
+ 1180 8
= 55304 55305
all 55306
spec 23 69 4850
spec 55307 70 55308
spec 55303 17 55309
subst 55289 55291 55249 55300 55310
= 55284 11038
refl 55282
law 55313
subst 55312 68 71 4850 55314
subst 55285 55286 55249 55311 55315
mulS 17 8
law 55317
subst 55281 55282 55249 55316 55318
= 55277 268
refl 55248
law 55321
subst 55320 43071 9 54228 55322
subst 55278 55279 55249 55319 55323
intro 55324
gen 55325
mp 55252 55276 55326
gen 55327
gen 55328
mp 75 55247 55329
intro 55330
= 236 53259
imp 65 55332
all 55333
= 40760 48
ind 65
= 40752 1
subst 36454 48 0 36453 36456
subst 55337 0 48 55338 40779
mp 55335 55336 55339
= 54051 1
= 55174 1
+ 64 5
= 1 37857
spec 62 1 4850
spec 61 5 55345
refl 53259
law 55347
subst 55344 53259 55343 55346 55348
= 55174 42
refl 55172
law 55351
subst 55350 59 64 4850 55352
subst 55342 55343 53259 55349 55353
subst 55341 55172 53259 55354 55179
intro 55355
gen 55356
mp 55334 55340 55357
gen 55358
mp 67 55331 55359
intro 55360
* 6 208
+ 236 208
= 55362 55363
imp 61 55364
all 55365
+ 40760 0
= 53368 55367
ind 61
= 53372 1
+ 40752 0
= 1 55371
add0 40760
law 55373
refl 55367
law 55375
subst 55372 55367 40760 55374 55376
subst 15102 40760 55367 55377 55150
subst 55370 0 55367 55378 53376
mp 55368 55369 55379
* 183 6
= 55381 1
+ 2010 183
= 55383 1
+ 60 6
+ 69 5
+ 55386 183
= 55387 1
+ 60 5
s 55389
+ 55386 17
s 55391
= 55392 1
+ 55172 1
s 55394
+ 55174 5
s 55396
= 55397 1
+ 55172 208
+ 55174 6
= 55400 825
refl 55399
law 55402
subst 55401 55172 236 55182 55403
= 1 55400
addS 55172 1
law 55406
subst 55405 55399 55395 55407 55403
subst 55398 55399 55363 55404 55408
= 55392 208
+ 55386 1
+ 905 5
= 55411 55412
+ 475 1
+ 1149 5
= 55414 55415
all 55416
spec 29 59 4850
spec 55417 1 55418
spec 55413 5 55419
refl 55390
law 55421
subst 55410 55389 55394 55420 55422
subst 55393 55395 55363 55409 55423
addS 60 5
law 55425
subst 55388 55390 55363 55424 55426
= 55383 14369
subst 55428 58 60 4850 53486
subst 55384 55385 55363 55427 55429
mulS 6 1
law 55431
subst 55382 53484 55363 55430 55432
intro 55433
gen 55434
mp 55366 55380 55435
gen 55436
mp 63 55361 55437
intro 55438
* 51 208
= 55440 208
imp 56 55441
all 55442
= 20314 0
ind 56
mp 55444 55445 20394
* 51 6
= 55447 1
+ 55 51
+ 1991 51
= 55450 1
+ 55 0
s 55452
+ 1991 0
s 55454
= 55455 1
s 55
= 1992 208
refl 55457
law 55459
subst 55458 55 1 4850 55460
= 55455 208
add0 55
law 55463
refl 55453
law 55465
subst 55462 55452 55 55464 55466
subst 55456 55457 208 55461 55467
addS 55 0
law 55469
subst 55451 55453 208 55468 55470
mulS 51 1
law 55472
subst 55448 55449 208 55471 55473
intro 55474
gen 55475
mp 55443 55446 55476
mp 57 55439 55477
intro 55478
= 22767 1
+ 40760 1
+ 40752 5
= 55482 1
= 55482 13
refl 55481
law 55485
subst 55484 40760 0 40779 55486
subst 55483 2 1 40769 55487
mulS 1 0
law 55489
subst 55480 55481 1 55488 55490
gen 55491
mp 54 55479 55492
intro 55493
* 0 208
= 55495 0
imp 49 55496
all 55497
* 0 0
= 55499 0
ind 49
mul0 0
law 55502
mp 55500 55501 55503
* 0 6
= 55505 1
+ 48 0
+ 1659 0
= 55508 1
add0 48
law 55510
subst 55509 48 0 4850 55511
mulS 0 1
law 55513
subst 55506 55507 0 55512 55514
intro 55515
gen 55516
mp 55498 55504 55517
mp 50 55494 55518
intro 55519
= 128 25
imp 55521 14941
= 143 8
imp 55523 15006
all 55524
spec 40 17 4850
spec 55525 5 55526
spec 55522 1 55527
= 1568 1
spec 14 5 11076
subst 55529 13 8 55530 4850
subst 42421 42 8 55531 40606
mp 36 55528 55532
intro 55533
gen 55534
gen 55535
gen 55536
mp 47 55520 55537
intro 55538
+ 17 208
= 55540 43071
imp 55541 37
imp 38 55542
all 55543
= 11083 11081
imp 55545 119
ind 38
subst 55085 11081 1 11087 4850
subst 1196 11083 1 55548 42529
intro 55549
mp 55546 55547 55550
= 54449 9
inj 25 8
law 55553
+ 127 6
= 55555 1
subst 55556 43071 9 54228 4850
= 1 55555
addS 17 1
law 55559
refl 55540
law 55561
subst 55558 55540 54449 55560 55562
subst 54452 55540 9 55557 55563
mp 55552 55554 55564
mp 36 4850 55565
intro 55566
intro 55567
gen 55568
mp 55544 55551 55569
gen 55570
gen 55571
mp 41 55539 55572
intro 55573
+ 127 18
= 55575 1
+ 1541 5
= 55577 1
= 1558 50125
spec 49451 17 49452
spec 55579 1 55580
= 55577 13
refl 19
law 55583
subst 55582 18 14557 42265 55584
subst 55578 14567 31 55581 55585
= 1 55577
+ 1541 1
= 55588 50124
spec 40990 5 40991
spec 55589 1 55590
subst 55587 19 20 55591 55584
subst 55576 19 31 55586 55592
gen 55593
gen 55594
gen 55595
mp 35 55574 55596
intro 55597
+ 17 13
+ 150 17
= 1 55600
spec 40990 1 40991
spec 49450 5 55602
refl 26
law 55604
subst 55601 26 55599 55603 55605
= 55575 128
refl 20
law 55608
subst 55607 8 13 43096 55609
subst 55576 55599 26 55606 55610
subst 55578 20 26 55611 55591
gen 55612
gen 55613
gen 55614
mp 30 55598 55615
intro 55616
+ 18 208
+ 17 43071
= 55618 55619
imp 21 55620
all 55621
+ 8 0
+ 5 11081
= 55623 55624
ind 21
+ 18 0
= 55627 1
= 18 25
= 1 11083
refl 11081
law 55631
subst 55630 11081 1 11087 55632
subst 55629 1 11081 55633 40498
add0 8
law 55635
subst 55628 8 55624 55634 55636
mp 55625 55626 55637
+ 1541 6
= 55639 1
s 19
s 55577
= 55642 1
s 20
s 55575
= 55645 1
+ 17 9
+ 127 54224
= 55648 128
refl 55647
law 55650
subst 55649 9 43071 54229 55651
= 1 55648
addS 17 8
law 55654
subst 55653 55647 55644 55655 55651
subst 55646 55647 55619 55652 55656
= 55642 208
refl 55641
law 55659
subst 55658 19 20 4850 55660
subst 55643 55644 55619 55657 55661
addS 18 1
law 55663
subst 55640 55641 55619 55662 55664
intro 55665
gen 55666
mp 55622 55638 55667
gen 55668
gen 55669
mp 24 55617 55670
intro 55671
= 43071 51812
imp 14 55673
all 55674
= 11081 2
ind 14
= 1 46469
refl 2
law 55679
subst 55678 2 1 40769 55680
subst 55083 1 2 55681 11087
mp 55676 55677 55682
s 13
= 1 51815
spec 11 1 4850
spec 10 5 55686
subst 55685 51812 55684 55687 51822
= 54224 208
refl 9
law 55690
subst 55689 8 13 4850 55691
subst 54225 55684 51812 55688 55692
subst 43088 9 51812 55693 54228
intro 55694
gen 55695
mp 55675 55683 55696
gen 55697
mp 16 55672 55698
intro 55699
+ 6 208
s 43071
= 55701 55702
imp 10 55703
all 55704
+ 208 0
= 55706 11082
ind 10
+ 6 0
= 55709 1
subst 2927 1 11081 55633 33625
add0 208
law 55712
subst 55710 208 11082 55711 55713
mp 55707 55708 55714
+ 183 6
= 55716 1
s 7
s 43089
= 55719 1
s 9
s 54224
= 55722 208
refl 55721
law 55724
subst 55723 9 43071 54229 55725
= 55719 208
refl 55718
law 55728
subst 55727 7 9 4850 55729
subst 55720 55721 55702 55726 55730
addS 6 1
law 55732
subst 55717 55718 55702 55731 55733
intro 55734
gen 55735
mp 55705 55715 55736
gen 55737
mp 12 55700 55738
intro 55739
+ 0 208
= 55741 208
imp 3 55742
all 55743
= 20411 0
ind 3
mp 55745 55746 20413
+ 0 6
= 55748 1
s 2
s 46469
= 55751 208
refl 55750
law 55753
subst 55752 2 1 4850 55754
addS 0 1
law 55756
subst 55749 55750 208 55755 55757
intro 55758
gen 55759
mp 55744 55747 55760
mp 4 55740 55761"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))))) :=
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
