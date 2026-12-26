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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
= 11 2
imp 42 7
= 3 2
imp 44 7
= 11 3
imp 46 7
= 2 0
= 11 0
imp 48 49
+ 1 3
= 51 2
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
= 57 2
imp 58 7
all 59
imp 60 7
* 2 5
+ 62 3
v n4
= 63 64
imp 65 7
imp 61 66
imp 67 7
imp 68 7
all 69
imp 70 7
imp 55 71
imp 72 7
imp 50 73
imp 74 7
= 3 0
imp 48 76
* 2 11
+ 78 3
= 79 13
imp 80 7
imp 61 81
imp 82 7
imp 83 7
all 84
imp 85 7
imp 55 86
imp 87 7
imp 77 88
imp 89 7
* 5 11
+ 3 3
= 91 92
imp 93 7
all 94
imp 95 7
* 5 5
v n6
* 98 11
+ 97 99
v n5
* 98 3
+ 101 102
= 100 103
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
imp 110 7
all 111
imp 112 7
* 101 11
+ 97 114
* 101 3
+ 98 116
= 115 117
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 113 127
imp 127 113
imp 129 7
imp 128 130
imp 131 7
imp 96 132
imp 132 96
imp 134 7
imp 133 135
imp 136 7
imp 137 7
imp 90 138
imp 139 7
imp 140 7
imp 75 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 47 149
imp 45 150
imp 43 151
imp 41 152
imp 26 153
all 154
all 155
s 2
s 157
= 158 0
= 1 11
imp 159 160
= 51 158
imp 162 7
all 163
imp 164 7
= 4 158
imp 166 7
all 167
imp 168 7
* 158 3
+ 170 1
= 171 5
imp 172 7
all 173
imp 174 7
imp 175 7
imp 169 176
imp 177 7
imp 165 178
imp 179 7
imp 161 180
imp 181 7
* 64 11
+ 97 183
* 64 3
+ 13 185
= 184 186
imp 187 7
all 188
imp 189 7
imp 190 7
all 191
imp 192 7
imp 193 7
all 194
imp 195 7
* 13 11
+ 97 197
* 13 3
+ 64 199
= 198 200
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 196 210
imp 210 196
imp 212 7
imp 211 213
imp 214 7
imp 45 215
imp 182 216
imp 41 217
imp 26 218
all 219
all 220
= 157 11
imp 159 222
+ 158 3
= 224 158
imp 225 7
all 226
imp 227 7
+ 170 157
= 229 5
imp 230 7
all 231
imp 232 7
imp 233 7
imp 228 234
imp 235 7
imp 165 236
imp 237 7
imp 223 238
imp 239 7
= 157 3
imp 159 241
= 229 11
imp 243 7
all 244
imp 245 7
imp 246 7
imp 228 247
imp 248 7
imp 165 249
imp 250 7
imp 242 251
imp 252 7
imp 210 7
imp 196 254
imp 254 196
imp 256 7
imp 255 257
imp 258 7
imp 47 259
imp 253 260
imp 240 261
imp 41 262
imp 26 263
all 264
all 265
imp 266 7
imp 221 267
imp 268 7
imp 156 269"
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
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
imp 245 207
all 246
= 7 17
imp 248 89
all 249
imp 250 89
imp 210 251
all 252
all 253
s 137
+ 255 1
v n5
s 257
= 256 258
imp 259 89
all 260
imp 261 89
* 255 5
+ 263 122
= 264 257
* 255 1
+ 266 17
= 267 257
imp 268 214
imp 265 269
imp 262 270
all 271
all 272
all 273
all 274
all 275
all 276
s 122
+ 278 1
= 279 257
imp 280 89
all 281
imp 282 89
* 137 122
+ 284 17
= 285 257
imp 286 89
imp 283 287
imp 288 89
= 7 257
imp 290 89
all 291
imp 292 89
* 137 5
+ 294 1
= 295 257
imp 296 89
imp 293 297
imp 298 89
= 122 5
= 17 1
imp 301 89
imp 300 302
imp 303 89
imp 299 304
imp 289 305
all 306
all 307
all 308
all 309
all 310
all 311
= 17 0
= 5 122
imp 313 314
= 241 122
imp 316 89
all 317
imp 318 89
= 179 122
imp 320 89
all 321
imp 322 89
* 122 1
+ 324 17
= 325 137
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
imp 319 332
imp 333 89
imp 315 334
imp 335 89
= 1 122
imp 313 337
= 7 122
imp 339 89
all 340
imp 341 89
+ 324 5
= 343 137
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 319 350
imp 351 89
imp 338 352
imp 353 89
imp 354 114
imp 336 355
all 356
all 357
all 358
all 359
s 51
s 361
s 362
= 363 0
= 51 1
imp 364 365
= 241 363
imp 367 89
all 368
imp 369 89
+ 361 1
= 371 363
imp 372 89
all 373
imp 374 89
* 363 1
+ 376 51
= 377 5
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 370 384
imp 385 89
imp 366 386
imp 387 89
= 1 361
imp 389 89
imp 388 390
all 391
imp 183 118
all 393
all 394
= 241 6
imp 396 89
all 397
imp 398 89
all 399
= 361 0
= 1 5
imp 401 402
= 241 361
imp 404 89
all 405
imp 406 89
= 7 361
imp 408 89
all 409
imp 410 89
* 361 1
+ 412 5
= 413 17
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 407 420
imp 421 89
imp 403 422
imp 423 89
= 1 51
imp 202 425
imp 424 426
all 427
all 428
+ 1 1
= 5 430
imp 431 89
all 432
imp 433 89
= 412 5
imp 435 89
all 436
imp 437 89
imp 434 438
imp 438 434
imp 440 89
imp 439 441
imp 442 89
all 443
imp 226 89
all 445
imp 446 89
imp 447 201
all 448
= 324 17
imp 450 89
all 451
imp 452 89
= 324 18
imp 454 89
all 455
imp 456 89
= 324 5
imp 458 89
all 459
imp 460 89
imp 457 461
imp 453 462
all 463
all 464
all 465
imp 457 453
imp 461 467
all 468
all 469
all 470
+ 17 158
+ 0 324
= 472 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
= 70 5
imp 481 89
all 482
imp 483 89
imp 480 484
all 485
all 486
+ 122 294
* 137 1
+ 17 489
= 488 490
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
+ 17 294
+ 122 489
= 498 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 497 506
all 507
all 508
all 509
= 7 278
imp 511 89
all 512
imp 513 89
* 278 1
+ 515 5
= 516 17
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
all 524
imp 525 89
all 526
all 527
+ 69 1
= 529 122
imp 530 89
imp 342 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 245 539
all 540
all 541
= 5 0
imp 313 543
= 7 137
imp 545 89
all 546
imp 547 89
* 122 17
+ 549 1
= 550 137
imp 551 89
imp 548 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 319 557
imp 558 89
imp 544 559
imp 560 89
imp 533 561
all 562
all 563
all 564
all 565
imp 543 201
= 241 17
imp 568 89
all 569
imp 570 89
imp 571 536
imp 572 89
imp 567 573
imp 574 89
imp 575 89
all 576
imp 577 89
all 578
all 579
imp 354 533
imp 561 581
imp 319 582
all 583
all 584
all 585
all 586
imp 354 530
imp 561 588
all 589
all 590
all 591
all 592
= 1 17
imp 543 594
+ 70 5
= 596 122
imp 597 89
all 598
imp 599 89
imp 600 89
imp 251 601
imp 602 89
imp 571 603
imp 604 89
imp 595 605
imp 606 89
+ 137 324
= 472 608
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 607 615
all 616
all 617
all 618
imp 533 354
all 620
all 621
all 622
all 623
imp 607 89
all 625
imp 626 89
all 627
all 628
= 25 69
imp 630 89
all 631
imp 632 89
imp 245 633
all 634
all 635
imp 202 118
imp 484 637
all 638
all 639
+ 17 137
* 257 5
+ 641 642
+ 17 122
* 257 1
+ 644 645
= 643 646
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
+ 137 642
+ 122 645
= 654 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 653 662
all 663
all 664
all 665
all 666
imp 662 653
all 668
all 669
all 670
all 671
imp 484 480
all 673
all 674
+ 122 17
+ 676 489
= 488 677
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 684 461
imp 461 684
imp 686 89
imp 685 687
imp 688 89
all 689
all 690
all 691
+ 644 1
= 693 5
imp 694 89
all 695
imp 696 89
imp 196 697
imp 497 698
all 699
all 700
all 701
+ 5 122
= 179 703
imp 704 89
all 705
imp 706 89
imp 707 118
imp 497 708
all 709
all 710
all 711
imp 342 114
imp 323 713
imp 497 714
all 715
all 716
all 717
+ 122 642
+ 17 645
= 719 720
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
= 654 720
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 727 734
imp 662 735
all 736
all 737
all 738
all 739
+ 17 324
= 472 741
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
all 748
all 749
* 0 5
+ 122 751
+ 17 48
= 752 753
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 114
imp 114 760
imp 762 89
imp 761 763
imp 764 89
all 765
all 766
= 137 0
imp 768 314
= 241 257
imp 770 89
all 771
imp 772 89
= 179 257
imp 774 89
all 775
imp 776 89
+ 645 17
= 778 137
imp 779 89
all 780
imp 781 89
imp 782 89
imp 777 783
imp 784 89
imp 773 785
imp 786 89
imp 769 787
imp 788 89
imp 768 594
+ 645 5
= 791 122
imp 792 89
all 793
imp 794 89
imp 795 89
imp 293 796
imp 797 89
imp 773 798
imp 799 89
imp 790 800
imp 801 89
v n6
* 803 5
+ 257 804
* 803 1
+ 137 806
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 114
imp 114 814
imp 816 89
imp 815 817
imp 818 89
imp 802 819
imp 789 820
all 821
all 822
all 823
all 824
all 825
= 596 0
imp 827 89
all 828
imp 829 89
imp 830 89
imp 251 831
imp 832 89
imp 571 833
imp 834 89
imp 567 835
imp 836 89
imp 837 201
all 838
all 839
= 70 122
imp 841 89
all 842
imp 843 89
imp 201 844
imp 844 201
imp 846 89
imp 845 847
imp 848 89
imp 607 849
all 850
all 851
all 852
+ 137 69
+ 122 70
= 854 855
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 543 337
= 596 137
imp 864 89
all 865
imp 866 89
imp 867 89
imp 251 868
imp 869 89
imp 571 870
imp 871 89
imp 863 872
imp 873 89
imp 874 594
all 875
imp 196 876
imp 862 877
all 878
all 879
all 880
imp 424 201
all 882
imp 434 883
imp 883 434
imp 885 89
imp 884 886
imp 887 89
all 888
imp 434 89
imp 424 425
all 891
imp 890 892
imp 892 890
imp 894 89
imp 893 895
imp 896 89
all 897
+ 156 642
+ 549 645
= 899 900
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 662 907
all 908
all 909
all 910
all 911
* 17 137
+ 913 642
* 17 122
+ 915 645
= 914 916
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 662 923
all 924
all 925
all 926
all 927
+ 122 804
+ 17 806
= 929 930
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
* 257 122
+ 938 804
+ 156 806
= 939 940
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 937 947
imp 814 948
all 949
all 950
all 951
all 952
all 953
imp 401 594
= 413 122
imp 956 89
all 957
imp 958 89
imp 959 89
imp 411 960
imp 961 89
imp 407 962
imp 963 89
imp 955 964
imp 965 89
imp 966 425
all 967
= 1 69
imp 401 969
= 413 549
imp 971 89
all 972
imp 973 89
imp 974 89
imp 411 975
imp 976 89
imp 407 977
imp 978 89
imp 970 979
imp 980 89
imp 981 425
all 982
imp 892 983
imp 968 984
all 985
all 986
= 69 430
imp 988 89
all 989
imp 990 89
= 17 430
imp 992 89
all 993
imp 994 89
imp 995 89
imp 996 434
imp 991 997
imp 997 991
imp 999 89
imp 998 1000
imp 1001 89
all 1002
all 1003
* 361 5
+ 1005 51
= 412 1006
imp 1007 89
all 1008
all 1009
imp 1009 89
imp 1011 89
all 1012
= 1006 430
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
+ 412 51
= 5 1020
imp 1021 89
all 1022
imp 1023 89
imp 890 1024
imp 1024 890
imp 1026 89
imp 1025 1027
imp 1028 89
all 1029
imp 438 89
imp 1024 1031
all 1032
= 5 361
imp 1034 89
imp 484 1035
imp 1024 1036
all 1037
all 1038
* 0 0
+ 1040 1
= 1041 0
imp 1042 89
all 1043
imp 1044 89
* 51 51
= 241 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 196 89
imp 1054 214
all 1055
all 1056
* 5 5
s 1058
+ 1059 1
* 6 6
= 1060 1061
imp 1062 89
all 1063
imp 1064 89
all 1065
+ 1058 1
= 1067 1058
imp 1068 89
all 1069
imp 1070 89
imp 1065 89
imp 1071 1072
imp 1073 89
all 1074
= 1067 17
imp 1076 89
all 1077
imp 1078 89
= 179 1061
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1079 1084
imp 1085 89
= 1067 278
imp 1087 89
all 1088
imp 1089 89
s 278
+ 1091 1
= 1092 1061
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1086 1102
all 1103
all 1104
imp 1086 89
all 1106
imp 1107 89
all 1108
= 5 51
imp 1110 89
= 371 5
imp 1112 89
all 1113
imp 1114 89
= 59 17
imp 1116 89
all 1117
imp 1118 89
imp 425 89
imp 1120 402
imp 1119 1121
all 1122
imp 1123 89
imp 1115 1124
imp 1125 89
imp 1126 89
imp 197 1127
imp 1111 1128
imp 484 1129
all 1130
all 1131
= 371 17
imp 1133 89
all 1134
imp 1135 89
imp 196 1127
imp 1136 1137
imp 484 1138
all 1139
all 1140
= 256 122
imp 1142 89
all 1143
imp 1144 89
s 156
+ 1146 1
= 1147 158
imp 1148 89
all 1149
imp 1150 89
imp 118 1151
imp 571 1152
imp 1145 1153
all 1154
all 1155
all 1156
all 1157
= 7 1058
imp 1159 89
all 1160
imp 1161 89
imp 1115 1162
all 1163
imp 1086 251
imp 1136 1165
all 1166
all 1167
all 1165
imp 1115 1169
all 1170
imp 402 89
imp 1172 89
imp 1120 1173
imp 1174 89
imp 1175 89
imp 1119 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1127 1181
imp 1115 1182
all 1183
= 48 5
imp 1185 89
all 1186
imp 1187 89
imp 1188 201
all 1189
imp 543 89
imp 202 1191
imp 484 1192
all 1193
all 1194
imp 251 89
imp 1115 1196
imp 1197 89
imp 1198 89
imp 1119 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1127 1204
imp 1115 1205
all 1206
* 17 17
+ 1208 1
= 1209 122
imp 1210 89
all 1211
imp 1212 89
= 1067 122
imp 1214 89
all 1215
imp 1216 89
= 279 1061
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1217 1222
imp 1223 89
imp 1224 118
imp 1213 1225
all 1226
all 1227
all 1228
all 1225
imp 1119 89
imp 1230 1231
imp 1115 1232
all 1233
imp 1234 89
imp 1115 1235
imp 1236 89
imp 1126 1237
imp 1237 1126
imp 1239 89
imp 1238 1240
imp 1241 89
all 1242
= 59 122
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 214 1248
imp 1115 1249
all 1250
imp 1120 594
imp 1247 1252
all 1253
imp 1254 89
imp 1136 1255
imp 1256 89
imp 1251 1257
imp 1083 1258
imp 1136 1259
all 1260
all 1261
= 371 361
imp 1263 89
all 1264
imp 1265 89
= 59 361
imp 1267 89
all 1268
imp 1269 89
imp 1120 389
imp 1270 1271
all 1272
imp 1273 89
imp 1266 1274
imp 1275 89
imp 892 390
imp 390 892
imp 1278 89
imp 1277 1279
imp 1280 89
imp 1126 1281
all 1282
imp 401 201
+ 1005 1
= 1285 17
imp 1286 89
imp 411 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 407 1292
imp 1293 89
imp 1284 1294
imp 1295 89
s 430
= 5 1297
imp 1296 1298
imp 1035 1299
imp 1257 1300
all 1301
all 1302
= 51 5
imp 364 1304
= 377 17
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 375 1310
imp 1311 89
imp 370 1312
imp 1313 89
imp 1305 1314
imp 1315 89
imp 1296 434
imp 1316 1317
imp 1257 1318
all 1319
all 1320
imp 401 543
* 361 17
+ 1323 1
= 1324 137
imp 1325 89
imp 411 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 407 1331
imp 1332 89
imp 1322 1333
imp 1334 89
= 1285 122
imp 1336 89
imp 411 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 407 1342
imp 1343 89
imp 1284 1344
imp 1345 89
+ 1208 804
+ 257 806
= 1347 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
+ 1208 642
+ 803 645
= 1359 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1358 1370
imp 1370 1358
imp 1372 89
imp 1371 1373
imp 1374 89
imp 991 1375
imp 1375 991
imp 1377 89
imp 1376 1378
imp 1379 89
imp 1380 89
imp 1346 1381
imp 1382 89
imp 1383 89
imp 1335 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 197 1392
imp 390 1393
imp 1035 1394
imp 1126 1395
imp 1257 1396
all 1397
all 1398
+ 1208 294
= 1400 499
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
+ 1208 158
= 1411 608
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1410 1421
imp 1421 1410
imp 1423 89
imp 1422 1424
imp 1425 89
imp 390 1426
imp 1316 1427
imp 1126 1428
imp 1257 1429
imp 1399 1430
all 1431
all 1432
= 362 1
imp 364 1434
+ 363 1
= 1436 363
imp 1437 89
all 1438
imp 1439 89
+ 376 362
= 1441 5
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 370 1448
imp 1449 89
imp 1435 1450
imp 1451 89
imp 1452 390
all 1453
= 362 5
imp 364 1455
= 1441 17
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1440 1461
imp 1462 89
imp 370 1463
imp 1464 89
imp 1456 1465
imp 1466 89
imp 1296 890
imp 1467 1468
imp 1257 1469
all 1470
all 1471
imp 1421 89
imp 1410 1473
imp 1473 1410
imp 1475 89
imp 1474 1476
imp 1477 89
imp 197 1478
imp 1452 1479
imp 1467 1480
imp 1126 1481
imp 1257 1482
imp 1399 1483
all 1484
all 1485
all 1483
all 1487
all 1430
all 1489
hyp
= 371 122
imp 1492 89
all 1493
imp 1494 89
= 59 137
imp 1496 89
all 1497
imp 1498 89
imp 1120 337
imp 1499 1500
all 1501
imp 1502 89
imp 1495 1503
imp 1504 89
= 51 17
imp 364 1506
= 377 122
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 375 1512
imp 1513 89
imp 370 1514
imp 1515 89
imp 1507 1516
imp 1517 89
= 1359 655
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
+ 257 324
= 1411 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1528 1539
imp 1539 1528
imp 1541 89
imp 1540 1542
imp 1543 89
imp 390 1544
imp 1518 1545
imp 1126 1546
imp 1505 1547
imp 1399 1548
spec 1432 5 1491
spec 1549 1 1550
mp 1399 1551 1491
mp 1257 1552 1491
mp 1126 1553 1491
mp 1316 1554 1491
mp 390 1555 1491
intro 1556
intro 1557
intro 1558
intro 1559
gen 1560
gen 1561
mp 1490 1491 1562
= 362 17
imp 364 1564
= 1441 122
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1440 1570
imp 1571 89
imp 370 1572
imp 1573 89
imp 1565 1574
imp 1575 89
imp 1539 89
imp 1528 1577
imp 1577 1528
imp 1579 89
imp 1578 1580
imp 1581 89
imp 302 1582
imp 1452 1583
imp 1576 1584
imp 1126 1585
imp 1505 1586
imp 1399 1587
spec 1485 5 1491
spec 1588 1 1589
mp 1399 1590 1491
mp 1257 1591 1491
mp 1126 1592 1491
mp 1467 1593 1491
mp 1452 1594 1491
mp 197 1595 1491
intro 1596
intro 1597
intro 1598
intro 1599
intro 1600
gen 1601
gen 1602
mp 1488 1563 1603
intro 1604
intro 1605
intro 1606
= 17 361
imp 1608 89
= 1324 257
imp 1610 89
imp 411 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 407 1616
imp 1617 89
imp 1322 1618
imp 1619 89
v n7
* 1621 5
+ 1208 1622
* 1621 1
+ 257 1624
= 1623 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
+ 1621 645
= 1359 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1635 1646
imp 1646 1635
imp 1648 89
imp 1647 1649
imp 1650 89
imp 991 1651
imp 1651 991
imp 1653 89
imp 1652 1654
imp 1655 89
imp 1656 89
imp 1346 1657
imp 1658 89
imp 1659 89
imp 1620 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 302 1668
imp 390 1669
imp 1609 1670
imp 1126 1671
imp 1505 1672
spec 1398 5 1491
spec 1673 1 1674
mp 1257 1675 1491
mp 1126 1676 1491
mp 1035 1677 1491
mp 390 1678 1491
mp 197 1679 1491
+ 137 645
= 1359 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
+ 257 489
= 1400 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1691 1703
imp 1703 1691
imp 1705 89
imp 1704 1706
imp 1707 89
imp 1370 89
imp 1358 1709
imp 1709 1358
imp 1711 89
imp 1710 1712
imp 1713 89
= 371 137
imp 1715 89
all 1716
imp 1717 89
= 59 257
imp 1719 89
all 1720
imp 1721 89
= 1 137
imp 1120 1723
imp 1722 1724
all 1725
imp 1726 89
imp 1718 1727
imp 1728 89
= 362 122
imp 364 1730
= 1441 137
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1440 1736
imp 1737 89
imp 370 1738
imp 1739 89
imp 1731 1740
imp 1741 89
= 1285 137
imp 1743 89
imp 411 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 407 1749
imp 1750 89
imp 1284 1751
imp 1752 89
imp 1753 890
imp 1742 1754
imp 1729 1755
spec 1471 17 1491
spec 1756 1 1757
mp 1505 1758 1491
mp 1576 1759 1491
mp 1346 1760 1491
= 158 430
imp 1762 89
all 1763
imp 1764 89
= 122 430
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1770 434
imp 1765 1771
imp 1771 1765
imp 1773 89
imp 1772 1774
imp 1775 89
spec 1003 5 1491
spec 1776 1 1777
mp 998 1491 1491
intro 1779
intro 1780
mp 1001 1778 1781
intro 1782
dne 1783
mp 991 1784 1491
= 371 257
imp 1786 89
all 1787
imp 1788 89
= 59 803
imp 1790 89
all 1791
imp 1792 89
= 1 257
imp 1120 1794
imp 1793 1795
all 1796
imp 1797 89
imp 1789 1798
imp 1799 89
= 362 137
imp 364 1801
= 1441 257
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1440 1807
imp 1808 89
imp 370 1809
imp 1810 89
imp 1802 1811
imp 1812 89
= 1285 257
imp 1814 89
imp 411 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 407 1820
imp 1821 89
imp 1284 1822
imp 1823 89
imp 1824 890
imp 1813 1825
imp 1800 1826
spec 1471 122 1491
spec 1827 5 1828
mp 1729 1829 1491
mp 1742 1830 1491
mp 1335 1831 1491
mp 996 1785 1832
mp 434 1761 1833
intro 1834
mp 1377 1491 1491
intro 1836
intro 1837
mp 1379 1491 1838
intro 1839
dne 1840
mp 1375 1841 1491
mp 991 1835 1842
intro 1843
intro 1491
mp 1371 1491 1845
mp 1372 1846 1845
intro 1847
mp 1375 1844 1848
intro 1849
intro 1850
mp 1710 1491 1851
mp 1358 1491 1491
intro 1853
dne 1854
intro 1855
mp 1371 1491 1856
mp 1370 1491 1491
intro 1858
dne 1859
intro 1860
mp 1372 1857 1861
intro 1862
mp 1375 1844 1863
intro 1864
dne 1865
intro 1866
mp 1711 1852 1867
intro 1868
intro 1869
mp 1380 1491 1491
intro 1871
intro 1872
mp 1382 1491 1873
intro 1874
dne 1875
mp 1380 1870 1876
intro 1877
mp 1346 1491 1491
intro 1879
intro 1880
mp 1382 1491 1881
intro 1882
dne 1883
mp 1346 1878 1884
intro 1885
mp 1383 1491 1491
intro 1887
intro 1888
mp 1385 1491 1889
intro 1890
dne 1891
mp 1383 1886 1892
intro 1893
mp 1335 1491 1491
intro 1895
intro 1896
mp 1385 1491 1897
intro 1898
dne 1899
mp 1335 1894 1900
intro 1901
mp 1386 1902 1491
mp 1714 1491 1903
intro 1904
gen 1905
mp 1388 1491 1906
intro 1907
dne 1908
mp 1708 1491 1909
intro 1910
gen 1911
mp 1391 1680 1912
intro 1913
dne 1914
intro 1915
spec 1453 1 1491
mp 1452 1917 1491
mp 390 1916 1918
intro 1919
spec 1453 5 1491
mp 1467 1921 1491
mp 1035 1920 1922
intro 1923
intro 1924
intro 1925
intro 1926
intro 1927
intro 1928
gen 1929
gen 1930
mp 1486 1607 1931
intro 1932
imp 364 201
= 7 363
imp 1935 89
all 1936
imp 1937 89
* 363 5
+ 1939 1
= 1940 122
imp 1941 89
imp 1938 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 370 1947
imp 1948 89
imp 1934 1949
imp 1950 89
imp 1951 89
all 1952
= 529 137
imp 1954 89
imp 342 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 571 1960
imp 1961 89
imp 567 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
spec 579 5 1491
spec 1967 363 1968
spec 1012 1 1491
+ 430 51
+ 5 5
+ 1972 51
= 1973 1
+ 51 430
= 1 1006
= 1006 1
+ 1 241
+ 5 241
+ 51 8
= 1979 1980
spec 34 1 1491
spec 33 51 1982
spec 1981 1 1983
+ 1 51
+ 1 1985
+ 5 51
+ 5 1987
= 1988 8
spec 15 1 1491
spec 14 51 1990
refl 1986
law 1992
subst 1989 1985 241 1991 1993
+ 1972 1
+ 5 8
= 1995 1996
spec 23 1 1491
spec 22 1 1998
spec 1997 51 1999
subst 1974 1986 1978 1994 2000
subst 1974 1978 1975 1984 2001
= 1006 1985
= 1005 1
+ 51 51
* 2005 1
* 2005 5
= 2007 1
+ 55 55
* 51 5
+ 2010 2010
= 2011 1
+ 1 55
+ 5 2010
= 2014 8
spec 56 1 1491
refl 2013
law 2017
subst 2015 55 1 2016 2018
+ 1 2010
= 2011 2020
refl 2009
law 2022
subst 2021 55 1 2016 2023
subst 2012 2013 430 2019 2024
= 2006 2009
+ 51 5
* 2027 1
+ 55 59
= 2028 2029
all 2030
spec 80 51 1491
spec 2031 51 2032
spec 2026 1 2033
subst 2008 2009 430 2025 2034
= 1005 64
= 1 2005
= 2005 1
+ 51 0
s 2039
= 2040 203
add0 51
law 2042
refl 2040
law 2044
subst 2041 2039 51 2043 2045
addS 51 0
law 2047
subst 2038 2040 361 2046 2048
refl 2005
law 2050
subst 2037 2005 361 2049 2051
refl 412
law 2053
subst 2036 361 2005 2052 2054
subst 2004 2006 430 2035 2055
refl 1020
law 2057
subst 2003 412 430 2056 2058
subst 1977 1971 1975 2002 2059
subst 1976 1020 1975 2060 2058
subst 1974 1975 1020 2061 2002
= 361 203
imp 2063 89
all 2064
imp 401 89
spec 208 361 1491
= 0 361
= 0 1
imp 2069 89
imp 245 2070
spec 199 0 1491
spec 2071 361 2072
spec 399 51 1491
mp 407 2073 2074
refl 361
law 2076
subst 389 361 0 1491 2077
mp 2068 2075 2078
intro 2079
mp 2066 2067 2080
= 17 1973
* 1973 203
= 230 2083
* 122 203
+ 17 17
+ 2086 51
* 2087 203
= 2085 2088
= 122 2087
imp 2089 2090
* 137 203
= 2092 231
= 137 5
imp 2093 2094
all 2095
spec 239 17 1491
spec 2096 1973 2097
spec 2091 1 2098
* 2087 1
= 324 2100
* 122 361
= 2102 1
* 1973 361
+ 122 122
= 2105 1
+ 1939 361
* 363 17
+ 2108 361
= 2109 1
+ 5 1972
+ 5 2111
+ 51 2112
+ 51 2113
* 2087 361
= 1 2115
= 2115 1
+ 51 1972
* 2118 2005
+ 51 2086
* 2120 2005
= 2121 1
+ 2005 2112
+ 2005 1
+ 51 241
= 2124 2125
+ 2027 1
= 2127 1980
all 2128
spec 23 51 1491
spec 2129 51 2130
spec 2126 2112 2131
* 51 2005
* 1972 2005
+ 2133 2134
* 2086 2005
+ 2133 2136
= 2137 1
+ 2005 2134
+ 2005 2136
= 2140 2124
= 2136 1
+ 1972 1972
+ 2086 1
+ 17 25
= 2144 2145
+ 122 8
= 169 2147
all 2148
spec 23 5 1491
spec 2149 5 2150
spec 2146 1972 2151
* 5 2005
+ 2153 2153
* 17 2005
+ 2155 2155
= 2156 1
+ 1972 2153
+ 2086 2155
= 2159 2144
= 2155 1
* 5 51
+ 2162 2162
* 17 51
+ 2164 2164
= 2165 1
+ 5 2162
+ 17 2164
= 2168 25
spec 53 5 1491
refl 2167
law 2171
subst 2169 2162 5 2170 2172
+ 1 2164
= 2165 2174
refl 2163
law 2176
subst 2175 2162 5 2170 2177
subst 2166 2167 1972 2173 2178
* 17 241
+ 2164 70
= 2180 2181
* 122 8
+ 158 324
= 2183 2184
all 2185
spec 74 5 1491
spec 2186 51 2187
spec 2182 51 2188
subst 2161 2163 1972 2179 2189
refl 2158
law 2191
subst 2160 2153 1972 2190 2192
+ 1 2155
= 2156 2194
refl 2154
law 2196
subst 2195 2153 1972 2190 2197
subst 2157 2158 2143 2193 2198
* 2086 1
+ 70 70
= 2200 2201
* 145 1
+ 324 59
= 2203 2204
all 2205
spec 80 5 1491
spec 2206 5 2207
spec 2202 2005 2208
subst 2142 2154 2143 2199 2209
subst 2142 2143 2112 2152 2210
refl 2139
law 2212
subst 2141 2134 2112 2211 2213
+ 1 2136
= 2137 2215
= 2133 1
+ 1046 1046
= 2218 1
+ 51 1046
= 2220 241
spec 56 51 1491
refl 2220
law 2223
subst 2221 1046 51 2222 2224
+ 1 1046
= 2218 2226
refl 2218
law 2228
subst 2227 1046 51 2222 2229
subst 2219 2220 2005 2225 2230
* 51 241
+ 1046 55
= 2232 2233
* 51 8
+ 2010 55
= 2235 2236
all 2237
spec 74 51 1491
spec 2238 51 2239
spec 2234 51 2240
subst 2217 2218 2005 2231 2241
refl 2135
law 2243
subst 2216 2133 2005 2242 2244
subst 2138 2139 2123 2214 2245
* 2120 1
+ 55 2200
= 2247 2248
spec 2031 1972 2032
spec 2249 2005 2250
subst 2122 2135 2123 2246 2251
subst 2122 2123 2114 2132 2252
* 2118 361
* 2120 361
= 2255 2247
refl 2254
law 2257
subst 2256 361 2005 2052 2258
* 1 361
= 2115 2260
= 2087 1
+ 5 2027
+ 17 241
+ 51 25
= 2264 2265
+ 5 123
= 2147 2267
all 2268
spec 34 5 1491
spec 2269 51 2270
spec 2266 5 2271
+ 17 51
+ 17 2273
= 2274 25
= 25 42
spec 15 5 1491
spec 2276 51 2277
refl 1988
law 2279
subst 2275 1987 2027 2278 2280
spec 2146 51 2151
subst 2262 1988 2263 2281 2282
subst 2262 2263 2118 2272 2283
refl 2104
law 2285
subst 2261 1973 2118 2284 2286
subst 2117 2254 2119 2259 2287
subst 2117 2119 2114 2253 2288
subst 2116 2104 2114 2289 2286
+ 2112 2005
+ 17 2086
+ 17 2292
+ 2293 2005
= 2294 1
+ 51 2111
+ 51 2296
+ 5 2297
+ 51 2292
+ 51 2299
+ 17 2300
= 2301 1
+ 5 2296
+ 51 2303
+ 17 2299
+ 51 2305
= 2306 241
spec 2266 2111 2271
refl 2304
law 2309
subst 2307 2303 2113 2308 2310
spec 2266 2296 2271
subst 2302 2304 2114 2311 2312
+ 2111 2005
+ 5 2314
+ 2292 2005
+ 17 2316
= 2317 25
= 2316 1
+ 51 2118
+ 5 2320
+ 51 2120
+ 17 2322
= 2323 1
+ 5 2118
+ 51 2325
+ 17 2120
+ 51 2327
= 2328 241
spec 2266 1972 2271
refl 2326
law 2331
subst 2329 2325 2296 2330 2332
spec 2266 2118 2271
subst 2324 2326 2297 2333 2334
+ 1972 2005
+ 5 2336
+ 2086 2005
+ 17 2338
= 2339 25
= 2338 1
+ 51 2027
+ 5 2342
+ 51 17
+ 51 2344
+ 17 2345
= 2346 1
+ 51 2263
+ 17 2344
+ 51 2349
= 2350 241
refl 2348
law 2352
subst 2351 2263 2118 2272 2353
spec 2266 2027 2271
subst 2347 2348 2320 2354 2355
+ 5 2005
+ 5 2357
+ 17 2005
+ 17 2359
= 2360 25
= 2359 1
+ 51 1987
+ 51 2273
= 2364 241
refl 2363
law 2366
subst 2365 1987 2027 2278 2367
spec 2266 51 2271
subst 2362 2363 2342 2368 2369
refl 2358
law 2371
subst 2361 2357 2342 2370 2372
spec 2146 2005 2151
subst 2341 2358 2343 2373 2374
subst 2341 2343 2320 2356 2375
refl 2337
law 2377
subst 2340 2336 2320 2376 2378
+ 2292 1
+ 17 2144
= 2380 2381
spec 2149 1972 2150
spec 2382 2005 2383
subst 2319 2337 2321 2379 2384
subst 2319 2321 2297 2335 2385
refl 2315
law 2387
subst 2318 2314 2297 2386 2388
+ 2293 1
+ 17 2380
= 2390 2391
spec 2149 2111 2150
spec 2392 2005 2393
subst 2295 2315 2298 2389 2394
subst 2295 2298 2114 2313 2395
+ 2112 361
+ 2293 361
= 2398 2390
refl 2397
law 2400
subst 2399 361 2005 2052 2401
+ 1 361
= 2109 2403
= 2108 1
+ 51 2005
+ 51 2406
* 2407 5
* 2407 17
= 2409 1
* 2406 5
+ 2010 2411
* 51 17
* 2406 17
+ 2413 2414
= 2415 1
+ 5 2411
+ 17 2414
= 2418 25
= 2414 1
+ 2010 2007
* 2005 17
+ 2413 2422
= 2423 1
+ 5 2007
+ 17 2422
= 2426 25
= 2422 1
+ 2413 2413
= 2429 1
+ 17 2413
= 2431 25
spec 56 5 1491
refl 2014
law 2434
subst 2432 2010 5 2433 2435
+ 1 2413
= 2429 2437
refl 2011
law 2439
subst 2438 2010 5 2433 2440
subst 2430 2014 1972 2436 2441
spec 2026 5 2033
subst 2428 2011 1972 2442 2443
refl 2425
law 2445
subst 2427 2007 1972 2444 2446
+ 1 2422
= 2423 2448
refl 2421
law 2450
subst 2449 2010 5 2433 2451
subst 2424 2425 2111 2447 2452
* 2406 1
+ 55 2006
= 2454 2455
spec 2031 2005 2032
spec 2456 5 2457
subst 2420 2421 2111 2453 2458
refl 2417
law 2460
subst 2419 2411 2111 2459 2461
+ 1 2414
= 2415 2463
refl 2412
law 2465
subst 2464 2010 5 2433 2466
subst 2416 2417 2112 2462 2467
* 2407 1
+ 55 2454
= 2469 2470
spec 2031 2406 2032
spec 2471 5 2472
subst 2410 2412 2112 2468 2473
* 1 17
= 2108 2475
= 363 1
+ 2406 51
= 2478 1
+ 2005 51
+ 51 2480
= 2481 241
spec 2126 51 2131
refl 2481
law 2484
subst 2482 2480 2406 2483 2485
+ 2406 1
+ 51 2124
= 2487 2488
spec 2129 2005 2130
spec 2489 51 2490
subst 2479 2481 2407 2486 2491
s 2406
= 1 2478
+ 2406 0
s 2495
= 2496 203
add0 2406
law 2498
refl 2496
law 2500
subst 2497 2495 2406 2499 2501
addS 2406 0
law 2503
subst 2479 2496 2493 2502 2504
refl 2478
law 2506
subst 2494 2478 2493 2505 2507
= 363 203
s 2005
= 1 2480
= 2480 1
+ 2005 0
s 2513
= 2514 203
add0 2005
law 2516
refl 2514
law 2518
subst 2515 2513 2005 2517 2519
addS 2005 0
law 2521
subst 2512 2514 2510 2520 2522
refl 2480
law 2524
subst 2511 2480 2510 2523 2525
= 362 203
refl 362
law 2528
subst 2527 361 2005 2052 2529
subst 1434 2510 2480 2526 2530
subst 1434 2480 2406 2483 2531
refl 363
law 2533
subst 2509 362 2406 2532 2534
subst 2477 2493 2478 2508 2535
subst 2477 2478 2407 2492 2536
refl 1939
law 2538
subst 2476 363 2407 2537 2539
subst 2405 2408 2112 2474 2540
refl 2107
law 2542
subst 2404 1939 2112 2541 2543
subst 2110 2397 2291 2402 2544
subst 2110 2291 2114 2396 2545
subst 2110 2114 2104 2290 2546
+ 2107 51
= 2087 2548
+ 2105 1
+ 2109 1
= 2550 2551
= 2105 2109
imp 2552 2553
+ 137 137
+ 2555 1
= 2556 8
= 2555 5
imp 2557 2558
all 2559
spec 40 2086 1491
spec 2560 2107 2561
spec 2554 51 2562
+ 2105 51
= 2564 1
s 2086
s 2105
= 2567 1
= 137 1
+ 1939 362
+ 2108 362
= 2571 1
+ 51 2114
+ 2109 51
= 1 2574
= 2574 1
+ 2114 51
+ 51 2293
+ 51 2578
+ 2579 51
= 2580 1
+ 2113 51
+ 51 2582
+ 2578 51
+ 51 2584
= 2585 241
= 2584 1
+ 2112 51
+ 51 2588
+ 2293 51
+ 51 2590
= 2591 241
= 2590 1
+ 2111 51
+ 5 2594
+ 2292 51
+ 17 2596
= 2597 25
= 2596 1
+ 5 1973
+ 17 2087
= 2601 25
refl 2600
law 2603
subst 2602 1973 2118 2284 2604
spec 2382 51 2383
subst 2599 2600 2325 2605 2606
subst 2599 2325 2296 2330 2607
refl 2595
law 2609
subst 2598 2594 2296 2608 2610
spec 2392 51 2393
subst 2593 2595 2303 2611 2612
subst 2593 2303 2113 2308 2613
refl 2589
law 2615
subst 2592 2588 2113 2614 2616
+ 2578 1
+ 51 2390
= 2618 2619
spec 2129 2112 2130
spec 2620 51 2621
subst 2587 2589 2114 2617 2622
refl 2583
law 2624
subst 2586 2582 2114 2623 2625
+ 2579 1
+ 51 2618
= 2627 2628
spec 2129 2113 2130
spec 2629 51 2630
subst 2581 2583 2573 2626 2631
= 2574 1985
refl 2548
law 2634
subst 2633 2107 2114 2546 2635
subst 2576 2577 2573 2632 2636
subst 2575 2548 2573 2637 2635
+ 2112 2406
+ 2293 2406
= 2640 1
+ 51 2297
+ 5 2642
+ 51 2300
+ 17 2644
= 2645 1
+ 51 2298
+ 51 2301
= 2648 241
refl 2647
law 2650
subst 2649 2298 2114 2313 2651
spec 2266 2297 2271
subst 2646 2647 2573 2652 2653
+ 2111 2406
+ 5 2655
+ 2292 2406
+ 17 2657
= 2658 25
= 2657 1
+ 51 2320
+ 5 2661
+ 51 2322
+ 17 2663
= 2664 1
+ 51 2321
+ 51 2323
= 2667 241
refl 2666
law 2669
subst 2668 2321 2297 2335 2670
spec 2266 2320 2271
subst 2665 2666 2642 2671 2672
+ 1972 2406
+ 5 2674
+ 2086 2406
+ 17 2676
= 2677 25
= 2676 1
+ 51 2342
+ 5 2680
+ 51 2345
+ 17 2682
= 2683 1
+ 51 2343
+ 51 2346
= 2686 241
refl 2685
law 2688
subst 2687 2343 2320 2356 2689
spec 2266 2342 2271
subst 2684 2685 2661 2690 2691
+ 5 2406
+ 5 2693
+ 17 2406
+ 17 2695
= 2696 25
= 2695 1
+ 51 2357
+ 51 2359
= 2700 241
refl 2699
law 2702
subst 2701 2357 2342 2370 2703
spec 2266 2005 2271
subst 2698 2699 2680 2704 2705
refl 2694
law 2707
subst 2697 2693 2680 2706 2708
spec 2146 2406 2151
subst 2679 2694 2681 2709 2710
subst 2679 2681 2661 2692 2711
refl 2675
law 2713
subst 2678 2674 2661 2712 2714
spec 2382 2406 2383
subst 2660 2675 2662 2715 2716
subst 2660 2662 2642 2673 2717
refl 2656
law 2719
subst 2659 2655 2642 2718 2720
spec 2392 2406 2393
subst 2641 2656 2643 2721 2722
subst 2641 2643 2573 2654 2723
+ 2112 362
+ 2293 362
= 2726 2390
refl 2725
law 2728
subst 2727 362 2406 2532 2729
+ 1 362
= 2571 2731
refl 2570
law 2733
subst 2732 1939 2112 2541 2734
subst 2572 2725 2639 2730 2735
subst 2572 2639 2573 2724 2736
subst 2572 2573 2548 2638 2737
= 1 2571
imp 364 543
+ 2108 1
= 2741 137
imp 2742 89
imp 1938 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 370 2748
imp 2749 89
imp 2740 2750
imp 2751 89
imp 364 313
* 363 122
+ 2754 1
= 2755 257
imp 2756 89
imp 1938 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 370 2762
imp 2763 89
imp 2753 2764
imp 2765 89
imp 364 1723
+ 376 5
= 2768 257
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 1938 2773
imp 2774 89
imp 370 2775
imp 2776 89
imp 2767 2777
imp 2778 89
imp 2779 2742
imp 2766 2780
= 2741 803
imp 2782 89
imp 1938 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 370 2788
imp 2789 89
imp 2740 2790
imp 2791 89
imp 364 1794
= 2768 803
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 1938 2798
imp 2799 89
imp 370 2800
imp 2801 89
imp 2793 2802
imp 2803 89
= 1940 257
imp 2804 2805
imp 2792 2806
all 2807
= 550 1621
imp 2809 89
imp 548 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 319 2815
imp 2816 89
imp 544 2817
imp 2818 89
= 1 803
imp 313 2820
= 343 1621
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 342 2826
imp 2827 89
imp 319 2828
imp 2829 89
imp 2821 2830
imp 2831 89
= 529 803
imp 2832 2833
imp 2819 2834
all 2835
all 2836
spec 592 122 1491
spec 2837 363 2838
spec 2808 5 2839
spec 2781 362 2840
mp 2752 2841 1491
mp 1742 2842 1491
subst 2739 2570 122 2843 2734
subst 2569 2570 2548 2738 2844
refl 122
law 2846
subst 1723 122 2566 1491 2847
subst 2568 122 2548 2845 2848
= 1 2567
+ 122 241
+ 51 123
= 2851 2852
+ 137 8
+ 5 138
= 2854 2855
all 2856
spec 34 17 1491
spec 2857 51 2858
spec 2853 17 2859
+ 122 51
+ 122 2861
= 2862 123
+ 1 122
= 123 2864
spec 15 17 1491
spec 2865 51 2866
refl 2274
law 2868
subst 2863 2273 2344 2867 2869
+ 122 123
= 2550 2871
+ 137 5
+ 2873 1
= 2874 2854
all 2875
spec 23 17 1491
spec 2876 17 2877
spec 2872 51 2878
subst 2565 2274 2349 2870 2879
subst 2565 2349 2120 2860 2880
= 1 2564
+ 2086 0
s 2883
+ 2105 0
s 2885
= 2886 203
add0 2086
law 2888
refl 2884
law 2890
subst 2887 2883 2086 2889 2891
addS 2086 0
law 2893
subst 2565 2884 2566 2892 2894
refl 2087
law 2896
subst 2882 2087 2566 2895 2897
subst 2568 2087 2120 2881 2898
refl 2566
law 2900
subst 2850 2566 2120 2899 2901
subst 2565 2120 2566 2902 2881
subst 2565 2566 2548 2849 2903
mp 2549 2563 2904
subst 2106 2107 2104 2547 2905
* 122 2005
= 2907 1
* 122 51
+ 2909 2909
= 2910 1
+ 122 2909
= 2912 123
spec 53 17 1491
refl 2168
law 2915
subst 2913 2164 17 2914 2916
+ 1 2909
= 2910 2918
refl 2165
law 2920
subst 2919 2164 17 2914 2921
subst 2911 2168 2086 2917 2922
* 122 241
+ 2909 324
= 2924 2925
* 137 8
+ 294 489
= 2927 2928
all 2929
spec 74 17 1491
spec 2930 51 2931
spec 2926 51 2932
subst 2908 2165 2086 2923 2933
= 2102 324
* 17 361
refl 2936
law 2937
subst 2935 361 2005 2052 2938
subst 2103 2155 2086 2934 2939
subst 2103 2086 2104 2906 2940
subst 2101 361 203 1491 2941
mp 2084 2099 2942
mp 2082 1491 2943
intro 2944
gen 2945
mp 2065 2081 2946
intro 2947
dne 2948
subst 301 1971 1020 2062 2949
= 412 17
imp 2951 89
all 2952
imp 2953 89
imp 995 2954
imp 2954 995
imp 2956 89
imp 2955 2957
spec 443 5 1491
mp 2955 1491 1491
intro 2960
intro 2961
mp 2958 2959 2962
intro 2963
dne 2964
mp 995 2965 1491
subst 438 5 1020 2950 2966
mp 1011 1970 2967
intro 2968
mp 996 1491 2969
intro 2970
gen 2971
mp 1953 1969 2972
intro 2973
dne 2974
intro 2975
= 17 1297
imp 1346 2977
imp 1609 2978
imp 1505 2979
spec 1302 5 1491
spec 2980 1 2981
mp 1257 2982 1491
mp 1035 2983 1491
mp 1296 2984 1491
mp 1298 2976 2985
intro 2986
mp 1035 2987 1922
intro 2988
intro 2989
intro 2990
gen 2991
gen 2992
mp 1472 1933 2993
intro 2994
gen 1970
mp 1013 2995 2996
intro 2997
= 362 361
= 361 362
+ 362 1
= 3001 362
imp 3002 89
all 3003
imp 3004 89
= 3001 5
imp 3006 89
all 3007
imp 3008 89
= 361 1
imp 3010 89
imp 3009 3011
spec 199 361 1491
spec 3012 362 3013
+ 362 0
= 3015 362
spec 3003 0 1491
= 3015 1
= 1 362
subst 3019 362 2406 2532 2529
+ 1 0
= 3015 3021
refl 3015
law 3023
subst 3022 362 2406 2532 3024
subst 3018 2495 2406 2499 3025
subst 3018 2406 362 3020 3026
mp 3016 3017 3027
intro 3028
mp 3005 3014 3029
subst 3019 362 361 1491 2529
mp 3000 3030 3031
intro 3032
= 361 361
imp 364 3034
= 3001 363
imp 3036 89
all 3037
imp 3038 89
+ 376 361
= 3040 361
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 370 3047
imp 3048 89
imp 3035 3049
imp 3050 89
imp 364 2999
= 1441 361
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 1440 3057
imp 3058 89
imp 370 3059
imp 3060 89
imp 3052 3061
imp 3062 89
imp 364 389
= 2768 361
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 1938 3069
imp 3070 89
imp 370 3071
imp 3072 89
imp 3064 3073
imp 3074 89
imp 3075 1434
imp 3063 3076
imp 364 1034
= 179 363
imp 3079 89
all 3080
imp 3081 89
+ 376 17
= 3083 361
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 370 3090
imp 3091 89
imp 3078 3092
imp 3093 89
imp 3075 114
imp 3094 3095
all 3096
imp 313 1034
= 325 361
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 323 3103
imp 3104 89
imp 319 3105
imp 3106 89
imp 3098 3107
imp 3108 89
imp 313 389
= 343 361
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 342 3115
imp 3116 89
imp 319 3117
imp 3118 89
imp 3110 3119
imp 3120 89
imp 3121 114
imp 3109 3122
all 3123
all 3124
spec 359 361 1491
spec 3125 363 3126
spec 3097 362 3127
spec 3077 361 3128
subst 1452 1 361 1491 1491
mp 3063 3129 3130
intro 2077
mp 3035 1491 3132
+ 362 51
= 3134 363
spec 3037 51 1491
= 3134 1
= 1 363
subst 3138 363 2407 2537 2534
= 3134 1985
refl 3134
law 3141
subst 3140 362 2406 2532 3142
subst 3137 2478 2407 2492 3143
subst 3137 2407 363 3139 3144
mp 3135 3136 3145
intro 3146
mp 3039 1491 3147
* 363 0
+ 3149 361
= 3150 361
spec 3042 0 1491
= 3150 1
subst 389 361 2005 2052 2077
+ 0 2005
spec 3 2005 1491
+ 0 361
= 3157 2
refl 3157
law 3159
subst 3158 361 2005 2052 3160
= 3150 2403
= 3149 1
* 2407 0
mul0 2407
law 3165
* 1 0
= 3149 3167
refl 3149
law 3169
subst 3168 363 2407 2537 3170
subst 3163 3164 0 3166 3171
refl 3150
law 3173
subst 3162 3149 0 3172 3174
subst 3153 3157 3155 3161 3175
subst 3153 3155 2005 3156 3176
subst 3153 2005 361 3154 3177
mp 3151 3152 3178
intro 3179
mp 3044 3148 3180
intro 3181
intro 3182
mp 3048 3133 3183
intro 3184
mp 3051 3131 3185
mp 2999 3033 3186
intro 3187
intro 3188
gen 3189
mp 1454 2998 3190
intro 3191
imp 1691 1702
imp 1702 1691
imp 3194 89
imp 3193 3195
imp 3196 89
mp 1376 1491 1491
intro 3198
intro 3199
mp 1379 1491 3200
intro 3201
dne 3202
mp 999 1491 1491
intro 3204
intro 3205
mp 1001 1778 3206
intro 3207
dne 3208
= 51 122
imp 364 3210
= 377 137
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 375 3216
imp 3217 89
imp 370 3218
imp 3219 89
imp 3211 3220
imp 3221 89
= 51 137
imp 364 3223
= 377 257
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 375 3229
imp 3230 89
imp 370 3231
imp 3232 89
imp 3224 3233
imp 3234 89
imp 1824 434
imp 3235 3236
imp 1800 3237
spec 1320 122 1491
spec 3238 5 3239
mp 1729 3240 1491
mp 3222 3241 1491
mp 1335 3242 1491
mp 995 1491 3243
intro 3244
dne 3245
intro 3246
mp 997 3209 3247
mp 991 3203 3248
intro 3249
mp 1380 3250 1876
intro 3251
mp 1346 3252 1884
intro 3253
mp 1383 3254 1892
intro 3255
mp 1335 3256 1900
intro 3257
mp 1386 3258 1491
mp 1375 1491 3259
intro 3260
gen 3261
mp 1388 1491 3262
intro 3263
dne 3264
mp 3197 1491 3265
intro 3266
gen 3267
mp 1391 1680 3268
intro 3269
dne 3270
intro 3271
spec 391 5 1491
mp 1316 3273 1491
mp 1035 3272 3274
mp 1426 1491 3275
intro 3276
+ 137 489
= 1400 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 3288
mp 3289 1491 1845
mp 3289 3290 1845
intro 3291
subst 1544 5 1 1491 3292
mp 1426 1491 3293
intro 3294
mp 197 3277 3295
intro 3296
dne 3297
intro 3298
intro 3299
intro 3300
intro 3301
intro 3302
gen 3303
gen 3304
mp 1433 3192 3305
intro 3306
spec 993 1 1491
= 17 1972
* 1972 203
= 230 3310
* 2086 203
= 2085 3312
= 122 2086
imp 3313 3314
spec 2096 1972 2097
spec 3315 1 3316
= 324 2200
* 1972 361
* 2086 361
= 1 3320
= 3320 1
= 3320 2200
refl 3319
law 3324
subst 3323 361 2005 2052 3325
subst 3322 2134 2112 2211 3326
subst 3321 3319 2112 3327 3325
subst 2405 2112 3319 3328 2541
+ 1939 51
= 2087 3330
= 2550 2741
= 2105 2108
imp 3332 3333
spec 2560 1939 2561
spec 3334 51 3335
refl 3330
law 3337
+ 2108 51
= 1 3339
spec 2781 51 2840
mp 2752 3341 1491
mp 3222 3342 1491
subst 3340 3330 122 3343 3338
subst 2569 3330 3330 3338 3344
subst 2568 122 3330 3345 2848
subst 2565 2566 3330 3346 2903
mp 3331 3336 3347
subst 2106 1939 3319 3329 3348
subst 2103 2086 3319 3349 2940
subst 3318 361 203 1491 3350
mp 3311 3317 3351
mp 3309 1491 3352
intro 3353
gen 3354
mp 2065 2081 3355
intro 3356
dne 3357
mp 431 3308 3358
intro 3359
mp 995 1491 3360
intro 3361
gen 3362
mp 1953 1969 3363
intro 3364
dne 3365
intro 3366
mp 1298 3367 2985
intro 3368
mp 1035 3369 3274
intro 3370
intro 3371
intro 3372
gen 3373
gen 3374
mp 1321 3307 3375
intro 3376
imp 966 89
all 3378
imp 874 89
all 3380
imp 3381 89
spec 628 5 1491
spec 3382 361 3383
s 1972
= 17 3385
= 122 1
= 1324 2566
imp 401 337
= 413 137
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 411 3394
imp 3395 89
imp 407 3396
imp 3397 89
imp 3389 3398
imp 3399 89
imp 3400 425
all 3401
imp 3402 1609
imp 1609 3402
imp 3404 89
imp 3403 3405
spec 1282 17 1491
mp 1505 3407 1491
mp 3404 1491 1491
intro 3409
intro 3410
mp 3406 3408 3411
intro 3412
dne 3413
mp 1609 3414 1491
spec 3401 1 3415
mp 966 3416 1491
refl 1
law 3418
subst 402 1 51 3417 3419
+ 1323 51
= 3421 1
= 1 2566
= 2566 1
= 1 2087
+ 1972 0
s 3426
= 2884 203
add0 1972
law 3429
refl 3427
law 3431
subst 3428 3426 1972 3430 3432
addS 1972 0
law 3434
subst 2262 3427 3385 3433 3435
refl 1973
law 3437
subst 3425 1973 3385 3436 3438
subst 3424 1973 2118 2284 3439
refl 3385
law 3441
subst 3423 3385 2118 3440 3442
= 3421 1985
= 1323 1
= 1323 2475
refl 1005
law 3447
subst 3446 361 2005 2052 3448
subst 3445 2007 1972 2444 3449
refl 1006
law 3451
subst 3444 1005 1972 3450 3452
subst 3422 1973 2118 2284 3453
subst 3422 2118 3385 3443 3454
subst 3388 51 1 3420 3455
+ 1323 5
= 1 3457
= 1324 122
imp 3459 89
imp 411 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 407 3465
imp 3466 89
imp 1322 3467
imp 3468 89
imp 401 313
* 361 122
+ 3471 1
= 3472 137
imp 3473 89
imp 411 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 407 3479
imp 3480 89
imp 3470 3481
imp 3482 89
imp 3400 3459
imp 3483 3484
imp 401 1723
= 413 257
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 411 3491
imp 3492 89
imp 407 3493
imp 3494 89
imp 3486 3495
imp 3496 89
imp 3497 1743
imp 1620 3498
all 3499
= 550 803
imp 3501 89
imp 548 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 319 3507
imp 3508 89
imp 544 3509
imp 3510 89
imp 313 1794
= 343 803
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 342 3517
imp 3518 89
imp 319 3519
imp 3520 89
imp 3512 3521
imp 3522 89
= 529 257
imp 3523 3524
imp 3511 3525
all 3526
all 3527
spec 592 17 1491
spec 3528 361 3529
spec 3500 5 3530
spec 3485 1 3531
mp 3469 3532 1491
mp 966 3533 1491
refl 1285
law 3535
subst 3458 1285 17 3534 3536
subst 3387 1285 3385 3456 3537
mp 3386 1491 3538
intro 3539
gen 3540
mp 3379 3384 3541
intro 3542
dne 3543
intro 3544
intro 3545
intro 3546
gen 3547
gen 3548
mp 1303 3377 3549
intro 3550
spec 1038 1 1491
spec 1037 1 3552
mp 1024 3553 1491
spec 92 1 1491
mp 92 3554 3555
intro 3556
spec 1029 1 1491
mp 1025 1491 1491
intro 3559
intro 3560
mp 1028 3558 3561
intro 3562
dne 3563
spec 897 1 1491
mp 894 1491 1491
intro 3566
intro 3567
mp 896 3565 3568
intro 3569
dne 3570
mp 892 3571 1491
mp 890 3564 3572
mp 1024 3557 3573
intro 3574
mp 1277 1491 3575
mp 893 1491 1491
intro 3577
intro 3578
mp 896 3565 3579
intro 3580
dne 3581
mp 1026 1491 1491
intro 3583
intro 3584
mp 1028 3558 3585
intro 3586
dne 3587
= 361 51
imp 3589 89
mp 1123 1491 1491
intro 3591
intro 3592
mp 1125 1491 3593
intro 3594
dne 3595
spec 1122 361 3596
spec 443 1 1491
mp 439 1491 1491
intro 3599
intro 3600
mp 442 3598 3601
intro 3602
dne 3603
mp 434 3604 1491
mp 438 3597 3605
= 51 361
imp 365 89
imp 1115 3608
spec 199 51 1491
spec 3609 361 3610
mp 1266 1491 1491
intro 3612
intro 3613
mp 1275 1491 3614
intro 3615
dne 3616
mp 1266 3611 3617
subst 389 361 51 1491 2077
mp 3607 3618 3619
intro 3620
mp 3590 3606 3621
subst 389 361 1 3622 2077
mp 389 1491 3623
intro 3624
mp 890 3564 3625
mp 1024 3588 3626
mp 890 3582 3627
intro 3628
mp 1278 3576 3629
intro 3630
intro 3631
gen 3632
mp 1283 3551 3633
intro 3634
= 8 51
imp 3636 89
all 3637
imp 3638 89
imp 1270 89
imp 3639 3640
imp 1115 3641
all 3642
* 361 361
= 3001 3644
imp 3645 89
all 3646
imp 3647 89
= 3001 1061
imp 3649 89
all 3650
imp 3651 89
imp 214 3640
imp 1115 3653
all 3654
imp 3655 1276
imp 3652 3656
imp 1266 3657
spec 1261 361 1491
spec 3658 51 3659
+ 361 0
= 3661 361
spec 1264 0 1491
= 3661 1
= 3661 3021
refl 3661
law 3666
subst 3665 361 2005 2052 3667
subst 3664 2513 2005 2517 3668
subst 3664 2005 361 3154 3669
mp 3662 3663 3670
intro 3671
mp 1266 3660 3672
= 3134 3644
spec 3646 51 1491
= 1 3644
= 3644 1
* 2005 2005
= 3678 1
+ 2005 2005
spec 2126 2005 2131
+ 2133 2133
= 3682 1
+ 2005 2133
= 3684 2124
refl 3684
law 3686
subst 3685 2133 2005 2242 3687
+ 1 2133
= 3682 3689
refl 3682
law 3691
subst 3690 2133 2005 2242 3692
subst 3683 3684 3680 3688 3693
spec 2026 2005 2033
subst 3679 3682 3680 3694 3695
subst 3679 3680 2407 3681 3696
* 2005 361
= 3698 2006
refl 3698
law 3700
subst 3699 361 2005 2052 3701
= 3644 2260
refl 3644
law 3704
subst 3703 361 2005 2052 3705
subst 3677 3698 3678 3702 3706
subst 3677 3678 2407 3697 3707
subst 3676 3644 2407 3708 3705
subst 3137 2407 3644 3709 3144
mp 3674 3675 3710
intro 3711
mp 3648 3673 3712
= 371 51
imp 3714 89
all 3715
imp 3716 89
spec 191 51 1491
imp 118 1115
imp 1136 3719
all 3720
spec 135 361 1491
spec 3721 1 3722
spec 3720 51 3723
mp 1115 3724 1491
mp 3639 3725 1491
mp 3717 3718 3726
intro 3727
intro 3728
intro 3729
gen 3730
mp 3643 3713 3731
mp 1276 3635 3732
intro 3733
= 1067 137
imp 3735 89
all 3736
imp 3737 89
= 256 1061
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3738 3743
imp 3744 89
imp 3745 118
all 3746
imp 3747 1248
imp 1115 3748
all 3749
imp 3750 89
imp 1136 3751
imp 3752 89
imp 1257 3753
imp 3753 1257
imp 3755 89
imp 3754 3756
spec 1242 5 1491
mp 3755 1491 1491
intro 3759
intro 3760
mp 3757 3758 3761
intro 3762
dne 3763
mp 1136 1491 1491
= 8 122
imp 3766 89
all 3767
imp 3768 89
imp 1499 89
imp 3769 3770
imp 1115 3771
spec 3772 1 1491
mp 1115 3773 1491
= 279 5
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3779 3769
spec 1056 5 1491
spec 3780 1 3781
imp 3745 89
all 3783
spec 1108 17 1491
= 256 137
imp 3786 89
all 3787
imp 3788 89
spec 191 122 1491
* 278 278
+ 3791 1
= 3792 137
imp 3793 89
all 3794
imp 3795 89
= 256 3791
imp 3797 89
all 3798
imp 3799 89
+ 258 1
* 255 255
= 3801 3802
imp 3803 89
all 3804
imp 3805 89
+ 3802 1
= 3807 5
imp 3808 89
all 3809
imp 3810 89
= 3801 5
imp 3812 89
all 3813
imp 3814 89
imp 3811 3815
imp 3806 3816
s 803
+ 3818 1
= 3819 17
imp 3820 89
all 3821
imp 3822 89
= 3819 5
imp 3824 89
all 3825
imp 3826 89
imp 118 3827
imp 3823 3828
all 3829
* 178 178
spec 135 278 1491
spec 3830 3831 3832
spec 3817 122 3833
mp 3800 3834 1491
= 3792 1058
imp 3836 89
all 3837
imp 3838 89
= 3807 1208
imp 3840 89
all 3841
imp 3842 89
= 1209 5
imp 3844 89
all 3845
imp 3846 89
imp 3847 3811
imp 3843 3848
* 258 258
+ 3850 1
= 3851 17
imp 3852 89
all 3853
imp 3854 89
= 3851 5
imp 3856 89
all 3857
imp 3858 89
imp 118 3859
imp 3855 3860
all 3861
* 1 1
spec 135 3831 1491
spec 3862 3863 3864
spec 3849 122 3865
= 256 17
imp 3867 89
all 3868
imp 3869 89
= 256 5
imp 3871 89
all 3872
imp 3873 89
= 3807 69
imp 3875 89
all 3876
imp 3877 89
imp 3874 3878
imp 3870 3879
= 3801 122
imp 3881 89
all 3882
imp 3883 89
* 258 17
+ 3885 1
= 3886 158
imp 3887 89
all 3888
imp 3889 89
imp 118 3890
imp 3884 3891
all 3892
= 3819 122
imp 3894 89
all 3895
imp 3896 89
* 3818 17
+ 3898 1
= 3899 158
imp 3900 89
all 3901
imp 3902 89
imp 118 3903
imp 3897 3904
all 3905
all 3906
spec 167 178 1491
spec 3907 1 3908
spec 3893 178 3909
spec 3880 1 3910
= 279 17
imp 3912 89
all 3913
imp 3914 89
imp 131 3874
imp 1145 3916
= 3801 17
imp 3918 89
all 3919
imp 3920 89
imp 118 3815
imp 3921 3922
all 3923
spec 135 178 1491
spec 3924 5 3925
spec 3917 1 3926
mp 3915 3927 1491
= 1067 257
imp 3929 89
all 3930
imp 3931 89
= 3801 1061
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3932 3937
imp 3938 89
imp 3939 131
spec 3940 1 1491
mp 3745 3941 1491
mp 118 3928 3942
mp 3778 3911 3943
mp 3778 3944 3943
mp 3839 3866 3945
mp 3738 1491 1491
intro 3947
intro 3948
mp 3744 1491 3949
intro 3950
dne 3951
mp 3738 3946 3952
mp 3796 3835 3953
mp 3789 3790 3954
mp 89 1491 3955
intro 3956
gen 3957
mp 3784 3785 3958
intro 3959
dne 3960
intro 3961
mp 1054 3782 3962
mp 214 3774 3963
mp 1247 3964 1491
intro 3965
intro 3966
intro 3967
gen 3968
mp 3750 3765 3969
intro 3970
mp 3753 3764 3971
intro 3972
intro 3973
intro 3974
gen 3975
gen 3976
mp 1262 3734 3977
intro 3978
mp 1115 1491 1491
intro 3980
intro 3981
mp 1125 1491 3982
intro 3983
dne 3984
mp 1115 1491 3985
imp 1224 89
all 3987
spec 1108 5 1491
imp 3778 1127
imp 1495 3990
imp 461 3991
spec 1140 5 1491
spec 3992 17 3993
mp 844 3994 1491
mp 1136 3995 1491
= 279 178
imp 3997 89
all 3998
imp 3999 89
imp 196 3778
imp 4000 4001
imp 118 3874
imp 3870 4003
all 4004
spec 135 6 1491
spec 4005 203 4006
spec 4002 17 4007
= 279 6
imp 4009 89
all 4010
imp 4011 89
imp 131 4012
spec 185 5 1491
spec 4013 1 4014
imp 3745 131
spec 4016 1 1491
mp 1224 4017 1491
mp 118 4015 4018
mp 183 4008 4019
imp 3745 548
spec 1170 17 1491
mp 1495 1491 1491
intro 4023
intro 4024
mp 1504 1491 4025
intro 4026
dne 4027
mp 1495 4022 4028
spec 4021 1 4029
mp 1224 4030 1491
mp 342 4020 4031
mp 323 3996 4032
mp 1505 4033 1491
mp 89 1491 4034
intro 4035
gen 4036
mp 3988 3989 4037
intro 4038
dne 4039
intro 4040
intro 4041
intro 4042
gen 4043
mp 1234 3986 4044
intro 4045
intro 4046
mp 1238 1491 4047
spec 1206 1 1491
mp 1115 4049 1491
mp 1127 4050 1491
imp 3939 118
all 4052
imp 4053 3770
imp 1115 4054
spec 4055 1 1491
imp 3608 1115
imp 245 4057
spec 220 51 1491
spec 4058 1 4059
imp 2070 245
imp 107 4061
spec 220 0 1491
spec 4062 1 4063
spec 107 1 1491
mp 107 4064 4065
imp 313 89
spec 1194 1 1491
spec 1193 17 4068
= 64 17
spec 1245 5 1491
* 5 17
= 4072 1
= 70 2475
spec 66 5 1491
spec 4074 1 4075
refl 59
law 4077
subst 969 59 64 4076 4078
subst 4073 59 17 1491 4079
mp 4070 4071 4080
intro 4081
mp 1247 4069 4082
= 0 17
spec 2071 17 2072
imp 1115 245
imp 407 4086
imp 118 245
imp 571 4088
all 4089
spec 135 51 1491
spec 4090 361 4091
spec 4087 17 4092
spec 112 51 1491
mp 407 4093 4094
mp 1495 4095 1491
mp 319 4085 4096
refl 17
law 4098
subst 337 17 0 1491 4099
mp 4084 4097 4100
intro 4101
mp 4067 4083 4102
refl 0
law 4104
subst 201 0 1 1491 4105
mp 201 4103 4106
intro 4107
mp 2070 4066 4108
mp 245 4060 4109
= 5 17
imp 3778 302
spec 199 5 1491
spec 4112 17 4113
mp 323 4114 1491
= 70 17
subst 402 1 51 1491 3419
subst 4116 51 1 4117 2170
subst 969 59 5 4118 4078
subst 301 59 17 1491 4119
mp 4111 4115 4120
intro 4121
refl 51
law 4123
subst 425 51 1 1491 4124
mp 425 4122 4125
intro 4126
mp 3608 4110 4127
mp 1115 4056 4128
= 1209 137
imp 4130 89
all 4131
imp 4132 89
* 122 122
+ 4134 1
= 4135 257
imp 4136 89
all 4137
imp 4138 89
imp 4139 3940
= 1209 803
imp 4141 89
all 4142
imp 4143 89
= 1067 803
imp 4145 89
all 4146
imp 4147 89
= 3819 1061
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4148 4153
imp 4154 89
imp 4155 118
imp 4144 4156
all 4157
spec 1228 122 1491
spec 4158 5 4159
spec 4140 1 4160
all 552
imp 4162 89
= 1209 549
imp 4164 89
all 4165
imp 4166 89
= 4135 284
imp 4168 89
all 4169
imp 4170 89
+ 284 1
= 4172 5
imp 4173 89
all 4174
imp 4175 89
= 4135 5
imp 4177 89
all 4178
imp 4179 89
imp 4176 4180
imp 4171 4181
* 137 137
+ 4183 1
= 4184 17
imp 4185 89
all 4186
imp 4187 89
= 4184 5
imp 4189 89
all 4190
imp 4191 89
imp 118 4192
imp 4188 4193
all 4194
spec 135 1058 1491
spec 4195 69 4196
spec 4182 122 4197
= 25 17
imp 4199 89
all 4200
imp 4201 89
= 25 122
imp 4203 89
all 4204
imp 4205 89
= 123 137
imp 4207 89
all 4208
imp 4209 89
= 4135 294
imp 4211 89
all 4212
imp 4213 89
imp 131 4214
imp 4210 4215
= 138 257
imp 4217 89
all 4218
imp 4219 89
= 157 642
imp 4221 89
all 4222
imp 4223 89
imp 118 4224
imp 4220 4225
all 4226
+ 257 1
= 4228 122
imp 4229 89
all 4230
imp 4231 89
* 257 17
+ 4233 1
= 4234 158
imp 4235 89
all 4236
imp 4237 89
imp 118 4238
imp 4232 4239
all 4240
all 4241
spec 167 5 1491
spec 4242 17 4243
spec 4227 5 4244
spec 4216 5 4245
imp 127 89
= 138 5
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
= 8 137
imp 4253 89
all 4254
imp 4255 89
imp 4252 4256
spec 216 17 1491
spec 4257 5 4258
mp 4247 4259 1491
mp 4206 4246 4260
spec 102 5 1491
mp 4202 4261 4262
mp 4167 4198 4263
= 69 122
= 549 1
imp 4266 4176
spec 120 69 1491
spec 4267 122 4268
mp 4265 4269 1491
mp 4163 4264 4270
mp 4133 4161 4271
mp 3745 4272 1491
intro 4273
gen 4274
mp 3747 4129 4275
mp 1247 4276 4082
mp 89 1491 4277
intro 4278
all 4016
spec 4055 5 1491
mp 1136 4281 1491
= 4135 137
imp 4283 89
all 4284
imp 4285 89
= 4184 257
imp 4287 89
all 4288
imp 4289 89
imp 3939 4251
imp 4290 4291
spec 4158 17 4159
spec 4292 1 4293
= 4135 549
imp 4295 89
all 4296
imp 4297 89
= 4184 284
imp 4299 89
all 4300
imp 4301 89
imp 4176 4192
imp 4302 4303
* 257 257
+ 4305 1
= 4306 17
imp 4307 89
all 4308
imp 4309 89
= 4306 5
imp 4311 89
all 4312
imp 4313 89
imp 118 4314
imp 4310 4315
all 4316
spec 135 1208 1491
spec 4317 69 4318
spec 4304 122 4319
= 123 122
imp 4321 89
all 4322
imp 4323 89
= 138 137
imp 4325 89
all 4326
imp 4327 89
= 4184 294
imp 4329 89
all 4330
imp 4331 89
imp 4251 4332
imp 4328 4333
= 4228 257
imp 4335 89
all 4336
imp 4337 89
= 4234 642
imp 4339 89
all 4340
imp 4341 89
imp 118 4342
imp 4338 4343
all 4344
+ 803 1
= 4346 122
imp 4347 89
all 4348
imp 4349 89
* 803 17
+ 4351 1
= 4352 158
imp 4353 89
all 4354
imp 4355 89
imp 118 4356
imp 4350 4357
all 4358
all 4359
spec 167 17 1491
spec 4360 17 4361
spec 4345 17 4362
spec 4334 5 4363
spec 102 17 1491
mp 4324 4364 4365
mp 127 4366 1491
mp 4298 4320 4367
mp 4163 4368 4270
mp 4286 4294 4369
mp 3745 4370 1491
intro 4371
gen 4372
mp 4280 4282 4373
mp 844 4374 1491
mp 89 1491 4375
intro 4376
mp 210 4279 4377
intro 4378
dne 4379
mp 89 1491 4380
intro 4381
gen 4382
mp 1118 1491 4383
intro 4384
dne 4385
intro 4386
mp 251 1491 1491
intro 4388
intro 4389
mp 1197 1491 4390
intro 4391
dne 4392
mp 251 4387 4393
intro 4394
mp 1197 1491 3982
intro 4396
dne 4397
mp 1115 4395 4398
intro 4399
mp 1198 1491 1491
intro 4401
intro 4402
mp 1200 1491 4403
intro 4404
dne 4405
mp 1198 4400 4406
intro 4407
mp 1119 1491 1491
intro 4409
intro 4410
mp 1200 1491 4411
intro 4412
dne 4413
mp 1119 4408 4414
intro 4415
mp 1201 4416 1491
mp 89 1491 4417
intro 4418
gen 4419
mp 1203 4051 4420
intro 4421
dne 4422
intro 4423
dne 4424
intro 4425
mp 1234 1491 1491
intro 4427
intro 4428
mp 1236 1491 4429
intro 4430
dne 4431
mp 1234 4426 4432
intro 4433
mp 1236 1491 3982
intro 4435
dne 4436
mp 1115 4434 4437
intro 4438
mp 1237 4439 1491
intro 4440
mp 1239 4048 4441
intro 4442
gen 4443
mp 1243 3979 4444
intro 4445
spec 1056 1 1491
spec 1055 5 4447
= 279 122
imp 4449 89
all 4450
imp 4451 89
spec 191 17 1491
+ 1061 1
= 4454 122
imp 4455 89
all 4456
imp 4457 89
= 256 3831
imp 4459 89
all 4460
imp 4461 89
+ 3831 1
= 4463 5
imp 4464 89
all 4465
imp 4466 89
imp 4467 3874
imp 4462 4468
* 203 203
spec 3924 4470 3925
spec 4469 17 4471
mp 1221 1491 1491
intro 4473
intro 4474
mp 1223 1491 4475
intro 4476
dne 4477
mp 1221 4472 4478
= 4454 1208
imp 4480 89
all 4481
imp 4482 89
= 4463 4134
imp 4484 89
all 4485
imp 4486 89
imp 4180 4467
imp 4487 4488
= 3792 17
imp 4490 89
all 4491
imp 4492 89
= 3792 5
imp 4494 89
all 4495
imp 4496 89
imp 118 4497
imp 4493 4498
all 4499
spec 135 4470 1491
spec 4500 1058 4501
spec 4489 17 4502
= 4463 158
imp 4504 89
all 4505
imp 4506 89
imp 196 4507
imp 323 4508
= 279 137
imp 4510 89
all 4511
imp 4512 89
* 278 17
+ 4514 1
= 4515 294
imp 4516 89
all 4517
imp 4518 89
imp 118 4519
imp 4513 4520
all 4521
* 255 17
+ 4523 1
= 4524 158
imp 4525 89
all 4526
imp 4527 89
imp 118 4528
imp 1145 4529
all 4530
all 4531
spec 167 203 1491
spec 4532 5 4533
spec 4522 203 4534
spec 4509 5 4535
mp 251 4536 1491
mp 251 4537 1491
mp 4483 4503 4538
mp 1213 4539 1491
mp 4458 4479 4540
mp 4452 4453 4541
intro 4542
mp 1196 4448 4543
intro 4544
intro 4545
gen 4546
gen 4547
gen 4548
mp 1229 4446 4549
intro 4550
spec 1183 1 1491
mp 1115 4552 1491
mp 1127 4553 1491
imp 342 89
imp 1115 4555
imp 4556 89
imp 4557 89
imp 1247 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
spec 4561 1 1491
spec 1193 5 4068
mp 1119 4565 1491
= 0 5
spec 2071 5 2072
spec 4087 5 4092
mp 407 4569 4094
mp 1136 4570 1491
mp 571 4568 4571
refl 5
law 4573
subst 594 5 0 1491 4574
mp 4567 4572 4575
intro 4576
mp 1191 4566 4577
mp 201 4578 4106
intro 4579
mp 2070 4066 4580
mp 245 4060 4581
mp 425 1491 4125
intro 4583
mp 3608 4582 4584
mp 1115 1491 4585
spec 220 1 1491
spec 219 5 4587
spec 639 1 1491
spec 638 5 4589
mp 1119 4590 1491
mp 1191 4591 4577
mp 214 4588 4592
mp 1172 4593 1491
mp 251 4586 4594
intro 4595
mp 1198 4409 4596
intro 4597
mp 1201 4564 4598
intro 4599
intro 4600
mp 1172 1491 1491
intro 4602
intro 4603
mp 1174 1491 4604
intro 4605
dne 4606
mp 1172 4601 4607
intro 4608
mp 1120 1491 1491
intro 4610
intro 4611
mp 1174 1491 4612
intro 4613
dne 4614
mp 1120 4609 4615
intro 4616
mp 1175 1491 1491
intro 4618
intro 4619
mp 1177 1491 4620
intro 4621
dne 4622
mp 1175 4617 4623
intro 4624
mp 1177 1491 4411
intro 4626
dne 4627
mp 1119 4625 4628
intro 4629
mp 1178 4630 1491
mp 4563 1491 4631
intro 4632
gen 4633
mp 1180 4554 4634
intro 4635
dne 4636
intro 4637
intro 4638
gen 4639
mp 1207 4551 4640
intro 4641
spec 1189 1 1491
subst 1119 5 0 1491 1491
mp 1188 4643 4644
mp 201 1491 4645
intro 4646
intro 4647
intro 4648
gen 4649
gen 4650
mp 1195 4642 4651
intro 4652
spec 49 1 1491
= 1 751
refl 48
law 4656
subst 4655 48 5 1491 4657
subst 301 48 0 4654 4658
mp 543 1491 4659
intro 4660
gen 4661
mp 1187 1491 4662
intro 4663
dne 4664
intro 4665
gen 4666
mp 1190 4653 4667
intro 4668
imp 594 89
imp 4670 89
imp 1120 4671
imp 4672 89
imp 4673 89
imp 1247 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
spec 4677 1 1491
mp 1172 4610 1491
intro 4681
mp 1175 4409 4682
intro 4683
mp 1178 4680 4684
intro 4685
mp 4679 1491 4686
intro 4687
dne 4688
intro 4689
intro 4690
gen 4691
mp 1123 3980 4692
intro 4693
mp 1126 1491 4694
intro 4695
dne 4696
intro 4697
intro 4698
gen 4699
mp 1184 4669 4700
intro 4701
imp 1224 342
imp 1495 4703
spec 1167 5 1491
spec 4704 1 4705
mp 1136 4706 1491
mp 1086 4707 1491
intro 4708
gen 4709
intro 4710
gen 4711
mp 1171 4702 4712
intro 4713
imp 131 89
imp 4715 342
spec 253 5 1491
spec 4716 1 4717
= 179 17
imp 4719 89
all 4720
imp 4721 89
spec 191 5 1491
= 1209 17
imp 4724 89
all 4725
imp 4726 89
= 179 1208
imp 4728 89
all 4729
imp 4730 89
= 279 4134
imp 4732 89
all 4733
imp 4734 89
imp 4180 3778
imp 4735 4736
spec 4005 1058 4006
spec 4737 5 4738
spec 1163 5 1491
mp 1136 4740 1491
mp 4731 4739 4741
= 1209 1058
imp 4743 89
all 4744
imp 4745 89
= 4135 1208
imp 4747 89
all 4748
imp 4749 89
imp 3847 4180
imp 4750 4751
spec 4195 3863 4196
spec 4752 5 4753
= 4135 69
imp 4755 89
all 4756
imp 4757 89
imp 131 4758
imp 127 4759
spec 4242 1 4243
spec 165 5 4761
spec 4760 1 4762
mp 118 4763 1491
mp 118 4764 1491
mp 4746 4754 4765
mp 1079 1491 1491
intro 4767
intro 4768
mp 1085 1491 4769
intro 4770
dne 4771
mp 1079 4766 4772
mp 4727 4742 4773
mp 4722 4723 4774
intro 4775
mp 210 4718 4776
intro 4777
intro 4778
gen 4779
gen 4780
mp 1168 4714 4781
intro 4782
s 2010
+ 4784 1
= 4785 1058
imp 4786 89
all 4787
imp 4788 89
= 7 4784
imp 4790 89
all 4791
imp 4792 89
s 2413
= 179 4794
imp 4795 89
all 4796
imp 4797 89
+ 4794 1
= 4799 5
imp 4800 89
all 4801
imp 4802 89
imp 4803 196
imp 4798 4804
imp 118 3778
imp 3915 4806
all 4807
s 55
spec 135 203 1491
spec 4808 4809 4810
spec 4805 3863 4811
= 203 4809
= 6 1
imp 4814 196
spec 120 203 1491
spec 4815 4809 4816
= 1 4784
= 4784 1
= 1 1987
= 1987 1
s 3021
+ 5 0
s 4823
= 4824 203
add0 1
law 4826
refl 4822
law 4828
subst 4825 3021 1 4827 4829
addS 1 0
law 4831
subst 4821 4822 203 4830 4832
refl 1985
law 4834
subst 4820 1985 203 4833 4835
= 4784 203
refl 4809
law 4838
subst 4837 55 1 2016 4839
subst 4819 203 1985 4836 4840
subst 4819 1985 241 1991 4841
subst 4818 4809 241 4842 4839
subst 4814 1985 241 1991 4836
subst 4814 241 4809 4843 4844
mp 4813 4817 4845
mp 4793 4812 4846
= 4799 1208
imp 4848 89
all 4849
imp 4850 89
imp 3847 4803
imp 4851 4852
* 51 122
s 4854
+ 4855 1
= 4856 17
imp 4857 89
all 4858
imp 4859 89
= 4856 5
imp 4861 89
all 4862
imp 4863 89
imp 118 4864
imp 4860 4865
all 4866
spec 135 4809 1491
spec 4867 3863 4868
spec 4853 3863 4869
= 4799 69
imp 4871 89
all 4872
imp 4873 89
imp 118 4874
imp 571 4875
imp 1136 4876
= 4799 158
imp 4878 89
all 4879
imp 4880 89
imp 118 4881
imp 571 4882
imp 1495 4883
all 4884
all 4885
spec 1157 51 1491
spec 4886 1 4887
spec 4885 1 4888
spec 4877 1 4889
mp 1115 4890 1491
spec 4087 1 4092
mp 407 4892 4094
mp 1115 4893 1491
mp 245 4891 4894
spec 102 1 1491
mp 102 4895 4896
mp 4789 4870 4897
= 3863 3863
= 1058 1
imp 4900 3847
spec 120 3863 1491
spec 4901 3863 4902
refl 3863
law 4904
mp 4899 4903 4905
mp 1071 4898 4906
mp 4789 4847 4907
intro 4908
gen 4909
mp 1164 4783 4910
intro 4911
= 1147 4523
imp 4913 89
all 4914
imp 4915 89
s 938
+ 4917 1
* 258 122
= 4918 4919
imp 4920 89
all 4921
imp 4922 89
+ 4919 1
= 4924 5
imp 4925 89
all 4926
imp 4927 89
= 4918 5
imp 4929 89
all 4930
imp 4931 89
imp 4928 4932
imp 4923 4933
* 803 137
s 4935
+ 4936 1
= 4937 17
imp 4938 89
all 4939
imp 4940 89
= 4937 5
imp 4942 89
all 4943
imp 4944 89
imp 118 4945
imp 4941 4946
all 4947
* 278 5
s 158
spec 135 4950 1491
spec 4948 4949 4951
spec 4934 70 4952
+ 156 51
+ 4954 1
= 4955 4523
imp 4956 89
all 4957
imp 4958 89
= 1147 4954
imp 4960 89
all 4961
imp 4962 89
+ 938 51
= 4918 4964
imp 4965 89
all 4966
imp 4967 89
+ 4964 1
= 4969 5
imp 4970 89
all 4971
imp 4972 89
imp 4973 4932
imp 4968 4974
+ 158 51
spec 4948 4976 4951
spec 4975 4949 4977
= 4950 4976
= 1146 1
imp 4980 4932
spec 120 4950 1491
spec 4981 4976 4982
* 5 122
+ 51 4984
= 1 4954
= 4954 1
+ 4984 51
+ 913 1
+ 1 913
= 4989 4990
spec 15 4984 1491
spec 4991 51 4992
= 4954 1985
* 1 137
= 489 4995
spec 66 122 1491
spec 4996 5 4997
refl 4976
law 4999
subst 4994 158 4984 4998 5000
subst 4987 4988 4985 4993 5001
subst 4986 4976 4985 5002 5000
s 4984
+ 913 51
= 1 5005
= 5005 1
+ 4984 0
s 5008
+ 913 0
s 5010
= 5011 203
add0 4984
law 5013
refl 5009
law 5015
subst 5012 5008 4984 5014 5016
addS 4984 0
law 5018
subst 5007 5009 5004 5017 5019
refl 4988
law 5021
subst 5006 4988 5004 5020 5022
= 1146 203
refl 4950
law 5025
subst 5024 158 4984 4998 5026
subst 4980 5004 4988 5023 5027
subst 4980 4988 4985 4993 5028
subst 4980 4985 4976 5003 5029
mp 4979 4983 5030
mp 4963 4978 5031
+ 156 17
+ 5033 1
= 5034 4523
imp 5035 89
all 5036
imp 5037 89
= 4955 5033
imp 5039 89
all 5040
imp 5041 89
+ 938 122
= 4969 5043
imp 5044 89
all 5045
imp 5046 89
+ 5043 1
= 5048 5
imp 5049 89
all 5050
imp 5051 89
imp 5052 4973
imp 5047 5053
+ 4935 51
+ 5055 1
= 5056 17
imp 5057 89
all 5058
imp 5059 89
= 5056 5
imp 5061 89
all 5062
imp 5063 89
imp 118 5064
imp 5060 5065
all 5066
+ 158 5
spec 135 4976 1491
spec 5067 5068 5069
spec 5054 4949 5070
= 157 156
imp 5072 89
all 5073
imp 5074 89
+ 938 1
= 5076 938
imp 5077 89
all 5078
imp 5079 89
+ 938 5
= 4969 5081
imp 5082 89
all 5083
imp 5084 89
imp 245 5085
imp 5080 5086
+ 4935 1
= 5088 4935
imp 5089 89
all 5090
imp 5091 89
+ 4935 17
+ 5093 1
+ 4935 5
= 5094 5095
imp 5096 89
all 5097
imp 5098 89
imp 118 5099
imp 5092 5100
all 5101
* 1621 257
+ 5103 1
= 5104 122
imp 5105 89
all 5106
imp 5107 89
+ 5103 17
+ 5109 1
= 5110 145
imp 5111 89
all 5112
imp 5113 89
imp 118 5114
imp 5108 5115
all 5116
all 5117
spec 154 158 1491
spec 5118 158 5119
spec 5102 51 5120
spec 5087 5 5121
spec 102 158 1491
mp 5075 5122 5123
mp 571 5124 1491
mp 5042 5071 5125
= 5068 4949
= 5033 1
imp 5128 5052
spec 120 5068 1491
spec 5129 4949 5130
+ 5 4984
= 1 4523
= 4523 1
+ 51 122
* 5135 5
+ 51 137
* 5137 17
= 5138 1
+ 2010 158
+ 2413 156
= 5141 1
+ 5 158
+ 17 156
= 5144 25
refl 5143
law 5146
subst 5145 158 4984 4998 5147
+ 1 156
= 5141 5149
refl 5140
law 5151
subst 5150 2010 5 2433 5152
subst 5142 5143 5132 5148 5153
* 5137 1
+ 55 489
= 5155 5156
spec 2031 122 2032
spec 5157 5 5158
subst 5139 5140 5132 5154 5159
= 4523 2475
= 255 1
+ 1 137
= 138 5163
spec 15 122 1491
spec 5164 51 5165
+ 137 51
= 1 5167
= 5167 1
+ 122 0
s 5170
+ 137 0
s 5172
= 5173 203
add0 122
law 5175
refl 5171
law 5177
subst 5174 5170 122 5176 5178
addS 122 0
law 5180
subst 5169 5171 278 5179 5181
refl 2861
law 5183
subst 5168 2861 278 5182 5184
subst 5162 2861 5135 5166 5185
refl 4949
law 5187
subst 5161 278 5135 5186 5188
subst 5134 5136 5132 5160 5189
subst 5133 4949 5132 5190 5188
+ 4984 5
spec 4991 5 4992
= 5033 42
refl 5068
law 5195
subst 5194 158 4984 4998 5196
subst 5128 5192 5132 5193 5197
subst 5128 5132 4949 5191 5198
mp 5127 5131 5199
mp 5038 5126 5200
mp 4959 5032 5201
mp 4916 4953 5202
= 3801 137
imp 5204 89
all 5205
imp 5206 89
= 4924 294
imp 5208 89
all 5209
imp 5210 89
imp 131 5211
imp 5207 5212
= 3819 257
imp 5214 89
all 5215
imp 5216 89
= 3899 642
imp 5218 89
all 5219
imp 5220 89
imp 118 5221
imp 5217 5222
all 5223
s 1621
+ 5225 1
= 5226 122
imp 5227 89
all 5228
imp 5229 89
* 5225 17
+ 5231 1
= 5232 158
imp 5233 89
all 5234
imp 5235 89
imp 118 5236
imp 5230 5237
all 5238
all 5239
spec 167 278 1491
spec 5240 17 5241
spec 5224 5 5242
spec 5213 1 5243
mp 1145 5244 1491
mp 118 5245 1491
mp 4528 5203 5246
intro 5247
intro 5248
intro 5249
gen 5250
gen 5251
gen 5252
gen 5253
mp 1158 4912 5254
intro 5255
= 17 51
imp 5257 89
imp 302 1127
imp 5258 5259
imp 461 5260
spec 1131 5 1491
spec 5261 1 5262
mp 484 5263 1491
spec 3609 5 3610
mp 1136 5265 1491
subst 594 5 51 1491 4574
mp 1304 5266 5267
intro 5268
mp 1111 5264 5269
spec 4112 1 4113
mp 196 5271 1491
mp 197 5270 5272
intro 5273
intro 5274
intro 5275
gen 5276
gen 5277
mp 1141 5256 5278
intro 5279
spec 1122 5 3596
mp 484 5281 1491
mp 1111 5282 1491
mp 114 1491 5283
intro 5284
intro 5285
intro 5286
intro 5287
gen 5288
gen 5289
mp 1132 5280 5290
intro 5291
= 1067 178
imp 5293 89
all 5294
imp 5295 89
s 178
+ 5297 1
= 5298 1061
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 1108 5308
all 5309
= 1067 0
imp 5311 89
all 5312
imp 5313 89
= 241 1061
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5314 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
ind 1108
spec 5322 0 1491
mp 1053 5326 1491
intro 5327
mp 5324 5325 5328
= 1067 255
imp 5330 89
all 5331
imp 5332 89
s 255
+ 5334 1
= 5335 1061
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 1224 5345
spec 1104 5 1491
spec 5346 1 5347
mp 1086 5348 1491
mp 1102 1491 5349
intro 5350
gen 5351
mp 1107 1491 5352
intro 5353
dne 5354
intro 5355
gen 5356
mp 5310 5329 5357
mp 1109 5292 5358
intro 5359
= 4454 178
imp 5361 89
all 5362
imp 5363 89
s 6
* 5365 5365
= 5298 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
spec 1100 203 1491
* 5297 5297
= 7 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 4467 5380
imp 5381 89
= 8 3831
imp 5383 89
all 5384
imp 5385 89
= 1061 1
imp 5386 5387
imp 4467 5388
spec 224 4470 1491
spec 5389 6 5390
= 1092 5
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
= 8 278
imp 5397 89
all 5398
imp 5399 89
imp 5396 5400
spec 1056 6 1491
spec 5401 4470 5402
mp 5303 5403 1491
mp 5364 5391 5404
mp 1083 1491 1491
intro 5406
intro 5407
mp 1085 1491 5408
intro 5409
dne 5410
mp 1083 5405 5411
spec 1074 203 1491
subst 5382 4470 6 5412 5413
mp 5373 5374 5414
intro 5415
mp 1102 1491 5416
intro 5417
spec 1100 1 1491
= 25 178
imp 5420 89
all 5421
imp 5422 89
imp 131 3847
imp 1213 5424
= 4135 17
imp 5426 89
all 5427
imp 5428 89
imp 118 4180
imp 5429 5430
all 5431
spec 135 3863 1491
spec 5432 5 5433
spec 5425 6 5434
mp 1079 5435 4772
spec 112 5 1491
mp 5423 5436 5437
mp 5296 1491 5438
mp 5302 5439 1491
intro 5440
mp 5305 5419 5441
intro 5442
mp 1102 1491 5443
intro 5444
mp 5303 5418 5445
intro 5446
dne 5447
intro 5448
gen 5449
gen 5450
mp 1105 5360 5451
intro 5452
spec 102 3863 1491
mp 1071 1491 5454
spec 1065 1 1491
mp 1065 5455 5456
intro 5457
gen 5458
mp 1075 5453 5459
intro 5460
s 3863
+ 5462 430
= 5463 4470
spec 1063 430 1491
+ 1059 1972
= 5466 1
+ 1 3863
+ 1 5468
+ 51 5469
= 1 1061
* 241 241
* 2027 2027
= 5473 1
+ 241 5468
spec 2129 1 2130
spec 2128 5468 5476
* 1 241
+ 2232 5478
* 51 2027
* 5 2027
+ 5480 5481
= 5482 1
+ 241 5478
+ 2027 5481
= 5485 2127
= 5481 1
+ 52 3863
+ 2162 1058
+ 1 1058
= 5489 5490
spec 53 1 1491
refl 5488
law 5493
subst 5491 52 1 5492 5494
* 5 241
+ 2162 59
= 5496 5497
spec 74 1 1491
spec 73 51 5499
spec 5498 1 5500
subst 5487 5488 5468 5495 5501
refl 5484
law 5503
subst 5486 5478 5468 5502 5504
+ 1 5481
= 5482 5506
= 5480 1
+ 1046 2010
= 5509 1
+ 51 55
+ 51 2010
= 5512 241
refl 5511
law 5514
subst 5513 55 1 2016 5515
= 5509 2020
refl 2233
law 5518
subst 5517 1046 51 2222 5519
subst 5510 5511 241 5516 5520
spec 2234 1 2240
subst 5508 2233 241 5521 5522
refl 5479
law 5524
subst 5507 2232 241 5523 5525
subst 5483 5484 5475 5505 5526
spec 2031 1 2032
spec 2030 241 5528
subst 5474 5479 5475 5527 5529
subst 5474 5475 5470 5477 5530
* 241 203
* 2027 6
= 5533 2028
refl 5532
law 5535
subst 5534 203 241 4844 5536
* 1 6
= 1061 5538
refl 4470
law 5540
subst 5539 203 241 4844 5541
subst 5387 5532 5472 5537 5542
subst 5387 5472 5470 5531 5543
subst 5471 4470 5470 5544 5541
+ 51 3863
+ 5546 430
+ 51 1058
+ 5548 1972
= 5549 1
+ 3863 430
+ 51 5551
+ 1058 1972
+ 51 5553
= 5554 241
= 5553 1
+ 3863 1
+ 1 5557
+ 1058 5
+ 5 5559
= 5560 8
= 1067 5490
spec 15 3863 1491
spec 5562 1 5563
refl 5558
law 5565
subst 5561 5557 5468 5564 5566
+ 1058 8
+ 5 1067
= 5568 5569
+ 1208 8
+ 5 1209
= 5571 5572
all 5573
spec 34 3863 1491
spec 5574 1 5575
spec 5570 1 5576
subst 5556 5558 5469 5567 5577
refl 5552
law 5579
subst 5555 5551 5469 5578 5580
+ 5548 1
+ 51 1067
= 5582 5583
spec 2129 3863 2130
spec 5584 430 5585
subst 5550 5552 5470 5581 5586
+ 1 1972
= 5466 5588
= 1059 1
+ 3863 51
spec 5562 51 5563
+ 1058 51
= 1 5593
= 5593 1
+ 3863 0
s 5596
+ 1058 0
s 5598
= 5599 203
add0 3863
law 5601
refl 5597
law 5603
subst 5600 5596 3863 5602 5604
addS 3863 0
law 5606
subst 5595 5597 5462 5605 5607
refl 5591
law 5609
subst 5594 5591 5462 5608 5610
subst 5590 5591 5546 5592 5611
refl 5463
law 5613
subst 5589 5462 5546 5612 5614
subst 5467 5547 5470 5587 5615
subst 5467 5470 4470 5545 5616
mp 5464 5465 5617
intro 5618
gen 5619
mp 1066 5461 5620
intro 5621
imp 214 89
spec 253 1 1491
spec 252 5 5624
mp 5623 5625 1491
mp 196 1491 5626
intro 5627
dne 5628
intro 5629
gen 5630
gen 5631
mp 1057 5622 5632
intro 5633
+ 1040 0
= 5635 0
spec 1043 0 1491
= 5635 1
+ 0 0
add0 0
law 5640
= 5635 3021
mul0 0
law 5643
refl 5635
law 5645
subst 5642 1040 0 5644 5646
subst 5638 5639 0 5641 5647
mp 5636 5637 5648
intro 5649
mp 1045 1491 5650
= 2039 1046
spec 1048 0 1491
= 2039 1
= 1 1046
refl 1046
law 5656
subst 5655 1046 51 2222 5657
subst 5654 51 1046 5658 2043
mp 5652 5653 5659
intro 5660
mp 1050 5651 5661
intro 5662
mp 1053 5634 5663
intro 5664
spec 1032 1 1491
mp 1024 5666 1491
subst 1119 5 361 1491 1491
mp 438 5667 5668
intro 5669
intro 5670
intro 5671
gen 5672
gen 5673
mp 1039 5665 5674
intro 5675
mp 1024 3588 1491
mp 440 1491 1491
intro 5678
intro 5679
mp 442 3598 5680
intro 5681
dne 5682
mp 438 5683 1491
mp 434 5677 5684
intro 5685
intro 5686
gen 5687
mp 1033 5676 5688
intro 5689
imp 1296 89
all 5691
spec 579 1 1491
spec 578 361 5693
= 17 1020
imp 5695 89
all 5696
imp 5697 89
= 122 1020
imp 5699 89
all 5700
imp 5701 89
= 17 1006
spec 5700 5 1491
= 1 3421
= 3421 1324
imp 1770 3402
imp 3402 1770
imp 5708 89
imp 5707 5709
spec 897 17 1491
mp 5707 1491 1491
intro 5712
intro 5713
mp 5710 5711 5714
intro 5715
dne 5716
mp 1770 5717 1491
spec 3401 1 5718
mp 966 5719 1491
subst 402 1 51 5720 3419
subst 5706 51 1 5721 3452
subst 3422 1285 17 3534 5722
subst 5705 1006 17 5723 3452
mp 5703 5704 5724
intro 5725
mp 5702 1491 5726
intro 5727
gen 5728
mp 3379 3384 5729
intro 5730
dne 5731
mp 5698 1491 5732
intro 5733
gen 5734
mp 5692 5694 5735
intro 5736
dne 5737
intro 5738
mp 1025 1491 5739
subst 594 5 1020 1491 4574
spec 1018 1 1491
subst 890 1020 5 5741 5742
mp 996 1491 5743
intro 5744
gen 5745
mp 1023 1491 5746
intro 5747
dne 5748
intro 5749
mp 1026 5740 5750
intro 5751
gen 5752
mp 1030 5690 5753
intro 5754
imp 1017 1011
imp 1011 1017
imp 5757 89
imp 5756 5758
spec 443 1020 1491
mp 5756 1491 1491
intro 5761
intro 5762
mp 5759 5760 5763
intro 5764
dne 5765
mp 1017 5766 1491
mp 1011 1970 5767
intro 5768
gen 5769
mp 1019 5755 5770
intro 5771
= 412 3421
imp 5773 89
spec 1009 5 1491
spec 5774 1 5775
mp 1007 5776 1491
mp 89 1491 5777
intro 5778
gen 5779
mp 1009 1491 5780
intro 5781
dne 5782
intro 5783
gen 5784
mp 1013 5772 5785
intro 5786
s 3421
+ 5788 1
= 5789 3421
imp 5790 89
all 5791
imp 5792 89
spec 191 1006 1491
+ 3421 1
= 5795 3421
imp 5796 89
all 5797
imp 5798 89
+ 3471 51
s 5800
+ 5801 1
= 5802 5800
imp 5803 89
all 5804
imp 5805 89
+ 5800 1
= 5807 5
imp 5808 89
all 5809
imp 5810 89
= 5802 5
imp 5812 89
all 5813
imp 5814 89
imp 5811 5815
imp 5806 5816
* 361 137
+ 5818 51
s 5819
+ 5820 1
= 5821 17
imp 5822 89
all 5823
imp 5824 89
= 5821 5
imp 5826 89
all 5827
imp 5828 89
imp 118 5829
imp 5825 5830
all 5831
s 1006
spec 135 5833 1491
spec 5832 1006 5834
spec 5817 1006 5835
* 361 178
+ 5837 1
= 5838 3421
imp 5839 89
all 5840
imp 5841 89
= 5789 5837
imp 5843 89
all 5844
imp 5845 89
* 361 278
= 5802 5847
imp 5848 89
all 5849
imp 5850 89
+ 5847 1
= 5852 5
imp 5853 89
all 5854
imp 5855 89
imp 5856 5815
imp 5851 5857
* 361 6
spec 5832 5859 5834
spec 5858 1006 5860
= 5833 5859
= 5788 1
imp 5863 5815
spec 120 5833 1491
spec 5864 5859 5865
= 1 5837
= 5837 1
* 2005 2027
* 2005 2344
= 5870 1
+ 2027 2027
+ 2344 2344
= 5873 1
+ 2344 1
= 5875 2265
spec 2129 5 2130
spec 5876 2027 5877
subst 5874 2348 2320 2354 5878
+ 5480 5480
* 51 2344
+ 5881 5881
= 5882 1
+ 2027 5480
+ 2344 5881
= 5885 5875
= 5881 1
+ 1046 2413
= 5888 1
+ 51 2413
= 5890 241
refl 5512
law 5892
subst 5891 2010 5 2433 5893
= 5888 2437
refl 5509
law 5896
subst 5895 1046 51 2222 5897
subst 5889 5512 2027 5894 5898
spec 2234 5 2240
subst 5887 5509 2027 5899 5900
refl 5884
law 5902
subst 5886 5480 2027 5901 5903
+ 1 5881
= 5882 5905
refl 5880
law 5907
subst 5906 5480 2027 5901 5908
subst 5883 5884 5872 5904 5909
spec 2026 2027 2033
subst 5871 5880 5872 5910 5911
subst 5871 5872 2320 5879 5912
* 2005 6
* 2005 178
= 5915 2006
= 178 1
= 1 2273
= 2273 1
+ 17 0
s 5920
= 5921 203
add0 5
law 5923
refl 4824
law 5925
subst 5922 4823 5 5924 5926
addS 5 0
law 5928
subst 5919 4824 6 5927 5929
refl 1987
law 5931
subst 5918 1987 6 5930 5932
subst 5917 1987 2027 2278 5933
refl 5914
law 5935
subst 5916 6 2027 5934 5936
* 1 178
= 5837 5938
refl 5859
law 5940
subst 5939 361 2005 2052 5941
subst 5868 5914 5869 5937 5942
subst 5868 5869 2320 5913 5943
subst 5867 5859 2320 5944 5941
+ 2118 51
+ 2120 51
= 5947 1
+ 51 1973
+ 51 2087
= 5950 241
refl 5949
law 5952
subst 5951 1973 2118 2284 5953
+ 2120 1
+ 51 2144
= 5955 5956
spec 2129 1972 2130
spec 5957 51 5958
subst 5948 5949 2320 5954 5959
s 2118
= 1 5947
+ 2118 0
s 5963
+ 2120 0
s 5965
= 5966 203
add0 2118
law 5968
refl 5964
law 5970
subst 5967 5963 2118 5969 5971
addS 2118 0
law 5973
subst 5948 5964 5961 5972 5974
refl 5946
law 5976
subst 5962 5946 5961 5975 5977
= 5788 203
refl 5833
law 5980
subst 5979 1006 2118 3454 5981
subst 5863 5961 5946 5978 5982
subst 5863 5946 2320 5960 5983
subst 5863 2320 5859 5945 5984
mp 5862 5866 5985
mp 5846 5861 5986
= 1285 3421
imp 5988 89
all 5989
imp 5990 89
= 5838 1005
imp 5992 89
all 5993
imp 5994 89
= 5852 1323
imp 5996 89
all 5997
imp 5998 89
= 1324 5
imp 6000 89
all 6001
imp 6002 89
imp 6003 5856
imp 5999 6004
* 361 255
+ 6006 1
= 6007 17
imp 6008 89
all 6009
imp 6010 89
= 6007 5
imp 6012 89
all 6013
imp 6014 89
imp 118 6015
imp 6011 6016
all 6017
spec 135 5859 1491
spec 6018 412 6019
spec 6005 1006 6020
= 5852 1005
imp 6022 89
all 6023
imp 6024 89
imp 3778 6025
imp 1266 6026
= 1324 1005
imp 6028 89
all 6029
imp 6030 89
imp 118 6031
imp 1266 6032
all 6033
= 1324 158
imp 6035 89
all 6036
imp 6037 89
imp 118 6038
imp 1495 6039
all 6040
all 6041
spec 167 361 1491
spec 6042 361 6043
spec 6034 6 6044
spec 6027 1 6045
spec 102 361 1491
mp 1266 6046 6047
mp 196 6048 5626
mp 5995 6021 6049
imp 2004 6003
spec 120 412 1491
spec 6051 1006 6052
mp 1007 6053 1491
mp 5991 6050 6054
mp 5842 5987 6055
mp 5793 5836 6056
spec 102 1006 1491
mp 5799 6057 6058
mp 5793 5794 6059
mp 89 1491 6060
intro 6061
s 1323
+ 6063 1
= 6064 1323
imp 6065 89
all 6066
imp 6067 89
spec 191 1005 1491
= 1324 1323
imp 6070 89
all 6071
imp 6072 89
s 3471
+ 6074 1
= 6075 3471
imp 6076 89
all 6077
imp 6078 89
= 3472 5
imp 6080 89
all 6081
imp 6082 89
= 6075 5
imp 6084 89
all 6085
imp 6086 89
imp 6083 6087
imp 6079 6088
s 5818
+ 6090 1
= 6091 17
imp 6092 89
all 6093
imp 6094 89
= 6091 5
imp 6096 89
all 6097
imp 6098 89
imp 118 6099
imp 6095 6100
all 6101
s 1005
spec 135 6103 1491
spec 6102 1005 6104
spec 6089 1005 6105
= 1285 1323
imp 6107 89
all 6108
imp 6109 89
= 6064 1005
imp 6111 89
all 6112
imp 6113 89
= 6075 1323
imp 6115 89
all 6116
imp 6117 89
imp 6003 6087
imp 6118 6119
spec 6102 412 6104
spec 6120 1005 6121
= 6103 412
= 6063 1
imp 6124 6087
spec 120 6103 1491
spec 6125 412 6126
= 1 1005
subst 6128 412 1006 1491 2054
subst 5705 1006 2118 3454 3452
= 6063 203
refl 6103
law 6132
subst 6131 1005 1972 3450 6133
subst 6124 3385 1973 3439 6134
subst 6124 1973 2118 2284 6135
subst 6124 2118 1006 6130 6136
subst 6124 1006 412 6129 6137
mp 6123 6127 6138
mp 6114 6122 6139
spec 6034 1 6044
spec 6033 5 6141
mp 1266 6142 6047
mp 214 6143 1491
mp 6110 6140 6144
mp 6068 6106 6145
spec 102 1005 1491
mp 6073 6146 6147
mp 6068 6069 6148
mp 89 1491 6149
intro 6150
mp 5623 6062 6151
intro 6152
dne 6153
intro 6154
gen 6155
gen 6156
mp 1010 5787 6157
intro 6158
imp 991 89
imp 6160 983
imp 983 6160
imp 6162 89
imp 6161 6163
spec 897 59 1491
mp 6162 1491 1491
intro 6166
intro 6167
mp 6164 6165 6168
intro 6169
dne 6170
= 1 158
imp 401 6172
= 413 156
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 411 6178
imp 6179 89
imp 407 6180
imp 6181 89
imp 6173 6182
imp 6183 89
imp 6184 425
all 6185
imp 892 6186
imp 3402 6187
spec 986 5 1491
spec 6188 1 6189
imp 996 968
imp 968 996
imp 6192 89
imp 6191 6193
spec 897 5 1491
mp 6191 1491 1491
intro 6196
intro 6197
mp 6194 6195 6198
intro 6199
dne 6200
mp 996 6201 1491
mp 968 6190 6202
mp 890 3582 1491
mp 892 6203 6204
mp 983 6171 6205
mp 991 6206 1491
intro 6207
dne 6208
intro 6209
intro 6210
mp 998 1491 6211
= 549 430
imp 6213 89
all 6214
imp 6215 89
= 412 549
imp 6217 89
all 6218
imp 6219 89
imp 6216 6220
imp 6220 6216
imp 6222 89
imp 6221 6223
spec 443 69 1491
mp 6222 1491 1491
intro 6226
intro 6227
mp 6224 6225 6228
intro 6229
dne 6230
* 361 2475
= 6232 69
spec 6218 2475 1491
* 361 4984
= 6235 1
* 17 412
* 122 1005
= 6238 324
refl 6237
law 6240
subst 6239 412 5 1491 6241
+ 2475 2475
= 1 6238
= 6238 1
* 17 430
* 122 1972
= 6247 1
+ 158 158
= 6249 1
+ 2475 70
+ 4984 158
+ 4984 1
= 6252 6253
* 1 122
= 324 6255
spec 66 17 1491
spec 6256 1 6257
refl 6251
law 6259
subst 6254 70 2475 6258 6260
+ 1 158
= 6249 6262
refl 2201
law 6264
subst 6263 70 2475 6258 6265
subst 6250 6251 6243 6261 6266
spec 2930 1 2931
spec 2185 1 6268
subst 6248 2201 6243 6267 6269
subst 6239 412 430 2056 6241
subst 6245 6246 6243 6270 6271
subst 6244 6237 6243 6272 6241
* 2005 2475
* 2005 4984
= 6275 1
* 51 2475
+ 6277 6277
* 51 4984
+ 6279 6279
= 6280 1
+ 2475 6277
+ 4984 6279
= 6283 6253
spec 56 2475 1491
refl 6282
law 6286
subst 6284 6277 2475 6285 6287
+ 1 6279
= 6280 6289
refl 6278
law 6291
subst 6290 6277 2475 6285 6292
subst 6281 6282 6243 6288 6293
spec 2026 2475 2033
subst 6276 6278 6243 6294 6295
* 1 4984
= 6235 6297
refl 6232
law 6299
subst 6298 361 2005 2052 6300
subst 6236 6274 6243 6296 6301
subst 6236 6243 6237 6273 6302
subst 6236 6237 69 6242 6303
mp 6233 6234 6304
intro 6305
mp 6220 6231 6306
mp 6216 1491 6307
intro 6308
gen 6309
mp 437 3605 6310
intro 6311
dne 6312
intro 6313
mp 996 1491 1491
mp 434 6314 6315
mp 991 1491 6316
intro 6317
* 361 64
= 6319 69
spec 6218 64 1491
* 361 4072
= 6322 1
* 412 5
* 1005 17
= 6325 2475
refl 6324
law 6327
subst 6326 412 17 1491 6328
+ 64 64
= 1 6325
= 6325 1
* 430 5
* 1972 1
+ 59 59
= 6334 6335
spec 80 1 1491
spec 79 1 6337
spec 6336 5 6338
subst 6326 412 430 2056 6328
subst 6332 6333 6330 6339 6340
subst 6331 6324 6330 6341 6328
* 2005 64
* 2005 4072
= 6344 1
* 51 64
+ 6346 6346
* 51 4072
+ 6348 6348
= 6349 1
+ 64 6346
+ 4072 6348
+ 4072 1
= 6352 6353
spec 56 64 1491
refl 6351
law 6356
subst 6354 6346 64 6355 6357
+ 1 6348
= 6349 6359
refl 6347
law 6361
subst 6360 6346 64 6355 6362
subst 6350 6351 6330 6358 6363
spec 2026 64 2033
subst 6345 6347 6330 6364 6365
* 1 4072
= 6322 6367
refl 6319
law 6369
subst 6368 361 2005 2052 6370
subst 6323 6343 6330 6366 6371
subst 6323 6330 6324 6342 6372
subst 6323 6324 69 6329 6373
mp 6320 6321 6374
intro 6375
mp 6220 6231 6376
mp 6216 1491 6377
intro 6378
gen 6379
mp 2953 2966 6380
intro 6381
dne 6382
mp 991 1491 6383
intro 6384
mp 996 6318 6385
intro 6386
dne 6387
intro 6388
mp 999 6212 6389
intro 6390
gen 6391
gen 6392
mp 1004 6159 6393
intro 6394
+ 549 1005
+ 51 412
= 6396 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
+ 284 69
+ 51 70
= 6405 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
= 1 549
imp 543 6414
= 596 284
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 251 6420
imp 6421 89
imp 571 6422
imp 6423 89
imp 6415 6424
imp 6425 89
imp 6426 425
all 6427
imp 1115 6428
imp 6413 6429
* 257 137
+ 6431 69
= 6432 855
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
= 1 284
imp 543 6440
= 596 6431
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 251 6446
imp 6447 89
imp 571 6448
imp 6449 89
imp 6441 6450
imp 6451 89
imp 6452 594
all 6453
imp 196 6454
imp 6439 6455
all 6456
spec 880 59 1491
spec 6457 51 6458
spec 6430 361 6459
+ 284 1005
+ 17 412
= 6461 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
+ 17 1005
+ 1046 412
= 6470 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
= 6470 6397
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
+ 122 1005
= 6486 6397
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
+ 137 1005
= 6494 6397
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
= 6486 6462
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
+ 2413 412
= 6461 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6508 6516
imp 6501 6517
+ 257 1005
= 6519 6397
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
+ 938 1005
= 6527 6509
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6508 6534
imp 6526 6535
all 6536
+ 803 1005
+ 137 412
= 6538 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
* 803 122
+ 6547 1005
+ 156 412
= 6548 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6508 6556
imp 6546 6557
all 6558
all 6559
= 6519 6539
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
= 6527 6549
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6508 6574
imp 6567 6575
all 6576
all 6577
all 6578
spec 953 361 1491
spec 6579 5 6580
spec 6560 51 6581
spec 6537 1 6582
spec 6518 51 6583
= 6519 6462
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
spec 3401 1 1491
mp 966 6592 1491
= 6470 6539
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
+ 122 412
= 6470 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6508 6608
all 6609
spec 509 361 1491
spec 6610 1 6611
spec 6609 17 6612
+ 257 412
= 6470 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 3400 6621
imp 543 1723
= 596 257
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 251 6628
imp 6629 89
imp 571 6630
imp 6631 89
imp 6623 6632
imp 6633 89
+ 803 324
= 472 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6634 6642
all 6643
spec 618 17 1491
spec 6644 361 6645
spec 6622 1 6646
mp 966 6647 1491
mp 6600 6613 6648
subst 6591 1 51 6593 6649
mp 6501 1491 6650
intro 6651
gen 6652
mp 3379 3384 6653
intro 6654
dne 6655
mp 6493 6584 6656
imp 424 89
all 6658
spec 628 1 1491
spec 627 361 6660
= 6494 6462
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
spec 967 1 1491
mp 424 6669 1491
spec 6609 5 6612
imp 966 6600
= 472 1529
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 874 6679
all 6680
spec 618 5 1491
spec 6681 361 6682
spec 6672 1 6683
mp 424 6684 1491
mp 6608 6671 6685
subst 6668 1 51 6670 6686
mp 6493 1491 6687
intro 6688
gen 6689
mp 6659 6661 6690
intro 6691
dne 6692
mp 6485 6657 6693
subst 6478 59 59 4078 6694
subst 6469 1046 51 2222 6695
mp 6404 6460 6696
mp 1266 6697 3672
intro 6698
intro 6699
gen 6700
gen 6701
mp 987 6395 6702
intro 6703
+ 284 804
= 6705 940
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
+ 284 806
= 939 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
+ 4935 1622
+ 6431 1624
= 6721 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
+ 6431 1622
+ 17 1624
= 6730 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 6721 6731
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6738 6745
imp 6729 6746
v n8
* 6748 5
+ 5103 6749
* 6748 1
+ 122 6751
= 6750 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
+ 122 6749
+ 17 6751
= 6760 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
= 6750 6761
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6768 6775
imp 6759 6776
all 6777
v n9
* 6779 5
+ 137 6780
* 6779 1
+ 122 6782
= 6781 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
+ 122 6780
+ 17 6782
= 6791 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
= 6781 6792
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6799 6806
imp 6790 6807
all 6808
all 6809
spec 739 137 1491
spec 6810 158 6811
spec 6778 69 6812
spec 6747 70 6813
+ 803 1622
= 6815 1625
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
+ 4351 1622
+ 4233 1624
= 6823 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6822 6831
+ 1621 6749
= 6833 6752
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
* 1621 17
+ 6841 6749
+ 549 6751
= 6842 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6840 6850
all 6851
+ 156 6780
+ 549 6782
= 6853 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6790 6861
all 6862
all 6863
spec 911 137 1491
spec 6864 122 6865
spec 6852 17 6866
spec 6832 5 6867
mp 814 6868 1491
mp 6720 6814 6869
+ 137 1622
+ 122 1624
= 6871 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
+ 913 1622
+ 915 1624
= 6880 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6879 6888
+ 257 6749
= 6890 6752
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
* 17 257
+ 6898 6749
+ 915 6751
= 6899 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6897 6907
all 6908
+ 913 6780
+ 915 6782
= 6910 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6790 6918
all 6919
all 6920
spec 927 137 1491
spec 6921 5 6922
spec 6909 1 6923
spec 6889 17 6924
mp 937 6925 1491
mp 6712 6870 6926
intro 6927
intro 6928
gen 6929
gen 6930
gen 6931
gen 6932
gen 6933
mp 954 6704 6934
intro 6935
* 122 257
+ 6937 804
* 122 137
+ 6939 806
= 6938 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
* 137 803
+ 6948 1622
* 137 257
+ 6950 1624
= 6949 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
* 803 549
+ 6937 6959
= 6960 6940
imp 6961 89
all 6962
imp 6963 89
spec 6956 69 1491
* 257 69
+ 913 6966
* 257 70
+ 915 6968
= 6967 6969
spec 6962 70 1491
= 6960 1
* 17 654
+ 257 4351
* 122 6974
= 6975 1
* 17 655
+ 137 804
* 122 6978
= 6979 1
* 1 6898
+ 6981 915
* 803 158
+ 6939 6983
= 1 6984
= 6984 1
+ 915 6981
+ 6939 1
+ 1 6939
= 6988 6989
spec 15 915 1491
spec 6990 6981 6991
= 6984 6988
= 6983 1
* 257 2475
* 803 4984
= 6996 1
* 1 4233
* 5 6547
= 6999 59
* 1 803
= 806 7001
spec 66 257 1491
spec 7002 17 7003
refl 6998
law 7005
subst 7000 4233 6898 7004 7006
* 1 257
* 7008 17
* 5 803
* 7010 1
* 5 806
= 7011 7012
spec 86 1 1491
spec 85 257 7014
spec 7013 17 7015
* 645 17
* 804 122
= 7018 6255
spec 7002 1 7003
refl 7017
law 7021
subst 7019 645 7008 7020 7022
= 1 7018
* 804 1
* 803 59
= 7025 7026
* 1622 1
* 1621 59
= 7028 7029
all 7030
spec 86 257 1491
spec 7031 1 7032
spec 7027 17 7033
subst 7024 7017 6995 7034 7022
subst 6997 7017 7009 7023 7035
subst 6997 7009 6998 7016 7036
subst 6997 6998 6981 7007 7037
= 6983 806
refl 6968
law 7040
subst 7039 70 2475 6258 7041
subst 6994 6995 6981 7038 7042
refl 6969
law 7044
subst 6993 6968 6981 7043 7045
subst 6986 6987 6982 6992 7046
subst 6985 6969 6982 7047 7045
+ 7008 122
* 17 7049
+ 7010 137
* 122 7051
= 7052 1
* 17 7008
+ 7054 915
* 122 7010
+ 7056 6939
= 7057 6989
= 7056 1
* 2475 257
* 4984 1
* 5 324
= 7061 7062
spec 85 17 7014
spec 7063 257 7064
* 70 257
* 158 803
= 7067 7001
refl 7066
law 7069
subst 7068 70 2475 6258 7070
= 1 7067
* 158 1
* 122 59
= 7073 7074
* 294 1
* 137 59
= 7076 7077
all 7078
spec 86 17 1491
spec 7079 1 7080
spec 7075 257 7081
subst 7072 7066 7054 7082 7070
subst 7059 7066 7060 7071 7083
subst 7059 7060 6981 7065 7084
refl 7055
law 7086
subst 7058 7054 6981 7085 7087
+ 7010 1
* 122 7089
+ 7056 324
= 7090 7091
spec 2930 7008 2931
spec 7092 122 7093
subst 7053 7055 6982 7088 7094
= 6979 324
= 6978 1
+ 122 7008
spec 5164 7008 5165
= 6978 138
refl 655
law 7101
subst 7100 645 7008 7020 7102
subst 7097 7098 7049 7099 7103
refl 6977
law 7105
subst 7096 655 7049 7104 7106
subst 6980 7050 6982 7095 7107
subst 6980 6982 6969 7048 7108
= 6975 324
refl 6973
law 7111
subst 7110 654 655 1491 7112
subst 6976 6977 6969 7109 7113
* 5 6898
+ 7115 913
= 1 6975
* 5 257
+ 7118 137
* 17 7119
* 17 803
+ 7121 257
* 122 7122
= 7123 1
* 17 7118
+ 7125 913
* 122 7121
+ 7127 6937
+ 1 6937
= 7128 7129
= 7127 1
* 4072 257
* 915 1
* 17 324
= 7133 7134
all 7075
spec 86 5 1491
spec 7136 17 7137
spec 7135 257 7138
* 69 257
* 549 803
= 7141 7001
spec 6256 5 6257
refl 7140
law 7144
subst 7142 69 4072 7143 7145
= 1 7141
* 549 1
* 122 70
= 7148 7149
spec 7079 5 7080
spec 7150 257 7151
subst 7147 7140 7125 7152 7145
subst 7131 7140 7132 7146 7153
subst 7131 7132 7115 7139 7154
refl 7126
law 7156
subst 7130 7125 7115 7155 7157
+ 7121 1
* 122 7159
+ 7127 324
= 7160 7161
spec 2930 7118 2931
spec 7162 137 7163
subst 7124 7126 7116 7158 7164
= 6974 1
+ 137 7118
+ 1 257
= 4228 7168
spec 15 137 1491
spec 7169 7118 7170
= 6974 4228
spec 7002 5 7003
refl 654
law 7174
subst 7172 642 7118 7173 7175
subst 7166 7167 7119 7171 7176
subst 7110 654 7119 7177 7112
subst 6976 7120 7116 7165 7178
subst 7117 6973 7116 7179 7112
+ 913 7115
+ 6937 1
= 7182 7129
spec 15 913 1491
spec 7183 7115 7184
= 6960 7182
= 6959 1
* 257 4072
* 803 915
= 7189 1
* 5 4233
* 17 6547
= 7192 70
refl 7191
law 7194
subst 7193 4233 6898 7004 7195
* 7118 17
* 7121 1
* 17 806
= 7198 7199
spec 7136 257 7137
spec 7200 17 7201
* 642 17
* 4351 122
= 7204 6255
refl 7203
law 7206
subst 7205 642 7118 7173 7207
= 1 7204
* 4351 1
* 803 70
= 7210 7211
spec 7031 5 7032
spec 7212 17 7213
subst 7209 7203 7188 7214 7207
subst 7190 7203 7197 7208 7215
subst 7190 7197 7191 7202 7216
subst 7190 7191 7115 7196 7217
= 6959 806
refl 6966
law 7220
subst 7219 69 4072 7143 7221
subst 7187 7188 7115 7218 7222
refl 6967
law 7224
subst 7186 6966 7115 7223 7225
subst 6972 7181 7116 7185 7226
subst 6972 7116 6973 7180 7227
subst 6972 6973 6969 7114 7228
mp 6970 6971 7229
intro 7230
mp 6964 6965 7231
intro 7232
mp 6958 1491 7233
intro 7234
gen 7235
mp 658 1491 7236
intro 7237
dne 7238
mp 6947 1491 7239
intro 7240
gen 7241
mp 661 1491 7242
intro 7243
dne 7244
intro 7245
gen 7246
gen 7247
gen 7248
gen 7249
mp 928 6936 7250
intro 7251
+ 938 6959
= 7253 6713
imp 7254 89
all 7255
imp 7256 89
spec 6727 69 1491
+ 156 6966
+ 549 6968
= 7259 7260
spec 7255 70 1491
= 7253 1
* 654 17
* 6974 122
= 7265 1
* 655 17
* 6978 122
= 7268 1
+ 284 6983
= 1 7270
= 7270 1
+ 1 6983
= 7270 7273
spec 4996 17 4997
refl 7260
law 7276
subst 7274 549 915 7275 7277
subst 7272 6969 6987 7046 7278
subst 7272 6987 6982 6992 7279
subst 7271 7260 6982 7280 7277
* 7049 17
* 7051 122
= 7283 1
+ 7009 549
* 7010 122
+ 7286 284
= 7287 1
+ 6981 549
* 122 803
* 5 7290
+ 7291 284
+ 7291 1
= 7292 7293
refl 7289
law 7295
subst 7294 549 915 7275 7296
+ 1 284
= 7287 7298
= 7286 1
subst 7300 6998 6981 7007 7016
refl 7285
law 7302
subst 7299 7009 6981 7301 7303
subst 7288 7289 6982 7297 7304
* 7051 1
+ 7011 489
= 7306 7307
* 17 1621
+ 7309 5
* 7310 1
* 7309 1
+ 7312 59
= 7311 7313
all 7314
spec 80 7008 1491
spec 7315 122 7316
spec 7308 17 7317
subst 7284 7285 6982 7305 7318
= 7268 6255
refl 7267
law 7321
subst 7320 655 7049 7104 7322
subst 7269 7282 6982 7319 7323
subst 7269 6982 7260 7281 7324
= 7265 6255
refl 7264
law 7327
subst 7326 654 655 1491 7328
subst 7266 7267 7260 7325 7329
= 1 7265
* 7119 17
* 7122 122
= 7333 1
+ 7197 156
* 7121 122
+ 7336 938
= 7337 1
+ 7115 156
* 17 7290
+ 7340 938
+ 7340 1
= 7341 7342
= 645 7008
spec 66 137 1491
spec 7344 17 7345
refl 7339
law 7347
subst 7343 156 913 7346 7348
+ 1 938
= 7337 7350
= 7336 1
subst 7352 7191 7115 7196 7202
refl 7335
law 7354
subst 7351 7197 7115 7353 7355
subst 7338 7339 7116 7349 7356
* 7122 1
+ 7198 645
= 7358 7359
* 122 1621
+ 7361 5
* 7362 1
* 7361 1
+ 7364 59
= 7363 7365
all 7366
spec 80 7118 1491
spec 7367 137 7368
spec 7360 17 7369
subst 7334 7335 7116 7357 7370
subst 7326 654 7119 7177 7328
subst 7266 7332 7116 7371 7372
subst 7331 7264 7116 7373 7328
+ 1 6959
= 7253 7375
refl 7259
law 7377
subst 7376 156 913 7346 7378
subst 7263 6967 7181 7226 7379
subst 7263 7181 7116 7185 7380
subst 7263 7116 7264 7374 7381
subst 7263 7264 7260 7330 7382
mp 7261 7262 7383
intro 7384
mp 7257 7258 7385
intro 7386
mp 6729 1491 7387
intro 7388
gen 7389
mp 658 1491 7390
intro 7391
dne 7392
mp 6720 1491 7393
intro 7394
gen 7395
mp 661 1491 7396
intro 7397
dne 7398
intro 7399
gen 7400
gen 7401
gen 7402
gen 7403
mp 912 7252 7404
intro 7405
imp 966 426
spec 428 5 1491
spec 7407 1 7408
mp 424 7409 1491
mp 2956 1491 1491
intro 7411
intro 7412
mp 2958 2959 7413
intro 7414
dne 7415
imp 201 2954
imp 2954 201
imp 7418 89
imp 7417 7419
= 412 122
imp 7421 89
all 7422
imp 7423 89
imp 201 7424
imp 7424 201
imp 7426 89
imp 7425 7427
imp 7428 89
imp 966 7429
= 70 137
imp 7431 89
all 7432
imp 7433 89
imp 201 7434
imp 7434 201
imp 7436 89
imp 7435 7437
imp 7438 89
imp 874 7439
all 7440
spec 852 5 1491
spec 7441 361 7442
spec 7430 1 7443
mp 424 7444 1491
mp 7417 1491 1491
intro 7446
intro 7447
mp 7420 7445 7448
intro 7449
dne 7450
mp 201 7451 1491
mp 2954 7416 7452
mp 995 1491 7453
intro 7454
mp 202 7410 7455
intro 7456
gen 7457
intro 7458
mp 893 1491 7459
= 0 51
= 241 51
imp 7462 89
all 7463
imp 7464 89
spec 2071 51 2072
spec 399 0 1491
mp 7465 7466 7467
imp 966 201
all 7469
imp 995 7470
imp 7470 995
imp 7472 89
imp 7471 7473
spec 888 5 1491
mp 7471 1491 1491
intro 7476
intro 7477
mp 7474 7475 7478
intro 7479
dne 7480
mp 995 7481 1491
spec 7469 1 7482
mp 424 7483 1491
subst 402 1 0 7484 3419
subst 2069 1 51 6670 7485
mp 7461 7468 7486
mp 89 1491 7487
intro 7488
gen 7489
mp 6659 6661 7490
intro 7491
dne 7492
intro 7493
intro 7494
mp 894 7460 7495
intro 7496
gen 7497
mp 898 7406 7498
intro 7499
+ 0 412
= 6470 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
+ 122 69
+ 0 70
= 7509 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 607 201
all 7518
imp 245 7519
imp 7517 7520
spec 880 1 1491
spec 879 0 7522
spec 7521 361 7523
imp 438 7508
spec 674 361 1491
spec 7525 1 7526
mp 438 7527 3605
mp 7508 7524 7528
= 2005 361
spec 405 51 1491
mp 7530 7531 3154
intro 7532
mp 407 7529 7533
intro 7534
mp 884 1491 7535
imp 7508 438
spec 486 361 1491
spec 7537 1 7538
= 6486 7501
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
spec 7469 1 1491
mp 424 7547 1491
subst 6668 1 0 7548 6686
mp 7546 1491 7549
intro 7550
gen 7551
mp 6659 6661 7552
intro 7553
dne 7554
mp 7508 7539 7555
mp 438 5683 7556
intro 7557
mp 885 7536 7558
intro 7559
gen 7560
mp 889 7500 7561
intro 7562
= 179 137
imp 7564 89
all 7565
imp 7566 89
imp 548 114
imp 7567 7568
imp 727 7569
all 7570
spec 717 5 1491
spec 7571 1 7572
spec 715 17 7573
+ 257 158
= 7575 608
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
+ 803 489
= 488 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
+ 803 294
= 7591 490
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 497
imp 7590 7599
+ 122 806
= 6978 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
= 6978 930
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 937 7615
imp 7608 7616
all 7617
all 7618
spec 739 5 1491
spec 7619 1 7620
spec 737 122 7621
spec 7600 17 7622
imp 313 1723
= 343 257
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 342 7629
imp 7630 89
imp 319 7631
imp 7632 89
imp 7624 7633
imp 7634 89
= 498 7583
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7635 7642
imp 543 1794
= 596 803
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 251 7649
imp 7650 89
imp 571 7651
imp 7652 89
imp 7644 7653
imp 7654 89
+ 1621 324
= 472 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7655 7663
all 7664
spec 618 122 1491
spec 7665 5 7666
spec 7643 1 7667
mp 874 7668 1491
mp 6679 7623 7669
mp 7582 7670 1491
mp 615 7574 7671
mp 871 1491 1491
intro 7673
intro 7674
mp 873 1491 7675
intro 7676
dne 7677
= 241 278
imp 7679 89
all 7680
imp 7681 89
= 241 255
imp 7683 89
all 7684
imp 7685 89
imp 3874 245
imp 7686 7687
spec 4090 178 4091
spec 7688 5 7689
= 2 122
imp 7691 89
all 7692
imp 7693 89
imp 107 399
spec 185 0 1491
spec 7695 17 7696
spec 107 17 1491
mp 7694 7697 7698
mp 7682 7690 7699
mp 3915 7700 1491
mp 571 7678 7701
mp 869 7702 4390
intro 7703
dne 7704
mp 251 7672 7705
mp 3915 7706 1491
intro 7707
gen 7708
intro 7709
intro 7710
gen 7711
gen 7712
gen 7713
mp 881 7563 7714
intro 7715
+ 137 158
= 7717 473
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
+ 0 489
= 498 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 461
spec 486 5 1491
spec 7733 17 7734
+ 257 294
= 7736 490
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
+ 17 642
= 7744 655
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 727 7751
all 7752
spec 509 5 1491
spec 7753 1 7754
spec 507 17 7755
= 498 1692
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 354 7763
spec 6644 5 6645
spec 7764 1 7765
mp 607 7766 1491
mp 615 7756 7767
subst 7743 1 0 1491 7768
mp 7724 7735 7769
intro 7770
mp 845 1491 7771
imp 313 201
= 343 0
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 342 7778
imp 7779 89
imp 319 7780
imp 7781 89
imp 7773 7782
imp 7783 89
imp 7784 89
all 7785
imp 837 89
all 7787
imp 7788 89
spec 628 0 1491
spec 7789 5 7790
= 122 0
imp 7792 201
= 241 137
imp 7794 89
all 7795
imp 7796 89
+ 489 5
= 7798 0
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 548 7803
imp 7804 89
imp 7797 7805
imp 7806 89
imp 7793 7807
imp 7808 89
imp 7809 201
spec 839 17 1491
spec 7810 1 7811
mp 7784 7812 1491
= 7736 7725
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 114
imp 114 7820
imp 7822 89
imp 7821 7823
= 17 137
imp 7792 7825
+ 489 122
= 7827 257
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 4513 7832
imp 7833 89
imp 7797 7834
imp 7835 89
imp 7826 7836
imp 7837 89
+ 803 642
+ 0 645
= 7839 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 301
imp 301 7847
imp 7849 89
imp 7848 7850
imp 7851 89
imp 7809 7852
imp 7838 7853
= 5 257
imp 768 7855
= 778 803
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 777 7861
imp 7862 89
imp 773 7863
imp 7864 89
imp 7856 7865
imp 7866 89
imp 768 201
= 791 0
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 293 7873
imp 7874 89
imp 773 7875
imp 7876 89
imp 7868 7877
imp 7878 89
+ 1621 804
+ 0 806
= 7880 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 114
imp 114 7888
imp 7890 89
imp 7889 7891
imp 7892 89
imp 7879 7893
imp 7867 7894
all 7895
= 257 0
= 5 803
imp 7897 7898
= 241 803
imp 7900 89
all 7901
imp 7902 89
= 179 803
imp 7904 89
all 7905
imp 7906 89
+ 806 17
= 7908 1621
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7907 7913
imp 7914 89
imp 7903 7915
imp 7916 89
imp 7899 7917
imp 7918 89
imp 7897 594
= 7 803
imp 7921 89
all 7922
imp 7923 89
+ 806 5
= 7925 122
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7924 7930
imp 7931 89
imp 7903 7932
imp 7933 89
imp 7920 7934
imp 7935 89
+ 6748 1622
+ 137 1624
= 7937 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 114
imp 114 7945
imp 7947 89
imp 7946 7948
imp 7949 89
imp 7936 7950
imp 7919 7951
all 7952
all 7953
= 803 0
imp 7955 314
= 241 1621
imp 7957 89
all 7958
imp 7959 89
= 179 1621
imp 7961 89
all 7962
imp 7963 89
+ 1624 17
= 7965 137
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
imp 7960 7972
imp 7973 89
imp 7956 7974
imp 7975 89
imp 7955 594
= 7 1621
imp 7978 89
all 7979
imp 7980 89
+ 1624 5
= 7982 122
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7960 7989
imp 7990 89
imp 7977 7991
imp 7992 89
+ 137 6751
= 6890 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 114
imp 114 8001
imp 8003 89
imp 8002 8004
imp 8005 89
imp 7993 8006
imp 7976 8007
all 8008
all 8009
all 8010
spec 825 17 1491
spec 8011 122 8012
spec 7954 0 8013
spec 7896 5 8014
spec 7854 1 8015
mp 336 8016 1491
mp 7784 8017 1491
mp 7821 1491 1491
intro 8019
intro 8020
mp 7824 8018 8021
intro 8022
dne 8023
= 324 137
imp 8025 89
all 8026
imp 8027 89
= 489 5
imp 8029 89
all 8030
imp 8031 89
= 7744 7840
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8032 8039
spec 674 17 1491
spec 8040 122 8041
mp 8028 8042 1491
mp 7820 8024 8043
subst 301 1 0 7813 8044
mp 543 1491 8045
intro 8046
gen 8047
mp 7786 7791 8048
intro 8049
dne 8050
intro 8051
mp 846 7772 8052
intro 8053
intro 8054
gen 8055
gen 8056
gen 8057
mp 853 7716 8058
intro 8059
= 0 0
imp 543 8061
+ 70 0
= 8063 0
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 571 8068
imp 8069 89
imp 571 8070
imp 8071 89
imp 8062 8072
imp 8073 89
= 325 0
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 323 8079
imp 8080 89
imp 319 8081
imp 8082 89
imp 544 8083
imp 8084 89
imp 7784 114
imp 8085 8086
imp 7792 543
+ 489 17
= 8089 0
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 7567 8094
imp 8095 89
imp 7797 8096
imp 8097 89
imp 8088 8098
imp 8099 89
imp 7809 114
imp 8100 8101
all 8102
all 8087
all 8104
spec 359 0 1491
spec 8105 5 8106
spec 8103 1 8107
spec 8087 0 8108
mp 837 8109 1491
intro 4105
mp 8062 1491 8111
mp 571 1491 1491
* 5 0
+ 8114 0
= 8115 0
spec 8065 0 1491
* 17 0
+ 8118 0
= 8119 1
= 8119 3021
mul0 5
law 8122
refl 8115
law 8124
subst 8121 8114 0 8123 8125
subst 8120 5639 0 5641 8126
mp 8116 8117 8127
intro 8128
mp 8067 8113 8129
intro 8130
intro 8131
mp 8071 8112 8132
intro 8133
mp 8074 8110 8134
intro 8135
gen 8136
gen 8137
mp 840 8060 8138
intro 8139
imp 768 89
= 6871 6731
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
= 279 803
imp 8149 89
all 8150
imp 8151 89
imp 7924 301
imp 8152 8153
imp 8148 8154
imp 7981 114
imp 7964 8156
imp 6768 8157
all 8158
spec 717 137 1491
spec 8159 5 8160
spec 8155 1 8161
= 805 930
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
= 929 1348
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
+ 803 1624
= 6871 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
= 6815 6731
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 8148
imp 8184 8192
= 6890 6761
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 6768 8200
imp 6897 8201
all 8202
spec 6810 5 6811
spec 8203 122 8204
spec 8193 1 8205
imp 7897 1723
= 7925 257
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 7924 8212
imp 8213 89
imp 7903 8214
imp 8215 89
imp 8207 8216
imp 8217 89
+ 17 1622
= 8219 8177
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8218 8226
spec 7665 137 7666
spec 8227 5 8228
mp 789 8229 1491
mp 8176 8206 8230
+ 257 1622
= 8232 6731
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 8191
imp 6822 8240
= 6833 6761
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 6768 8248
imp 6840 8249
all 8250
spec 6810 122 6811
spec 8251 17 8252
spec 8241 1 8253
mp 814 8254 1491
+ 17 804
= 8256 807
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
+ 122 1622
= 8264 6731
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
= 8219 6872
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8271 8278
+ 17 6749
= 8280 6752
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 6768 8287
all 8288
spec 509 137 1491
spec 8289 1 8290
spec 8279 17 8291
imp 7897 337
= 7925 137
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 7924 8298
imp 8299 89
imp 7903 8300
imp 8301 89
imp 8293 8302
imp 8303 89
= 8219 1625
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8304 8311
spec 6644 137 6645
spec 8312 1 8313
mp 802 8314 1491
mp 8263 8292 8315
mp 7615 8255 8316
mp 8169 8231 8317
mp 937 8162 8318
mp 786 1491 1491
intro 8320
intro 8321
mp 788 1491 8322
intro 8323
dne 8324
= 0 137
imp 8326 89
= 2 257
imp 8328 89
all 8329
imp 8330 89
spec 4062 137 4063
spec 107 137 1491
mp 8331 8332 8333
subst 201 0 137 1491 4105
mp 768 1491 8335
intro 8336
mp 8327 8334 8337
mp 773 8325 8338
mp 777 1491 1491
intro 8340
intro 8341
mp 784 8339 8342
intro 8343
dne 8344
mp 777 8319 8345
mp 799 1491 1491
intro 8347
intro 8348
mp 801 1491 8349
intro 8350
dne 8351
mp 773 8352 8338
mp 293 1491 1491
intro 8354
intro 8355
mp 797 8353 8356
intro 8357
dne 8358
mp 293 8346 8359
mp 114 1491 8360
intro 8361
mp 790 1491 1491
intro 8363
intro 8364
mp 801 1491 8365
intro 8366
dne 8367
mp 768 8368 1491
subst 402 1 17 8369 3419
+ 257 751
+ 137 48
= 8371 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
= 122 17
imp 8379 8380
imp 8380 8379
imp 8382 89
imp 8381 8383
+ 803 751
= 8385 753
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 2569
imp 2569 8392
imp 8394 89
imp 8393 8395
imp 8396 89
spec 766 122 1491
spec 8397 17 8398
mp 8381 1491 1491
intro 8400
intro 8401
mp 8384 8399 8402
intro 8403
dne 8404
+ 803 69
+ 257 70
= 8406 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
subst 8414 137 0 1491 1491
mp 8379 8405 8415
subst 2569 17 1 8370 8416
mp 769 1491 1491
intro 8418
intro 8419
mp 788 1491 8420
intro 8421
dne 8422
mp 768 8423 1491
subst 301 122 1 8417 8424
mp 114 1491 8425
intro 8426
mp 8141 8362 8427
intro 8428
dne 8429
intro 8430
mp 815 1491 8431
= 929 807
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
= 805 7601
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
= 6815 7938
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8148 8191
imp 8453 8454
spec 8251 5 8252
spec 8455 17 8456
= 8219 7938
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8148 8464
spec 8289 5 8290
spec 8465 122 8466
mp 8176 8467 8230
mp 8446 8457 8468
subst 594 5 1 1491 4574
subst 8311 1 5 8470 8315
mp 8439 8469 8471
intro 8472
mp 816 8432 8473
intro 8474
intro 8475
intro 8476
gen 8477
gen 8478
gen 8479
gen 8480
gen 8481
mp 826 8140 8482
intro 8483
* 0 17
+ 137 8485
= 8486 1
= 752 1
add0 17
law 8489
= 752 123
refl 753
law 8492
subst 8491 48 0 4654 8493
subst 8488 5920 17 8490 8494
subst 8487 753 17 8495 1491
= 1 8486
= 8486 138
spec 49 5 1491
refl 752
law 8500
subst 8498 751 0 8499 8501
subst 8487 5170 122 5176 8502
subst 8497 752 122 8503 8501
subst 2569 752 17 8496 8504
mp 8380 1491 8505
intro 8506
gen 8507
mp 756 1491 8508
intro 8509
dne 8510
mp 37 1491 8511
intro 8512
gen 8513
mp 759 1491 8514
intro 8515
dne 8516
intro 8517
mp 761 1491 8518
+ 137 751
= 8520 753
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
+ 17 751
= 8528 753
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
spec 749 0 1491
spec 8535 5 8536
subst 8527 5 1 1491 8537
intro 8538
mp 762 8519 8539
intro 8540
gen 8541
gen 8542
mp 767 8484 8543
intro 8544
+ 5 8118
+ 5 70
= 8546 8547
imp 8548 89
all 8549
imp 8550 89
spec 746 0 1491
+ 1 8114
= 8553 8553
spec 8549 0 1491
refl 8553
law 8556
mp 8554 8555 8557
intro 8558
mp 8551 8552 8559
intro 8560
gen 8561
gen 8562
mp 750 8545 8563
intro 8564
= 8232 7938
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
+ 257 6751
= 6833 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
+ 6748 6780
+ 803 6782
= 8580 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
* 6748 143
+ 1621 8589
= 8590 8572
imp 8591 89
all 8592
imp 8593 89
spec 8586 145 1491
* 1621 145
+ 803 8596
* 1621 25
+ 137 8598
= 8597 8599
spec 8592 25 1491
= 8590 1
* 1621 122
+ 803 8603
+ 8604 1622
* 6748 137
+ 1621 8606
* 6748 17
+ 8607 8608
= 8609 1
+ 257 6841
+ 8611 1622
* 6748 122
+ 803 8613
+ 8614 8608
= 8615 1
+ 8232 6841
+ 803 8608
+ 8618 8613
= 8619 1
+ 7938 6841
+ 6890 8613
= 8622 1
* 1 1621
+ 7309 137
+ 8624 8625
* 6748 145
+ 257 8627
= 1 8628
= 8628 1
+ 8624 7309
+ 137 8631
* 5 6748
* 122 6748
+ 8633 8634
+ 257 8635
= 8636 1
+ 137 7309
+ 8624 8638
+ 257 8634
+ 8633 8640
+ 8633 1
= 8641 8642
spec 7169 7309 7170
refl 8639
law 8645
subst 8643 8638 8625 8644 8646
+ 257 8642
+ 8633 4228
= 8648 8649
+ 803 8
+ 5 4346
= 8651 8652
all 8653
spec 34 137 1491
spec 8654 8624 8655
spec 8650 7309 8656
subst 8637 8639 8626 8647 8657
= 8628 4228
= 8627 1
* 1621 42
* 6748 703
= 8662 1
+ 1624 6841
+ 6749 8613
= 8665 1
+ 8624 6841
+ 8633 8613
= 8668 8642
* 1 6748
= 6751 8670
spec 66 1621 1491
spec 8671 17 8672
refl 8667
law 8674
subst 8669 6841 7309 8673 8675
+ 1 8613
= 8665 8677
spec 8671 1 8672
refl 8664
law 8680
subst 8678 1624 8624 8679 8681
subst 8666 8667 8631 8676 8682
* 6748 8
+ 6749 6751
= 8684 8685
* 6779 8
+ 6780 6782
= 8687 8688
all 8689
spec 74 1621 1491
spec 8690 1 8691
spec 8686 17 8692
subst 8663 8664 8631 8683 8693
= 8627 6751
spec 2865 1 2866
refl 8598
law 8697
subst 8695 25 42 8696 8698
subst 8660 8661 8631 8694 8699
refl 8599
law 8701
subst 8659 8598 8631 8700 8702
subst 8630 8632 8626 8658 8703
subst 8629 8599 8626 8704 8702
+ 8624 137
+ 8706 7309
+ 8633 257
+ 8708 8634
= 8709 1
+ 8708 1
= 8711 8649
* 17 6779
+ 8713 5
+ 8714 1
+ 8713 8
= 8715 8716
all 8717
spec 23 8624 1491
spec 8718 137 8719
spec 8712 7309 8720
subst 8710 8639 8626 8647 8721
+ 8706 6841
+ 8708 8613
= 8724 8711
refl 8723
law 8726
subst 8725 6841 7309 8673 8727
= 8622 8677
= 6890 1
+ 137 8624
spec 7169 8624 7170
= 6890 4228
refl 7938
law 8734
subst 8733 1624 8624 8679 8735
subst 8730 8731 8706 8732 8736
refl 8621
law 8738
subst 8729 7938 8706 8737 8739
subst 8623 8723 8707 8728 8740
subst 8623 8707 8626 8722 8741
subst 8623 8626 8599 8705 8742
= 8619 8677
refl 8617
law 8745
subst 8744 8232 7938 1491 8746
subst 8620 8621 8599 8743 8747
* 5 1621
+ 7309 257
+ 8749 8750
= 1 8619
+ 8749 257
+ 8753 7309
* 17 6748
+ 8755 803
+ 8756 8634
= 8757 1
+ 257 7309
+ 8749 8759
+ 803 8634
+ 8755 8761
+ 8755 1
= 8762 8763
+ 1 803
= 4346 8765
spec 15 257 1491
spec 8766 7309 8767
refl 8760
law 8769
subst 8764 8759 8750 8768 8770
+ 8756 1
+ 8755 4346
= 8772 8773
* 122 6779
+ 8775 5
+ 8776 1
+ 8775 8
= 8777 8778
all 8779
spec 23 8749 1491
spec 8780 257 8781
spec 8774 7309 8782
subst 8758 8760 8751 8771 8783
+ 8753 6841
+ 8756 8613
= 8786 8772
refl 8785
law 8788
subst 8787 6841 7309 8673 8789
= 8618 1
+ 257 8749
spec 8766 8749 8767
= 8618 4346
spec 8671 5 8672
refl 8232
law 8796
subst 8794 1622 8749 8795 8797
subst 8791 8792 8753 8793 8798
subst 8744 8232 8753 8799 8746
subst 8620 8785 8754 8790 8800
subst 8620 8754 8751 8784 8801
subst 8752 8617 8751 8802 8746
+ 8750 8749
+ 8634 803
+ 8805 8755
= 8806 1
+ 7309 8753
+ 8634 8763
+ 8634 1
+ 8755 8810
= 8809 8811
* 137 6779
+ 8813 8
+ 8813 1
+ 5 8815
= 8814 8816
all 8817
spec 34 7309 1491
spec 8818 8749 8819
spec 8812 257 8820
+ 7309 8792
+ 803 8755
+ 8634 8823
= 8824 8810
refl 8822
law 8826
subst 8825 8792 8753 8793 8827
+ 8805 1
+ 8634 4346
= 8829 8830
+ 8813 5
+ 8832 1
= 8833 8814
all 8834
spec 23 7309 1491
spec 8835 257 8836
spec 8831 8749 8837
subst 8807 8822 8808 8828 8838
subst 8807 8808 8751 8821 8839
+ 8750 1622
+ 8805 8608
= 8842 8829
refl 8841
law 8844
subst 8843 1622 8749 8795 8845
+ 1 8608
= 8615 8847
= 8614 1
= 8614 4346
refl 8611
law 8851
subst 8850 6841 7309 8673 8852
subst 8849 8759 8750 8768 8853
refl 8612
law 8855
subst 8848 8611 8750 8854 8856
subst 8616 8841 8804 8846 8857
subst 8616 8804 8751 8840 8858
subst 8616 8751 8617 8803 8859
subst 8616 8617 8599 8748 8860
= 8609 8847
refl 8605
law 8863
subst 8862 8604 8611 1491 8864
subst 8610 8612 8599 8861 8865
+ 7361 803
+ 8749 8867
= 1 8609
+ 8867 8749
* 137 6748
+ 8871 1621
+ 8872 8755
= 8873 1
+ 8749 803
+ 7361 8875
+ 8871 8763
+ 8871 1
+ 8755 8878
= 8877 8879
* 257 6779
+ 8881 8
+ 8881 1
+ 5 8883
= 8882 8884
all 8885
spec 34 7361 1491
spec 8886 8749 8887
spec 8880 803 8888
+ 803 8749
+ 7361 8890
+ 1621 8755
+ 8871 8892
= 8893 8878
+ 1621 1
+ 1 1621
= 8895 8896
spec 15 803 1491
spec 8897 8749 8898
refl 8891
law 8900
subst 8894 8890 8875 8899 8901
+ 8872 1
+ 8871 8895
= 8903 8904
+ 8881 5
+ 8906 1
= 8907 8882
all 8908
spec 23 7361 1491
spec 8909 803 8910
spec 8905 8749 8911
subst 8874 8891 8876 8902 8912
subst 8874 8876 8868 8889 8913
+ 8867 1622
+ 8872 8608
= 8916 8903
refl 8915
law 8918
subst 8917 1622 8749 8795 8919
= 8607 1
+ 803 7361
spec 8897 7361 8898
= 8607 8895
spec 8671 122 8672
refl 8604
law 8926
subst 8924 8603 7361 8925 8927
subst 8921 8922 8867 8923 8928
subst 8862 8604 8867 8929 8864
subst 8610 8915 8870 8920 8930
subst 8610 8870 8868 8914 8931
subst 8869 8605 8868 8932 8864
+ 8749 7361
+ 803 8934
+ 8755 8871
+ 1621 8936
= 8937 1
+ 8749 8922
+ 1621 8871
+ 8755 8940
= 8941 8763
refl 8939
law 8943
subst 8942 8922 8867 8923 8944
+ 1621 8763
+ 8755 8895
= 8946 8947
+ 6748 8
+ 6748 1
+ 5 8950
= 8949 8951
all 8952
spec 34 803 1491
spec 8953 8749 8954
spec 8948 7361 8955
subst 8938 8939 8868 8945 8956
= 8590 8895
= 8589 1
* 1621 703
* 6748 641
= 8961 1
+ 1622 8603
+ 8608 8606
= 8964 1
+ 8749 8603
+ 8755 8606
= 8967 8763
refl 8966
law 8969
subst 8968 8603 7361 8925 8970
+ 1 8606
= 8964 8972
refl 8963
law 8974
subst 8973 1622 8749 8795 8975
subst 8965 8966 8934 8971 8976
* 6748 25
+ 8608 6751
= 8978 8979
spec 8690 5 8691
spec 8980 122 8981
subst 8962 8963 8934 8977 8982
= 8589 6751
spec 5164 5 5165
refl 8596
law 8986
subst 8984 145 703 8985 8987
subst 8959 8960 8934 8983 8988
refl 8597
law 8990
subst 8958 8596 8934 8989 8991
subst 8602 8935 8868 8957 8992
subst 8602 8868 8605 8933 8993
subst 8602 8605 8599 8866 8994
mp 8600 8601 8995
intro 8996
mp 8594 8595 8997
intro 8998
mp 8588 1491 8999
intro 9000
gen 9001
mp 8568 1491 9002
intro 9003
dne 9004
mp 8579 1491 9005
intro 9006
gen 9007
mp 8571 1491 9008
intro 9009
dne 9010
mp 8453 1491 9011
intro 9012
gen 9013
mp 658 1491 9014
intro 9015
dne 9016
mp 8446 1491 9017
intro 9018
gen 9019
mp 661 1491 9020
intro 9021
dne 9022
intro 9023
intro 9024
gen 9025
gen 9026
gen 9027
gen 9028
mp 740 8565 9029
intro 9030
imp 3769 301
imp 131 9032
spec 224 5 1491
spec 9033 1 9034
+ 5 137
= 279 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 131
imp 734 9041
+ 5 257
= 179 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 118
imp 937 9048
all 9049
spec 711 17 1491
spec 9050 5 9051
spec 9042 1 9052
mp 497 9053 1491
= 123 703
imp 9055 89
all 9056
imp 9057 89
imp 4251 3778
imp 4513 9059
spec 4005 17 4006
spec 9060 42 9061
mp 323 9062 1491
spec 9056 1 1491
mp 2276 9064 8696
intro 9065
mp 9058 9063 9066
mp 707 9054 9067
mp 118 9035 9068
= 7 644
imp 9070 89
all 9071
imp 9072 89
= 179 9036
imp 9074 89
all 9075
imp 9076 89
imp 9077 118
imp 727 9078
spec 9050 1 9051
spec 9079 5 9080
= 7744 1681
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 734 9088
= 8256 7601
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 937 9096
all 9097
spec 509 17 1491
spec 9098 5 9099
spec 9089 1 9100
mp 497 9101 1491
mp 506 9081 9102
= 123 644
imp 9104 89
all 9105
imp 9106 89
imp 4251 196
imp 7567 9108
+ 5 17
spec 4808 17 4810
spec 9109 9110 9111
mp 342 9112 1491
= 18 9110
spec 9105 5 1491
spec 2865 5 2866
mp 9114 9115 9116
intro 9117
mp 9107 9113 9118
mp 9073 9103 9119
mp 214 9069 9120
intro 9121
intro 9122
intro 9123
gen 9124
gen 9125
gen 9126
mp 718 9031 9127
intro 9128
+ 703 1
= 9130 17
imp 9131 89
all 9132
imp 9133 89
= 279 641
imp 9135 89
all 9136
imp 9137 89
+ 641 1
= 9139 5
imp 9140 89
all 9141
imp 9142 89
imp 9143 3778
imp 9138 9144
spec 4005 42 4006
spec 9145 5 9146
mp 707 9147 1491
imp 196 9143
imp 727 9149
+ 17 257
+ 9151 1
= 9152 5
imp 9153 89
all 9154
imp 9155 89
imp 196 9156
imp 937 9157
all 9158
spec 701 17 1491
spec 9159 1 9160
spec 9150 5 9161
mp 506 9162 9102
mp 210 4718 1491
mp 251 9163 9164
mp 9134 9148 9165
mp 4722 4723 9166
intro 9167
dne 9168
intro 9169
intro 9170
gen 9171
gen 9172
gen 9173
mp 712 9129 9174
intro 9175
= 123 278
imp 9177 89
all 9178
imp 9179 89
imp 3778 131
imp 9180 9181
= 138 17
imp 9183 89
all 9184
imp 9185 89
imp 118 4251
imp 9186 9187
all 9188
spec 135 5 1491
spec 9189 6 9190
spec 9182 1 9191
mp 5423 9192 5437
mp 196 9193 1491
+ 122 137
+ 9195 1
= 9196 17
imp 9197 89
all 9198
imp 9199 89
= 169 17
imp 9201 89
all 9202
imp 9203 89
= 9196 145
imp 9205 89
all 9206
imp 9207 89
+ 137 257
+ 9209 1
= 9210 143
imp 9211 89
all 9212
imp 9213 89
= 144 5
imp 9215 89
all 9216
imp 9217 89
= 9210 5
imp 9219 89
all 9220
imp 9221 89
imp 9218 9222
imp 9214 9223
+ 257 803
+ 9225 1
= 9226 17
imp 9227 89
all 9228
imp 9229 89
= 9226 5
imp 9231 89
all 9232
imp 9233 89
imp 118 9234
imp 9230 9235
all 9236
spec 135 644 1491
spec 9237 25 9238
spec 9224 5 9239
= 4228 5
imp 9241 89
all 9242
imp 9243 89
= 9210 2873
imp 9245 89
all 9246
imp 9247 89
imp 9244 9248
imp 4328 9249
+ 257 17
+ 9251 1
+ 257 5
= 9252 9253
imp 9254 89
all 9255
imp 9256 89
imp 118 9257
imp 4338 9258
all 9259
+ 803 17
+ 9261 1
= 9262 145
imp 9263 89
all 9264
imp 9265 89
imp 118 9266
imp 4350 9267
all 9268
all 9269
spec 154 17 1491
spec 9270 17 9271
spec 9260 122 9272
spec 9250 1 9273
mp 4324 9274 4365
= 645 5
imp 9276 89
all 9277
imp 9278 89
imp 202 9244
imp 9279 9280
spec 639 122 1491
spec 9281 1 9282
+ 143 645
= 654 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 8032
imp 8032 9291
imp 9293 89
imp 9292 9294
+ 9251 806
= 805 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 9279
imp 9279 9303
imp 9305 89
imp 9304 9306
imp 9307 89
+ 676 1624
= 8264 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
= 806 5
imp 9317 89
all 9318
imp 9319 89
imp 9316 9320
imp 9320 9316
imp 9322 89
imp 9321 9323
imp 9324 89
all 9325
spec 691 122 1491
spec 9326 17 9327
spec 9308 1 9328
mp 9292 1491 1491
intro 9330
intro 9331
mp 9295 9329 9332
intro 9333
dne 9334
= 1 145
refl 25
law 9337
subst 9336 25 5 1491 9338
subst 8169 5 25 9339 1491
mp 9291 9335 9340
mp 8032 9283 9341
mp 202 9342 1491
mp 4251 9275 9343
mp 9208 9240 9344
= 145 1
imp 9346 9218
spec 120 25 1491
spec 9347 5 9348
mp 115 9349 1491
mp 9204 9345 9350
intro 9351
imp 3387 89
imp 3874 9353
spec 199 17 1491
spec 9354 5 9355
mp 3915 9356 1491
= 5170 1
= 5170 123
subst 402 1 0 1491 3419
refl 5920
law 9361
subst 9359 0 1 9360 9362
subst 9358 25 5 1491 9363
= 1 5170
subst 9365 5920 17 8490 9362
subst 3387 5920 5 9364 9366
mp 37 9357 9367
intro 9368
mp 202 9352 9369
mp 9200 1491 9370
intro 9371
gen 9372
mp 117 9194 9373
intro 9374
dne 9375
intro 9376
intro 9377
gen 9378
gen 9379
gen 9380
mp 702 9176 9381
intro 9382
imp 8039 8032
spec 486 17 1491
spec 9384 1 9385
+ 676 294
+ 5170 489
= 9387 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
+ 644 642
+ 5920 645
= 9396 9397
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
= 719 7840
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9404 9411
+ 641 804
+ 644 806
= 9413 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 7608
all 9422
+ 641 1622
+ 644 1624
= 9424 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 6879
all 9433
all 9434
spec 666 17 1491
spec 9435 1 9436
spec 9423 0 9437
spec 9412 5 9438
+ 137 122
+ 9440 642
= 9441 720
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
= 1 5920
refl 4823
law 9450
subst 9449 4823 5 5924 9451
refl 8
law 9453
spec 9089 8 9100
mp 684 9455 1491
subst 9088 8 8 9454 9456
subst 9448 5 4823 9452 9457
mp 9395 9439 9458
mp 7732 9386 9459
intro 9460
mp 685 1491 9461
= 9387 499
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
+ 9440 645
= 7744 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9448 9477
spec 9098 8 9099
spec 9478 5 9479
+ 5172 645
= 7744 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9411 9404
imp 7608 9421
all 9490
imp 6879 9432
all 9492
all 9493
spec 671 17 1491
spec 9494 1 9495
spec 9491 0 9496
spec 9489 5 9497
spec 8040 1 8041
mp 461 9499 1491
mp 7732 9498 9500
subst 9488 8 8 9454 9501
subst 9448 4823 5 5924 9502
mp 9469 9480 9503
intro 9504
mp 686 9462 9505
intro 9506
gen 9507
gen 9508
gen 9509
mp 692 9383 9510
intro 9511
= 488 7725
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
* 122 0
+ 17 9520
= 9521 473
imp 9522 89
all 9523
imp 9524 89
spec 9517 0 1491
= 8546 7510
spec 9523 1 1491
= 9521 1
= 158 1
+ 0 158
= 1 9531
= 9531 1
+ 0 2475
spec 3 2475 1491
= 9531 2
refl 7510
law 9537
subst 9536 70 2475 6258 9538
subst 9533 9534 2475 9535 9539
subst 9532 7510 2475 9540 9538
subst 9530 2475 7510 9541 6258
refl 70
law 9543
subst 6172 70 5 1491 9544
subst 301 70 7510 9542 9545
= 9521 25
mul0 17
law 9548
refl 8546
law 9550
subst 9547 8118 0 9549 9551
subst 9529 4823 5 5924 9552
subst 9529 5 7510 9546 9553
mp 9527 9528 9554
intro 9555
mp 9525 9526 9556
intro 9557
mp 9519 1491 9558
intro 9559
gen 9560
mp 483 1491 9561
intro 9562
dne 9563
intro 9564
gen 9565
gen 9566
mp 675 9512 9567
intro 9568
+ 122 257
+ 9570 804
+ 9195 806
= 9571 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
+ 137 803
+ 9580 1622
+ 9209 1624
= 9581 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
+ 9570 4351
= 9590 9572
imp 9591 89
all 9592
imp 9593 89
spec 9587 5 1491
spec 9592 1 1491
= 9590 1
+ 17 654
+ 122 6974
= 9599 1
+ 17 655
+ 122 6978
= 9602 1
+ 7008 644
+ 9195 804
= 1 9605
= 9605 1
+ 644 7008
+ 9195 7010
= 9609 1
+ 17 7049
+ 122 7089
+ 7010 123
= 9612 9613
spec 2857 7008 2858
spec 9614 122 9615
+ 17 7098
+ 137 7010
+ 122 9618
= 9619 123
refl 9617
law 9621
subst 9620 7098 7049 7099 9622
+ 122 138
= 9196 9624
spec 2876 122 2877
spec 9625 7008 9626
subst 9610 9617 9611 9623 9627
subst 9610 9611 9604 9616 9628
= 9605 9196
refl 646
law 9631
subst 9630 645 7008 7020 9632
subst 9607 9608 9604 9629 9633
subst 9606 646 9604 9634 9632
= 9602 123
refl 9601
law 9637
subst 9636 655 7049 7104 9638
subst 9603 9611 9604 9616 9639
subst 9603 9604 646 9635 9640
= 9599 123
refl 9598
law 9643
subst 9642 654 655 1491 9644
subst 9600 9601 646 9641 9645
+ 7118 641
= 1 9599
+ 17 7119
+ 122 7159
+ 7121 123
= 9650 9651
spec 2857 7118 2858
spec 9652 137 9653
subst 9642 654 7119 7177 9644
subst 9600 9649 9647 9654 9655
subst 9648 9598 9647 9656 9644
+ 641 7118
+ 9570 7121
= 9659 1
+ 17 7167
+ 257 7121
+ 122 9662
= 9663 123
refl 9661
law 9665
subst 9664 7167 7119 7171 9666
+ 9570 1
+ 122 4228
= 9668 9669
spec 2876 137 2877
spec 9670 7118 9671
subst 9660 9661 9649 9667 9672
subst 9660 9649 9647 9654 9673
= 9590 9668
refl 643
law 9676
subst 9675 642 7118 7173 9677
subst 9597 9658 9647 9674 9678
subst 9597 9647 9598 9657 9679
subst 9597 9598 646 9646 9680
mp 647 9596 9681
intro 9682
mp 9594 9595 9683
intro 9684
mp 9589 1491 9685
intro 9686
gen 9687
mp 658 1491 9688
intro 9689
dne 9690
mp 9579 1491 9691
intro 9692
gen 9693
mp 661 1491 9694
intro 9695
dne 9696
intro 9697
gen 9698
gen 9699
gen 9700
gen 9701
mp 672 9569 9702
intro 9703
= 6974 807
imp 9705 89
all 9706
imp 9707 89
spec 6820 5 1491
spec 9706 1 1491
= 9598 9601
+ 1 6974
+ 1 6978
= 9712 9713
= 6974 6978
imp 9714 9715
+ 1 8604
= 9717 13
= 8604 5
imp 9718 9719
all 9720
spec 46 654 1491
spec 9721 655 9722
spec 9716 17 9723
= 1 9602
subst 9725 9601 9604 9640 9638
subst 9607 9604 9601 9726 9634
subst 9597 646 9601 9727 1491
= 1 9590
subst 9729 643 9647 9679 9677
subst 9600 9647 643 9730 9656
subst 9600 643 9601 9728 9731
mp 9711 9724 9732
mp 656 9710 9733
intro 9734
mp 9708 9709 9735
intro 9736
mp 6822 1491 9737
intro 9738
gen 9739
mp 649 1491 9740
intro 9741
dne 9742
mp 814 1491 9743
intro 9744
gen 9745
mp 652 1491 9746
intro 9747
dne 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
mp 667 9704 9754
intro 9755
+ 158 1
= 9757 17
imp 9758 89
all 9759
imp 9760 89
= 123 158
imp 9762 89
all 9763
imp 9764 89
= 138 156
imp 9766 89
all 9767
imp 9768 89
= 157 5
imp 9770 89
all 9771
imp 9772 89
imp 9773 4251
imp 9769 9774
= 4228 17
imp 9776 89
all 9777
imp 9778 89
imp 118 9244
imp 9779 9780
all 9781
spec 135 17 1491
spec 9782 70 9783
spec 9775 5 9784
= 138 294
imp 9786 89
all 9787
imp 9788 89
imp 245 9789
spec 635 17 1491
spec 9790 1 9791
mp 201 1491 4106
intro 9793
mp 2070 4066 9794
mp 245 9792 9795
mp 9765 9785 9796
imp 9530 9773
spec 120 70 1491
spec 9798 5 9799
mp 481 9800 1491
mp 9761 9797 9801
intro 9802
= 158 324
subst 9804 1 0 1491 9544
subst 9530 8118 0 9549 9805
subst 301 70 0 9806 9545
mp 543 1491 9807
intro 9808
mp 202 9803 9809
mp 127 1491 9810
intro 9811
gen 9812
mp 483 1491 9813
intro 9814
dne 9815
intro 9816
intro 9817
gen 9818
gen 9819
mp 640 9756 9820
intro 9821
+ 2164 1
= 9823 69
imp 9824 89
all 9825
imp 9826 89
= 25 2164
imp 9828 89
all 9829
imp 9830 89
= 123 2909
imp 9832 89
all 9833
imp 9834 89
+ 2909 1
= 9836 5
imp 9837 89
all 9838
imp 9839 89
imp 9840 131
imp 9835 9841
spec 9189 2162 9190
spec 9842 59 9843
= 5 2162
imp 301 131
spec 120 5 1491
spec 9846 2162 9847
= 1 2164
refl 2162
law 9850
subst 9849 2162 5 2170 9851
mp 9845 9848 9852
mp 9831 9844 9853
= 9836 158
imp 9855 89
all 9856
imp 9857 89
imp 245 9858
imp 4324 9859
= 157 294
imp 9861 89
all 9862
imp 9863 89
imp 118 9864
imp 4328 9865
all 9866
spec 4242 5 4243
spec 9867 51 9868
spec 9860 1 9869
mp 4202 9870 4262
mp 245 9871 1491
mp 9827 9854 9872
intro 9873
gen 9874
gen 9875
mp 636 9822 9876
intro 9877
imp 1960 89
all 9879
imp 9880 89
imp 245 9881
spec 541 5 1491
spec 9882 1 9883
mp 245 9884 9795
imp 354 89
all 9886
imp 9887 89
imp 7792 1723
= 7798 257
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 548 9894
imp 9895 89
imp 7797 9896
imp 9897 89
imp 9889 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
spec 9901 1 1491
imp 554 9900
imp 768 1794
= 791 803
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 293 9911
imp 9912 89
imp 773 9913
imp 9914 89
imp 9906 9915
imp 9916 89
imp 299 9917
all 9918
imp 2833 89
imp 342 9920
imp 9921 89
imp 9922 2832
all 9923
all 9924
spec 623 122 1491
spec 9925 17 9926
spec 9919 5 9927
spec 9905 1 9928
mp 533 9929 1491
mp 354 9904 9930
intro 9931
mp 9903 1491 9932
intro 9933
gen 9934
mp 535 1491 9935
intro 9936
dne 9937
mp 9888 1491 9938
intro 9939
gen 9940
mp 538 9885 9941
intro 9942
dne 9943
mp 627 1491 9944
intro 9945
= 5 5
imp 201 9947
+ 59 17
= 9949 17
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 196 9954
imp 9955 89
imp 245 9956
imp 9957 89
imp 9948 9958
imp 9959 89
spec 625 5 1491
intro 4574
mp 9948 1491 9962
spec 2071 1 2072
mp 245 9964 1491
mp 2069 9965 9360
intro 9966
dne 9967
intro 9968
mp 9957 9963 9969
intro 9970
mp 9960 9961 9971
intro 9972
mp 627 1491 9973
intro 9974
mp 202 9946 9975
intro 9976
dne 9977
gen 9978
gen 9979
mp 629 9878 9980
intro 9981
= 241 178
imp 9983 89
all 9984
imp 9985 89
imp 196 245
imp 9986 9987
spec 4090 203 4091
spec 9988 17 9989
spec 7695 1 7696
mp 107 9991 4065
mp 399 9990 9992
mp 342 1491 1491
intro 9994
intro 9995
mp 532 1491 9996
intro 9997
dne 9998
mp 342 9993 9999
mp 319 4085 10000
mp 4084 10001 4100
intro 10002
dne 10003
intro 10004
mp 338 1491 10005
mp 342 1491 9999
spec 345 5 1491
mp 530 1491 1491
intro 10009
intro 10010
mp 532 1491 10011
intro 10012
dne 10013
mp 530 10008 10014
intro 10015
mp 347 10007 10016
intro 10017
intro 10018
mp 351 10006 10019
intro 10020
intro 10021
gen 10022
gen 10023
gen 10024
gen 10025
mp 624 9982 10026
intro 10027
= 9757 137
imp 10029 89
imp 548 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 319 10035
imp 10036 89
imp 7773 10037
imp 10038 89
imp 10039 89
all 10040
imp 3524 89
imp 342 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 571 10047
imp 10048 89
imp 567 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
spec 579 17 1491
spec 10054 5 10055
= 488 1692
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
spec 10061 1 1491
+ 122 8118
= 8547 10065
spec 610 0 1491
= 472 1
+ 158 17
= 10069 1
+ 137 9520
= 1 10071
= 10071 1
= 10071 138
refl 10065
law 10075
subst 10074 8118 0 9549 10076
subst 10073 5170 122 5176 10077
subst 10072 10065 122 10078 10076
= 157 257
imp 10080 89
imp 293 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 7797 10086
imp 10087 89
imp 8088 10088
imp 10089 89
imp 9900 10029
imp 10090 10091
imp 768 543
= 4234 803
imp 10094 89
imp 7924 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 773 10100
imp 10101 89
imp 10093 10102
imp 10103 89
imp 9917 296
imp 10104 10105
all 10106
spec 2837 17 2838
spec 10107 1 10108
spec 10092 5 10109
mp 10039 10110 1491
mp 336 10111 1491
subst 10070 122 10065 10079 10112
+ 2475 5
= 1 10069
= 10069 42
refl 596
law 10117
subst 10116 70 2475 6258 10118
subst 10115 596 10114 10119 10118
+ 5 2475
spec 2276 2475 2277
= 472 25
refl 8547
law 10124
subst 10123 70 2475 6258 10125
subst 10068 10121 10114 10122 10126
subst 10068 10114 596 10120 10127
subst 10068 596 10065 10113 10128
mp 10066 10067 10129
intro 10130
mp 612 10064 10131
intro 10132
mp 10063 1491 10133
intro 10134
gen 10135
mp 10041 10056 10136
intro 10137
dne 10138
intro 10139
gen 10140
gen 10141
gen 10142
mp 619 10028 10143
intro 10144
imp 7792 313
= 4172 257
imp 10147 89
imp 293 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 7797 10153
imp 10154 89
imp 10146 10155
imp 10156 89
imp 9900 554
imp 10157 10158
imp 7797 10159
imp 9917 299
imp 10104 10161
imp 773 10162
all 10163
imp 2832 9922
imp 2819 10165
imp 319 10166
all 10167
all 10168
spec 586 122 1491
spec 10169 17 10170
spec 10164 5 10171
spec 10160 1 10172
imp 4084 89
spec 4062 17 4063
mp 7694 10175 7698
subst 201 0 17 1491 4105
mp 313 1491 10177
intro 10178
mp 10174 10176 10179
mp 319 10173 10180
mp 561 10181 1491
mp 354 10182 1491
mp 532 10183 10011
intro 10184
dne 10185
mp 530 1491 10186
intro 10187
+ 549 5
= 10189 1
mp 338 1491 1491
intro 10191
intro 10192
mp 353 1491 10193
intro 10194
dne 10195
mp 313 10196 1491
spec 3 1 1491
= 10189 13
= 549 2475
refl 69
law 10201
subst 10200 17 0 1491 10202
subst 4266 751 0 8499 10203
refl 529
law 10205
subst 10199 69 0 10204 10206
subst 10190 2 1 10198 10207
subst 10190 1 122 10197 10208
mp 530 1491 10209
intro 10210
mp 4067 10188 10211
intro 10212
dne 10213
intro 10214
intro 10215
gen 10216
gen 10217
gen 10218
gen 10219
mp 593 10145 10220
intro 10221
mp 558 1491 1491
intro 10223
intro 10224
mp 560 1491 10225
intro 10226
dne 10227
mp 319 10228 1491
= 10189 137
imp 10230 89
imp 7567 10231
imp 10232 89
= 8089 257
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 7567 10238
imp 10239 89
imp 283 10235
imp 10241 89
+ 6431 1
= 10243 803
imp 10244 89
imp 7924 10245
imp 10246 89
imp 4111 89
imp 3387 10248
+ 284 5
= 10250 257
imp 10251 89
imp 777 10252
imp 10253 89
+ 6431 17
= 10255 803
imp 10256 89
imp 8152 10257
imp 10258 89
+ 642 1
= 10260 803
imp 10261 89
imp 7924 10262
imp 10263 89
imp 2094 302
imp 10265 89
imp 10264 10266
imp 10259 10267
= 256 1621
imp 10269 89
all 10270
imp 10271 89
* 803 257
+ 10273 122
= 10274 1621
imp 10275 89
imp 10272 10276
imp 10277 89
+ 804 1
= 10279 1621
imp 10280 89
imp 7981 10281
imp 10282 89
= 257 5
imp 10284 9353
imp 10285 89
imp 10283 10286
imp 10278 10287
all 10288
= 279 6748
imp 10290 89
all 10291
imp 10292 89
* 1621 803
+ 10294 17
= 10295 6748
imp 10296 89
imp 10293 10297
imp 10298 89
= 7 6748
imp 10300 89
all 10301
imp 10302 89
+ 1622 1
= 10304 6748
imp 10305 89
imp 10303 10306
imp 10307 89
= 803 5
imp 10309 302
imp 10310 89
imp 10308 10311
imp 10299 10312
all 10313
all 10314
= 279 6779
imp 10316 89
all 10317
imp 10318 89
+ 8613 17
= 10320 6779
imp 10321 89
imp 10319 10322
imp 10323 89
= 7 6779
imp 10325 89
all 10326
imp 10327 89
+ 6749 1
= 10329 6779
imp 10330 89
imp 10328 10331
imp 10332 89
imp 10333 304
imp 10324 10334
all 10335
all 10336
all 10337
v n10
= 285 10339
imp 10340 89
imp 283 10341
imp 10342 89
= 295 10339
imp 10344 89
imp 293 10345
imp 10346 89
imp 10347 304
imp 10343 10348
all 10349
all 10350
all 10351
all 10352
spec 311 257 1491
spec 10353 137 10354
spec 10338 122 10355
spec 10315 5 10356
spec 10289 1 10357
spec 10268 17 10358
mp 10254 10359 1491
mp 10242 10360 1491
mp 4111 1491 1491
intro 10362
intro 10363
mp 10249 10361 10364
intro 10365
dne 10366
subst 10247 5 17 10367 1491
intro 10368
mp 283 1491 1491
mp 10234 10370 1491
intro 10371
mp 10242 10369 10372
mp 289 1491 10373
intro 10374
gen 10375
mp 10236 1491 10376
intro 10377
dne 10378
intro 10379
mp 10237 1491 1491
intro 10381
intro 10382
mp 10239 1491 10383
intro 10384
dne 10385
mp 10237 10380 10386
intro 10387
mp 7567 1491 1491
intro 10389
intro 10390
mp 10239 1491 10391
intro 10392
dne 10393
mp 7567 10388 10394
intro 10395
= 5 137
imp 7792 10397
imp 7797 10240
imp 10399 89
imp 10398 10400
mp 10399 1491 1491
intro 10402
intro 10403
mp 10401 1491 10404
intro 10405
dne 10406
mp 7797 10407 1491
mp 10240 10396 10408
intro 10409
mp 551 1491 1491
intro 10411
intro 10412
mp 553 1491 10413
intro 10414
dne 10415
mp 551 10410 10416
intro 10417
mp 548 1491 1491
intro 10419
intro 10420
mp 553 1491 10421
intro 10422
dne 10423
mp 548 10418 10424
intro 10425
mp 554 10426 1491
mp 10233 1491 10427
intro 10428
gen 10429
mp 556 10229 10430
intro 10431
dne 10432
intro 10433
intro 10434
intro 10435
gen 10436
gen 10437
gen 10438
gen 10439
mp 587 10222 10440
intro 10441
imp 10041 89
imp 299 89
all 10444
imp 10445 89
imp 7797 10446
imp 10447 89
imp 7793 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
spec 10451 5 1491
imp 554 10157
imp 299 10104
all 10456
imp 9922 2819
all 10458
all 10459
spec 565 122 1491
spec 10460 17 10461
spec 10457 5 10462
spec 10455 1 10463
mp 533 10464 1491
mp 561 10454 10465
intro 10466
mp 10453 1491 10467
intro 10468
gen 10469
mp 535 1491 10470
intro 10471
dne 10472
mp 10443 1491 10473
intro 10474
gen 10475
mp 538 9885 10476
intro 10477
dne 10478
mp 578 1491 10479
intro 10480
imp 201 8061
+ 8114 1
= 10483 17
imp 10484 89
imp 251 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 245 10490
imp 10491 89
imp 10482 10492
imp 10493 89
spec 576 0 1491
mp 10482 1491 8111
mp 10491 10496 9969
intro 10497
mp 10494 10495 10498
intro 10499
mp 578 1491 10500
intro 10501
mp 202 10481 10502
intro 10503
dne 10504
gen 10505
gen 10506
mp 580 10442 10507
intro 10508
mp 544 1491 10005
spec 555 1 1491
mp 533 10511 1491
intro 10512
intro 10513
mp 558 10510 10514
intro 10515
intro 10516
gen 10517
gen 10518
gen 10519
gen 10520
mp 566 10509 10521
intro 10522
spec 246 1 1491
mp 245 10524 1491
imp 10035 89
all 10526
imp 10527 89
imp 10047 89
all 10529
imp 10530 89
subst 594 5 203 1491 4574
= 7 178
imp 10533 89
all 10534
imp 10535 89
* 178 1
+ 10537 5
= 10538 137
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
all 10546
spec 527 1 1491
spec 526 17 10548
= 7 255
imp 10550 89
all 10551
imp 10552 89
+ 4949 1
= 10554 257
imp 10555 89
imp 10553 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
= 7 258
imp 10565 89
all 10566
imp 10567 89
+ 263 1
= 10569 803
imp 10570 89
imp 10568 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 10577 1 1491
= 179 278
imp 10581 89
all 10582
imp 10583 89
imp 10584 10540
imp 10585 89
spec 10559 5 1491
mp 10584 1491 1491
mp 10539 10588 1491
intro 10589
mp 10586 10587 10590
intro 10591
mp 10561 10580 10592
intro 10593
mp 10579 1491 10594
intro 10595
gen 10596
mp 10541 1491 10597
intro 10598
dne 10599
intro 10600
mp 10542 1491 1491
intro 10602
intro 10603
mp 10544 1491 10604
intro 10605
dne 10606
mp 10542 10601 10607
intro 10608
mp 10536 1491 1491
intro 10610
intro 10611
mp 10544 1491 10612
intro 10613
dne 10614
mp 10536 10609 10615
intro 10616
mp 10545 10617 1491
mp 10564 1491 10618
intro 10619
gen 10620
mp 10547 10549 10621
intro 10622
dne 10623
subst 10531 203 5 10532 10624
mp 10528 1491 10625
intro 10626
gen 10627
mp 206 10525 10628
intro 10629
dne 10630
intro 10631
gen 10632
gen 10633
mp 542 10523 10634
intro 10635
= 516 178
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 514 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 526 10646
all 10647
= 10538 0
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10536 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
ind 526
+ 58 0
= 10660 0
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 399 10665
imp 10666 89
spec 10656 0 1491
spec 399 1 1491
mp 399 1491 10669
* 203 0
+ 10671 0
= 10672 0
spec 10662 0 1491
* 6 0
+ 10675 0
= 10676 1
mul0 203
law 10678
add0 10671
law 10680
subst 10677 10671 0 10679 10681
mp 10673 10674 10682
intro 10683
mp 10664 10670 10684
intro 10685
mp 10667 10668 10686
intro 10687
mp 10658 10659 10688
+ 266 5
= 10690 278
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10553 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
mp 520 1491 1491
intro 10701
intro 10702
mp 522 1491 10703
intro 10704
dne 10705
* 258 1
+ 10707 5
= 10708 255
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10568 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
= 6 278
imp 10719 89
= 5298 255
imp 10721 89
all 10722
imp 10723 89
+ 266 178
= 10725 278
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10724 10730
imp 10731 89
spec 10716 6 1491
= 179 255
imp 10734 89
all 10735
imp 10736 89
imp 5917 89
imp 10738 5395
imp 3778 10739
spec 220 6 1491
spec 10740 278 10741
mp 10737 10742 1491
mp 10720 10743 1491
mp 10724 1491 10744
+ 515 6
= 10746 178
spec 10727 1 1491
+ 263 178
= 10749 1
s 516
+ 263 17
s 10752
= 10753 203
refl 10751
law 10755
subst 10754 516 17 1491 10756
addS 515 5
law 10758
subst 10750 10751 178 10757 10759
mp 10747 10748 10760
intro 10761
mp 10729 10745 10762
intro 10763
mp 10732 10733 10764
intro 10765
mp 10718 1491 10766
intro 10767
+ 266 0
= 10769 278
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 7686 10774
imp 10775 89
spec 10716 0 1491
spec 399 122 1491
mp 7686 1491 10778
* 278 203
+ 10780 0
= 10781 178
spec 10771 203 1491
* 255 6
+ 10784 0
= 10785 1
+ 515 278
+ 263 255
= 10788 1
+ 64 1
+ 64 178
= 10790 10791
= 1 255
= 1 178
refl 6
law 10795
subst 10794 6 278 1491 10796
refl 278
law 10798
subst 10793 278 6 10797 10799
+ 58 6
refl 10801
law 10802
subst 10792 6 278 10800 10803
subst 10789 10746 178 10760 10804
mulS 278 1
law 10806
add0 10780
law 10808
subst 10786 10780 10787 10807 10809
subst 10786 10787 178 10805 10810
mp 10782 10783 10811
intro 10812
mp 10773 10779 10813
intro 10814
mp 10776 10777 10815
intro 10816
mp 10718 1491 10817
intro 10818
mp 10720 10768 10819
intro 10820
dne 10821
mp 10718 1491 10822
intro 10823
gen 10824
mp 519 10706 10825
intro 10826
dne 10827
intro 10828
mp 514 1491 1491
intro 10830
intro 10831
mp 522 1491 10832
intro 10833
dne 10834
mp 514 10829 10835
mp 10700 1491 10836
intro 10837
gen 10838
mp 525 1491 10839
intro 10840
dne 10841
intro 10842
gen 10843
mp 10648 10689 10844
gen 10845
mp 528 10636 10846
intro 10847
= 719 1681
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 6978 1348
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
spec 10860 1 1491
= 490 488
spec 10850 5 1491
+ 137 4233
= 1 10866
refl 488
law 10868
subst 10867 488 490 1491 10869
mp 10864 10865 10870
intro 10871
mp 10852 10863 10872
intro 10873
mp 10862 1491 10874
intro 10875
gen 10876
mp 493 1491 10877
intro 10878
dne 10879
mp 10855 1491 10880
intro 10881
gen 10882
mp 496 1491 10883
intro 10884
dne 10885
intro 10886
gen 10887
gen 10888
gen 10889
mp 510 10848 10890
intro 10891
= 489 122
imp 10893 89
all 10894
imp 10895 89
+ 122 156
= 489 10897
imp 10898 89
all 10899
imp 10900 89
= 489 156
imp 10902 89
all 10903
imp 10904 89
= 645 2873
imp 10906 89
all 10907
imp 10908 89
= 645 137
imp 10910 89
all 10911
imp 10912 89
imp 10909 10913
imp 9279 10914
= 806 18
imp 10916 89
all 10917
imp 10918 89
= 806 17
imp 10920 89
all 10921
imp 10922 89
imp 10919 10923
imp 9320 10924
all 10925
spec 470 122 1491
spec 10926 17 10927
spec 10915 158 10928
= 158 158
spec 10903 5 1491
refl 158
law 10932
mp 10930 10931 10933
intro 10934
mp 10905 10929 10935
= 324 472
spec 10899 1 1491
= 294 1
= 1 10897
refl 472
law 10941
subst 10940 472 473 1491 10942
+ 0 294
= 1 10944
= 10944 1
+ 0 6255
spec 3 6255 1491
= 10944 2
spec 4996 1 4997
refl 473
law 10951
subst 10949 324 6255 10950 10952
subst 10946 10947 6255 10948 10953
subst 10945 473 6255 10954 10952
subst 10939 6255 473 10955 10950
subst 10939 473 472 10943 10956
mp 10937 10938 10957
intro 10958
mp 10901 10936 10959
mp 10896 1491 10960
intro 10961
gen 10962
mp 476 1491 10963
intro 10964
dne 10965
mp 453 1491 10966
intro 10967
gen 10968
mp 479 1491 10969
intro 10970
dne 10971
intro 10972
gen 10973
gen 10974
mp 487 10892 10975
intro 10976
= 324 9110
imp 10978 89
all 10979
imp 10980 89
= 489 17
imp 10982 89
all 10983
imp 10984 89
= 489 18
imp 10986 89
all 10987
imp 10988 89
imp 10989 8032
imp 10985 10990
= 645 17
imp 10992 89
all 10993
imp 10994 89
= 645 18
imp 10996 89
all 10997
imp 10998 89
imp 10999 9279
imp 10995 11000
all 11001
spec 465 17 1491
spec 11002 1 11003
spec 10991 5 11004
mp 461 11005 1491
spec 2276 1 2277
subst 8032 8 13 11007 1491
mp 10981 11006 11008
intro 11009
intro 11010
gen 11011
gen 11012
gen 11013
mp 471 10977 11014
intro 11015
= 489 676
imp 11017 89
all 11018
= 645 122
imp 11020 89
all 11021
imp 11022 89
+ 9440 1
= 11024 137
imp 11025 89
all 11026
imp 11027 89
spec 97 137 1491
subst 9320 0 17 4100 11029
intro 11030
= 123 0
imp 11032 89
all 11033
imp 11034 89
spec 448 17 1491
+ 0 137
= 9196 11037
imp 11038 89
all 11039
imp 11040 89
+ 0 5
= 2874 11042
imp 11043 89
all 11044
imp 11045 89
= 138 0
imp 11047 89
all 11048
imp 11049 89
imp 11046 11050
+ 9253 1
= 11052 18
imp 11053 89
all 11054
imp 11055 89
imp 11056 9779
all 11057
spec 176 17 1491
spec 11058 0 11059
spec 11051 122 11060
= 11024 11037
imp 11062 89
all 11063
imp 11064 89
= 9196 9440
imp 11066 89
all 11067
imp 11068 89
+ 257 137
= 9210 11070
imp 11071 89
all 11072
imp 11073 89
+ 11070 1
= 11075 5
imp 11076 89
all 11077
imp 11078 89
imp 11079 9222
imp 11074 11080
+ 0 122
spec 9237 676 9238
spec 11081 11082 11083
= 644 676
= 9195 1
imp 11086 9222
spec 120 644 1491
spec 11087 676 11088
= 1 9440
spec 5164 17 5165
refl 676
law 11092
subst 11090 676 644 11091 11093
mp 11085 11089 11094
mp 11069 11084 11095
= 138 11037
imp 11097 89
all 11098
imp 11099 89
= 11075 257
imp 11101 89
all 11102
imp 11103 89
imp 9244 11079
imp 11104 11105
+ 803 257
+ 11107 1
= 11108 17
imp 11109 89
all 11110
imp 11111 89
= 11108 5
imp 11113 89
all 11114
imp 11115 89
imp 118 11116
imp 11112 11117
all 11118
spec 135 676 1491
spec 11119 122 11120
spec 11106 11082 11121
mp 11028 11122 1491
= 122 11082
imp 2569 9244
spec 120 122 1491
spec 11125 11082 11126
= 1 11037
spec 3 122 1491
refl 11082
law 11130
subst 11128 11082 122 11129 11131
mp 11124 11127 11132
mp 11100 11123 11133
mp 11065 11096 11134
mp 11041 11061 11135
mp 11035 11036 11136
mp 313 11031 11137
intro 11138
= 10260 137
imp 11140 89
all 11141
imp 11142 89
= 11024 642
imp 11144 89
all 11145
imp 11146 89
= 11075 4351
imp 11148 89
all 11149
imp 11150 89
= 4352 5
imp 11152 89
all 11153
imp 11154 89
imp 11155 11079
imp 11151 11156
spec 11119 489 11120
spec 11157 122 11158
= 676 489
= 9440 1
imp 11161 11079
spec 120 676 1491
spec 11162 489 11163
= 1 642
refl 489
law 11166
subst 11165 489 676 1491 11167
mp 11160 11164 11168
mp 11147 11159 11169
= 4234 137
imp 11171 89
all 11172
imp 11173 89
= 10260 4233
imp 11175 89
all 11176
imp 11177 89
= 4352 6547
imp 11179 89
all 11180
imp 11181 89
+ 6547 1
= 11183 5
imp 11184 89
all 11185
imp 11186 89
imp 11187 11155
imp 11182 11188
+ 8603 1
= 11190 17
imp 11191 89
all 11192
imp 11193 89
= 11190 5
imp 11195 89
all 11196
imp 11197 89
imp 118 11198
imp 11194 11199
all 11200
spec 135 489 1491
spec 11201 294 11202
spec 11189 122 11203
= 4346 803
imp 11205 89
all 11206
imp 11207 89
= 4352 804
imp 11209 89
all 11210
imp 11211 89
imp 118 11212
imp 11208 11213
= 8895 1621
imp 11215 89
all 11216
imp 11217 89
+ 6841 1
= 11219 1622
imp 11220 89
all 11221
imp 11222 89
imp 118 11223
imp 11218 11224
all 11225
= 8950 122
imp 11227 89
all 11228
imp 11229 89
+ 8608 1
= 11231 158
imp 11232 89
all 11233
imp 11234 89
imp 118 11235
imp 11230 11236
all 11237
all 11238
spec 167 137 1491
spec 11239 137 11240
spec 11226 1 11241
spec 11214 5 11242
spec 102 137 1491
mp 4338 11243 11244
imp 4715 3769
spec 216 5 1491
spec 11246 1 11247
mp 210 11248 1491
mp 214 11245 11249
mp 11178 11204 11250
= 294 122
= 4233 1
imp 11253 11187
spec 120 294 1491
spec 11254 122 11255
mp 11252 11256 1491
mp 11174 11251 11257
mp 11143 11170 11258
mp 11028 11139 11259
mp 11023 1491 11260
intro 11261
= 806 137
imp 11263 89
all 11264
imp 11265 89
spec 11264 1 1491
= 1681 9440
+ 1 804
= 11269 5163
= 804 137
imp 11270 11271
+ 1 6841
= 11273 13
= 6841 5
imp 11274 11275
all 11276
spec 46 645 1491
spec 11277 122 11278
spec 11272 137 11279
= 805 1
+ 4233 645
+ 6547 804
= 11283 1
* 257 25
* 803 145
= 11286 1
= 11286 806
refl 11285
law 11289
subst 11288 25 5 1491 11290
subst 11287 642 9440 1491 11291
= 1 11286
* 803 123
+ 6547 806
= 11294 11295
* 1621 8
+ 1622 1624
= 11297 11298
all 11299
spec 74 257 1491
spec 11300 17 11301
spec 11296 1 11302
subst 11293 11285 11282 11303 11290
subst 11284 11285 9440 11292 11304
= 805 11269
= 1 6547
refl 4233
law 11308
subst 11307 4233 137 1491 11309
refl 1681
law 11311
subst 11306 137 4233 11310 11312
subst 11281 11282 9440 11305 11313
mp 11268 11280 11314
mp 11020 11267 11315
intro 11316
mp 11266 1491 11317
intro 11318
gen 11319
mp 117 1491 11320
intro 11321
dne 11322
mp 11023 1491 11323
intro 11324
mp 210 11262 11325
intro 11326
dne 11327
mp 11023 1491 11328
intro 11329
gen 11330
mp 11019 1491 11331
intro 11332
dne 11333
mp 10985 1491 11334
intro 11335
gen 11336
mp 452 1491 11337
intro 11338
dne 11339
intro 11340
intro 11341
gen 11342
gen 11343
gen 11344
mp 466 11016 11345
intro 11346
spec 224 1 1491
spec 223 0 11348
mp 447 11349 1491
mp 107 11350 4065
intro 11351
gen 11352
mp 449 11347 11353
intro 11354
spec 2952 1 1491
subst 594 5 430 1491 4574
subst 2004 430 5 11357 2056
mp 435 11356 11358
intro 11359
mp 2954 1491 11360
intro 11361
gen 11362
mp 433 1491 11363
intro 11364
dne 11365
intro 11366
mp 439 1491 11367
subst 6128 412 5 1491 2054
subst 301 412 430 2056 11369
mp 431 3308 11370
intro 11371
mp 995 1491 11372
intro 11373
gen 11374
mp 437 1491 11375
intro 11376
dne 11377
intro 11378
mp 440 11368 11379
intro 11380
gen 11381
mp 444 11355 11382
intro 11383
spec 223 51 11348
spec 394 1 1491
spec 393 51 11386
mp 421 1491 1491
intro 11388
intro 11389
mp 423 1491 11390
intro 11391
dne 11392
mp 407 11393 2074
mp 411 1491 1491
intro 11395
intro 11396
mp 419 11394 11397
intro 11398
dne 11399
mp 411 11387 11400
mp 3639 11385 11401
mp 245 11402 9795
intro 11403
intro 11404
gen 11405
gen 11406
mp 429 11384 11407
intro 11408
gen 9992
mp 400 11409 11410
intro 11411
+ 2273 1
= 11413 1987
imp 11414 89
all 11415
imp 11416 89
= 2874 18
imp 11418 89
all 11419
imp 11420 89
imp 11421 9186
all 11422
spec 176 5 1491
spec 11423 1 11424
spec 174 51 11425
= 179 1987
imp 11427 89
all 11428
imp 11429 89
= 11413 178
imp 11431 89
all 11432
imp 11433 89
+ 2861 1
= 11435 278
imp 11436 89
all 11437
imp 11438 89
= 11435 5
imp 11440 89
all 11441
imp 11442 89
imp 3778 11443
imp 11439 11444
+ 5167 1
= 11446 17
imp 11447 89
all 11448
imp 11449 89
= 11446 5
imp 11451 89
all 11452
imp 11453 89
imp 118 11454
imp 11450 11455
all 11456
spec 135 1987 1491
spec 11457 6 11458
spec 11445 1985 11459
= 1987 6
imp 5919 11443
spec 120 1987 1491
spec 11462 6 11463
subst 10794 6 2027 5934 10796
subst 5919 2027 6 11465 2278
mp 11461 11464 11466
mp 11434 11460 11467
= 7 1987
imp 11469 89
all 11470
imp 11471 89
spec 4002 1985 4007
mp 183 11473 1491
= 203 1985
spec 4815 1985 4816
subst 4820 1985 241 1991 4835
subst 4814 241 1985 11477 4844
mp 11475 11476 11478
mp 11472 11474 11479
mp 11430 11468 11480
mp 11417 11426 11481
intro 11482
gen 11483
gen 11484
mp 395 11412 11485
intro 11486
mp 1266 3611 3672
imp 364 3607
= 377 361
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 375 11494
imp 11495 89
imp 370 11496
imp 11497 89
imp 11489 11498
imp 11499 89
imp 3075 365
imp 11500 11501
spec 3097 51 3127
spec 11502 361 11503
subst 388 1 361 1491 1491
mp 11500 11504 11505
mp 3051 11506 3185
mp 3607 11488 11507
intro 11508
intro 11509
gen 11510
mp 392 11487 11511
intro 11512
imp 4513 327
imp 11514 89
imp 8380 89
imp 114 11516
= 256 257
imp 11518 89
all 11519
imp 11520 89
+ 294 122
= 11522 257
imp 11523 89
imp 11521 11524
imp 11525 89
= 3801 803
imp 11527 89
all 11528
imp 11529 89
+ 4233 137
= 11531 803
imp 11532 89
imp 11530 11533
imp 11534 89
imp 2569 89
imp 37 11536
imp 11537 89
imp 10264 11538
imp 11535 11539
= 3819 1621
imp 11541 89
all 11542
imp 11543 89
+ 6547 257
= 11545 1621
imp 11546 89
imp 11544 11547
imp 11548 89
= 257 1
imp 11550 89
imp 300 11551
imp 11552 89
imp 10283 11553
imp 11549 11554
all 11555
* 1621 137
+ 11557 17
= 11558 6748
imp 11559 89
imp 10293 11560
imp 11561 89
imp 10308 10266
imp 11562 11563
all 11564
all 11565
spec 10338 5 10355
spec 11566 122 11567
spec 11556 1 11568
spec 11540 17 11569
mp 11526 11570 1491
mp 10242 11571 1491
mp 8380 1491 1491
intro 11573
intro 11574
mp 11517 11572 11575
intro 11576
dne 11577
intro 11578
mp 10242 11579 10372
mp 8380 1491 11580
intro 11581
gen 11582
mp 10236 1491 11583
intro 11584
dne 11585
intro 11586
mp 10237 11587 10386
intro 11588
mp 7567 11589 10394
intro 11590
= 0 122
imp 11592 89
= 2 137
imp 11594 89
all 11595
imp 11596 89
spec 4062 122 4063
spec 107 122 1491
mp 11597 11598 11599
subst 201 0 122 1491 4105
mp 7792 1491 11601
intro 11602
mp 11593 11600 11603
mp 7797 10407 11604
mp 10240 11591 11605
intro 11606
mp 4513 1491 1491
mp 326 11608 1491
intro 11609
mp 11515 11607 11610
mp 37 1491 11611
intro 11612
gen 11613
mp 328 1491 11614
intro 11615
dne 11616
intro 11617
mp 329 1491 1491
intro 11619
intro 11620
mp 331 1491 11621
intro 11622
dne 11623
mp 329 11618 11624
intro 11625
mp 323 1491 1491
intro 11627
intro 11628
mp 331 1491 11629
intro 11630
dne 11631
mp 323 11626 11632
intro 11633
mp 333 1491 1491
intro 11635
intro 11636
mp 335 1491 11637
intro 11638
dne 11639
mp 319 11640 10180
mp 332 11634 11641
mp 114 1491 11642
intro 11643
subst 402 1 122 10197 3419
mp 315 1491 1491
intro 11646
intro 11647
mp 335 1491 11648
intro 11649
dne 11650
mp 313 11651 1491
subst 301 122 1 11645 11652
mp 114 1491 11653
intro 11654
mp 4067 11644 11655
intro 11656
dne 11657
intro 11658
intro 11659
gen 11660
gen 11661
gen 11662
gen 11663
mp 360 11513 11664
intro 11665
= 257 203
imp 11667 89
all 11668
spec 246 137 1491
spec 7688 137 7689
mp 7682 11671 7699
intro 10370
intro 11673
mp 288 1491 11674
intro 11675
dne 11676
mp 283 11672 11677
mp 773 11670 11678
= 137 17
imp 300 89
imp 11680 11681
imp 11682 89
= 256 6
imp 11684 89
all 11685
imp 11686 89
* 203 137
+ 11688 122
= 11689 803
imp 11690 89
imp 11687 11691
imp 11692 89
* 203 17
+ 11694 5
= 11695 803
imp 11696 89
imp 183 11697
imp 11698 89
= 123 257
imp 11700 89
all 11701
imp 11702 89
= 4346 5
imp 11704 89
all 11705
imp 11706 89
= 8 803
imp 11708 89
all 11709
imp 11710 89
imp 11711 11550
imp 11707 11712
spec 224 137 1491
spec 11713 17 11714
* 6 122
+ 11716 17
= 11717 1621
+ 58 137
= 11719 1621
imp 11720 4256
imp 11718 11721
imp 4000 11722
= 256 278
imp 11724 89
all 11725
imp 11726 89
* 178 5
+ 11728 122
= 11729 6748
+ 10537 257
= 11731 6748
imp 11732 214
imp 11730 11733
imp 11727 11734
all 11735
= 3801 255
imp 11737 89
all 11738
imp 11739 89
+ 4949 137
= 11741 6779
+ 515 17
= 11743 6779
imp 11744 214
imp 11742 11745
imp 11740 11746
all 11747
all 11748
= 264 10339
= 267 10339
imp 11751 214
imp 11750 11752
imp 262 11753
all 11754
all 11755
all 11756
v n11
= 264 11758
= 267 11758
imp 11760 214
imp 11759 11761
imp 262 11762
all 11763
all 11764
all 11765
all 11766
spec 276 803 1491
spec 11767 1 11768
spec 11757 5 11769
spec 11749 122 11770
spec 11736 17 11771
spec 11723 137 11772
mp 183 11773 1491
mp 11696 11774 1491
mp 11690 11775 1491
mp 4232 11715 11776
= 3801 178
imp 11778 89
all 11779
imp 11780 89
* 6 257
+ 11782 137
= 11783 1621
+ 58 17
= 11785 1621
imp 11786 11711
imp 11784 11787
imp 11781 11788
= 3819 278
imp 11790 89
all 11791
imp 11792 89
+ 11728 257
= 11794 6748
+ 10537 122
= 11796 6748
imp 11797 214
imp 11795 11798
imp 11793 11799
all 11800
= 5226 255
imp 11802 89
all 11803
imp 11804 89
+ 4949 803
= 11806 6779
imp 11807 11745
imp 11805 11808
all 11809
all 11810
spec 11757 122 11769
spec 11811 5 11812
spec 11801 137 11813
spec 11789 17 11814
mp 11687 11815 1491
mp 11690 11816 1491
mp 11696 11817 1491
mp 11703 11777 11818
mp 11680 1491 11819
+ 11688 5
= 11689 11821
= 5163 42
imp 11823 11680
= 7168 13
imp 11825 10284
all 11826
spec 46 122 1491
spec 11827 5 11828
spec 11824 11688 11829
= 11783 1
= 1621 1
= 11717 11785
refl 137
law 11834
subst 1794 137 17 11819 11835
refl 11695
law 11837
subst 11833 17 137 11836 11838
= 1 11717
subst 11840 11695 803 1491 11838
subst 11832 11695 11821 11839 11841
subst 11831 803 11821 11842 1491
mp 11822 11830 11843
mp 300 11820 11844
intro 11845
intro 11846
mp 11696 1491 1491
intro 11848
intro 11849
mp 11698 1491 11850
intro 11851
dne 11852
mp 11696 11847 11853
intro 11854
mp 183 1491 1491
intro 11856
intro 11857
mp 11698 1491 11858
intro 11859
dne 11860
mp 183 11855 11861
intro 11862
+ 6255 17
= 11864 1621
imp 11865 89
imp 3778 11866
imp 11867 89
subst 11868 257 203 1491 1491
mp 11699 11863 11869
intro 11870
mp 11690 1491 1491
intro 11872
intro 11873
mp 11692 1491 11874
intro 11875
dne 11876
mp 11690 11871 11877
intro 11878
mp 11687 1491 1491
intro 11880
intro 11881
mp 11692 1491 11882
intro 11883
dne 11884
mp 11687 11879 11885
intro 11886
+ 7008 137
= 11888 1621
imp 11889 89
imp 3815 11890
imp 11891 89
subst 11892 257 203 1491 1491
mp 11693 11887 11893
mp 11683 1491 11894
intro 11895
gen 11896
mp 11669 11679 11897
intro 11898
dne 11899
intro 11900
intro 11901
gen 11902
gen 11903
gen 11904
gen 11905
gen 11906
gen 11907
mp 312 11666 11908
intro 11909
+ 3885 137
s 11911
+ 11912 1
= 11913 11911
imp 11914 89
all 11915
imp 11916 89
spec 191 264 1491
* 258 5
+ 11919 122
+ 11920 1
= 11921 11911
imp 11922 89
all 11923
imp 11924 89
= 11913 11920
imp 11926 89
all 11927
imp 11928 89
* 3818 122
+ 11930 257
s 11931
+ 11932 1
+ 3898 137
= 11933 11934
imp 11935 89
all 11936
imp 11937 89
+ 11934 1
= 11939 5
imp 11940 89
all 11941
imp 11942 89
= 11933 5
imp 11944 89
all 11945
imp 11946 89
imp 11943 11947
imp 11938 11948
* 5225 137
+ 11950 803
s 11951
+ 11952 1
= 11953 17
imp 11954 89
all 11955
imp 11956 89
= 11953 5
imp 11958 89
all 11959
imp 11960 89
imp 118 11961
imp 11957 11962
all 11963
s 264
spec 135 11965 1491
spec 11964 267 11966
spec 11949 264 11967
+ 3885 258
+ 11969 1
= 11970 11920
imp 11971 89
all 11972
imp 11973 89
= 11913 11969
imp 11975 89
all 11976
imp 11977 89
+ 11930 3818
= 11933 11979
imp 11980 89
all 11981
imp 11982 89
+ 11979 1
= 11984 5
imp 11985 89
all 11986
imp 11987 89
imp 11988 11947
imp 11983 11989
spec 11964 10788 11966
spec 11990 267 11991
+ 3885 255
+ 11993 1
= 11994 11969
imp 11995 89
all 11996
imp 11997 89
= 11913 11993
imp 11999 89
all 12000
imp 12001 89
+ 11930 258
= 11933 12003
imp 12004 89
all 12005
imp 12006 89
+ 12003 1
= 12008 5
imp 12009 89
all 12010
imp 12011 89
imp 12012 11947
imp 12007 12013
+ 263 278
spec 11964 12015 11966
spec 12014 10788 12016
= 11965 12015
= 11912 1
imp 12019 11947
spec 120 11965 1491
spec 12020 12015 12021
= 1 11993
addS 263 122
law 12024
refl 12015
law 12026
subst 12023 12015 11965 12025 12027
mp 12018 12022 12028
mp 12002 12017 12029
= 3886 3885
imp 12031 89
all 12032
imp 12033 89
+ 11930 1
= 12035 11930
imp 12036 89
all 12037
imp 12038 89
+ 11930 5
= 12008 12040
imp 12041 89
all 12042
imp 12043 89
imp 3815 12044
imp 12039 12045
+ 11950 1
= 12047 11950
imp 12048 89
all 12049
imp 12050 89
+ 11950 17
+ 12052 1
+ 11950 5
= 12053 12054
imp 12055 89
all 12056
imp 12057 89
imp 118 12058
imp 12051 12059
all 12060
s 6748
* 12062 257
+ 12063 1
= 12064 122
imp 12065 89
all 12066
imp 12067 89
+ 12063 17
+ 12069 1
= 12070 145
imp 12071 89
all 12072
imp 12073 89
imp 118 12074
imp 12068 12075
all 12076
all 12077
spec 154 263 1491
spec 12078 263 12079
spec 12061 278 12080
spec 12046 255 12081
spec 102 263 1491
mp 12034 12082 12083
mp 262 12084 1491
mp 11998 12030 12085
mp 11978 11992 12086
+ 11919 1
= 12088 11920
imp 12089 89
all 12090
imp 12091 89
= 11970 11919
imp 12093 89
all 12094
imp 12095 89
= 11984 3898
imp 12097 89
all 12098
imp 12099 89
= 3899 5
imp 12101 89
all 12102
imp 12103 89
imp 12104 11988
imp 12100 12105
+ 11950 5225
+ 12107 1
= 12108 17
imp 12109 89
all 12110
imp 12111 89
= 12108 5
imp 12113 89
all 12114
imp 12115 89
imp 118 12116
imp 12112 12117
all 12118
spec 135 10788 1491
spec 12119 266 12120
spec 12106 267 12121
* 258 178
+ 12123 1
= 12124 11919
imp 12125 89
all 12126
imp 12127 89
= 11970 12123
imp 12129 89
all 12130
imp 12131 89
* 3818 278
= 11984 12133
imp 12134 89
all 12135
imp 12136 89
+ 12133 1
= 12138 5
imp 12139 89
all 12140
imp 12141 89
imp 12142 11988
imp 12137 12143
spec 12119 10784 12120
spec 12144 266 12145
= 10788 10784
= 11969 1
imp 12148 11988
spec 120 10788 1491
spec 12149 10784 12150
= 1 12123
mulS 255 5
law 12153
refl 10784
law 12155
subst 12152 10784 10788 12154 12156
mp 12147 12151 12157
mp 12132 12146 12158
= 3801 258
imp 12160 89
all 12161
imp 12162 89
= 3819 3818
imp 12164 89
all 12165
imp 12166 89
* 3818 5
= 12138 12168
imp 12169 89
all 12170
imp 12171 89
imp 3778 12172
imp 12167 12173
= 5226 5225
imp 12175 89
all 12176
imp 12177 89
* 5225 5
= 5232 12179
imp 12180 89
all 12181
imp 12182 89
imp 118 12183
imp 12178 12184
all 12185
+ 12062 1
= 12187 122
imp 12188 89
all 12189
imp 12190 89
* 12062 17
+ 12192 1
= 12193 158
imp 12194 89
all 12195
imp 12196 89
imp 118 12197
imp 12191 12198
all 12199
all 12200
spec 167 255 1491
spec 12201 255 12202
spec 12186 6 12203
spec 12174 1 12204
spec 102 255 1491
mp 12163 12205 12206
mp 196 12207 1491
mp 12128 12159 12208
mp 12096 12122 12209
= 267 267
spec 12090 17 1491
refl 267
law 12213
mp 12211 12212 12214
intro 12215
mp 12092 12210 12216
mp 11974 12087 12217
mp 11929 11968 12218
= 267 264
= 11920 1
imp 12221 11943
spec 120 267 1491
spec 12222 264 12223
= 1 11911
refl 264
law 12226
subst 12225 264 257 1491 12227
subst 12221 257 264 12228 1491
mp 12220 12224 12229
mp 11925 12219 12230
mp 11917 11918 12231
intro 12232
mp 196 12233 5626
intro 12234
dne 12235
intro 12236
intro 12237
intro 12238
gen 12239
gen 12240
gen 12241
gen 12242
gen 12243
gen 12244
mp 277 11910 12245
intro 12246
mp 214 4588 11249
spec 9846 1 9847
subst 402 1 5 1491 3419
mp 114 12249 12250
mp 118 1491 12251
intro 12252
mp 1172 12248 12253
intro 12254
gen 12255
gen 12256
mp 254 12247 12257
intro 12258
spec 208 1 1491
mp 202 12260 9967
intro 12261
gen 12262
mp 247 12259 12263
intro 12264
= 231 230
= 230 2085
= 17 122
imp 12267 12268
imp 4210 12269
= 2085 231
imp 12271 300
imp 9186 12272
all 12273
spec 236 5 1491
spec 12274 17 12275
spec 12270 1 12276
mp 4206 12277 4260
* 122 6
= 1 12279
refl 230
law 12281
subst 12280 230 231 1491 12282
mp 12266 12278 12283
subst 594 5 17 12284 4574
mp 37 1491 12285
intro 12286
= 2085 230
imp 12288 8380
imp 142 12289
imp 9779 2095
all 12291
spec 236 17 1491
spec 12292 5 12293
spec 12290 1 12294
mp 127 12295 1491
mp 232 12296 1491
mp 37 1491 12297
intro 12298
mp 4247 12287 12299
intro 12300
dne 12301
intro 12302
gen 12303
gen 12304
gen 12305
mp 240 12265 12306
intro 12307
= 5538 0
= 137 138
= 1 5172
refl 5170
law 12312
subst 12311 5170 122 5176 12313
subst 12310 0 1 9360 12314
subst 2569 123 17 1491 12315
intro 12316
= 10790 0
= 6353 0
imp 12319 201
spec 228 64 1491
spec 12320 1 12321
+ 4072 5
= 12323 1
* 5 178
= 1 12325
mulS 1 5
law 12327
refl 5538
law 12329
subst 12326 5538 10790 12328 12330
subst 12324 5538 0 1491 12331
mp 12318 12322 12332
mp 201 12317 12333
intro 12334
+ 12279 5538
+ 12279 0
= 12336 12337
+ 1 12325
= 12339 3021
= 12325 0
imp 12340 12341
* 17 278
+ 1 12343
= 12344 13
= 12343 5
imp 12345 12346
all 12347
spec 46 5538 1491
spec 12348 0 12349
spec 12342 12279 12350
* 137 178
+ 12352 12325
= 12353 1
* 123 6
* 2873 178
= 12356 1
* 17 6
* 122 178
= 12359 1
+ 12352 0
= 1 12361
add0 12279
law 12363
refl 12337
law 12365
subst 12362 12337 12279 12364 12366
= 1 12352
refl 12279
law 12369
subst 12368 12279 12358 1491 12370
subst 12360 12279 12337 12367 12371
= 12356 5938
refl 12355
law 12374
subst 12373 123 17 1491 12375
subst 12357 12358 12337 12372 12376
+ 4984 122
+ 64 12378
+ 1 12379
= 1 12356
* 2864 2027
* 9036 2344
= 12383 1
+ 1 64
+ 12385 12378
+ 5 4072
+ 12387 1
+ 5 6353
= 12388 12389
spec 22 64 1998
spec 12390 12378 12391
* 1 2027
* 122 2027
+ 12393 12394
* 5 2344
* 137 2344
+ 12396 12397
= 12398 1
+ 12385 12394
+ 12387 12397
= 12401 12388
= 12397 1
+ 122 4984
spec 5164 4984 5165
+ 2909 158
* 137 51
+ 12407 156
= 12408 1
+ 122 158
+ 137 156
= 12411 138
refl 12410
law 12413
subst 12412 158 4984 4998 12414
= 12408 5149
spec 53 122 1491
refl 12406
law 12418
subst 12416 2909 122 12417 12419
subst 12409 12410 12404 12415 12420
* 137 241
+ 12407 489
= 12422 12423
* 257 8
+ 642 645
= 12425 12426
all 12427
spec 74 122 1491
spec 12428 51 12429
spec 12424 5 12430
subst 12403 12406 12404 12421 12431
subst 12403 12404 12378 12405 12432
refl 12400
law 12434
subst 12402 12394 12378 12433 12435
+ 1 12397
= 12398 12437
= 12396 1
+ 52 64
+ 2162 4072
+ 1 4072
= 12441 12442
refl 12440
law 12444
subst 12443 52 1 5492 12445
spec 5498 5 5500
subst 12439 12440 12385 12446 12447
refl 12395
law 12449
subst 12438 12393 12385 12448 12450
subst 12399 12400 12386 12436 12451
* 9036 1
+ 59 489
= 12453 12454
spec 79 122 6337
spec 12455 2027 12456
subst 12384 12395 12386 12452 12457
subst 12384 12386 12380 12392 12458
* 2864 6
* 9036 178
= 12461 12453
refl 12460
law 12463
subst 12462 6 2027 5934 12464
spec 5164 1 5165
subst 12373 123 2864 12466 12375
subst 12357 12460 12382 12465 12467
subst 12357 12382 12380 12459 12468
subst 12381 12355 12380 12469 12375
+ 12378 12385
+ 913 137
+ 12472 12387
= 12473 1
+ 64 122
+ 1 12475
+ 4984 12476
+ 4072 137
+ 5 12478
+ 913 12479
= 12480 1
+ 4984 12475
+ 1 12482
+ 913 12478
+ 5 12484
= 12485 8
+ 913 6353
+ 4072 4989
= 12487 12488
+ 6937 8
+ 5 7182
= 12490 12491
all 12492
spec 34 4984 1491
spec 12493 64 12494
spec 12489 122 12495
refl 12483
law 12497
subst 12486 12482 12379 12496 12498
+ 913 8
+ 5 4989
= 12500 12501
spec 12493 1 12494
spec 12502 12475 12503
subst 12481 12483 12380 12499 12504
+ 122 12385
+ 4984 12506
+ 137 12387
+ 913 12508
= 12509 4989
= 12508 1
+ 122 64
+ 1 12512
+ 137 4072
+ 5 12514
= 12515 8
spec 5164 64 5165
refl 12513
law 12518
subst 12516 12512 12475 12517 12519
+ 257 8
+ 5 4228
= 12521 12522
all 12523
spec 34 122 1491
spec 12524 1 12525
spec 2856 64 12526
subst 12511 12513 12476 12520 12527
refl 12507
law 12529
subst 12510 12506 12476 12528 12530
+ 12472 1
+ 913 138
= 12532 12533
+ 6937 5
+ 12535 1
= 12536 12490
all 12537
spec 23 4984 1491
spec 12538 122 12539
spec 12534 12385 12540
subst 12474 12507 12477 12531 12541
subst 12474 12477 12380 12505 12542
+ 12378 5538
+ 12472 12325
= 12545 12532
= 12325 1
= 12325 59
subst 12548 6 2027 5934 12330
subst 12547 12393 12385 12448 12549
refl 12544
law 12551
subst 12546 5538 12385 12550 12552
= 12353 12339
= 12352 1
= 12352 489
subst 12556 6 2027 5934 12370
subst 12555 12394 12378 12433 12557
refl 12336
law 12559
subst 12554 12279 12378 12558 12560
subst 12354 12544 12471 12553 12561
subst 12354 12471 12380 12543 12562
subst 12354 12380 12355 12470 12563
subst 12354 12355 12337 12377 12564
mp 12338 12351 12565
mp 12309 12335 12566
mp 8380 1491 12567
intro 12568
gen 12569
mp 126 1491 12570
intro 12571
dne 12572
intro 12573
intro 12574
gen 12575
gen 12576
gen 12577
mp 237 12308 12578
intro 12579
+ 5 203
= 12581 0
= 203 0
imp 12582 12583
imp 227 12584
all 12585
= 3021 0
imp 12587 8061
ind 227
mp 12588 12589 8111
= 9 0
nz 8
law 12592
s 18
= 12594 1
+ 17 6
= 1 12596
addS 5 1
law 12598
refl 12581
law 12600
subst 12597 12581 9 12599 12601
subst 12595 12581 0 1491 12602
mp 12591 12593 12603
intro 12604
dne 12605
intro 12606
intro 12607
gen 12608
mp 12586 12590 12609
gen 12610
mp 229 12580 12611
intro 12612
spec 4005 1 4006
spec 4807 5 12614
imp 302 3778
imp 131 12616
spec 220 5 1491
spec 12617 1 12618
mp 118 12619 1491
mp 197 12620 1491
mp 196 12615 12621
mp 214 12622 1491
mp 4722 4723 12623
intro 12624
dne 12625
intro 12626
intro 12627
gen 12628
gen 12629
mp 225 12613 12630
intro 12631
mp 202 12260 1491
spec 1143 1 1491
+ 255 5
= 12635 1
= 1 143
refl 145
law 12638
subst 12637 145 17 1491 12639
subst 337 17 145 12640 4099
= 12635 138
+ 51 2864
+ 122 203
+ 137 6
= 1 12645
= 12645 1
+ 137 2027
= 12648 1
+ 51 2873
= 12650 241
refl 2852
law 12652
subst 12651 123 2864 12466 12653
+ 137 241
+ 51 138
= 12655 12656
spec 12524 51 12525
spec 12657 1 12658
subst 12649 2852 12643 12654 12659
= 12645 138
refl 12644
law 12662
subst 12661 203 241 4844 12663
subst 12647 2851 12643 12660 12664
subst 12646 12644 12643 12665 12663
+ 5135 1
+ 5137 5
= 12668 1
+ 5137 1
= 12670 12656
spec 2129 122 2130
spec 12671 1 12672
subst 12669 2852 12643 12654 12673
= 12635 13
refl 279
law 12676
subst 12675 278 5135 5186 12677
subst 12636 12667 12643 12674 12678
subst 12636 12643 12644 12666 12679
subst 12642 203 5 10532 12680
subst 12636 145 17 12641 12681
mp 3912 12634 12682
intro 12683
mp 1145 1491 12684
intro 12685
gen 12686
mp 206 12633 12687
intro 12688
dne 12689
mp 3915 1491 12690
intro 12691
= 122 123
subst 12693 0 1 9360 9366
subst 3387 25 5 1491 12694
mp 37 1491 12695
intro 12696
dne 12697
mp 3915 1491 12698
intro 12699
mp 202 12692 12700
intro 12701
dne 12702
mp 3915 1491 12703
intro 12704
gen 12705
mp 117 1491 12706
intro 12707
dne 12708
intro 12709
intro 12710
gen 12711
gen 12712
mp 221 12632 12713
intro 12714
= 8 178
imp 12716 89
all 12717
imp 12718 89
imp 1054 12719
all 12720
imp 216 12721
all 12722
imp 107 89
imp 12724 447
all 12725
ind 216
mp 107 1491 4065
intro 12728
dne 12729
intro 12730
gen 12731
mp 12726 12727 12732
= 25 278
imp 12734 89
all 12735
imp 12736 89
= 8 255
imp 12738 89
all 12739
imp 12740 89
spec 185 1 1491
spec 184 17 12742
spec 4257 1 1491
imp 4251 11687
spec 185 17 1491
spec 12745 1 12746
mp 131 12747 1491
subst 3874 203 5 10532 12748
mp 3915 1491 12749
intro 12750
mp 4715 12744 12751
mp 3769 12743 12752
subst 12741 203 5 10532 12753
mp 12737 1491 12754
intro 12755
gen 12756
mp 206 12633 12757
intro 12758
dne 12759
mp 12719 1491 12760
intro 12761
spec 107 6 1491
subst 5400 0 1 9360 12763
mp 12719 1491 12764
intro 12765
mp 202 12762 12766
intro 12767
dne 12768
intro 12769
gen 12770
intro 12771
gen 12772
mp 12723 12733 12773
mp 217 12715 12774
intro 12775
imp 12583 89
= 6 203
imp 12778 89
all 12779
imp 12780 89
imp 12777 12781
imp 208 12782
all 12783
imp 8061 89
= 0 203
imp 12786 89
all 12787
imp 12788 89
imp 12785 12789
ind 208
mp 8061 1491 4105
intro 12792
dne 12793
intro 12794
mp 12790 12791 12795
= 203 203
spec 12779 1 1491
refl 203
law 12799
mp 12797 12798 12800
intro 12801
intro 12802
intro 12803
gen 12804
mp 12784 12796 12805
mp 209 12776 12806
intro 12807
mp 196 12615 1491
spec 120 1 1491
spec 119 5 12810
mp 402 12811 8470
mp 214 12809 12812
mp 4722 4723 12813
intro 12814
intro 12815
gen 12816
gen 12817
mp 200 12808 12818
intro 12819
nz 1
law 12821
= 12581 4823
+ 1 6
= 12824 3021
= 6 0
imp 12825 12826
+ 1 178
= 12828 13
= 178 5
imp 12829 12830
all 12831
spec 46 203 1491
spec 12832 0 12833
spec 12827 5 12834
= 12596 1
+ 178 5
= 12837 1
subst 12838 5 4823 9452 1491
+ 51 13
= 1 12837
+ 2344 5
= 12842 1
+ 51 18
= 12844 241
refl 1980
law 12846
subst 12845 8 13 11007 12847
spec 5876 1 5877
subst 12843 1980 12840 12848 12849
= 12837 13
refl 7
law 12852
subst 12851 6 2027 5934 12853
subst 12838 2127 12840 12850 12854
subst 12841 7 12840 12855 12853
+ 17 2027
= 12857 1
spec 2266 1 2271
subst 12858 1980 12840 12848 12859
= 12596 25
subst 12861 203 241 4844 12601
subst 12836 1979 12840 12860 12862
subst 12836 12840 7 12856 12863
subst 12836 7 4823 12839 12864
mp 12823 12835 12865
mp 12583 12822 12866
mp 89 1491 12867
intro 12868
gen 12869
mp 189 1491 12870
intro 12871
dne 12872
intro 12873
gen 12874
mp 192 12820 12875
intro 12876
spec 3998 1 1491
+ 278 5
= 12879 203
subst 594 5 25 9339 4574
= 12879 1
+ 51 42
s 25
s 145
= 1 12885
= 12885 1
+ 42 51
+ 703 51
= 12889 1
+ 1 2344
spec 1981 17 1983
+ 1 2273
+ 5 2861
= 12894 8
refl 12893
law 12896
subst 12895 2273 2344 2867 12897
= 9130 2267
spec 22 17 1998
spec 12899 51 12900
subst 12890 12893 12891 12898 12901
subst 12890 12891 12883 12892 12902
s 42
= 1 12889
+ 42 0
s 12906
+ 703 0
s 12908
= 12909 203
add0 42
law 12911
refl 12907
law 12913
subst 12910 12906 42 12912 12914
addS 42 0
law 12916
subst 12890 12907 12904 12915 12917
refl 12888
law 12919
subst 12905 12888 12904 12918 12920
= 12885 203
refl 12884
law 12923
subst 12922 25 42 8696 12924
subst 12887 12904 12888 12921 12925
subst 12887 12888 12883 12903 12926
subst 12886 12884 12883 12927 12924
+ 5135 5
= 12929 1
+ 51 145
= 12931 241
refl 2265
law 12933
subst 12932 25 42 8696 12934
= 12667 2852
spec 2129 17 2130
spec 12936 1 12937
subst 12930 2265 12883 12935 12938
= 12879 13
= 278 1
= 1 2861
= 2861 1
= 5171 203
refl 5921
law 12945
subst 12944 5920 17 8490 12946
addS 17 0
law 12948
subst 12943 5921 178 12947 12949
refl 2273
law 12951
subst 12942 2273 178 12950 12952
subst 12941 2273 2344 2867 12953
refl 179
law 12955
subst 12940 178 2344 12954 12956
subst 12882 5875 12883 12939 12957
subst 12882 12883 12884 12928 12958
subst 12880 25 5 12881 12959
mp 180 12878 12960
intro 12961
mp 4000 1491 12962
intro 12963
gen 12964
mp 117 1491 12965
intro 12966
dne 12967
intro 12968
gen 12969
gen 12970
mp 186 12877 12971
intro 12972
spec 140 1 1491
+ 123 5
= 12975 18
= 2874 123
= 2873 122
imp 12977 12978
= 9252 8
= 9251 5
imp 12980 12981
all 12982
spec 40 123 1491
spec 12983 17 12984
spec 12979 5 12985
+ 2873 17
= 12987 1
+ 1 703
+ 143 5
= 1 12990
= 12990 1
+ 641 5
= 12993 1
+ 5 2864
spec 2269 1 2270
spec 32 122 12996
+ 17 2873
= 12998 25
refl 2267
law 13000
subst 12999 123 2864 12466 13001
+ 17 138
= 9139 13003
spec 2149 122 2150
spec 13004 1 13005
subst 12994 2267 12995 13002 13006
subst 12994 12995 12989 12997 13007
= 12990 13
refl 169
law 13010
subst 13009 145 703 8985 13011
subst 12992 9130 12989 13008 13012
subst 12991 169 12989 13013 13011
+ 2864 5
+ 9036 17
= 13016 1
+ 1 145
+ 5 143
= 13019 8
refl 13018
law 13021
subst 13020 145 703 8985 13022
+ 9036 1
= 13024 2855
spec 22 122 1998
spec 13025 5 13026
subst 13017 13018 12989 13023 13027
= 12987 42
refl 12975
law 13030
subst 13029 123 2864 12466 13031
subst 12988 13015 12989 13028 13032
subst 12988 12989 169 13014 13033
subst 12988 169 18 1491 13034
mp 12976 12986 13035
mp 124 12974 13036
intro 13037
mp 142 1491 13038
intro 13039
gen 13040
mp 172 1491 13041
intro 13042
dne 13043
intro 13044
gen 13045
gen 13046
gen 13047
mp 177 12973 13048
intro 13049
= 5076 156
imp 13051 89
all 13052
imp 13053 89
= 5088 938
imp 13055 89
all 13056
imp 13057 89
+ 4984 489
+ 938 13059
= 13060 156
spec 13056 13059 1491
+ 913 64
+ 4935 13063
= 13064 6255
= 1 9261
refl 9253
law 13067
subst 13066 9253 137 1491 13068
subst 1794 137 9253 13069 11835
* 9261 5
+ 913 13071
+ 4935 13072
* 9261 1
= 13073 13074
= 1 2873
refl 123
law 13077
subst 13076 123 17 1491 13078
subst 337 17 123 13079 4099
= 13073 1
+ 4984 6937
+ 7008 13082
+ 64 13083
* 9253 123
* 9261 2873
= 1 13086
= 13086 1
* 9043 2864
+ 17 803
* 13090 9036
= 13091 1
+ 64 4984
+ 7008 6937
+ 13093 13094
+ 4072 913
+ 7010 6948
+ 13096 13097
= 13098 1
+ 4984 13094
+ 64 13100
+ 913 13097
+ 4072 13102
= 13103 6353
+ 913 7089
+ 7010 4989
= 13105 13106
spec 12493 7008 12494
spec 13107 6937 13108
refl 13101
law 13110
subst 13104 13100 13083 13109 13111
+ 13096 1
= 13113 12488
+ 915 5
+ 13115 1
+ 915 8
= 13116 13117
all 13118
spec 23 64 1491
spec 13119 4984 13120
spec 13114 13094 13121
subst 13099 13101 13084 13112 13122
* 5 2864
* 257 2864
+ 13124 13125
* 17 9036
* 803 9036
+ 13127 13128
= 13129 1
+ 13093 13125
+ 13096 13128
= 13132 13113
= 13128 1
+ 645 938
+ 804 4935
= 13136 1
+ 7008 938
+ 7010 4935
= 13139 7089
spec 7002 122 7003
refl 13138
law 13142
subst 13140 938 6937 13141 13143
+ 1 4935
= 13136 13145
refl 13135
law 13147
subst 13146 645 7008 7020 13148
subst 13137 13138 13094 13144 13149
* 803 8
+ 804 806
= 13151 13152
spec 11300 1 11301
spec 13153 122 13154
subst 13134 13135 13094 13150 13155
refl 13131
law 13157
subst 13133 13125 13094 13156 13158
+ 1 13128
= 13129 13160
= 13127 1
+ 59 4984
+ 69 913
= 13164 4990
refl 13163
law 13166
subst 13165 59 64 4076 13167
spec 2186 1 2187
spec 72 122 13169
subst 13162 13163 13093 13168 13170
refl 13126
law 13172
subst 13161 13124 13093 13171 13173
subst 13130 13131 13095 13159 13174
* 13090 1
+ 70 806
= 13176 13177
spec 2206 257 2207
spec 13178 2864 13179
subst 13092 13126 13095 13175 13180
subst 13092 13095 13084 13123 13181
* 9043 123
* 13090 2873
= 13184 13176
refl 13183
law 13186
subst 13185 123 2864 12466 13187
* 1 2873
= 13086 13189
spec 8766 5 8767
refl 13085
law 13192
subst 13190 9253 9043 13191 13193
subst 13088 13183 13089 13188 13194
subst 13088 13089 13084 13182 13195
subst 13087 13085 13084 13196 13193
+ 7008 4984
+ 64 13198
+ 6937 13199
+ 7010 913
+ 4072 13201
+ 6948 13202
= 13203 1
+ 6937 13198
+ 64 13205
+ 6948 13201
+ 4072 13207
= 13208 6353
= 13207 1
+ 6937 4984
+ 7008 13211
+ 6948 913
+ 7010 13213
= 13214 7089
+ 6948 1
+ 1 6948
= 13216 13217
spec 15 6937 1491
spec 13218 4984 13219
refl 13212
law 13221
subst 13215 13211 13082 13220 13222
+ 6948 7089
+ 7010 13216
= 13224 13225
* 257 1621
+ 13227 8
+ 13227 1
+ 5 13229
= 13228 13230
all 13231
spec 34 6937 1491
spec 13232 7008 13233
spec 13226 4984 13234
subst 13210 13212 13083 13223 13235
refl 13206
law 13237
subst 13209 13205 13083 13236 13238
+ 6948 6353
+ 4072 13216
= 13240 13241
spec 13232 64 13233
spec 13242 13198 13243
subst 13204 13206 13084 13239 13244
* 9253 1
+ 4984 13246
+ 6937 13247
+ 6948 13072
= 13249 13216
= 13072 1
+ 64 7008
+ 4984 13252
+ 4072 7010
+ 913 13254
= 13255 1
+ 4984 7008
+ 64 13257
+ 913 7010
+ 4072 13259
= 13260 6353
spec 4991 7008 4992
refl 13258
law 13263
subst 13261 13257 13198 13262 13264
spec 12489 7008 12495
subst 13256 13258 13199 13265 13266
= 13072 4989
= 13071 1
* 9043 1
* 13090 5
= 13271 1
+ 59 645
+ 69 804
= 13274 1
+ 64 645
+ 4072 804
= 13277 6353
refl 13276
law 13279
subst 13278 645 7008 7020 13280
= 13274 11269
refl 13273
law 13283
subst 13282 59 64 4076 13284
subst 13275 13276 13252 13281 13285
spec 13178 1 13179
subst 13272 13273 13252 13286 13287
= 13071 64
refl 13246
law 13290
subst 13289 9253 9043 13191 13291
subst 13269 13270 13252 13288 13292
refl 13247
law 13294
subst 13268 13246 13252 13293 13295
subst 13251 13253 13199 13267 13296
refl 13248
law 13298
subst 13250 13247 13199 13297 13299
+ 1 13072
= 13073 13301
+ 938 13247
refl 13303
law 13304
subst 13302 938 6937 13141 13305
subst 13081 13248 13200 13300 13306
subst 13081 13200 13084 13245 13307
subst 13081 13084 13085 13197 13308
subst 13075 123 17 13080 13309
subst 13065 9253 137 13070 13310
mp 13061 13062 13311
intro 13312
mp 13058 1491 13313
intro 13314
gen 13315
mp 126 1491 13316
intro 13317
dne 13318
mp 13054 1491 13319
intro 13320
gen 13321
mp 141 1491 13322
intro 13323
dne 13324
intro 13325
intro 13326
gen 13327
gen 13328
gen 13329
gen 13330
mp 168 13050 13331
intro 13332
+ 257 122
+ 13334 1
= 13335 143
imp 13336 89
all 13337
imp 13338 89
+ 803 137
+ 13340 1
= 13341 13334
imp 13342 89
all 13343
imp 13344 89
+ 13334 8
= 13346 143
spec 13343 8 1491
+ 13340 18
= 13349 2864
= 13349 9262
= 13349 1
+ 5 9570
+ 1 13353
+ 9253 123
+ 9261 2873
= 1 13356
= 13356 1
+ 9043 2864
+ 13090 9036
= 13360 1
+ 1 9570
+ 5 13362
spec 32 9570 12996
+ 257 2864
+ 5 13365
+ 803 9036
+ 17 13367
= 13368 25
= 13367 1
+ 1 13334
+ 5 13340
= 13372 8
spec 8766 122 8767
refl 13371
law 13375
subst 13373 13334 9570 13374 13376
+ 1621 8
+ 5 8895
= 13378 13379
all 13380
spec 34 257 1491
spec 13381 1 13382
spec 8653 122 13383
subst 13370 13371 13362 13377 13384
refl 13366
law 13386
subst 13369 13365 13362 13385 13387
+ 13090 1
+ 17 4346
= 13389 13390
spec 2149 257 2150
spec 13391 2864 13392
subst 13361 13366 13363 13388 13393
subst 13361 13363 13354 13364 13394
+ 9043 123
+ 13090 2873
= 13397 13389
refl 13396
law 13399
subst 13398 123 2864 12466 13400
+ 1 2873
= 13356 13402
refl 13355
law 13404
subst 13403 9253 9043 13191 13405
subst 13358 13396 13359 13401 13406
subst 13358 13359 13354 13395 13407
subst 13357 13355 13354 13408 13405
+ 9570 13
+ 9580 9110
= 13411 1
+ 1 9043
+ 122 13413
+ 5 13090
+ 137 13415
= 13416 1
+ 122 9043
+ 1 13418
+ 137 13090
+ 5 13420
= 13421 8
+ 137 25
= 13423 13003
spec 12524 5 12525
spec 13424 257 13425
refl 13419
law 13427
subst 13422 13418 13353 13426 13428
spec 2856 9043 12526
subst 13417 13419 13354 13429 13430
+ 257 13
+ 122 13432
+ 803 9110
+ 137 13434
= 13435 138
= 13434 1
+ 1 9253
+ 5 9261
= 13439 8
refl 13438
law 13441
subst 13440 9253 9043 13191 13442
spec 8653 5 13383
subst 13437 13438 13413 13443 13444
refl 13433
law 13446
subst 13436 13432 13413 13445 13447
+ 9580 1
+ 137 4346
= 13449 13450
= 11052 12521
all 13452
spec 23 122 1491
spec 13453 257 13454
spec 13451 13 13455
subst 13412 13433 13414 13448 13456
subst 13412 13414 13354 13431 13457
+ 9570 8
+ 9580 18
= 13460 13449
refl 13459
law 13462
subst 13461 8 13 11007 13463
+ 1 18
= 13349 13465
refl 13346
law 13467
subst 13466 13334 9570 13374 13468
subst 13352 13459 13410 13464 13469
subst 13352 13410 13354 13458 13470
subst 13352 13354 13355 13409 13471
subst 13351 123 17 13080 13472
subst 13350 9253 137 13070 13473
mp 13347 13348 13474
intro 13475
mp 13345 1491 13476
intro 13477
gen 13478
mp 126 1491 13479
intro 13480
dne 13481
mp 13339 1491 13482
intro 13483
gen 13484
mp 141 1491 13485
intro 13486
dne 13487
intro 13488
intro 13489
gen 13490
gen 13491
gen 13492
gen 13493
mp 155 13333 13494
intro 13495
= 2854 17
spec 4230 8 1491
+ 257 18
= 13499 1
= 13499 13
= 1 9251
refl 2873
law 13503
subst 13502 2873 122 1491 13504
subst 1723 122 2873 13505 2847
+ 1 9036
+ 9251 5
= 1 13508
= 13508 1
+ 9151 5
= 13511 1
+ 5 5163
spec 32 137 12996
+ 17 9253
= 13515 25
spec 7169 1 7170
refl 2855
law 13518
subst 13516 138 5163 13517 13519
+ 17 4228
= 9152 13521
spec 2149 137 2150
spec 13522 1 13523
subst 13512 2855 13513 13520 13524
subst 13512 13513 13507 13514 13525
= 13508 13
spec 7169 5 7170
refl 2874
law 13529
subst 13527 2873 9036 13528 13530
subst 13510 13024 13507 13526 13531
subst 13509 2874 13507 13532 13530
+ 137 13
+ 257 9110
= 13535 1
+ 5 9251
= 13537 8
refl 13402
law 13539
subst 13538 2873 9036 13528 13540
spec 8654 1 8655
spec 12523 5 13542
subst 13536 13402 13507 13541 13543
= 13499 4228
refl 2854
law 13546
subst 13545 8 13 11007 13547
subst 13500 13534 13507 13544 13548
subst 13500 13507 2874 13533 13549
subst 13501 2873 122 13506 13550
subst 13500 123 17 13080 13551
mp 13497 13498 13552
intro 13553
mp 4232 1491 13554
intro 13555
gen 13556
mp 126 1491 13557
intro 13558
dne 13559
mp 9186 1491 13560
intro 13561
gen 13562
mp 126 1491 13563
intro 13564
dne 13565
intro 13566
intro 13567
gen 13568
gen 13569
gen 13570
mp 136 13496 13571
intro 13572
= 4823 1
spec 116 0 1491
= 5920 1
subst 13576 5 1 1491 5924
mp 13574 13575 13577
intro 13578
intro 13579
gen 13580
gen 13581
mp 121 13573 13582
intro 13583
= 1985 203
spec 110 51 1491
= 1 6
subst 13587 203 241 4844 12800
subst 4821 241 203 13588 1991
mp 13585 13586 13589
intro 13590
gen 13591
mp 113 13584 13592
intro 13593
spec 105 1 1491
mp 3 13595 10198
intro 13596
gen 13597
mp 108 13594 13598
intro 13599
= 3021 1
spec 100 0 1491
mp 13601 13602 4827
intro 13603
gen 13604
mp 103 13600 13605
intro 13606
= 3167 0
spec 95 0 1491
mul0 1
law 13610
mp 13608 13609 13611
intro 13612
gen 13613
mp 98 13607 13614
intro 13615
spec 90 51 1491
mp 53 13617 5492
intro 13618
gen 13619
mp 93 13616 13620
intro 13621
* 69 203
* 17 231
= 13623 13624
imp 84 13625
all 13626
* 59 0
* 5 3167
= 13628 13629
ind 84
* 69 0
= 13632 1
= 8118 70
= 1 8114
refl 3167
law 13636
subst 13635 3167 0 13611 13637
refl 8114
law 13639
subst 13634 0 3167 13638 13640
= 1 8118
subst 13642 8114 0 8123 13640
subst 2069 8114 13629 13641 13643
mul0 59
law 13645
subst 13633 0 13629 13644 13646
mp 13630 13631 13647
* 549 6
= 13649 1
+ 82 69
* 549 5
+ 13652 549
= 13653 1
+ 83 69
* 122 69
+ 13656 549
= 13657 1
+ 59 5
* 17 13659
+ 69 17
* 122 13661
= 13662 324
= 1 12358
mulS 5 1
law 13665
refl 231
law 13667
subst 13664 231 13659 13666 13668
refl 13660
law 13670
subst 13663 13659 231 13669 13671
= 1 13662
* 122 529
+ 13656 324
= 13674 13675
spec 2930 59 2931
spec 13676 5 13677
subst 13673 13660 13655 13678 13671
subst 13658 13660 13624 13672 13679
+ 1 549
= 13653 13681
refl 13651
law 13683
subst 13682 82 83 1491 13684
subst 13654 13655 13624 13680 13685
mulS 69 1
law 13687
subst 13650 13651 13624 13686 13688
intro 13689
gen 13690
mp 13627 13648 13691
gen 13692
gen 13693
mp 87 13622 13694
intro 13695
* 676 5
= 13697 1
* 1 18
* 5 676
= 13700 1
+ 2475 64
+ 4984 4072
= 13703 1
+ 70 64
+ 158 4072
= 13706 9757
spec 66 1 1491
spec 65 5 13708
refl 13705
law 13710
subst 13707 64 59 13709 13711
= 13703 12442
spec 65 17 13708
refl 13702
law 13715
subst 13713 2475 70 13714 13716
subst 13704 13705 77 13712 13717
* 5 123
+ 4984 59
= 13719 13720
spec 73 17 5499
spec 13721 5 13722
subst 13701 13702 77 13718 13723
* 676 1
* 1 676
= 13725 13726
spec 66 18 1491
spec 13727 1 13728
subst 13698 13699 77 13724 13729
gen 13730
gen 13731
gen 13732
mp 81 13696 13733
intro 13734
* 17 12581
+ 69 230
= 13736 13737
imp 72 13738
all 13739
* 5 3021
+ 59 8114
= 13741 13742
ind 72
* 17 4823
= 13745 1
= 69 1
+ 59 0
+ 69 0
= 13749 529
refl 13748
law 13751
subst 13750 0 8114 13643 13752
= 1 13749
add0 59
law 13755
subst 13754 13748 59 13756 13752
subst 13747 13748 13742 13753 13757
= 13745 70
refl 13741
law 13760
subst 13759 3021 1 4827 13761
subst 13746 59 13742 13758 13762
mp 13743 13744 13763
* 122 12596
= 13765 1
* 17 9
* 122 12594
= 13768 1
+ 68 17
* 122 18
+ 13771 122
= 13772 1
+ 71 17
+ 549 158
+ 13775 122
= 13776 1
+ 70 17
+ 69 13778
+ 158 122
+ 549 13780
= 13781 550
mulS 17 1
law 13783
subst 12280 230 13778 13784 12282
refl 13779
law 13786
subst 13782 13778 230 13785 13787
+ 13775 1
+ 549 9757
= 13789 13790
+ 10250 1
+ 284 8
= 13792 13793
all 13794
spec 23 69 1491
spec 13795 70 13796
spec 13791 17 13797
subst 13777 13779 13737 13788 13798
= 13772 2864
refl 13770
law 13801
subst 13800 68 71 1491 13802
subst 13773 13774 13737 13799 13803
mulS 17 8
law 13805
subst 13769 13770 13737 13804 13806
= 13765 324
refl 13736
law 13809
subst 13808 12581 9 12599 13810
subst 13766 13767 13737 13807 13811
intro 13812
gen 13813
mp 13740 13764 13814
gen 13815
gen 13816
mp 75 13735 13817
intro 13818
* 203 5
= 231 13820
imp 65 13821
all 13822
= 3167 48
ind 65
= 8114 1
subst 4655 48 0 4654 4657
subst 13826 0 48 13827 13611
mp 13824 13825 13828
= 12358 1
= 13661 1
+ 64 5
* 6 17
= 1 13833
spec 62 1 1491
spec 61 5 13835
refl 13820
law 13837
subst 13834 13820 13832 13836 13838
= 13661 42
refl 13659
law 13841
subst 13840 59 64 1491 13842
subst 13831 13832 13820 13839 13843
subst 13830 13659 13820 13844 13666
intro 13845
gen 13846
mp 13823 13829 13847
gen 13848
mp 67 13819 13849
intro 13850
* 6 203
+ 231 203
= 13852 13853
imp 61 13854
all 13855
+ 3167 0
= 10671 13857
ind 61
= 10675 1
= 1 8115
add0 3167
law 13862
refl 13857
law 13864
subst 13861 13857 3167 13863 13865
subst 2069 3167 13857 13866 13638
subst 13860 0 13857 13867 10679
mp 13858 13859 13868
* 178 6
= 13870 1
+ 11728 178
= 13872 1
+ 60 6
+ 69 5
+ 13875 178
= 13876 1
+ 60 5
s 13878
+ 13875 17
s 13880
= 13881 1
+ 13659 1
s 13883
+ 13661 5
s 13885
= 13886 1
+ 13659 203
+ 13661 6
= 13889 12824
refl 13888
law 13891
subst 13890 13659 231 13669 13892
= 1 13889
addS 13659 1
law 13895
subst 13894 13888 13884 13896 13892
subst 13887 13888 13853 13893 13897
= 13881 203
+ 13875 1
+ 529 5
= 13900 13901
+ 10189 1
+ 550 5
= 13903 13904
all 13905
spec 29 59 1491
spec 13906 1 13907
spec 13902 5 13908
refl 13879
law 13910
subst 13899 13878 13883 13909 13911
subst 13882 13884 13853 13898 13912
addS 60 5
law 13914
subst 13877 13879 13853 13913 13915
= 13872 12828
subst 13917 58 60 1491 10803
subst 13873 13874 13853 13916 13918
mulS 6 1
law 13920
subst 13871 10801 13853 13919 13921
intro 13922
gen 13923
mp 13856 13869 13924
gen 13925
mp 63 13851 13926
intro 13927
* 51 203
= 13929 203
imp 56 13930
all 13931
* 51 0
= 13933 0
ind 56
mul0 51
law 13936
mp 13934 13935 13937
* 51 6
= 13939 1
+ 55 51
+ 2010 51
= 13942 1
+ 55 0
s 13944
+ 2010 0
s 13946
= 13947 1
subst 4837 55 1 1491 4839
= 13947 203
add0 55
law 13951
refl 13945
law 13953
subst 13950 13944 55 13952 13954
subst 13948 4809 203 13949 13955
addS 55 0
law 13957
subst 13943 13945 203 13956 13958
mulS 51 1
law 13960
subst 13940 13941 203 13959 13961
intro 13962
gen 13963
mp 13932 13938 13964
mp 57 13928 13965
intro 13966
= 2162 1
+ 3167 1
+ 8114 5
= 13970 1
= 13970 13
refl 13969
law 13973
subst 13972 3167 0 13611 13974
subst 13971 2 1 10198 13975
mulS 1 0
law 13977
subst 13968 13969 1 13976 13978
gen 13979
mp 54 13967 13980
intro 13981
* 0 203
= 13983 0
imp 49 13984
all 13985
= 1040 0
ind 49
mp 13987 13988 5644
* 0 6
= 13990 1
+ 48 0
+ 751 0
= 13993 1
add0 48
law 13995
subst 13994 48 0 1491 13996
mulS 0 1
law 13998
subst 13991 13992 0 13997 13999
intro 14000
gen 14001
mp 13986 13989 14002
mp 50 13982 14003
intro 14004
= 123 25
imp 14006 8380
= 138 8
imp 14008 2094
all 14009
spec 40 17 1491
spec 14010 5 14011
spec 14007 1 14012
= 703 1
spec 14 5 1990
subst 14014 13 8 14015 1491
subst 9346 42 8 14016 8696
mp 36 14013 14017
intro 14018
gen 14019
gen 14020
gen 14021
mp 47 14005 14022
intro 14023
+ 17 203
= 14025 12581
imp 14026 37
imp 38 14027
all 14028
= 4823 3021
imp 14030 114
ind 38
subst 13576 3021 1 4827 1491
subst 301 4823 1 14033 9452
intro 14034
mp 14031 14032 14035
= 12884 9
inj 25 8
law 14038
+ 122 6
= 14040 1
subst 14041 12581 9 12599 1491
= 1 14040
addS 17 1
law 14044
refl 14025
law 14046
subst 14043 14025 12884 14045 14047
subst 12887 14025 9 14042 14048
mp 14037 14039 14049
mp 36 1491 14050
intro 14051
intro 14052
gen 14053
mp 14029 14036 14054
gen 14055
gen 14056
mp 41 14024 14057
intro 14058
+ 122 18
= 14060 1
+ 676 5
= 14062 1
+ 9110 1
+ 17 123
= 693 14065
spec 2149 17 2150
spec 14066 1 14067
= 14062 13
refl 19
law 14070
subst 14069 18 9110 9116 14071
subst 14063 14064 31 14068 14072
= 1 14062
+ 676 1
+ 122 25
= 14075 14076
spec 2876 5 2877
spec 14077 1 14078
subst 14074 19 20 14079 14071
subst 14061 19 31 14073 14080
gen 14081
gen 14082
gen 14083
mp 35 14059 14084
intro 14085
+ 17 13
+ 145 17
= 1 14088
spec 2876 1 2877
spec 2148 5 14090
refl 26
law 14092
subst 14089 26 14087 14091 14093
= 14060 123
refl 20
law 14096
subst 14095 8 13 11007 14097
subst 14061 14087 26 14094 14098
subst 14063 20 26 14099 14079
gen 14100
gen 14101
gen 14102
mp 30 14086 14103
intro 14104
+ 18 203
+ 17 12581
= 14106 14107
imp 21 14108
all 14109
+ 8 0
+ 5 3021
= 14111 14112
ind 21
+ 18 0
= 14115 1
= 18 25
= 1 4823
refl 3021
law 14119
subst 14118 3021 1 4827 14120
subst 14117 1 3021 14121 9454
add0 8
law 14123
subst 14116 8 14112 14122 14124
mp 14113 14114 14125
+ 676 6
= 14127 1
s 19
s 14062
= 14130 1
s 20
s 14060
= 14133 1
+ 17 9
+ 122 12594
= 14136 123
refl 14135
law 14138
subst 14137 9 12581 12602 14139
= 1 14136
addS 17 8
law 14142
subst 14141 14135 14132 14143 14139
subst 14134 14135 14107 14140 14144
= 14130 203
refl 14129
law 14147
subst 14146 19 20 1491 14148
subst 14131 14132 14107 14145 14149
addS 18 1
law 14151
subst 14128 14129 14107 14150 14152
intro 14153
gen 14154
mp 14110 14126 14155
gen 14156
gen 14157
mp 24 14105 14158
intro 14159
+ 203 5
= 12581 14161
imp 14 14162
all 14163
= 3021 2
ind 14
= 1 11042
refl 2
law 14168
subst 14167 2 1 10198 14169
subst 13574 1 2 14170 4827
mp 14165 14166 14171
s 13
+ 6 17
= 1 14174
spec 11 1 1491
spec 10 5 14176
refl 14161
law 14178
subst 14175 14161 14173 14177 14179
= 12594 203
refl 9
law 14182
subst 14181 8 13 1491 14183
subst 12595 14173 14161 14180 14184
subst 12836 9 14161 14185 12599
intro 14186
gen 14187
mp 14164 14172 14188
gen 14189
mp 16 14160 14190
intro 14191
+ 6 203
s 12581
= 14193 14194
imp 10 14195
all 14196
+ 203 0
= 14198 4822
ind 10
+ 6 0
= 14201 1
subst 12778 1 3021 14121 12800
add0 203
law 14204
subst 14202 203 4822 14203 14205
mp 14199 14200 14206
+ 178 6
= 14208 1
s 7
s 12837
= 14211 1
s 9
s 12594
= 14214 203
refl 14213
law 14216
subst 14215 9 12581 12602 14217
= 14211 203
refl 14210
law 14220
subst 14219 7 9 1491 14221
subst 14212 14213 14194 14218 14222
addS 6 1
law 14224
subst 14209 14210 14194 14223 14225
intro 14226
gen 14227
mp 14197 14207 14228
gen 14229
mp 12 14192 14230
intro 14231
+ 0 203
= 14233 203
imp 3 14234
all 14235
= 5639 0
ind 3
mp 14237 14238 5641
+ 0 6
= 14240 1
s 2
s 11042
= 14243 203
refl 14242
law 14245
subst 14244 2 1 1491 14246
addS 0 1
law 14248
subst 14241 14242 203 14247 14249
intro 14250
gen 14251
mp 14236 14239 14252
mp 4 14232 14253"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n1)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n0 = n1) → False) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1))))) ∧ (((∃ n4 : Nat, ((n2 * n3) = (n4 + n4))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))))))))) ∧ ((((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))) → (∃ n4 : Nat, ((n2 * n3) = (n4 + n4)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ 0)) = n0))))) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4))))))) ∧ ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0))))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n1)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n1))))) → (((n0 = n1) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4)))))) → False)) ∧ (((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n1 * n3)) = (n0 + (n1 * n4)))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))))))))))))))))) :=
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
