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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 5 0
imp 16 17
v n2
= 19 0
imp 20 17
* 1 5
s 22
= 4 23
imp 24 7
all 25
imp 26 7
* 3 23
+ 28 1
= 19 29
imp 30 7
all 31
imp 32 7
imp 33 7
imp 27 34
imp 35 7
s 19
+ 37 3
v n7
= 38 39
imp 40 7
all 41
imp 42 7
s 5
+ 44 3
* 37 11
s 46
= 45 47
imp 48 7
all 49
imp 50 7
v n4
* 3 47
+ 53 5
= 52 54
imp 55 7
all 56
imp 57 7
imp 58 7
imp 51 59
imp 60 7
v n8
* 5 62
s 63
+ 64 3
s 37
* 66 11
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 3 68
+ 73 63
= 52 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
imp 61 81
imp 43 82
all 83
all 84
s 11
+ 86 3
v n5
s 88
* 89 5
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 11
= 19 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 85 105
imp 106 7
imp 107 7
imp 36 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
* 3 5
= 117 11
imp 118 7
imp 116 119
imp 120 7
imp 121 7
all 122
imp 123 7
= 4 11
imp 125 7
all 126
imp 127 7
imp 20 7
* 11 3
= 130 5
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 128 136
imp 137 7
imp 124 138
imp 139 7
imp 140 7
imp 21 141
imp 142 7
imp 143 7
imp 18 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 3 1
imp 149 150
all 151
= 1 0
imp 153 17
= 117 1
imp 155 7
imp 116 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 153 7
imp 162 135
imp 128 163
imp 164 7
imp 161 165
imp 166 7
imp 167 7
imp 154 168
imp 169 7
imp 170 7
imp 18 171
imp 172 7
imp 173 7
all 174
imp 175 7
= 3 0
imp 176 177
all 178
imp 179 7
imp 152 180
imp 181 7
imp 10 182
all 183"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
= 174 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 292
all 1709
all 1710
* 236 5
s 1712
= 742 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 117
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1726 89
imp 1711 1727
imp 1728 89
imp 1729 89
imp 252 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
= 237 5
imp 1740 89
all 1741
imp 1742 89
imp 1047 1408
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1224 1472
imp 1470 1749
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
imp 1407 1754
imp 1755 89
imp 1756 89
imp 1457 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 970
all 1763
imp 1743 1764
all 1765
imp 917 89
imp 1434 89
all 1768
imp 1769 89
imp 1770 196
all 1771
imp 1767 1772
all 1773
all 1774
= 25 51
imp 1776 89
all 1777
imp 1778 89
imp 1779 1772
all 1780
all 1781
= 51 0
imp 1783 1405
= 64 51
imp 1785 89
imp 1047 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1783 89
imp 1792 1472
imp 1470 1793
imp 1794 89
imp 1791 1795
imp 1796 89
imp 1797 89
imp 1784 1798
imp 1799 89
imp 1800 89
imp 1457 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 196
all 1807
all 1808
hyp
spec 1765 1 1810
mp 1743 1811 1810
mp 1764 1810 1812
spec 1808 1 1810
mp 1808 1813 1814
intro 1815
intro 1816
gen 1817
intro 1818
= 8 51
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1642 89
spec 1774 1 1810
spec 1773 51 1826
spec 115 1 1810
spec 114 51 1828
spec 1643 1 1810
mp 1642 1830 1810
mp 970 1829 1831
mp 1823 1810 1832
intro 1833
mp 1825 1827 1834
mp 1808 1810 1835
intro 1836
spec 1781 1 1810
spec 1780 51 1838
mp 1823 1839 1810
mp 1808 1810 1840
intro 1841
mp 1824 1837 1842
intro 1843
dne 1844
gen 1845
mp 1809 1819 1846
intro 1847
= 64 132
imp 1849 89
imp 1368 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1377 1278
imp 1238 1856
imp 1857 89
imp 1855 1858
imp 1859 89
imp 1860 89
imp 1341 1861
imp 1862 89
imp 1863 89
imp 1339 1864
imp 1865 89
imp 1866 1339
imp 1599 1561
all 1868
+ 596 1
= 1870 51
imp 1871 89
all 1872
imp 1873 89
imp 1874 1405
v n12
* 5 1876
s 1877
+ 1878 1
= 1879 278
imp 1880 89
all 1881
imp 1882 89
+ 283 1877
= 132 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1890 89
imp 271 1891
imp 1001 1892
all 1893
all 1894
imp 1895 1036
imp 1896 89
imp 1897 89
imp 252 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 1408
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
= 237 596
imp 1912 89
all 1913
imp 1914 89
* 596 1
= 1916 5
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1224 1921
imp 1915 1922
imp 1923 89
imp 1911 1924
imp 1925 89
imp 1926 89
imp 1407 1927
imp 1928 89
imp 1929 89
imp 1875 1930
imp 1931 89
imp 1932 1875
all 1933
all 1934
spec 1491 117 1810
spec 1935 17 1936
spec 1869 5 1937
spec 1867 1 1938
mp 1434 1939 1810
mp 1404 1940 1810
mp 1405 1810 1941
intro 1942
gen 1943
mp 1769 1810 1944
intro 1945
dne 1946
intro 1947
gen 1948
intro 1949
gen 1950
gen 1951
mp 1782 1848 1952
intro 1953
imp 1404 1458
imp 1223 1458
imp 256 1105
all 1957
all 1958
imp 1959 958
imp 1960 89
imp 1961 89
imp 252 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 1048 117
imp 1971 89
imp 1970 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 1418 117
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1224 1982
imp 1417 1983
imp 1984 89
imp 1977 1985
imp 1986 89
imp 1987 89
imp 1956 1988
imp 1989 89
imp 1990 89
imp 1955 1991
imp 1992 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 1996
all 1997
imp 1998 958
imp 1999 89
imp 2000 89
imp 252 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 1850
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 1858
imp 2015 89
imp 2016 89
imp 1995 2017
imp 2018 89
imp 2019 89
imp 1994 2020
imp 2021 89
imp 2022 1223
imp 1393 2023
imp 1874 1499
= 272 0
imp 2026 1499
= 174 1239
imp 2028 89
all 2029
imp 2030 89
imp 2031 1892
all 2032
all 2033
s 767
* 2035 5
s 2036
= 742 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 117
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2034 2051
imp 2052 89
imp 2053 89
imp 252 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 1048 589
imp 2063 89
imp 2062 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2026 89
= 1916 117
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2070 2075
imp 1915 2076
imp 2077 89
imp 2069 2078
imp 2079 89
imp 2080 89
imp 2027 2081
imp 2082 89
imp 2083 89
imp 2025 2084
imp 2085 89
imp 2026 1405
= 64 589
imp 2088 89
imp 1906 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2070 1921
imp 1915 2095
imp 2096 89
imp 2094 2097
imp 2098 89
imp 2099 89
imp 2087 2100
imp 2101 89
imp 2102 89
imp 1875 2103
imp 2104 89
= 132 5
imp 2105 2106
imp 2086 2107
all 2108
all 2109
+ 767 1
= 2111 51
imp 2112 89
all 2113
imp 2114 89
imp 2115 1340
= 589 0
imp 2117 1340
v n13
* 5 2119
s 2120
+ 2121 1
= 2122 278
imp 2123 89
all 2124
imp 2125 89
+ 283 2120
= 132 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 271 2134
imp 1282 2135
all 2136
all 2137
imp 2138 1302
imp 2139 89
imp 2140 89
imp 252 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
= 1048 596
imp 2150 89
imp 2149 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
= 237 767
imp 2157 89
all 2158
imp 2159 89
imp 2117 89
* 767 1
= 2162 117
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2161 2167
imp 2160 2168
imp 2169 89
imp 2156 2170
imp 2171 89
imp 2172 89
imp 2118 2173
imp 2174 89
imp 2175 89
imp 2116 2176
imp 2177 89
imp 2115 1405
imp 2117 1405
imp 1001 2135
all 2181
all 2182
imp 2183 1036
imp 2184 89
imp 2185 89
imp 252 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 64 596
imp 2195 89
imp 2194 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 2162 5
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2161 2206
imp 2160 2207
imp 2208 89
imp 2201 2209
imp 2210 89
imp 2211 89
imp 2180 2212
imp 2213 89
imp 2214 89
imp 2179 2215
imp 2216 89
imp 2217 1600
imp 2178 2218
all 2219
all 2220
all 2221
+ 800 1
= 2223 51
imp 2224 89
all 2225
imp 2226 89
imp 2227 1340
v n14
* 5 2229
s 2230
+ 2231 1
= 2232 278
imp 2233 89
all 2234
imp 2235 89
+ 283 2230
= 132 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 271 2244
imp 1282 2245
all 2246
all 2247
imp 2248 1302
imp 2249 89
imp 2250 89
imp 252 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 1533
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
= 237 800
imp 2265 89
all 2266
imp 2267 89
* 800 1
= 2269 117
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 1543 2274
imp 2268 2275
imp 2276 89
imp 2264 2277
imp 2278 89
imp 2279 89
imp 1500 2280
imp 2281 89
imp 2282 89
imp 2228 2283
imp 2284 89
imp 2227 1405
imp 1001 2245
all 2287
all 2288
imp 2289 1036
imp 2290 89
imp 2291 89
imp 252 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 1578
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
= 2269 5
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 1543 2310
imp 2268 2311
imp 2312 89
imp 2305 2313
imp 2314 89
imp 2315 89
imp 1562 2316
imp 2317 89
imp 2318 89
imp 2286 2319
imp 2320 89
imp 2321 1600
imp 2285 2322
all 2323
all 2324
all 2325
all 2326
spec 1607 117 1810
spec 2327 17 2328
spec 2222 5 2329
spec 2110 1 2330
spec 1603 0 2331
spec 2024 17 2332
mp 1434 2333 1810
refl 0
law 2335
intro 2336
mp 1955 1810 2337
mp 1956 1810 2337
imp 256 1017
all 2340
all 2341
imp 2342 296
imp 2343 89
imp 2344 89
imp 252 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
* 51 17
= 2354 17
imp 2355 89
imp 2353 2356
imp 2357 89
spec 1975 51 1810
spec 307 117 1810
mp 2353 1810 2360
spec 56 17 1810
mp 2355 2361 2362
intro 2363
mp 2358 2359 2364
intro 2365
mp 1977 1810 2366
intro 1810
intro 2368
mp 1984 2367 2369
intro 2370
mp 1987 2339 2371
intro 2372
mp 1990 2338 2373
intro 2374
mp 1993 2334 2375
mp 1405 1810 2376
intro 2377
gen 2378
mp 1769 1810 2379
intro 2380
dne 2381
intro 2382
gen 2383
intro 2384
gen 2385
gen 2386
mp 1775 1954 2387
intro 2388
imp 1708 942
all 2390
all 2391
= 639 1713
imp 2393 89
all 2394
imp 2395 89
+ 1718 132
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 2404 89
imp 2392 2405
imp 2406 89
imp 2407 89
imp 252 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 1708 850
all 2417
all 2418
+ 640 1
= 2420 1713
imp 2421 89
all 2422
imp 2423 89
+ 1718 272
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
imp 2432 89
imp 2419 2433
imp 2434 89
imp 2435 89
imp 252 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 1340 1405
imp 1214 1850
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1377 1423
imp 1417 2451
imp 2452 89
imp 2450 2453
imp 2454 89
imp 2455 89
imp 2445 2456
imp 2457 89
imp 2458 89
imp 1406 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 970
imp 2444 2465
imp 1708 1017
all 2467
all 2468
imp 2469 2405
imp 2470 89
imp 2471 89
imp 252 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1697 970
imp 2480 2481
all 2482
imp 1203 1072
imp 2484 89
imp 2485 89
imp 252 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 1576 1408
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 1224 1588
imp 1542 2500
imp 2501 89
imp 2499 2502
imp 2503 89
imp 2504 89
imp 1407 2505
imp 2506 89
imp 2507 89
imp 1561 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 1612
imp 2494 2514
all 2515
all 2516
imp 1470 2517
spec 1703 5 1810
spec 2518 51 2519
mp 1677 2520 1810
spec 2483 5 2521
spec 2466 1 2522
spec 1738 5 1810
mp 2416 2523 2524
mp 1762 2525 1810
intro 2526
gen 2527
intro 2528
gen 2529
mp 1766 2389 2530
intro 2531
imp 2392 1727
imp 2533 89
imp 2534 89
imp 252 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
spec 56 1 1810
* 117 132
s 2545
+ 2546 1
= 2547 1713
imp 2548 89
all 2549
imp 2550 89
+ 1718 2545
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 89
imp 2392 2560
imp 2561 89
imp 2562 89
imp 252 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 969 2571
spec 907 1 1810
spec 906 0 2573
spec 2572 51 2574
spec 307 1 1810
mp 307 2575 2576
subst 2543 55 1 2544 2577
gen 2578
mp 1739 2532 2579
intro 2580
imp 1576 1850
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 1377 1588
imp 1542 2587
imp 2588 89
imp 2586 2589
imp 2590 89
imp 2591 89
imp 2445 2592
imp 2593 89
imp 2594 89
imp 1561 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
= 1 117
imp 2600 2601
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2605 89
imp 2606 89
imp 252 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 52 17
imp 2616 89
imp 2615 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 1405 89
= 1418 51
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2623 2628
imp 1417 2629
imp 2630 89
imp 2622 2631
imp 2632 89
imp 2633 89
imp 2604 2634
imp 2635 89
imp 2636 89
imp 2603 2637
imp 2638 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 1686
imp 2647 89
imp 2648 89
imp 2641 2649
imp 2650 89
imp 2651 89
imp 2640 2652
imp 2653 89
imp 1906 1578
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 1543 1921
imp 1915 2660
imp 2661 89
imp 2659 2662
imp 2663 89
imp 2664 89
imp 1562 2665
imp 2666 89
imp 2667 89
imp 1875 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
= 1 132
imp 2673 2674
all 2675
imp 2654 2676
imp 2194 2089
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2070 2206
imp 2160 2683
imp 2684 89
imp 2682 2685
imp 2686 89
imp 2687 89
imp 2087 2688
imp 2689 89
imp 2690 89
imp 2179 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 1612
all 2697
imp 2597 2698
all 2699
imp 2321 89
all 2701
imp 2702 89
imp 2703 1612
all 2704
imp 1932 2705
all 2706
all 2707
spec 1618 117 1810
spec 2708 5 2709
spec 2700 17 2710
spec 2677 51 2711
imp 196 1340
imp 1313 1647
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 1273 51
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 197 2723
imp 1238 2724
imp 2725 89
imp 2718 2726
imp 2727 89
imp 2728 89
imp 2713 2729
imp 2730 89
imp 2731 89
imp 2640 2732
imp 2733 89
imp 2615 2734
imp 1238 2735
imp 760 1255
all 2737
all 2738
imp 2739 854
imp 2740 89
imp 2741 89
imp 252 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 1576 1647
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 1544 51
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 197 2760
imp 1542 2761
imp 2762 89
imp 2755 2763
imp 2764 89
imp 2765 89
imp 1645 2766
imp 2767 89
imp 2768 89
imp 1561 2769
imp 2770 89
imp 2750 2771
imp 1542 2772
all 2773
spec 1672 117 1810
spec 2774 17 2775
spec 2736 5 2776
mp 1417 2777 1810
mp 1083 2778 1810
mp 2639 2712 2779
spec 2602 1 2780
mp 1697 2781 1810
intro 2782
intro 2783
gen 2784
gen 2785
intro 2786
gen 2787
gen 2788
mp 1704 2581 2789
intro 2790
= 237 51
imp 2792 89
all 2793
imp 2794 89
spec 186 51 1810
imp 712 1743
imp 1417 2797
imp 113 1743
imp 1677 2799
all 2800
spec 130 236 1810
spec 2801 17 2802
spec 2798 51 2803
mp 1470 2804 1810
mp 1456 2805 1810
mp 2795 2796 2806
intro 2807
dne 2808
intro 2809
mp 1457 1810 2810
= 0 1
imp 2812 89
imp 322 2813
spec 194 0 1810
spec 2814 1 2815
imp 1047 322
imp 1119 322
all 2818
spec 1623 17 1810
= 309 236
imp 2821 89
all 2822
imp 2823 89
imp 1743 322
imp 2824 2825
imp 113 322
imp 318 2827
all 2828
spec 130 51 1810
spec 2829 236 2830
spec 2826 17 2831
spec 107 51 1810
mp 2824 2832 2833
mp 1470 2834 1810
mp 570 2820 2835
spec 2819 5 2836
spec 2817 1 2837
mp 865 2838 1810
mp 322 2816 2839
= 1 5
refl 1
law 2842
subst 2841 1 0 1810 2843
mp 2812 2840 2844
intro 2845
mp 196 2846 1810
intro 2847
dne 2848
intro 2849
mp 1645 1810 2850
imp 53 89
imp 865 2852
imp 2853 89
spec 1650 1 1810
mp 865 1810 1810
spec 53 1 1810
mp 53 2856 2857
intro 2858
mp 2854 2855 2859
intro 2860
mp 1652 1810 2861
= 17 51
= 51 17
= 51 1
imp 2865 89
imp 1743 2866
spec 194 51 1810
spec 2867 17 2868
mp 1470 2869 1810
refl 17
law 2871
subst 2601 17 51 1810 2872
mp 2864 2870 2873
intro 2874
spec 1643 17 1810
mp 1656 2876 1810
mp 2863 2875 2877
intro 2878
intro 2879
intro 2880
mp 1659 2862 2881
intro 2882
mp 1662 2851 2883
intro 2884
mp 1665 2811 2885
intro 2886
intro 2887
intro 2888
gen 2889
gen 2890
gen 2891
mp 1673 2791 2892
intro 2893
spec 1637 1 1810
spec 1636 51 2895
mp 1642 2896 1810
spec 92 1 1810
mp 92 2897 2898
intro 2899
gen 2900
mp 1644 2894 2901
intro 2902
= 17 1
imp 357 2904
imp 126 2905
spec 219 5 1810
spec 2906 1 2907
imp 197 126
imp 921 2909
spec 1627 5 1810
spec 2910 1 2911
mp 917 2912 1810
mp 197 2913 1810
mp 113 2908 2914
spec 1627 1 1810
spec 1626 5 2916
mp 361 2917 1810
mp 2623 2918 1810
mp 209 2915 2919
mp 109 1810 2920
intro 2921
refl 5
law 2923
subst 1612 5 0 1810 2924
subst 109 0 5 2925 1810
intro 2926
= 48 17
imp 2928 89
all 2929
imp 2930 89
spec 1633 5 1810
subst 493 1 0 1810 1810
mp 2931 2932 2933
mp 1405 2927 2934
subst 2841 1 5 2935 2843
mp 109 1810 2936
intro 2937
mp 197 2922 2938
intro 2939
dne 2940
mp 109 1810 2941
intro 2942
subst 2904 0 1 2844 1810
intro 2944
spec 1633 1 1810
subst 361 5 0 1810 1810
mp 1632 2946 2947
mp 196 2945 2948
mp 109 1810 2949
intro 2950
mp 2623 2943 2951
intro 2952
dne 2953
intro 2954
intro 2955
gen 2956
gen 2957
mp 1638 2903 2958
intro 2959
spec 49 1 1810
* 0 5
= 1 2962
refl 48
law 2964
subst 2963 48 5 1810 2965
subst 2904 48 0 2961 2966
mp 1405 1810 2967
intro 2968
gen 2969
mp 1631 1810 2970
intro 2971
dne 2972
intro 2973
gen 2974
mp 1634 2960 2975
intro 2976
+ 153 1
= 2978 17
imp 2979 89
all 2980
imp 2981 89
= 118 153
imp 2983 89
all 2984
imp 2985 89
= 133 151
imp 2987 89
all 2988
imp 2989 89
= 152 5
imp 2991 89
all 2992
imp 2993 89
imp 2994 712
imp 2990 2995
= 1334 17
imp 2997 89
all 2998
imp 2999 89
= 1334 5
imp 3001 89
all 3002
imp 3003 89
imp 113 3004
imp 3000 3005
all 3006
spec 130 17 1810
spec 3007 70 3008
spec 2996 5 3009
* 132 5
= 133 3011
imp 3012 89
all 3013
imp 3014 89
imp 322 3015
spec 352 17 1810
spec 3016 1 3017
imp 2813 322
imp 102 3019
spec 215 0 1810
spec 3020 1 3021
spec 102 1 1810
mp 102 3022 3023
subst 196 0 1 1810 2336
mp 196 1810 3025
intro 3026
mp 2813 3024 3027
mp 322 3018 3028
mp 2986 3010 3029
= 153 1
imp 3031 2994
spec 115 70 1810
spec 3032 5 3033
mp 914 3034 1810
mp 2982 3030 3035
intro 3036
* 17 0
mul0 17
law 3039
= 153 331
refl 70
law 3042
subst 3041 1 0 1810 3043
subst 3031 3038 0 3040 3044
= 1 153
subst 3046 70 5 1810 3043
subst 2904 70 0 3045 3047
mp 1405 1810 3048
intro 3049
mp 197 3037 3050
mp 122 1810 3051
intro 3052
gen 3053
mp 916 1810 3054
intro 3055
dne 3056
intro 3057
intro 3058
gen 3059
gen 3060
mp 1628 2977 3061
intro 3062
imp 997 322
all 3064
imp 1621 3065
all 3066
imp 969 322
all 3068
ind 1621
imp 256 850
all 3071
all 3072
imp 3073 958
imp 3074 89
imp 3075 89
imp 252 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 970
spec 972 5 1810
spec 3085 1 3086
mp 969 3087 1810
subst 2841 1 51 3088 2843
spec 97 51 1810
subst 322 51 1 3089 3090
intro 3091
gen 3092
mp 3069 3070 3093
= 174 1286
imp 3095 89
all 3096
imp 3097 89
imp 3098 1017
all 3099
all 3100
s 640
* 3102 5
s 3103
= 742 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 117
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3101 3118
imp 3119 89
imp 3120 89
imp 252 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
* 1 132
= 5 3130
imp 3131 89
imp 2615 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3129 3137
imp 870 1105
all 3139
all 3140
imp 3141 986
imp 3142 89
imp 3143 89
imp 252 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
* 1 272
= 5 3153
imp 3154 89
imp 1269 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3152 3160
all 3161
spec 1058 17 1810
spec 3162 5 3163
spec 3138 1 3164
mp 997 3165 1810
mp 1049 1810 1810
intro 3167
intro 3168
mp 1051 1810 3169
intro 3170
dne 3171
subst 1612 5 1048 3172 2924
spec 329 1 1810
spec 328 117 3174
imp 2615 322
spec 3176 1 1810
mp 1047 1810 1810
intro 3178
intro 3179
mp 1051 1810 3180
intro 3181
dne 3182
mp 1047 3177 3183
mp 322 3175 3184
mp 437 3185 1810
subst 322 1048 5 3173 3186
mp 318 1810 3187
intro 3188
gen 3189
mp 1054 3166 3190
intro 3191
dne 3192
intro 3193
gen 3194
intro 3195
gen 3196
mp 3067 3094 3197
intro 3198
gen 3199
mp 1624 3063 3200
intro 3201
= 5 117
imp 1874 1223
imp 2026 1223
imp 1170 1892
all 3206
all 3207
imp 3208 1357
imp 3209 89
imp 3210 89
imp 252 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
= 1369 589
imp 3220 89
imp 3219 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 1916 17
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 2070 3231
imp 1915 3232
imp 3233 89
imp 3226 3234
imp 3235 89
imp 3236 89
imp 3205 3237
imp 3238 89
imp 3239 89
imp 3204 3240
imp 3241 89
imp 2062 2089
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 2097
imp 3248 89
imp 3249 89
imp 2027 3250
imp 3251 89
imp 3252 89
imp 2025 3253
imp 3254 89
= 17 132
imp 3255 3256
imp 3242 3257
imp 2227 1499
= 596 0
imp 3260 1499
imp 2031 2245
all 3262
all 3263
imp 3264 2051
imp 3265 89
imp 3266 89
imp 252 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 1048 767
imp 3276 89
imp 3275 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3260 89
imp 3283 2274
imp 2268 3284
imp 3285 89
imp 3282 3286
imp 3287 89
imp 3288 89
imp 3261 3289
imp 3290 89
imp 3291 89
imp 3259 3292
imp 3293 89
imp 3260 1405
= 64 767
imp 3296 89
imp 2300 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3283 2310
imp 2268 3303
imp 3304 89
imp 3302 3305
imp 3306 89
imp 3307 89
imp 3295 3308
imp 3309 89
imp 3310 89
imp 2286 3311
imp 3312 89
imp 3313 2106
imp 3294 3314
all 3315
all 3316
+ 1239 1
= 3318 51
imp 3319 89
all 3320
imp 3321 89
imp 3322 1340
= 767 0
imp 3324 1340
v n15
* 5 3326
s 3327
+ 3328 1
= 3329 278
imp 3330 89
all 3331
imp 3332 89
+ 283 3327
= 132 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 271 3341
imp 1282 3342
all 3343
all 3344
imp 3345 1302
imp 3346 89
imp 3347 89
imp 252 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 1048 800
imp 3357 89
imp 3356 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
= 237 1239
imp 3364 89
all 3365
imp 3366 89
imp 3324 89
* 1239 1
= 3369 117
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3367 3375
imp 3376 89
imp 3363 3377
imp 3378 89
imp 3379 89
imp 3325 3380
imp 3381 89
imp 3382 89
imp 3323 3383
imp 3384 89
imp 3322 1405
imp 3324 1405
imp 1001 3342
all 3388
all 3389
imp 3390 1036
imp 3391 89
imp 3392 89
imp 252 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 64 800
imp 3402 89
imp 3401 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
= 3369 5
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3368 3413
imp 3367 3414
imp 3415 89
imp 3408 3416
imp 3417 89
imp 3418 89
imp 3387 3419
imp 3420 89
imp 3421 89
imp 3386 3422
imp 3423 89
imp 3424 1600
imp 3385 3425
all 3426
all 3427
all 3428
+ 1501 1
= 3430 51
imp 3431 89
all 3432
imp 3433 89
imp 3434 1340
v n16
* 5 3436
s 3437
+ 3438 1
= 3439 278
imp 3440 89
all 3441
imp 3442 89
+ 283 3437
= 132 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3443 3449
imp 3450 89
imp 271 3451
imp 1282 3452
all 3453
all 3454
imp 3455 1302
imp 3456 89
imp 3457 89
imp 252 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 1533
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
= 237 1501
imp 3472 89
all 3473
imp 3474 89
* 1501 1
= 3476 117
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 1543 3481
imp 3475 3482
imp 3483 89
imp 3471 3484
imp 3485 89
imp 3486 89
imp 1500 3487
imp 3488 89
imp 3489 89
imp 3435 3490
imp 3491 89
imp 3434 1405
imp 1001 3452
all 3494
all 3495
imp 3496 1036
imp 3497 89
imp 3498 89
imp 252 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 1578
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
= 3476 5
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 1543 3517
imp 3475 3518
imp 3519 89
imp 3512 3520
imp 3521 89
imp 3522 89
imp 1562 3523
imp 3524 89
imp 3525 89
imp 3493 3526
imp 3527 89
imp 3528 1600
imp 3492 3529
all 3530
all 3531
all 3532
all 3533
spec 1607 272 1810
spec 3534 132 3535
spec 3429 5 3536
spec 3317 1 3537
spec 2220 117 3538
spec 3258 17 3539
mp 1599 3540 1810
mp 1560 3541 1810
mp 3203 1810 3542
intro 3543
gen 3544
mp 1610 1810 3545
intro 3546
dne 3547
intro 3548
gen 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 1619 3202 3555
intro 3556
imp 1497 89
= 25 132
imp 3559 89
all 3560
imp 3561 89
= 8 272
imp 3563 89
all 3564
imp 3565 89
= 132 1
imp 3566 3567
imp 3004 3568
spec 219 117 1810
spec 3569 5 3570
= 59 589
imp 3572 89
all 3573
imp 3574 89
imp 1531 3575
all 3576
imp 3577 1319
imp 1319 3577
imp 3579 89
imp 3578 3580
imp 1576 1577
all 3582
imp 3219 2088
all 3584
= 59 596
imp 3586 89
all 3587
imp 3588 89
imp 2062 3589
all 3590
= 1334 117
imp 3592 89
all 3593
imp 3594 89
imp 3591 3595
imp 3595 3591
imp 3597 89
imp 3596 3598
imp 3599 89
imp 1921 3600
imp 3585 3601
imp 2070 3602
imp 1915 3603
imp 2194 2195
all 3605
= 174 1501
imp 3607 89
all 3608
imp 3609 89
imp 3610 2135
all 3611
all 3612
s 800
* 3614 5
s 3615
= 742 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 117
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 3613 3630
imp 3631 89
imp 3632 89
imp 252 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
= 59 767
imp 3642 89
all 3643
imp 3644 89
imp 3641 3645
all 3646
= 1493 17
imp 3648 89
all 3649
imp 3650 89
imp 3647 3651
imp 3651 3647
imp 3653 89
imp 3652 3654
imp 3655 89
imp 2206 3656
imp 3606 3657
imp 2161 3658
imp 2160 3659
all 3660
imp 2300 1270
all 3662
= 174 1876
imp 3664 89
all 3665
imp 3666 89
imp 3667 2245
all 3668
all 3669
s 1239
* 3671 5
s 3672
= 742 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 117
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 3670 3687
imp 3688 89
imp 3689 89
imp 252 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 574
all 3699
= 1870 17
imp 3701 89
all 3702
imp 3703 89
imp 3700 3704
imp 3704 3700
imp 3706 89
imp 3705 3707
imp 3708 89
imp 2310 3709
imp 3663 3710
imp 1224 3711
imp 2268 3712
all 3713
all 3714
imp 3401 1270
all 3716
imp 3356 574
all 3718
imp 3719 1319
imp 1319 3719
imp 3721 89
imp 3720 3722
imp 3723 89
imp 3413 3724
imp 3717 3725
imp 1224 3726
imp 3367 3727
all 3728
all 3729
all 3730
spec 1332 272 1810
spec 3731 117 3732
spec 3715 132 3733
spec 3661 5 3734
spec 3604 1 3735
= 1870 5
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
= 7 596
imp 3742 89
all 3743
imp 3744 89
imp 3741 3745
spec 636 272 1810
spec 3746 51 3747
mp 3558 3748 1810
mp 1542 3736 3749
mp 1543 3750 1810
imp 3219 2089
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 2097
imp 3757 89
imp 3758 89
imp 3205 3759
imp 3760 89
imp 3761 89
imp 3204 3762
imp 3763 89
imp 3764 3585
imp 2217 3606
all 3766
imp 2300 1408
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 1224 2310
imp 2268 3773
imp 3774 89
imp 3772 3775
imp 3776 89
imp 3777 89
imp 1407 3778
imp 3779 89
imp 3780 89
imp 2286 3781
imp 3782 89
imp 3783 3663
all 3784
all 3785
spec 1439 272 1810
spec 3786 132 3787
spec 3767 5 3788
spec 3765 1 3789
mp 1599 3790 1810
mp 3583 3751 3791
imp 3764 2096
imp 2217 2208
all 3794
imp 3783 3774
all 3796
all 3797
spec 1444 272 1810
spec 3798 132 3799
spec 3795 5 3800
spec 3793 1 3801
mp 1599 3802 1810
mp 1542 3803 3749
mp 1543 3804 1810
mp 1588 3792 3805
mp 3578 1810 1810
intro 3807
intro 3808
mp 3581 3806 3809
intro 3810
dne 3811
imp 3255 3591
imp 2194 3645
all 3814
imp 2217 3815
all 3816
imp 2300 574
all 3818
imp 3783 3819
all 3820
all 3821
spec 1451 272 1810
spec 3822 132 3823
spec 3817 117 3824
spec 3813 17 3825
mp 1560 3826 1810
mp 3577 3812 3827
mp 1319 3571 3828
imp 1576 3575
all 3830
imp 3831 3562
imp 3562 3831
imp 3833 89
imp 3832 3834
imp 1531 1532
all 3836
imp 2062 2088
all 3838
imp 3219 3589
all 3840
= 118 272
imp 3842 89
all 3843
imp 3844 89
imp 3841 3845
imp 3845 3841
imp 3847 89
imp 3846 3848
imp 3849 89
imp 1921 3850
imp 3839 3851
imp 2070 3852
imp 1915 3853
imp 2149 3645
all 3855
imp 3856 1319
imp 1319 3856
imp 3858 89
imp 3857 3859
imp 3860 89
imp 2206 3861
imp 3606 3862
imp 2161 3863
imp 2160 3864
all 3865
imp 3275 574
all 3867
imp 3868 3000
imp 3000 3868
imp 3870 89
imp 3869 3871
imp 3872 89
imp 2310 3873
imp 3663 3874
imp 1224 3875
imp 2268 3876
all 3877
all 3878
spec 3731 5 3732
spec 3879 132 3880
spec 3866 117 3881
spec 3854 17 3882
mp 1542 3883 3749
mp 1543 3884 1810
imp 3255 3839
spec 3767 117 3788
spec 3886 17 3887
mp 1560 3888 1810
mp 3837 3885 3889
imp 3255 2096
spec 3795 117 3800
spec 3891 17 3892
mp 1560 3893 1810
mp 1542 3894 3749
mp 1543 3895 1810
mp 1549 3890 3896
mp 3832 1810 1810
intro 3898
intro 3899
mp 3835 3897 3900
intro 3901
dne 3902
imp 3764 3841
spec 3817 5 3824
spec 3904 1 3905
mp 1599 3906 1810
mp 3831 3903 3907
mp 3562 3829 3908
mp 1600 1810 3909
intro 3910
imp 1576 1461
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 1471 1588
imp 1542 3917
imp 3918 89
imp 3916 3919
imp 3920 89
imp 3921 89
imp 1459 3922
imp 3923 89
imp 3924 89
imp 1561 3925
imp 3926 89
imp 1458 1223
imp 3219 1461
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 1471 1921
imp 1915 3934
imp 3935 89
imp 3933 3936
imp 3937 89
imp 3938 89
imp 3928 3939
imp 3940 89
imp 3941 89
imp 3204 3942
imp 3943 89
imp 3944 1223
imp 2194 1461
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 1471 2206
imp 2160 3951
imp 3952 89
imp 3950 3953
imp 3954 89
imp 3955 89
imp 1459 3956
imp 3957 89
imp 3958 89
imp 2179 3959
imp 3960 89
imp 3961 1405
all 3962
spec 1486 272 1810
spec 3963 5 3964
spec 3945 1 3965
imp 196 1223
= 1369 5
imp 3968 89
imp 3219 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 197 3231
imp 1915 3975
imp 3976 89
imp 3974 3977
imp 3978 89
imp 3979 89
imp 3967 3980
imp 3981 89
imp 3982 89
imp 3204 3983
imp 3984 89
subst 3985 132 0 1810 1810
mp 3927 3966 3986
subst 1612 5 0 3987 2924
imp 1458 1340
= 1048 0
imp 3990 89
imp 1531 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 1471 1549
imp 1542 3997
imp 3998 89
imp 3996 3999
imp 4000 89
imp 4001 89
imp 3989 4002
imp 4003 89
imp 4004 89
imp 1498 4005
imp 4006 89
imp 1458 1499
imp 2062 1461
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 3936
imp 4014 89
imp 4015 89
imp 4008 4016
imp 4017 89
imp 4018 89
imp 2025 4019
imp 4020 89
imp 4021 1499
spec 3963 117 3964
spec 4022 17 4023
imp 196 1499
= 3130 5
imp 4026 89
imp 2062 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 1916 132
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 197 4037
imp 1915 4038
imp 4039 89
imp 4032 4040
imp 4041 89
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4045 89
imp 2025 4046
imp 4047 89
subst 4048 132 0 1810 1810
mp 4007 4024 4049
subst 3567 0 5 3988 4050
mp 1600 1810 4051
intro 4052
mp 1543 3911 4053
intro 4054
dne 4055
mp 1600 1810 4056
intro 4057
imp 3764 3204
imp 2217 2179
all 4060
imp 3783 2286
all 4062
all 4063
spec 1491 272 1810
spec 4064 132 4065
spec 4061 5 4066
spec 4059 1 4067
mp 1599 4068 1810
mp 1497 4069 1810
subst 1612 5 0 4070 2924
imp 3255 2025
spec 4061 117 4066
spec 4072 17 4073
mp 1560 4074 1810
mp 1497 4075 1810
subst 3567 0 5 4071 4076
mp 1600 1810 4077
intro 4078
mp 3558 4058 4079
intro 4080
dne 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
gen 4087
gen 4088
gen 4089
mp 1608 3557 4090
intro 4091
mp 1404 1810 1810
intro 4093
mp 1425 1810 1810
intro 4095
intro 4096
mp 1427 1810 4097
intro 4098
dne 4099
mp 1425 4094 4100
intro 4101
mp 1413 1810 1810
intro 4103
intro 4104
mp 1427 1810 4105
intro 4106
dne 4107
mp 1413 4102 4108
intro 4109
mp 1428 1810 1810
intro 4111
intro 4112
mp 1430 1810 4113
intro 4114
dne 4115
mp 1428 4110 4116
intro 4117
mp 1407 1810 1810
intro 4119
intro 4120
mp 1430 1810 4121
intro 4122
dne 4123
mp 1407 4118 4124
intro 4125
mp 1431 1810 1810
intro 4127
intro 4128
mp 1433 1810 4129
intro 4130
dne 4131
mp 1431 4126 4132
intro 4133
mp 1406 1810 1810
intro 4135
intro 4136
mp 1433 1810 4137
intro 4138
dne 4139
mp 1406 4134 4140
intro 4141
mp 1434 4142 1810
intro 4143
intro 4144
gen 4145
gen 4146
gen 4147
gen 4148
mp 1492 4092 4149
intro 4150
mp 1458 1810 2336
intro 4152
mp 1474 1810 1810
intro 4154
intro 4155
mp 1476 1810 4156
intro 4157
dne 4158
mp 1474 4153 4159
intro 4160
mp 1466 1810 1810
intro 4162
intro 4163
mp 1476 1810 4164
intro 4165
dne 4166
mp 1466 4161 4167
intro 4168
mp 1477 1810 1810
intro 4170
intro 4171
mp 1479 1810 4172
intro 4173
dne 4174
mp 1477 4169 4175
intro 4176
mp 1459 1810 1810
intro 4178
intro 4179
mp 1479 1810 4180
intro 4181
dne 4182
mp 1459 4177 4183
intro 4184
mp 1480 1810 1810
intro 4186
intro 4187
mp 1482 1810 4188
intro 4189
dne 4190
mp 1480 4185 4191
intro 4192
mp 1457 1810 1810
intro 4194
intro 4195
mp 1482 1810 4196
intro 4197
dne 4198
mp 1457 4193 4199
intro 4200
mp 1483 4201 1810
intro 4202
gen 4203
gen 4204
gen 4205
mp 1487 4151 4206
intro 4207
spec 572 5 1810
imp 1368 1370
imp 1560 4210
imp 2062 3221
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 3234
imp 4217 89
imp 4218 89
imp 2027 4219
imp 4220 89
imp 4221 89
imp 2025 4222
imp 4223 89
imp 1531 1577
imp 4224 4225
all 4226
imp 2115 1223
imp 2117 1223
imp 1170 2135
all 4230
all 4231
imp 4232 1357
imp 4233 89
imp 4234 89
imp 252 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
= 1369 596
imp 4244 89
imp 4243 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
= 2162 17
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 2161 4255
imp 2160 4256
imp 4257 89
imp 4250 4258
imp 4259 89
imp 4260 89
imp 4229 4261
imp 4262 89
imp 4263 89
imp 4228 4264
imp 4265 89
imp 1906 2088
imp 4266 4267
all 4268
all 4269
imp 2227 1223
imp 1170 2245
all 4272
all 4273
imp 4274 1357
imp 4275 89
imp 4276 89
imp 252 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 1371
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 2269 17
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 1377 4295
imp 2268 4296
imp 4297 89
imp 4290 4298
imp 4299 89
imp 4300 89
imp 1341 4301
imp 4302 89
imp 4303 89
imp 4271 4304
imp 4305 89
imp 2194 1270
imp 4306 4307
all 4308
all 4309
all 4310
spec 1399 132 1810
spec 4311 117 4312
spec 4270 17 4313
spec 4227 5 4314
spec 4211 1 4315
mp 1393 4316 1810
mp 1214 4317 1810
mp 1270 4209 4318
intro 4319
intro 4320
gen 4321
intro 4322
gen 4323
gen 4324
gen 4325
gen 4326
mp 1452 4208 4327
intro 4328
mp 1417 1810 1810
mp 1224 4330 1810
intro 4331
mp 1425 4332 4100
intro 4333
mp 1413 4334 4108
intro 4335
mp 1428 4336 4116
intro 4337
mp 1407 4338 4124
intro 4339
mp 1431 4340 4132
intro 4341
mp 1406 4342 4140
intro 4343
mp 1434 4344 1810
intro 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 1445 4329 4352
intro 4353
intro 4318
gen 4355
intro 4356
gen 4357
gen 4358
gen 4359
gen 4360
mp 1440 4354 4361
intro 4362
* 5 17
= 4364 132
imp 1344 1189
imp 4366 89
imp 4367 89
imp 252 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
= 639 1288
imp 4377 89
all 4378
imp 4379 89
+ 1293 132
= 17 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 89
imp 1520 4389
imp 4390 89
imp 4391 89
imp 252 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 1531 109
imp 4400 4401
= 639 2037
imp 4403 89
all 4404
imp 4405 89
+ 2042 132
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4414 89
imp 2034 4415
imp 4416 89
imp 4417 89
imp 252 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 2062 109
imp 4426 4427
all 4428
imp 2183 1072
imp 4430 89
imp 4431 89
imp 252 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 2194 109
imp 4440 4441
all 4442
all 4443
spec 1088 272 1810
spec 4444 117 4445
spec 4429 1 4446
spec 4402 5 4447
mp 1368 4448 1810
mp 4376 4449 1810
subst 1532 1 5 4450 1810
intro 4451
mp 1370 1810 1810
intro 4453
intro 4454
mp 1372 1810 4455
intro 4456
dne 4457
mp 1370 4452 4458
intro 4459
mp 1368 1810 1810
intro 4461
intro 4462
mp 1372 1810 4463
intro 4464
dne 4465
mp 1368 4460 4466
intro 4467
mp 1373 4468 1810
mp 4365 1810 4469
intro 4470
gen 4471
mp 1375 1810 4472
intro 4473
dne 4474
intro 4475
mp 1384 1810 1810
intro 4477
intro 4478
mp 1386 1810 4479
intro 4480
dne 4481
mp 1384 4476 4482
intro 4483
mp 1376 1810 1810
intro 4485
intro 4486
mp 1386 1810 4487
intro 4488
dne 4489
mp 1376 4484 4490
intro 4491
mp 1387 1810 1810
intro 4493
intro 4494
mp 1389 1810 4495
intro 4496
dne 4497
mp 1387 4492 4498
intro 4499
mp 1341 1810 1810
intro 4501
intro 4502
mp 1389 1810 4503
intro 4504
dne 4505
mp 1341 4500 4506
intro 4507
mp 1390 1810 1810
intro 4509
intro 4510
mp 1392 1810 4511
intro 4512
dne 4513
mp 1390 4508 4514
intro 4515
mp 1339 1810 1810
intro 4517
intro 4518
mp 1392 1810 4519
intro 4520
dne 4521
mp 1339 4516 4522
intro 4523
mp 1393 4524 1810
intro 4525
intro 4526
gen 4527
gen 4528
gen 4529
gen 4530
gen 4531
mp 1400 4363 4532
intro 4533
imp 1269 89
all 4535
imp 760 1517
all 4537
all 4538
imp 4539 854
imp 4540 89
imp 4541 89
imp 252 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
spec 912 132 1810
spec 4553 5 4554
imp 2031 1517
all 4556
all 4557
imp 4558 2051
imp 4559 89
imp 4560 89
imp 252 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 760 1892
all 4572
all 4573
imp 4574 854
imp 4575 89
imp 4576 89
imp 252 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
spec 912 272 1810
spec 4588 132 4589
* 17 596
* 4591 1
= 4592 272
imp 4593 89
all 4594
imp 4595 89
* 17 117
= 4592 4597
imp 4598 89
all 4599
imp 4600 89
* 117 767
* 4602 1
= 4603 153
imp 4604 89
all 4605
imp 4606 89
imp 4607 2205
imp 1224 4608
* 151 1
= 4610 3011
imp 4611 89
all 4612
imp 4613 89
imp 4614 917
imp 1377 4615
all 4616
spec 1233 5 1810
spec 4617 589 4618
spec 4609 17 4619
= 272 1
spec 49 17 1810
subst 3990 0 5 2925 4622
= 1 4597
refl 4364
law 4625
subst 4624 4364 132 1810 4626
subst 4621 4364 0 4623 4627
mp 1499 1810 4628
intro 4629
mp 2623 4620 4630
= 4603 5
imp 4632 89
all 4633
imp 4634 89
subst 4635 132 4364 4627 1810
mp 4601 4631 4636
mp 2074 1810 4637
intro 4638
= 4592 5
imp 4640 89
all 4641
imp 4642 89
= 4603 17
imp 4644 89
all 4645
imp 4646 89
imp 917 4635
imp 4647 4648
* 132 800
* 4650 1
= 4651 17
imp 4652 89
all 4653
imp 4654 89
= 4651 5
imp 4656 89
all 4657
imp 4658 89
imp 917 4659
imp 4655 4660
all 4661
spec 925 927 1810
spec 4662 1 4663
spec 4649 132 4664
= 174 2035
imp 4666 89
all 4667
imp 4668 89
imp 4669 1517
all 4670
all 4671
s 4650
+ 4673 1
s 866
* 4675 5
s 4676
= 4674 4677
imp 4678 89
all 4679
imp 4680 89
* 1 4677
+ 4682 4650
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 89
imp 4672 4691
imp 4692 89
imp 4693 89
imp 252 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
= 639 589
imp 4703 89
all 4704
imp 4705 89
= 2420 596
imp 4707 89
all 4708
imp 4709 89
= 174 3614
imp 4711 89
all 4712
imp 4713 89
imp 4714 1892
all 4715
all 4716
* 272 1239
s 4718
+ 4719 1
s 1286
* 4721 5
s 4722
= 4720 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 4718
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4717 4737
imp 4738 89
imp 4739 89
imp 252 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 3610 1892
all 4749
all 4750
imp 4751 3630
imp 4752 89
imp 4753 89
imp 252 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 4635
imp 4748 4763
imp 4710 4764
+ 866 1
= 4766 767
imp 4767 89
all 4768
imp 4769 89
= 174 3671
imp 4771 89
all 4772
imp 4773 89
imp 4774 2135
all 4775
all 4776
s 2035
* 4778 5
s 4779
= 639 4780
imp 4781 89
all 4782
imp 4783 89
* 1 4780
+ 4785 132
= 17 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
imp 4793 89
imp 4777 4794
imp 4795 89
imp 4796 89
imp 252 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 3667 2135
all 4806
all 4807
imp 4808 3687
imp 4809 89
imp 4810 89
imp 252 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 917
imp 4805 4820
imp 4770 4821
all 4822
+ 1286 1
= 4824 117
imp 4825 89
all 4826
imp 4827 89
s 1501
= 174 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 2245
all 4834
all 4835
s 3614
* 4837 5
s 4838
= 639 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 132
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 89
imp 4836 4853
imp 4854 89
imp 4855 89
imp 252 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2300 917
imp 4864 4865
imp 4828 4866
all 4867
all 4868
imp 1170 3342
all 4870
all 4871
imp 4872 1189
imp 4873 89
imp 4874 89
imp 252 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 3401 917
imp 4883 4884
imp 137 4885
all 4886
all 4887
all 4888
spec 1221 589 1810
spec 4889 376 4890
spec 4869 272 4891
spec 4823 927 4892
spec 4765 1 4893
= 1493 132
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
spec 3746 117 3747
mp 4899 4900 1810
mp 4706 4894 4901
imp 1170 1517
all 4903
all 4904
imp 4905 1189
imp 4906 89
imp 4907 89
imp 252 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 1282 1892
all 4917
all 4918
imp 4919 1302
imp 4920 89
imp 4921 89
imp 252 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
* 117 1239
s 4931
+ 4932 1
= 4933 4723
imp 4934 89
all 4935
imp 4936 89
+ 4728 4931
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 4717 4946
imp 4947 89
imp 4948 89
imp 252 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4930 4957
imp 760 2135
all 4959
all 4960
imp 4961 854
imp 4962 89
imp 4963 89
imp 252 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 870 2135
all 4973
all 4974
* 117 1501
s 4976
+ 4977 1
= 4978 879
imp 4979 89
all 4980
imp 4981 89
+ 884 4976
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 4975 4991
imp 4992 89
imp 4993 89
imp 252 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4972 5002
all 5003
spec 907 589 1810
spec 5004 117 5005
spec 4958 5 5006
mp 4916 5007 1810
mp 4702 4902 5008
mp 4569 5009 1810
mp 4643 4665 5010
imp 4762 3575
spec 5012 1 1810
mp 4569 5013 1810
mp 445 5011 5014
mp 4596 4639 5015
intro 5016
imp 4930 1532
spec 5018 5 1810
mp 4916 5019 1810
mp 4365 5017 5020
mp 89 1810 5021
intro 5022
gen 5023
mp 4571 4590 5024
intro 5025
dne 5026
mp 89 1810 5027
intro 5028
gen 5029
mp 4536 4555 5030
intro 5031
dne 5032
intro 5033
dne 5034
intro 5035
mp 1320 1810 5036
imp 4905 1357
imp 5038 89
imp 5039 89
imp 252 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
spec 4588 17 4589
= 70 272
imp 5052 89
all 5053
imp 5054 89
= 1418 17
imp 5056 89
all 5057
imp 5058 89
imp 917 1422
imp 5059 5060
all 5061
spec 925 5 1810
spec 5062 1 5063
spec 923 132 5064
imp 4558 4415
imp 5066 89
imp 5067 89
imp 252 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
= 1870 272
imp 5077 89
all 5078
imp 5079 89
= 2420 3616
imp 5081 89
all 5082
imp 5083 89
+ 3621 272
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 4751 5093
imp 5094 89
imp 5095 89
imp 252 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 4930 921
imp 5104 5105
imp 5080 5106
= 2111 589
imp 5108 89
all 5109
imp 5110 89
= 639 3673
imp 5112 89
all 5113
imp 5114 89
+ 3678 132
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 4808 5124
imp 5125 89
imp 5126 89
imp 252 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 2031 2135
all 5136
all 5137
imp 5138 2051
imp 5139 89
imp 5140 89
imp 252 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 917
imp 5135 5150
imp 5111 5151
all 5152
= 2223 117
imp 5154 89
all 5155
imp 5156 89
= 174 2119
imp 5158 89
all 5159
imp 5160 89
imp 5161 2245
all 5162
all 5163
* 4829 5
s 5165
= 639 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 132
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 5179 89
imp 5164 5180
imp 5181 89
imp 5182 89
imp 252 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 4865
imp 5157 5192
all 5193
all 5194
spec 4889 272 4890
spec 5195 117 5196
spec 5153 5 5197
spec 5107 1 5198
mp 4898 5199 1810
mp 5076 5200 1810
mp 5048 5201 1810
mp 917 5065 5202
spec 443 17 1810
spec 5018 1 1810
mp 5048 5205 1810
mp 1370 5204 5206
intro 5207
mp 445 5203 5208
mp 5055 1810 5209
intro 5210
gen 5211
mp 5050 5051 5212
intro 5213
dne 5214
intro 5215
gen 5216
intro 5217
mp 1321 5037 5218
intro 5219
intro 5220
intro 5221
intro 5222
intro 5223
gen 5224
gen 5225
gen 5226
gen 5227
gen 5228
mp 1333 4534 5229
intro 5230
spec 333 1 1810
= 132 198
imp 5233 89
all 5234
spec 203 117 1810
mp 1377 5236 1810
= 153 17
* 153 198
= 5239 225
* 151 198
* 117 198
= 5241 5242
= 151 117
imp 5243 5244
* 1128 198
= 5246 226
= 1128 5
imp 5247 5248
all 5249
spec 234 153 1810
spec 5250 17 5251
spec 5245 1 5252
= 4610 331
* 151 272
= 5255 1
* 132 117
* 5257 5
* 17 132
* 272 132
* 5260 17
= 5261 1
= 1273 3153
spec 66 132 1810
spec 5263 17 5264
subst 5262 151 5259 5265 1810
* 5 2545
= 1 5261
* 2545 5
* 132 272
* 5270 17
= 5271 1
* 5 132
* 117 5273
* 17 272
* 132 5275
= 5276 1
* 5 117
* 5278 132
* 5259 1
* 17 1418
= 5280 5281
* 153 1
* 117 59
= 5283 5284
all 5285
spec 86 5 1810
spec 5286 117 5287
spec 5282 132 5288
* 153 132
= 5255 3153
= 1418 3130
spec 66 117 1810
spec 5292 5 5293
refl 5290
law 5295
subst 5291 153 5278 5294 5296
= 1 5255
* 132 70
= 4610 5299
* 272 5
* 5301 1
* 272 59
= 5302 5303
all 5304
spec 86 117 1810
spec 5305 5 5306
spec 5300 132 5307
subst 5298 5290 5274 5308 5296
subst 5277 5290 5279 5297 5309
subst 5277 5279 5267 5289 5310
* 117 3011
* 272 17
* 132 5313
= 5314 1418
spec 5263 5 5264
refl 5312
law 5317
subst 5315 3011 5273 5316 5318
* 5270 1
* 132 1273
= 5320 5321
spec 5305 132 5306
spec 5322 5 5323
subst 5272 5312 5274 5319 5324
subst 5272 5274 5267 5311 5325
= 5261 1369
spec 5263 117 5264
refl 5258
law 5329
subst 5327 5257 2545 5328 5330
subst 5262 5269 5267 5326 5331
subst 5268 5258 5267 5332 5330
subst 5256 5279 5267 5289 5297
subst 5256 5267 5258 5333 5334
subst 5256 5258 5259 5266 5335
subst 5254 132 198 1810 5336
mp 5240 5253 5337
mp 5238 1810 5338
intro 5339
gen 5340
mp 5235 5237 5341
intro 5342
dne 5343
mp 914 5232 5344
intro 5345
mp 335 1810 5346
intro 5347
gen 5348
mp 1228 1810 5349
intro 5350
dne 5351
intro 5352
intro 5353
gen 5354
gen 5355
gen 5356
mp 1234 5231 5357
intro 5358
spec 4588 1 4589
= 2420 1288
imp 5361 89
all 5362
imp 5363 89
+ 1293 272
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 1520 5373
imp 5374 89
imp 5375 89
imp 252 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
* 589 117
s 5385
+ 5386 1
= 5387 1288
imp 5388 89
all 5389
imp 5390 89
+ 1293 5385
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 89
imp 1520 5400
imp 5401 89
imp 5402 89
imp 252 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
* 596 132
s 5412
+ 5413 1
= 5414 2037
imp 5415 89
all 5416
imp 5417 89
+ 2042 5412
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 89
imp 2034 5427
imp 5428 89
imp 5429 89
imp 252 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 3011 1
imp 2062 5439
imp 5438 5440
= 639 3616
imp 5442 89
all 5443
imp 5444 89
+ 3621 132
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
imp 5453 89
imp 3613 5454
imp 5455 89
imp 5456 89
imp 252 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 3641 109
imp 5465 5466
all 5467
imp 2289 1072
imp 5469 89
imp 5470 89
imp 252 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 2300 109
imp 5479 5480
all 5481
all 5482
spec 1088 589 1810
spec 5483 132 5484
spec 5468 331 5485
spec 5441 17 5486
imp 588 1892
all 5488
all 5489
* 376 5
s 5491
= 5414 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 5412
= 17 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5505 89
imp 5490 5506
imp 5507 89
imp 5508 89
imp 252 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
+ 1501 596
= 174 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 1892
all 5523
all 5524
* 596 117
s 5526
+ 5527 1
+ 800 272
s 5529
* 5530 5
s 5531
= 5528 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 5526
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
imp 5545 89
imp 5525 5546
imp 5547 89
imp 5548 89
imp 252 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 1906 5557
+ 1876 589
= 174 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 2135
all 5564
all 5565
* 767 117
s 5567
+ 5568 1
+ 1239 132
s 5570
* 5571 5
s 5572
= 5569 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 5567
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5586 89
imp 5566 5587
imp 5588 89
imp 5589 89
imp 252 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 4972 5598
all 5599
= 4766 2037
imp 5601 89
all 5602
imp 5603 89
+ 2042 589
= 17 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
imp 5612 89
imp 4558 5613
imp 5614 89
imp 5615 89
imp 252 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 760 2245
all 5625
all 5626
imp 5627 854
imp 5628 89
imp 5629 89
imp 252 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
+ 2119 589
= 174 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 2245
all 5644
all 5645
+ 1501 132
s 5647
* 5648 5
s 5649
= 1130 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 1128
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5646 5664
imp 5665 89
imp 5666 89
imp 252 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5638 5675
all 5676
all 5677
imp 4762 5678
imp 760 3342
all 5680
all 5681
imp 5682 854
imp 5683 89
imp 5684 89
imp 252 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 1124 3342
all 5694
all 5695
imp 5696 1148
imp 5697 89
imp 5698 89
imp 252 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5693 5707
all 5708
all 5709
imp 4972 5710
all 5711
spec 1165 589 1810
spec 5712 272 5713
spec 5679 117 5714
mp 5624 5715 1810
spec 5600 5 5716
spec 5558 1 5717
mp 4550 5718 1810
subst 5517 552 132 1810 5719
mp 5411 5487 5720
mp 5384 5721 1810
= 331 331
= 1418 3011
imp 5724 89
spec 5725 1 1810
refl 331
law 5727
mp 5723 5726 5728
intro 5729
subst 1277 331 17 5722 5730
mp 1981 1810 5731
intro 5732
gen 5733
mp 4552 5360 5734
intro 5735
dne 5736
mp 335 1810 5737
intro 5738
gen 5739
mp 136 1810 5740
intro 5741
dne 5742
intro 5743
intro 5744
intro 5745
gen 5746
gen 5747
gen 5748
gen 5749
gen 5750
mp 1222 5359 5751
intro 5752
+ 767 866
= 174 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 1105
all 5759
all 5760
+ 589 638
s 5762
* 5763 5
s 5764
= 1130 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 1128
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
imp 5761 5779
imp 5780 89
imp 5781 89
imp 252 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 3152 5790
all 5791
imp 1161 5792
all 5793
imp 2342 958
imp 5795 89
imp 5796 89
imp 252 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 596 0
= 174 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 1017
all 5811
all 5812
s 5257
+ 5814 1
+ 272 0
s 5816
* 5817 5
s 5818
= 5815 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 5257
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
imp 5832 89
imp 5813 5833
imp 5834 89
imp 5835 89
imp 252 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5805 5844
all 5845
ind 1161
+ 767 0
= 174 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 1105
all 5853
all 5854
+ 589 0
s 5856
* 5857 5
s 5858
= 742 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 117
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 89
imp 5855 5873
imp 5874 89
imp 5875 89
imp 252 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
= 1 69
= 70 17
imp 1970 970
spec 972 117 1810
spec 5887 1 5888
mp 5805 5889 1810
subst 2841 1 51 5890 2843
spec 53 5 1810
subst 5886 51 1 5891 5892
refl 59
law 5894
subst 5885 59 5 5893 5895
imp 588 1105
all 5897
all 5898
= 2420 5492
imp 5900 89
all 5901
imp 5902 89
+ 5497 272
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 5899 5912
imp 5913 89
imp 5914 89
imp 252 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
+ 17 0
+ 117 0
= 1 5925
add0 17
law 5927
refl 5924
law 5929
subst 5926 5924 17 5928 5930
subst 5923 17 5924 5931 1810
subst 5884 5 59 5896 5932
intro 5933
gen 5934
mp 5846 5847 5935
imp 3098 1255
all 5937
all 5938
imp 5939 3118
imp 5940 89
imp 5941 89
imp 252 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
* 1 589
= 5 5951
imp 5952 89
imp 5048 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5950 5958
imp 870 1517
all 5960
all 5961
imp 5962 986
imp 5963 89
imp 5964 89
imp 252 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
* 1 596
= 5 5974
imp 5975 89
imp 1906 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5973 5981
all 5982
spec 1058 132 1810
spec 5983 5 5984
spec 5959 1 5985
mp 3152 5986 1810
+ 800 1286
= 174 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 1255
all 5993
all 5994
* 589 132
s 5996
+ 5997 1
+ 596 640
s 5999
* 6000 5
s 6001
= 5998 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 5996
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 89
imp 5995 6016
imp 6017 89
imp 6018 89
imp 252 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
+ 1239 2035
= 174 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 1517
all 6033
all 6034
s 5754
* 6036 5
s 6037
= 742 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 117
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6035 6052
imp 6053 89
imp 6054 89
imp 252 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
* 331 272
* 3011 589
= 6065 1
* 117 3153
* 132 927
= 6068 1418
subst 1612 5 3153 1810 2924
refl 6067
law 6071
subst 6069 3153 5 6070 6072
* 1 874
= 1 6068
= 6068 1
* 1048 272
* 5273 1
* 5 1418
= 6078 6079
spec 86 1 1810
spec 85 117 6081
spec 6080 272 6082
= 6065 5951
spec 5292 1 5293
refl 6064
law 6086
subst 6084 331 1048 6085 6087
= 1 6065
* 3011 1
* 132 59
= 6090 6091
spec 5305 1 5306
spec 6092 272 6093
subst 6089 6064 6067 6094 6087
subst 6076 6064 6077 6088 6095
subst 6076 6077 6074 6083 6096
subst 6075 6067 6074 6097 6072
subst 6066 6077 6074 6083 6088
subst 6066 6074 6067 6098 6099
subst 6066 6067 153 6073 6100
imp 588 1517
all 6102
all 6103
* 5412 800
s 6105
+ 6106 1
= 6107 5492
imp 6108 89
all 6109
imp 6110 89
+ 5497 6105
= 17 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6111 6117
imp 6118 89
imp 6119 89
imp 6104 6120
imp 6121 89
imp 6122 89
imp 252 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
s 138
+ 132 173
+ 272 117
s 6134
= 6135 1
+ 17 132
+ 51 6137
+ 272 376
= 1 6139
= 6139 1
+ 51 17
+ 132 6142
+ 51 117
+ 272 6144
= 6145 1
+ 51 138
+ 51 6134
= 6148 309
+ 1 272
= 1334 6150
spec 15 132 1810
spec 6151 17 6152
refl 6147
law 6154
subst 6149 138 6137 6153 6155
+ 272 309
+ 51 1334
= 6157 6158
+ 589 8
+ 5 1493
= 6160 6161
all 6162
spec 34 132 1810
spec 6163 51 6164
spec 6159 17 6165
subst 6146 6147 6138 6156 6166
= 6139 1334
= 376 1
+ 17 51
+ 1 117
= 118 6171
spec 15 17 1810
spec 6172 51 6173
+ 117 51
= 1 6175
= 6175 1
s 5924
s 5925
= 6179 198
refl 6178
law 6181
subst 6180 5924 17 5928 6182
addS 17 0
law 6184
subst 6177 6178 173 6183 6185
refl 6170
law 6187
subst 6176 6170 173 6186 6188
subst 6169 6170 6142 6174 6189
refl 6133
law 6191
subst 6168 173 6142 6190 6192
subst 6141 6143 6138 6167 6193
subst 6140 6133 6138 6194 6192
+ 6137 51
+ 117 272
+ 6197 51
= 6198 1
+ 51 132
+ 17 6200
+ 117 309
+ 51 118
= 6202 6203
+ 132 8
+ 5 133
= 6205 6206
all 6207
spec 34 17 1810
spec 6208 51 6209
spec 6204 132 6210
+ 132 51
+ 17 6212
+ 272 51
+ 117 6214
= 6215 118
spec 6151 51 6152
refl 6213
law 6218
subst 6216 6212 6200 6217 6219
+ 6197 1
+ 117 1334
= 6221 6222
+ 132 5
+ 6224 1
= 6225 6205
all 6226
spec 23 17 1810
spec 6227 132 6228
spec 6223 51 6229
subst 6199 6213 6201 6220 6230
subst 6199 6201 6138 6211 6231
s 6137
= 1 6198
+ 6137 0
s 6235
+ 6197 0
s 6237
= 6238 198
add0 6137
law 6240
refl 6236
law 6242
subst 6239 6235 6137 6241 6243
addS 6137 0
law 6245
subst 6199 6236 6233 6244 6246
refl 6196
law 6248
subst 6234 6196 6233 6247 6249
= 6135 198
refl 6132
law 6252
subst 6251 138 6137 6153 6253
subst 6136 6233 6196 6250 6254
subst 6136 6196 6138 6232 6255
subst 6136 6138 6133 6195 6256
+ 800 596
= 174 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 1255
all 6263
all 6264
+ 596 272
s 6266
* 6267 5
s 6268
= 5387 6269
imp 6270 89
all 6271
imp 6272 89
* 1 6269
+ 6274 5385
= 17 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
imp 6282 89
imp 6265 6283
imp 6284 89
imp 6285 89
imp 252 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
+ 1239 767
= 174 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 1517
all 6300
all 6301
s 1120
* 6303 5
s 6304
= 742 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 117
= 17 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 6302 6319
imp 6320 89
imp 6321 89
imp 252 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
s 6295
= 174 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 1517
all 6336
all 6337
* 117 800
s 6339
+ 6340 1
s 6303
* 6342 5
s 6343
= 6341 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 6339
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 89
imp 6338 6358
imp 6359 89
imp 6360 89
imp 252 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6330 6369
imp 870 1892
all 6371
all 6372
= 4933 879
imp 6374 89
all 6375
imp 6376 89
+ 884 4931
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6385 89
imp 6373 6386
imp 6387 89
imp 6388 89
imp 252 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 4585 6397
all 6398
spec 907 272 1810
spec 6399 138 6400
spec 6370 331 6401
= 5528 6305
imp 6403 89
all 6404
imp 6405 89
+ 6310 5526
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6406 6412
imp 6413 89
imp 6414 89
imp 6302 6415
imp 6416 89
imp 6417 89
imp 252 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 5048 6426
spec 6427 1 1810
mp 1269 6428 1810
mp 6294 6402 6429
subst 6131 6132 6133 6257 6430
subst 6063 6064 153 6101 6431
intro 6432
mp 3154 1810 1810
intro 6434
intro 6435
mp 3156 1810 6436
intro 6437
dne 6438
mp 3154 6433 6439
intro 6440
mp 1269 1810 1810
intro 6442
intro 6443
mp 3156 1810 6444
intro 6445
dne 6446
mp 1269 6441 6447
intro 6448
mp 3157 6449 1810
mp 6027 1810 6450
intro 6451
gen 6452
mp 3159 5987 6453
intro 6454
dne 6455
intro 6456
gen 6457
intro 6458
gen 6459
mp 5794 5936 6460
intro 6461
gen 6462
gen 6463
gen 6464
mp 1166 5753 6465
intro 6466
= 639 3104
imp 6468 89
all 6469
imp 6470 89
+ 3109 132
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 3101 6480
imp 6481 89
imp 6482 89
imp 252 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 3129 109
imp 6491 6492
all 6493
all 6494
imp 1087 6495
all 6496
= 639 239
imp 6498 89
all 6499
imp 6500 89
+ 244 132
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6501 6507
imp 6508 89
imp 6509 89
imp 3073 6510
imp 6511 89
imp 6512 89
imp 252 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 3084 109
imp 6521 6522
all 6523
all 6524
ind 1087
imp 5805 970
spec 972 17 1810
spec 6527 1 6528
mp 3084 6529 1810
subst 2841 1 51 6530 2843
spec 6527 5 6528
mp 6521 6532 1810
subst 2904 51 1 6531 6533
intro 6534
intro 6535
gen 6536
gen 6537
mp 6525 6526 6538
= 17 3130
imp 6540 89
imp 2615 6541
imp 6542 89
imp 6543 89
all 6544
imp 4669 1105
all 6546
all 6547
= 742 4677
imp 6549 89
all 6550
imp 6551 89
+ 4682 117
= 17 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 89
imp 6548 6561
imp 6562 89
imp 6563 89
imp 252 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 1313 3155
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6572 6577
imp 870 1255
all 6579
all 6580
imp 6581 986
imp 6582 89
imp 6583 89
imp 252 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 1576 5953
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6592 6597
all 6598
spec 1058 117 1810
spec 6599 17 6600
spec 6578 5 6601
mp 6491 6602 1810
= 17 3153
imp 6604 89
imp 1313 6605
imp 6606 89
imp 6607 89
all 6608
= 639 4677
imp 6610 89
all 6611
imp 6612 89
+ 4682 132
= 17 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6621 89
imp 6548 6622
imp 6623 89
imp 6624 89
imp 252 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 4714 1255
all 6634
all 6635
= 742 4723
imp 6637 89
all 6638
imp 6639 89
+ 4728 117
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 6636 6649
imp 6650 89
imp 6651 89
imp 252 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 4569 5953
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6660 6665
spec 5983 117 5984
spec 6666 5 6667
mp 6633 6668 1810
= 117 17
* 17 589
= 6671 1
mp 6604 1810 1810
intro 6673
intro 6674
mp 6606 1810 6675
intro 6676
dne 6677
subst 2601 17 3153 6678 2872
= 6671 5951
imp 1285 4389
imp 6681 89
imp 6682 89
imp 252 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
= 2420 2037
imp 6692 89
all 6693
imp 6694 89
+ 2042 272
= 17 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6695 6701
imp 6702 89
imp 6703 89
imp 4558 6704
imp 6705 89
imp 6706 89
imp 252 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 4569 2904
imp 6715 6716
imp 4751 5454
imp 6718 89
imp 6719 89
imp 252 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 4762 109
imp 6728 6729
all 6730
spec 6731 5 1810
spec 6717 1 6732
= 117 273
imp 6734 89
imp 6691 6735
mp 6691 1810 1810
intro 6737
intro 6738
mp 6736 1810 6739
intro 6740
dne 6741
mp 6691 6733 6742
mp 1313 1810 1810
intro 6744
intro 6745
mp 6606 1810 6746
intro 6747
dne 6748
mp 1313 6743 6749
refl 273
law 6751
subst 6680 5 1 6750 6752
subst 6672 3153 17 6679 6753
mp 6734 1810 1810
intro 6755
intro 6756
mp 6736 1810 6757
intro 6758
dne 6759
subst 3567 273 17 6754 6760
mp 6670 1810 6761
intro 6762
gen 6763
mp 6609 6669 6764
intro 6765
dne 6766
mp 37 1810 6767
intro 6768
gen 6769
mp 6545 6603 6770
intro 6771
dne 6772
intro 6773
intro 6774
gen 6775
gen 6776
intro 6777
gen 6778
mp 6497 6539 6779
gen 6780
mp 1089 6467 6781
intro 6782
imp 6545 89
= 117 3153
imp 6785 89
imp 1313 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
* 640 17
s 6792
= 7 6793
imp 6794 89
all 6795
imp 6796 89
* 1 6793
+ 6798 5
= 117 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6797 6804
imp 6805 89
imp 6806 89
all 6807
= 272 264
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 262 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
all 6818
spec 413 5 1810
spec 6819 1 6820
spec 411 117 6821
= 132 5951
imp 6823 89
imp 4569 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
spec 6827 1 1810
= 132 245
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 243 6835
imp 6836 89
= 589 264
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 262 6842
imp 6843 89
= 589 1097
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 1096 6849
imp 6850 89
imp 6844 6851
imp 1170 6852
all 6853
all 6854
= 174 1175
imp 6856 89
all 6857
imp 6858 89
+ 1180 17
= 132 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6859 6865
imp 6866 89
imp 6867 89
imp 6855 6868
imp 6869 89
imp 6870 89
imp 6837 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
spec 1311 17 1810
s 2354
= 237 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 51
= 117 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
* 276 132
s 6892
= 1004 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 1002
= 272 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
imp 824 6906
imp 1001 6907
all 6908
all 6909
imp 6910 6807
imp 6911 89
imp 6912 89
imp 6891 6913
imp 6914 89
spec 6874 5 1810
mp 6891 1810 1810
= 742 2035
imp 6918 89
all 6919
imp 6920 89
= 7 461
imp 6922 89
all 6923
imp 6924 89
* 1 461
+ 6926 5
= 589 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
s 376
* 6935 272
s 6936
= 1092 6937
imp 6938 89
all 6939
imp 6940 89
* 1 6937
+ 6942 1090
= 589 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6941 6948
imp 6949 89
imp 6934 6950
imp 6921 6951
* 276 589
s 6953
= 1242 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 1240
= 596 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 605 6967
imp 4714 6968
all 6969
spec 6970 5 1810
spec 6952 1 6971
= 1870 1286
imp 6973 89
all 6974
imp 6975 89
= 742 767
imp 6977 89
all 6978
imp 6979 89
= 2111 5
imp 6981 89
all 6982
imp 6983 89
= 742 5
imp 6985 89
all 6986
imp 6987 89
imp 6984 6988
imp 6980 6989
= 639 17
imp 6991 89
all 6992
imp 6993 89
= 639 5
imp 6995 89
all 6996
imp 6997 89
imp 113 6998
imp 6994 6999
all 7000
spec 130 6 1810
spec 7001 589 7002
spec 6990 866 7003
mp 1001 7004 1810
spec 107 589 1810
mp 6976 7005 7006
mp 3098 6972 7007
mp 824 7008 1810
intro 7009
intro 7010
gen 7011
gen 7012
mp 6910 1810 7013
mp 6806 7014 1810
intro 7015
mp 6912 6917 7016
intro 7017
mp 6915 6916 7018
intro 7019
mp 6876 6877 7020
intro 7021
mp 1313 1810 7022
* 3102 17
s 7024
= 929 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 927
= 117 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
= 639 7025
imp 7039 89
all 7040
imp 7041 89
+ 7030 132
= 117 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7042 7048
imp 7049 89
* 4675 117
s 7051
= 2420 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 272
= 132 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
= 7 7052
imp 7066 89
all 7067
imp 7068 89
+ 7057 5
= 132 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7069 7075
imp 7076 89
imp 7077 3567
imp 7065 7078
* 4721 132
s 7080
= 174 7081
imp 7082 89
all 7083
imp 7084 89
* 1 7081
+ 7086 17
= 272 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7085 7092
imp 7093 89
= 7 7081
imp 7095 89
all 7096
imp 7097 89
+ 7086 5
= 272 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 109
imp 7094 7107
all 7108
= 174 461
imp 7110 89
all 7111
imp 7112 89
+ 6926 17
= 589 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 6934 109
imp 7121 7122
all 7123
all 7124
= 596 539
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 537 7130
imp 7131 89
= 596 694
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 693 7137
imp 7138 89
imp 7139 109
imp 7132 7140
all 7141
all 7142
all 7143
spec 707 17 1810
spec 7144 5 7145
spec 7125 638 7146
spec 7109 117 7147
spec 7079 3153 7148
mp 7050 7149 1810
= 2420 640
imp 7151 89
all 7152
imp 7153 89
= 4766 866
imp 7155 89
all 7156
imp 7157 89
* 866 117
s 7159
= 7 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 5
= 132 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
= 837 7052
imp 7174 89
all 7175
imp 7176 89
+ 7057 835
= 132 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7173 7185
imp 7158 7186
imp 3098 6907
all 7188
spec 7189 132 1810
spec 7187 1 7190
spec 97 638 1810
mp 7154 7191 7192
mp 6806 7193 1810
mp 7038 7150 7194
mp 6785 7023 7195
intro 7196
mp 6788 6830 7197
intro 7198
mp 6829 1810 7199
intro 7200
gen 7201
mp 6808 6822 7202
intro 7203
dne 7204
intro 7205
mp 985 1810 1810
intro 7207
intro 7208
mp 987 1810 7209
intro 7210
dne 7211
mp 985 7206 7212
intro 7213
mp 873 1810 1810
intro 7215
intro 7216
mp 987 1810 7217
intro 7218
dne 7219
mp 873 7214 7220
intro 7221
mp 988 1810 1810
intro 7223
intro 7224
mp 990 1810 7225
intro 7226
dne 7227
mp 988 7222 7228
intro 7229
mp 252 1810 1810
intro 7231
intro 7232
mp 990 1810 7233
intro 7234
dne 7235
mp 252 7230 7236
intro 7237
mp 991 7238 1810
mp 6791 1810 7239
intro 7240
gen 7241
mp 993 1810 7242
intro 7243
dne 7244
mp 6784 1810 7245
intro 7246
gen 7247
mp 996 1810 7248
intro 7249
dne 7250
intro 7251
gen 7252
gen 7253
gen 7254
mp 1059 6783 7255
intro 7256
= 5 51
= 639 6878
imp 7259 89
all 7260
imp 7261 89
+ 6883 132
= 117 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
= 7 6878
imp 7271 89
all 7272
imp 7273 89
+ 6883 5
= 117 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
= 117 1
imp 7282 7283
imp 7270 7284
* 51 117
s 7286
= 174 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 17
= 132 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 7 7287
imp 7301 89
all 7302
imp 7303 89
+ 7292 5
= 132 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
imp 7312 109
imp 7300 7313
all 7314
= 589 539
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 537 7320
imp 7321 89
= 589 694
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 693 7327
imp 7328 89
imp 7329 109
imp 7322 7330
all 7331
all 7332
all 7333
spec 707 5 1810
spec 7334 1 7335
spec 705 0 7336
spec 7315 17 7337
spec 7285 51 7338
mp 957 7339 1810
mp 252 7340 1810
intro 7341
mp 957 1810 1810
intro 7343
intro 7344
mp 959 1810 7345
intro 7346
dne 7347
mp 957 7342 7348
intro 7349
mp 945 1810 1810
intro 7351
intro 7352
mp 959 1810 7353
intro 7354
dne 7355
mp 945 7350 7356
intro 7357
mp 960 1810 1810
intro 7359
intro 7360
mp 962 1810 7361
intro 7362
dne 7363
mp 960 7358 7364
intro 7365
mp 962 1810 7233
intro 7367
dne 7368
mp 252 7366 7369
intro 7370
mp 963 7371 1810
mp 2863 1810 7372
intro 7373
gen 7374
mp 965 1810 7375
intro 7376
dne 7377
mp 7258 1810 7378
intro 7379
gen 7380
mp 968 1810 7381
intro 7382
dne 7383
intro 7384
gen 7385
gen 7386
mp 973 7257 7387
intro 7388
= 1273 117
imp 7390 89
all 7391
imp 7392 89
= 6091 17
spec 7391 59 1810
* 272 69
= 7396 1
* 5313 5
= 7398 1
= 7398 64
refl 6090
law 7401
subst 7400 3011 117 1810 7402
subst 7399 331 17 1810 7403
= 1 7398
* 5313 1
* 272 70
= 7406 7407
* 589 5
* 7409 1
* 589 59
= 7410 7411
all 7412
spec 86 132 1810
spec 7413 5 7414
spec 7408 1 7415
subst 7405 6090 6091 7416 7402
subst 7397 6090 17 7404 7417
mp 7394 7395 7418
intro 7419
mp 7393 1810 7420
intro 7421
gen 7422
mp 334 1810 7423
intro 7424
dne 7425
mp 5059 1810 7426
intro 7427
gen 7428
mp 334 1810 7429
intro 7430
dne 7431
intro 7432
intro 7433
gen 7434
gen 7435
gen 7436
mp 926 7389 7437
intro 7438
imp 997 89
all 7440
imp 7441 89
imp 911 7442
all 7443
imp 969 89
all 7445
imp 7446 89
ind 911
spec 7445 51 1810
mp 307 7449 2576
intro 7450
mp 7447 7448 7451
imp 3129 89
all 7453
imp 7454 89
spec 7453 1369 1810
* 117 589
s 7457
+ 7458 1
= 7459 3104
imp 7460 89
all 7461
imp 7462 89
+ 3109 7457
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 3101 7472
imp 7473 89
imp 7474 89
imp 252 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 1047 7483
* 117 596
s 7485
+ 7486 1
= 7487 879
imp 7488 89
all 7489
imp 7490 89
+ 884 7485
= 17 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7491 7497
imp 7498 89
imp 7499 89
imp 3141 7500
imp 7501 89
imp 7502 89
imp 252 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 1119 7511
all 7512
spec 907 17 1810
spec 7513 5 7514
spec 7484 1 7515
mp 865 7516 1810
mp 904 7456 7517
intro 7518
mp 7455 1810 7519
intro 7520
gen 7521
mp 910 1810 7522
intro 7523
dne 7524
intro 7525
gen 7526
mp 7444 7452 7527
gen 7528
mp 913 7439 7529
intro 7530
* 132 589
s 7532
+ 7533 1
= 7534 3104
imp 7535 89
all 7536
imp 7537 89
+ 3109 7532
= 17 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 7546 89
imp 3101 7547
imp 7548 89
imp 7549 89
imp 252 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
* 272 596
s 7559
+ 7560 1
= 7561 4677
imp 7562 89
all 7563
imp 7564 89
+ 4682 7559
= 17 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 89
imp 6548 7574
imp 7575 89
imp 7576 89
imp 252 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
= 7 458
imp 7586 89
all 7587
imp 7588 89
* 1 458
+ 7590 5
= 589 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
imp 7598 271
imp 4669 7599
all 7600
all 7601
imp 7602 89
imp 7573 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 605 271
imp 4714 7611
all 7612
all 7613
imp 7614 89
imp 6648 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
= 800 769
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 766 7628
imp 7629 89
imp 7630 271
imp 760 7631
all 7632
all 7633
imp 7634 89
imp 756 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
all 7643
all 7644
spec 792 5 1810
spec 7645 1 7646
spec 790 376 7647
spec 7623 5259 7648
* 589 767
s 7650
+ 7651 1
= 7652 4723
imp 7653 89
all 7654
imp 7655 89
+ 4728 7650
= 17 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7656 7662
imp 7663 89
imp 7664 89
imp 6636 7665
imp 7666 89
imp 7667 89
imp 252 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 4774 1517
all 7677
all 7678
* 596 800
s 7680
+ 7681 1
= 7682 4780
imp 7683 89
all 7684
imp 7685 89
+ 4785 7680
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 7679 7695
imp 7696 89
imp 7697 89
imp 252 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
= 117 245
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 243 7711
imp 7712 89
= 272 1247
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 1246 7718
imp 7719 89
imp 6815 7720
imp 4714 7721
all 7722
all 7723
= 117 7657
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7656 7729
imp 7730 89
imp 7731 89
imp 7724 7732
imp 7733 89
imp 7734 89
imp 7713 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
spec 7704 5 1810
spec 7738 1 1810
= 237 7287
imp 7743 89
all 7744
imp 7745 89
+ 7292 51
= 132 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
= 309 866
imp 7755 89
all 7756
imp 7757 89
= 309 1286
imp 7759 89
all 7760
imp 7761 89
* 51 132
s 7763
= 7 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 5
= 272 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
imp 7777 7282
imp 7762 7778
spec 7601 0 1810
spec 7779 51 7780
spec 313 272 1810
mp 7758 7781 7782
mp 7754 7783 1810
mp 252 1810 7784
= 5 596
imp 7786 89
* 276 272
s 7788
= 1092 7789
imp 7790 89
all 7791
imp 7792 89
* 1 7789
+ 7794 1090
= 589 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7793 7800
imp 7801 89
+ 276 1
= 7803 2035
imp 7804 89
all 7805
imp 7806 89
+ 6935 1
= 7808 3614
imp 7809 89
all 7810
imp 7811 89
* 6935 589
s 7813
= 7 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 5
= 596 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
* 6935 132
s 7828
= 7 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 5
= 272 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
imp 7827 7842
imp 7812 7843
* 1 767
imp 776 7598
imp 4774 7846
all 7847
spec 7848 6 1810
spec 7844 7845 7849
= 7808 6
imp 7851 89
all 7852
imp 7853 89
imp 6988 7854
spec 180 6 1810
spec 7855 596 7856
mp 1170 7857 1810
mp 7807 7850 7858
= 742 800
imp 7860 89
all 7861
imp 7862 89
* 376 589
s 7864
= 7 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 5
= 596 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
= 1242 7814
imp 7879 89
all 7880
imp 7881 89
+ 7819 1240
= 596 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7878 7890
imp 7863 7891
* 276 596
s 7893
= 1504 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 1502
= 767 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
imp 776 7907
imp 2031 7908
all 7909
spec 7910 5 1810
spec 7892 1 7911
mp 1170 7912 1810
all 7848
imp 4833 810
all 7915
all 7916
= 742 3614
imp 7918 89
all 7919
imp 7920 89
imp 701 7878
imp 7921 7922
imp 7917 7923
s 1876
= 174 7925
imp 7926 89
all 7927
imp 7928 89
* 173 800
s 7930
= 7 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 5
= 1239 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 7944 776
imp 7929 7945
all 7946
all 7947
imp 7598 776
imp 4774 7949
imp 7948 7950
all 7951
* 173 1239
s 7953
= 7 7954
imp 7955 89
all 7956
imp 7957 89
* 1 7954
+ 7959 5
= 1501 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7958 7965
imp 7966 89
imp 7967 809
imp 588 7968
all 7969
all 7970
imp 605 809
imp 817 7972
imp 7971 7973
all 7974
all 7975
* 173 1501
s 7977
= 7 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 5
= 1876 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
= 1239 598
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 595 7996
imp 7997 89
imp 7991 7998
imp 588 7999
all 8000
all 8001
= 767 720
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 718 8007
imp 8008 89
imp 8009 7944
imp 817 8010
imp 8002 8011
all 8012
all 8013
all 8014
* 173 1876
s 8016
= 7 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 5
= 2119 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
imp 8030 605
imp 588 8031
all 8032
all 8033
imp 824 7967
imp 817 8035
imp 8034 8036
all 8037
all 8038
all 8039
all 8040
= 2229 802
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 799 8046
imp 8047 89
imp 8048 605
imp 588 8049
all 8050
all 8051
= 1876 598
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 595 8057
imp 8058 89
imp 824 8059
imp 817 8060
imp 8052 8061
all 8062
all 8063
all 8064
all 8065
all 8066
spec 833 272 1810
spec 8067 132 8068
spec 8041 117 8069
spec 8015 17 8070
spec 7976 1286 8071
spec 7952 5 8072
spec 7924 1 8073
mp 7914 8074 1810
mp 4669 8075 1810
mp 271 8076 1810
mp 7598 7913 8077
mp 7802 7859 8078
intro 8079
= 25 767
imp 8081 89
all 8082
imp 8083 89
imp 2904 89
imp 8085 6988
imp 126 8086
spec 215 5 1810
spec 8087 596 8088
= 742 6
imp 8090 89
all 8091
imp 8092 89
imp 8093 126
spec 345 5 1810
spec 8094 596 8095
mp 4669 8096 1810
mp 8084 8089 8097
mp 7787 8098 1810
mp 1170 8080 8099
mp 1104 1810 8100
intro 8101
* 17 1239
s 8103
+ 8104 1
s 6
* 8106 132
s 8107
= 8105 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 8103
= 272 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
subst 1612 5 596 1810 2924
* 4837 132
s 8123
= 1242 8124
imp 8125 89
all 8126
imp 8127 89
* 1 8124
+ 8129 1240
= 272 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8128 8135
imp 8136 89
* 2035 117
s 8138
= 7 8139
imp 8140 89
all 8141
imp 8142 89
* 1 8139
+ 8144 5
= 132 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
= 4824 8139
imp 8153 89
all 8154
imp 8155 89
+ 8144 596
= 132 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
+ 2035 1
* 3614 132
s 8166
= 8165 8167
imp 8168 89
all 8169
imp 8170 89
* 1 8167
+ 8172 767
= 272 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8171 8178
imp 8179 89
= 7 8167
imp 8181 89
all 8182
imp 8183 89
+ 8172 5
= 272 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8184 8190
imp 8191 89
= 596 1
imp 8192 8193
imp 8180 8194
* 3671 272
s 8196
= 174 8197
imp 8198 89
all 8199
imp 8200 89
* 1 8197
+ 8202 17
= 589 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8201 8208
imp 8209 89
= 7 8197
imp 8211 89
all 8212
imp 8213 89
+ 8202 5
= 589 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 109
imp 8210 8223
all 8224
= 174 7865
imp 8226 89
all 8227
imp 8228 89
+ 7870 17
= 596 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8229 8235
imp 8236 89
imp 7878 109
imp 8237 8238
all 8239
all 8240
= 767 539
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 537 8246
imp 8247 89
= 767 694
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 693 8253
imp 8254 89
imp 8255 109
imp 8248 8256
all 8257
all 8258
all 8259
spec 707 117 1810
spec 8260 17 8261
spec 8241 596 8262
spec 8225 589 8263
spec 8195 1 8264
* 2035 272
s 8266
= 4824 8267
imp 8268 89
all 8269
imp 8270 89
* 1 8267
+ 8272 596
= 589 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8271 8278
imp 8279 89
= 8165 2035
imp 8281 89
all 8282
imp 8283 89
+ 3614 1
= 8285 3614
imp 8286 89
all 8287
imp 8288 89
* 3614 589
s 8290
= 7 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 5
= 596 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
imp 8304 8192
imp 8289 8305
spec 7848 596 1810
spec 8306 589 8307
spec 97 1286 1810
mp 8284 8308 8309
mp 8280 8310 1810
mp 8164 8265 8311
= 174 502
imp 8313 89
all 8314
imp 8315 89
* 1 502
+ 8317 17
= 272 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
subst 8325 5 596 1810 1810
mp 8152 8312 8326
subst 8137 589 1 8327 1810
subst 8121 596 5 8122 8328
mp 1104 1810 8329
intro 8330
mp 7787 8102 8331
intro 8332
dne 8333
intro 8334
intro 8335
gen 8336
gen 8337
mp 6548 1810 8338
mp 7573 8339 1810
intro 8340
mp 7576 7785 8341
intro 8342
mp 7579 7742 8343
intro 8344
mp 7740 7741 8345
intro 8346
intro 8347
mp 7602 1810 1810
intro 8349
intro 8350
mp 7604 1810 8351
intro 8352
dne 8353
mp 7602 8348 8354
intro 8355
mp 7573 1810 1810
intro 8357
intro 8358
mp 7604 1810 8359
intro 8360
dne 8361
mp 7573 8356 8362
intro 8363
mp 7605 8364 1810
mp 7706 1810 8365
intro 8366
gen 8367
mp 7607 1810 8368
intro 8369
dne 8370
mp 7676 1810 8371
intro 8372
gen 8373
mp 7610 7649 8374
intro 8375
dne 8376
intro 8377
mp 756 1810 1810
intro 8379
intro 8380
mp 855 1810 8381
intro 8382
dne 8383
mp 756 8378 8384
intro 8385
mp 853 1810 1810
intro 8387
intro 8388
mp 855 1810 8389
intro 8390
dne 8391
mp 853 8386 8392
intro 8393
mp 856 1810 1810
intro 8395
intro 8396
mp 858 1810 8397
intro 8398
dne 8399
mp 856 8394 8400
intro 8401
mp 858 1810 7233
intro 8403
dne 8404
mp 252 8402 8405
intro 8406
mp 859 8407 1810
mp 7585 1810 8408
intro 8409
gen 8410
mp 861 1810 8411
intro 8412
dne 8413
mp 7558 1810 8414
intro 8415
gen 8416
mp 864 1810 8417
intro 8418
dne 8419
intro 8420
gen 8421
gen 8422
gen 8423
mp 908 7531 8424
intro 8425
* 376 596
s 8427
= 7 8428
imp 8429 89
all 8430
imp 8431 89
* 1 8428
+ 8433 5
= 767 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8432 8439
imp 8440 89
imp 8441 89
all 8442
imp 809 89
all 8444
imp 8445 89
= 1239 264
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 262 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
all 8456
spec 413 589 1810
spec 8457 272 8458
spec 8446 5 8459
= 174 8428
imp 8461 89
all 8462
imp 8463 89
+ 8433 17
= 767 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8464 8470
imp 8471 89
* 638 767
s 8473
= 7 8474
imp 8475 89
all 8476
imp 8477 89
* 1 8474
+ 8479 5
= 800 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8478 8485
imp 8486 89
* 638 589
s 8488
= 174 8489
imp 8490 89
all 8491
imp 8492 89
* 1 8489
+ 8494 17
= 596 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8493 8500
imp 8501 89
= 7 8489
imp 8503 89
all 8504
imp 8505 89
+ 8494 5
= 596 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
imp 8514 109
imp 8502 8515
* 640 596
s 8517
= 174 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 17
= 767 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 7 8518
imp 8532 89
all 8533
imp 8534 89
+ 8523 5
= 767 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8535 8541
imp 8542 89
imp 8543 109
imp 8531 8544
all 8545
* 376 767
s 8547
= 174 8548
imp 8549 89
all 8550
imp 8551 89
* 1 8548
+ 8553 17
= 800 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8552 8559
imp 8560 89
= 7 8548
imp 8562 89
all 8563
imp 8564 89
+ 8553 5
= 800 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8565 8571
imp 8572 89
imp 8573 109
imp 8561 8574
all 8575
all 8576
= 1239 539
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 537 8582
imp 8583 89
= 1239 694
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 693 8589
imp 8590 89
imp 8591 109
imp 8584 8592
all 8593
all 8594
all 8595
spec 707 272 1810
spec 8596 132 8597
spec 8577 17 8598
spec 8546 1 8599
spec 8516 5 8600
= 742 132
imp 8602 89
all 8603
imp 8604 89
= 639 272
imp 8606 89
all 8607
imp 8608 89
imp 8487 8514
imp 8609 8610
imp 760 7945
all 8612
spec 8613 17 1810
spec 8611 1 8614
mp 8605 8615 1810
mp 8441 8616 1810
mp 6934 8601 8617
mp 7121 8618 1810
subst 8487 1 5 8619 1810
mp 8472 1810 8620
intro 8621
gen 8622
mp 8443 8460 8623
intro 8624
dne 8625
intro 8626
intro 8627
intro 8628
gen 8629
gen 8630
gen 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 834 8426 8636
intro 8637
imp 441 361
imp 322 8639
all 8640
+ 272 17
+ 8642 1
= 8643 5
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
imp 8650 89
imp 322 8651
imp 8652 89
imp 8653 89
all 8654
+ 589 117
+ 8656 1
= 8657 5
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 364 8662
imp 8663 89
imp 8664 89
imp 322 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
spec 374 118 1810
spec 8670 5 8671
imp 809 271
imp 1001 8673
all 8674
all 8675
imp 8676 89
imp 1071 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 776 727
imp 760 8686
all 8687
all 8688
imp 8689 89
all 8690
imp 3566 361
imp 322 8692
all 8693
= 1493 5
imp 8695 89
all 8696
imp 8697 89
imp 809 727
imp 1001 8699
all 8700
all 8701
imp 8702 89
all 8703
imp 8704 89
imp 8698 8705
imp 8694 8706
imp 322 8707
imp 7944 727
imp 588 8709
all 8710
all 8711
imp 8712 89
all 8713
imp 8714 89
imp 3740 8715
imp 364 8716
imp 322 8717
all 8718
= 1501 598
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 595 8724
imp 8725 89
imp 8726 727
imp 588 8727
all 8728
all 8729
imp 8730 89
all 8731
imp 8732 89
imp 6984 8733
imp 364 8734
imp 322 8735
all 8736
all 8737
spec 740 132 1810
spec 8738 117 8739
spec 8719 17 8740
spec 8708 1 8741
mp 322 8742 1810
mp 8641 8743 1810
= 1334 8642
imp 8745 89
all 8746
imp 8747 89
= 1493 8656
imp 8749 89
all 8750
imp 8751 89
imp 8661 8698
imp 8752 8753
imp 113 3740
imp 3704 8755
all 8756
spec 130 132 1810
spec 8757 6224 8758
spec 8754 1 8759
= 6224 6224
spec 8746 5 1810
refl 6224
law 8763
mp 8761 8762 8764
intro 8765
mp 8748 8760 8766
mp 8647 8767 1810
mp 3004 8744 8768
= 2420 1175
imp 8770 89
all 8771
imp 8772 89
+ 1180 272
= 17 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 7944 271
imp 1170 8782
all 8783
all 8784
imp 8785 89
imp 8781 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
* 640 117
s 8795
= 639 8796
imp 8797 89
all 8798
imp 8799 89
* 1 8796
+ 8801 132
= 5 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
= 132 7591
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 7589 8814
imp 8815 89
= 117 7591
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 7589 8821
imp 8822 89
imp 8816 8823
imp 1001 8824
all 8825
all 8826
imp 8827 89
imp 8809 8828
imp 8829 89
imp 8830 89
all 8831
imp 3566 493
imp 322 8833
all 8834
= 8 589
imp 8836 89
all 8837
imp 8838 89
imp 8839 574
imp 322 8840
all 8841
* 866 132
s 8843
= 174 8844
imp 8845 89
all 8846
imp 8847 89
* 1 8844
+ 8849 17
= 5 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8848 8855
imp 8856 89
= 272 598
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 595 8862
imp 8863 89
imp 8864 612
imp 1170 8865
all 8866
all 8867
imp 8868 89
imp 8857 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 357 8874
imp 8842 8875
imp 570 8876
imp 357 445
imp 322 8878
all 8879
= 5 7114
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 7113 8885
imp 8886 89
= 589 769
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 766 8892
imp 8893 89
= 117 769
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 766 8899
imp 8900 89
imp 8894 8901
imp 588 8902
all 8903
all 8904
imp 8905 89
imp 8887 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 441 8911
imp 8880 8912
imp 437 8913
all 8914
spec 628 1 1810
spec 627 5 8916
spec 8915 117 8917
spec 8877 17 8918
mp 318 8919 1810
mp 8835 8920 1810
= 8657 17
imp 8922 89
all 8923
imp 8924 89
= 118 8656
imp 8926 89
all 8927
imp 8928 89
+ 596 132
= 133 8930
imp 8931 89
all 8932
imp 8933 89
+ 8930 1
= 8935 5
imp 8936 89
all 8937
imp 8938 89
imp 8939 712
imp 8934 8940
spec 3007 8642 3008
spec 8941 5 8942
+ 17 272
= 8944 8642
spec 8927 272 1810
spec 6172 272 6173
mp 8945 8946 8947
intro 8948
mp 8929 8943 8949
mp 8925 8950 1810
mp 122 8921 8951
= 4766 1288
imp 8953 89
all 8954
imp 8955 89
+ 1293 589
= 17 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 7967 271
imp 1282 8965
all 8966
all 8967
imp 8968 89
imp 8964 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
spec 8975 1 1810
imp 809 8823
imp 1001 8979
all 8980
all 8981
imp 8982 89
imp 8809 8983
imp 8984 89
spec 8789 17 1810
mp 8809 1810 1810
= 272 7871
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 7869 8992
imp 8993 89
= 132 7871
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 7869 8999
imp 9000 89
imp 8994 9001
imp 6980 9002
= 272 769
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 766 9008
imp 9009 89
imp 8894 9010
imp 1282 9011
all 9012
spec 9013 5 1810
spec 9003 1 9014
mp 1001 9015 1810
* 376 800
s 9017
= 7 9018
imp 9019 89
all 9020
imp 9021 89
* 1 9018
+ 9023 5
= 1239 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9022 9029
imp 9030 89
imp 9031 8994
imp 6980 9032
imp 7967 8894
imp 1282 9034
all 9035
spec 9036 5 1810
spec 9033 1 9037
mp 1001 9038 1810
mp 809 9039 1810
mp 8816 9016 9040
intro 9041
intro 9042
gen 9043
gen 9044
mp 8982 8987 9045
intro 9046
mp 8985 8986 9047
intro 9048
mp 8791 8978 9049
intro 9050
intro 9051
mp 8827 1810 1810
intro 9053
intro 9054
mp 8829 1810 9055
intro 9056
dne 9057
mp 8827 9052 9058
intro 9059
intro 8987
intro 9061
mp 8829 1810 9062
intro 9063
dne 9064
mp 8809 9060 9065
intro 9066
mp 8830 9067 1810
mp 8977 1810 9068
intro 9069
gen 9070
mp 8832 8952 9071
intro 9072
dne 9073
mp 8794 1810 9074
intro 9075
gen 9076
mp 8691 8769 9077
intro 9078
dne 9079
intro 9080
mp 8647 1810 1810
intro 9082
intro 9083
mp 8649 1810 9084
intro 9085
dne 9086
mp 8647 9081 9087
intro 9088
mp 8641 1810 1810
intro 9090
intro 9091
mp 8649 1810 9092
intro 9093
dne 9094
mp 8641 9089 9095
intro 9096
mp 8650 1810 1810
intro 9098
intro 9099
mp 8652 1810 9100
intro 9101
dne 9102
mp 8650 9097 9103
intro 9104
mp 322 1810 1810
intro 9106
intro 9107
mp 8652 1810 9108
intro 9109
dne 9110
mp 322 9105 9111
intro 9112
mp 8653 9113 1810
mp 8685 1810 9114
intro 9115
gen 9116
mp 8655 8672 9117
intro 9118
dne 9119
gen 9120
gen 9121
gen 9122
gen 9123
mp 793 8638 9124
intro 9125
= 174 132
imp 9127 89
all 9128
imp 9129 89
imp 776 8823
imp 9130 9131
all 9132
all 9133
imp 9134 89
all 9135
imp 9136 89
imp 357 9137
all 9138
= 25 17
imp 9140 89
all 9141
imp 9142 89
spec 9138 5 1810
spec 97 5 1810
mp 9143 9144 9145
intro 9146
= 174 638
imp 9148 89
all 9149
imp 9150 89
imp 9151 9131
all 9152
all 9153
imp 9154 89
all 9155
imp 9156 89
imp 500 9157
imp 9138 9158
all 9159
= 2 17
imp 9161 89
all 9162
imp 9163 89
imp 256 728
all 9165
all 9166
imp 9167 89
all 9168
imp 9169 89
imp 9164 9170
ind 9138
= 0 264
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 262 9177
imp 9178 89
imp 7598 9179
imp 256 9180
all 9181
all 9182
spec 9168 0 1810
= 174 17
imp 9185 89
all 9186
imp 9187 89
spec 186 5 1810
= 742 0
imp 9190 89
all 9191
imp 9192 89
imp 102 6988
imp 9193 9194
spec 7001 0 7002
spec 9195 5 9196
mp 256 9197 1810
spec 102 5 1810
mp 9164 9198 9199
mp 9188 9189 9200
intro 9201
dne 9202
intro 9203
intro 9204
gen 9205
gen 9206
mp 9183 9184 9207
intro 9208
intro 9209
mp 9171 9172 9210
mp 357 1810 1810
= 174 640
imp 9213 89
all 9214
imp 9215 89
imp 809 612
imp 9216 9217
all 9218
all 9219
imp 9220 89
all 9221
imp 9222 89
imp 7878 89
all 9224
imp 776 89
all 9226
imp 9227 89
= 800 264
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 262 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
all 9238
spec 413 272 1810
spec 9239 132 9240
spec 9228 5 9241
imp 7944 8901
imp 870 9243
all 9244
all 9245
imp 9246 89
all 9247
imp 9248 89
* 638 272
s 9250
= 174 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 17
= 5 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
imp 9010 8901
imp 760 9265
all 9266
all 9267
imp 9268 89
imp 9264 9269
imp 9270 89
imp 9271 89
all 9272
= 309 272
imp 9274 89
all 9275
imp 9276 89
imp 3566 3575
imp 322 9278
all 9279
* 640 589
s 9281
= 174 9282
imp 9283 89
all 9284
imp 9285 89
* 1 9282
+ 9287 17
= 5 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9286 9293
imp 9294 89
= 589 802
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 799 9300
imp 9301 89
= 117 802
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 799 9307
imp 9308 89
imp 9302 9309
imp 1001 9310
all 9311
all 9312
imp 9313 89
imp 9295 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 3566 9319
imp 9280 9320
imp 9277 9321
= 309 589
imp 9323 89
all 9324
imp 9325 89
imp 357 3589
imp 322 9327
all 9328
= 5 8465
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 8464 9334
imp 9335 89
= 596 7937
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 7935 9341
imp 9342 89
= 117 7937
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 7935 9348
imp 9349 89
imp 9343 9350
imp 588 9351
all 9352
all 9353
imp 9354 89
imp 9336 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 8839 9360
imp 9329 9361
imp 9326 9362
all 9363
= 767 598
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 595 9369
imp 9370 89
imp 9371 612
imp 588 9372
all 9373
all 9374
imp 9375 89
imp 584 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 357 9381
imp 577 9382
imp 570 9383
all 9384
all 9385
spec 628 5 1810
spec 9386 117 9387
spec 9364 17 9388
spec 9322 1 9389
mp 437 9390 1810
= 8 596
imp 9392 89
all 9393
imp 9394 89
imp 9395 3575
imp 322 9396
spec 9397 1 1810
mp 322 9398 1810
= 133 589
imp 9400 89
all 9401
imp 9402 89
= 25 272
imp 9404 89
all 9405
imp 9406 89
imp 3004 113
imp 9407 9408
spec 130 1 1810
spec 129 117 9410
spec 9409 272 9411
mp 441 9412 1810
mp 9403 9413 1810
mp 8839 9399 9414
intro 9415
intro 9416
gen 9417
mp 448 9391 9418
= 1870 132
imp 9420 89
all 9421
imp 9422 89
imp 6984 113
imp 8084 9424
spec 129 589 9410
spec 9425 117 9426
* 638 596
s 9428
= 7 9429
imp 9430 89
all 9431
imp 9432 89
* 1 9429
+ 9434 5
= 767 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9433 9440
imp 9441 89
= 8 767
imp 9443 89
all 9444
imp 9445 89
imp 9442 9446
= 8 800
imp 9448 89
all 9449
imp 9450 89
imp 809 9451
all 9452
= 8 1239
imp 9454 89
all 9455
imp 9456 89
imp 8453 9457
all 9458
all 9459
spec 633 589 1810
spec 9460 272 9461
spec 9453 17 9462
spec 9447 1 9463
mp 7878 9464 1810
mp 9395 9427 9465
mp 9423 9466 1810
mp 441 9419 9467
imp 7967 9309
imp 3098 9469
all 9470
all 9471
imp 9472 89
all 9473
imp 9474 89
spec 9473 1 1810
= 5 272
imp 9477 89
= 742 596
imp 9479 89
all 9480
imp 9481 89
= 589 8566
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 8565 9487
imp 9488 89
= 132 8566
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 8565 9494
imp 9495 89
imp 9489 9496
imp 9482 9497
= 272 7937
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 7935 9503
imp 9504 89
imp 9343 9505
imp 1170 9506
all 9507
spec 9508 5 1810
spec 9498 1 9509
mp 760 9510 1810
* 376 1239
s 9512
= 7 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 5
= 1501 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
imp 9526 9489
imp 9482 9527
imp 7991 9343
imp 1170 9529
all 9530
spec 9531 5 1810
spec 9528 1 9532
mp 760 9533 1810
mp 7944 9534 1810
mp 9010 9511 9535
intro 9536
= 25 589
imp 9538 89
all 9539
imp 9540 89
spec 8087 272 8088
spec 8094 272 8095
mp 870 9543 1810
mp 9541 9542 9544
mp 9478 9545 1810
mp 760 9537 9546
mp 8901 1810 9547
intro 9548
* 6 767
s 9550
= 174 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 17
= 132 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
subst 1612 5 272 1810 2924
* 866 800
s 9566
= 7 9567
imp 9568 89
all 9569
imp 9570 89
* 1 9567
+ 9572 5
= 1239 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9571 9578
imp 9579 89
* 1286 767
s 9581
= 7 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 5
= 132 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
= 639 9567
imp 9596 89
all 9597
imp 9598 89
+ 9572 132
= 1239 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
* 1286 1239
s 9608
= 2420 9609
imp 9610 89
all 9611
imp 9612 89
* 1 9609
+ 9614 272
= 1501 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9613 9620
imp 9621 89
= 7 9609
imp 9623 89
all 9624
imp 9625 89
+ 9614 5
= 1501 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9626 9632
imp 9633 89
imp 9634 3567
imp 9622 9635
* 2035 1501
s 9637
= 174 9638
imp 9639 89
all 9640
imp 9641 89
* 1 9638
+ 9643 17
= 1876 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9642 9649
imp 9650 89
= 7 9638
imp 9652 89
all 9653
imp 9654 89
+ 9643 5
= 1876 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9655 9661
imp 9662 89
imp 9663 109
imp 9651 9664
all 9665
* 376 1876
s 9667
= 174 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 17
= 2119 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
= 7 9668
imp 9682 89
all 9683
imp 9684 89
+ 9673 5
= 2119 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 9693 109
imp 9681 9694
all 9695
all 9696
= 2229 539
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 537 9702
imp 9703 89
= 2229 694
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 693 9709
imp 9710 89
imp 9711 109
imp 9704 9712
all 9713
all 9714
all 9715
spec 707 800 1810
spec 9716 767 9717
spec 9697 272 9718
spec 9666 117 9719
spec 9636 1 9720
mp 9607 9721 1810
mp 9580 9722 1810
subst 9595 117 1 9723 1810
intro 9724
* 6 1239
s 9726
= 174 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 17
= 1501 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
= 1 589
refl 272
law 9742
subst 9741 272 5 9565 9743
subst 9740 5 272 9744 1810
mp 9580 9725 9745
subst 9564 272 5 9565 9746
mp 8901 1810 9747
intro 9748
mp 9478 9549 9749
intro 9750
dne 9751
intro 9752
intro 9753
gen 9754
gen 9755
mp 9246 9476 9756
intro 9757
intro 9758
mp 9268 1810 1810
intro 9760
intro 9761
mp 9270 1810 9762
intro 9763
dne 9764
mp 9268 9759 9765
intro 9766
mp 9264 1810 1810
intro 9768
intro 9769
mp 9270 1810 9770
intro 9771
dne 9772
mp 9264 9767 9773
intro 9774
mp 9271 9775 1810
mp 9475 1810 9776
intro 9777
gen 9778
mp 9273 9468 9779
intro 9780
dne 9781
mp 9249 1810 9782
intro 9783
gen 9784
mp 9225 9242 9785
intro 9786
dne 9787
mp 9223 1810 9788
intro 9789
gen 9790
mp 9136 9212 9791
intro 9792
dne 9793
intro 9794
= 25 173
imp 9796 89
all 9797
imp 9798 89
imp 191 113
imp 9799 9800
spec 129 198 9410
spec 9801 17 9802
spec 107 1 1810
mp 107 9803 9804
mp 500 9805 1810
mp 357 9795 9806
intro 9807
intro 9808
gen 9809
mp 9160 9211 9810
mp 9139 9147 9811
intro 9812
intro 9813
intro 9814
gen 9815
gen 9816
gen 9817
gen 9818
mp 741 9126 9819
intro 9820
+ 547 5
= 9822 272
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 693 9827
imp 9828 89
+ 547 17
= 9830 272
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 537 9835
imp 9836 89
= 742 9251
imp 9838 89
all 9839
imp 9840 89
* 9251 1
+ 9842 117
= 9843 589
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
= 7 9251
imp 9851 89
all 9852
imp 9853 89
+ 9842 5
= 9855 589
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9854 9860
imp 9861 89
imp 9862 2904
imp 9850 9863
* 9282 1
+ 9865 17
= 9866 596
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9286 9871
imp 9872 89
= 7 9282
imp 9874 89
all 9875
imp 9876 89
+ 9865 5
= 9878 596
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 9885 109
imp 9873 9886
all 9887
= 664 767
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 663 9893
imp 9894 89
= 382 767
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 380 9900
imp 9901 89
imp 9902 109
imp 9895 9903
all 9904
all 9905
spec 683 132 1810
spec 9906 257 9907
spec 9888 5 9908
spec 9864 1 9909
+ 9256 5
= 589 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9854 9916
imp 9917 89
imp 9918 9862
* 591 1
+ 9920 5
= 9921 596
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 595 9926
imp 9927 89
imp 605 9928
all 9929
= 767 264
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 262 9935
imp 9936 89
= 396 767
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 262 9942
imp 9943 89
imp 9937 9944
all 9945
all 9946
spec 688 132 1810
spec 9947 117 9948
spec 9930 17 9949
spec 9919 5 9950
mp 546 9951 1810
mp 9837 9910 9952
spec 9919 1 9950
mp 701 9954 1810
mp 9829 9953 9955
intro 9956
intro 9957
gen 9958
gen 9959
gen 9960
gen 9961
gen 9962
mp 708 9821 9963
intro 9964
mp 262 1810 1810
intro 9966
intro 9967
mp 270 1810 9968
intro 9969
dne 9970
mp 262 1810 9971
mp 268 1810 1810
intro 9973
intro 9974
mp 270 1810 9975
intro 9976
dne 9977
spec 9832 1 1810
* 505 5
+ 9980 17
= 9981 1
= 1 272
refl 132
law 9984
subst 9983 132 264 1810 9985
= 9981 42
= 547 538
spec 66 258 1810
spec 9988 1 9989
refl 396
law 9991
subst 9987 395 263 9990 9992
subst 9982 264 132 9986 9993
mp 397 9979 9994
intro 9995
mp 9834 1810 9996
intro 9997
gen 9998
mp 267 9978 9999
intro 10000
dne 10001
mp 400 9972 10002
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
mp 689 9965 10009
intro 10010
imp 650 89
all 10012
+ 645 17
= 646 10014
+ 1 132
= 10016 6171
= 132 117
imp 10017 10018
= 6150 13
= 272 5
imp 10020 10021
all 10022
spec 46 117 1810
spec 10023 17 10024
spec 10019 645 10025
+ 6792 132
= 10027 1
= 589 1
* 640 1
+ 10030 117
+ 6792 117
= 10031 10032
= 742 640
imp 10034 89
all 10035
imp 10036 89
= 639 866
imp 10038 89
all 10039
imp 10040 89
+ 1021 117
= 10042 589
+ 10030 132
= 10044 589
imp 10045 209
imp 10043 10046
imp 10041 10047
= 2420 1286
imp 10049 89
all 10050
imp 10051 89
+ 1174 132
= 10053 596
* 866 1
+ 10055 272
= 10056 596
imp 10057 209
imp 10054 10058
imp 10052 10059
all 10060
= 4766 2035
imp 10062 89
all 10063
imp 10064 89
+ 1287 272
= 10066 767
* 1286 1
+ 10068 17
= 10069 767
imp 10070 209
imp 10067 10071
imp 10065 10072
all 10073
all 10074
= 639 3614
imp 10076 89
all 10077
imp 10078 89
+ 2036 117
= 10080 800
* 2035 1
+ 10082 17
= 10083 800
imp 10084 209
imp 10081 10085
imp 10079 10086
all 10087
all 10088
all 10089
= 646 1239
= 649 1239
imp 10092 209
imp 10091 10093
imp 644 10094
all 10095
all 10096
all 10097
all 10098
spec 658 272 1810
spec 10099 132 10100
spec 10090 17 10101
spec 10075 117 10102
spec 10061 1 10103
spec 10048 5 10104
mp 10037 10105 1810
mp 650 10106 1810
mp 647 10107 1810
mp 113 2908 10108
= 2420 866
imp 10110 89
all 10111
imp 10112 89
= 10027 589
= 10031 589
imp 10115 357
imp 10114 10116
imp 10113 10117
= 4766 1286
imp 10119 89
all 10120
imp 10121 89
+ 1174 272
= 10123 596
+ 10055 132
= 10125 596
imp 10126 209
imp 10124 10127
imp 10122 10128
all 10129
= 4824 2035
imp 10131 89
all 10132
imp 10133 89
+ 1287 589
= 10135 767
imp 10136 10071
imp 10134 10137
all 10138
all 10139
spec 10090 117 10101
spec 10140 17 10141
spec 10130 5 10142
spec 10118 1 10143
mp 644 10144 1810
mp 647 10145 1810
mp 650 10146 1810
mp 209 10109 10147
subst 1612 5 1 10148 2924
subst 2841 1 5 10149 2843
refl 10014
law 10151
subst 10033 5 1 10150 10152
= 1 10042
refl 649
law 10155
subst 10154 649 272 1810 10156
subst 10029 649 10014 10153 10157
subst 10028 272 10014 10158 1810
mp 10015 10026 10159
mp 6670 1810 10160
intro 10161
gen 10162
mp 10013 1810 10163
intro 10164
dne 10165
mp 37 1810 10166
intro 10167
gen 10168
mp 667 1810 10169
intro 10170
dne 10171
intro 10172
mp 675 1810 1810
intro 10174
intro 10175
mp 677 1810 10176
intro 10177
dne 10178
mp 675 10173 10179
intro 10180
mp 380 1810 1810
intro 10182
intro 10183
mp 677 1810 10184
intro 10185
dne 10186
mp 380 10181 10187
intro 10188
mp 678 10189 1810
intro 10190
mp 668 1810 1810
intro 10192
intro 10193
mp 670 1810 10194
intro 10195
dne 10196
mp 668 10191 10197
intro 10198
mp 663 1810 1810
intro 10200
intro 10201
mp 670 1810 10202
intro 10203
dne 10204
mp 663 10199 10205
intro 10206
mp 671 10207 1810
intro 10208
intro 10209
gen 10210
gen 10211
gen 10212
gen 10213
mp 684 10011 10214
intro 10215
s 10027
+ 10217 1
= 10218 10027
imp 10219 89
all 10220
imp 10221 89
spec 186 646 1810
+ 10042 1
= 10224 10027
imp 10225 89
all 10226
imp 10227 89
= 10218 10042
imp 10229 89
all 10230
imp 10231 89
+ 7159 272
s 10233
+ 10234 1
* 866 17
+ 10236 132
= 10235 10237
imp 10238 89
all 10239
imp 10240 89
+ 10237 1
= 10242 5
imp 10243 89
all 10244
imp 10245 89
= 10235 5
imp 10247 89
all 10248
imp 10249 89
imp 10246 10250
imp 10241 10251
* 1286 132
+ 10253 589
s 10254
+ 10255 1
= 10256 17
imp 10257 89
all 10258
imp 10259 89
= 10256 5
imp 10261 89
all 10262
imp 10263 89
imp 113 10264
imp 10260 10265
all 10266
s 646
spec 130 10268 1810
spec 10267 649 10269
spec 10252 646 10270
+ 6792 640
+ 10272 1
= 10273 10042
imp 10274 89
all 10275
imp 10276 89
= 10218 10272
imp 10278 89
all 10279
imp 10280 89
+ 7159 866
= 10235 10282
imp 10283 89
all 10284
imp 10285 89
+ 10282 1
= 10287 5
imp 10288 89
all 10289
imp 10290 89
imp 10291 10250
imp 10286 10292
+ 645 638
spec 10267 10294 10269
spec 10293 649 10295
+ 6792 638
+ 10297 1
= 10298 10272
imp 10299 89
all 10300
imp 10301 89
= 10218 10297
imp 10303 89
all 10304
imp 10305 89
+ 7159 640
= 10235 10307
imp 10308 89
all 10309
imp 10310 89
+ 10307 1
= 10312 5
imp 10313 89
all 10314
imp 10315 89
imp 10316 10250
imp 10311 10317
+ 645 376
spec 10267 10319 10269
spec 10318 10294 10320
= 10268 10319
= 10217 1
imp 10323 10250
spec 115 10268 1810
spec 10324 10319 10325
= 1 10297
addS 645 117
law 10328
refl 10319
law 10330
subst 10327 10319 10268 10329 10331
mp 10322 10326 10332
mp 10306 10321 10333
+ 6792 1
= 10335 6792
imp 10336 89
all 10337
imp 10338 89
+ 7159 1
= 10340 7159
imp 10341 89
all 10342
imp 10343 89
= 2420 5
imp 10345 89
all 10346
imp 10347 89
+ 7159 5
= 10312 10349
imp 10350 89
all 10351
imp 10352 89
imp 10348 10353
imp 10344 10354
+ 10253 1
= 10356 10253
imp 10357 89
all 10358
imp 10359 89
+ 10253 17
+ 10361 1
+ 10253 5
= 10362 10363
imp 10364 89
all 10365
imp 10366 89
imp 113 10367
imp 10360 10368
all 10369
+ 8266 1
= 10371 117
imp 10372 89
all 10373
imp 10374 89
+ 8266 17
+ 10376 1
= 10377 140
imp 10378 89
all 10379
imp 10380 89
imp 113 10381
imp 10375 10382
all 10383
all 10384
spec 149 645 1810
spec 10385 645 10386
spec 10370 376 10387
spec 10355 638 10388
spec 97 645 1810
mp 10339 10389 10390
mp 644 10391 1810
mp 10302 10334 10392
mp 10281 10296 10393
+ 1021 1
= 10395 10042
imp 10396 89
all 10397
imp 10398 89
= 10273 1021
imp 10400 89
all 10401
imp 10402 89
= 10287 10236
imp 10404 89
all 10405
imp 10406 89
+ 10236 1
= 10408 5
imp 10409 89
all 10410
imp 10411 89
imp 10412 10291
imp 10407 10413
+ 10253 1286
+ 10415 1
= 10416 17
imp 10417 89
all 10418
imp 10419 89
= 10416 5
imp 10421 89
all 10422
imp 10423 89
imp 113 10424
imp 10420 10425
all 10426
spec 130 10294 1810
spec 10427 648 10428
spec 10414 649 10429
* 640 173
+ 10431 1
= 10432 1021
imp 10433 89
all 10434
imp 10435 89
= 10273 10431
imp 10437 89
all 10438
imp 10439 89
* 866 376
= 10287 10441
imp 10442 89
all 10443
imp 10444 89
+ 10441 1
= 10446 5
imp 10447 89
all 10448
imp 10449 89
imp 10450 10291
imp 10445 10451
* 638 6
spec 10427 10453 10428
spec 10452 648 10454
= 10294 10453
= 10272 1
imp 10457 10291
spec 115 10294 1810
spec 10458 10453 10459
= 1 10431
mulS 638 5
law 10462
refl 10453
law 10464
subst 10461 10453 10294 10463 10465
mp 10456 10460 10466
mp 10440 10455 10467
= 10446 1174
imp 10469 89
all 10470
imp 10471 89
imp 6988 10472
imp 7158 10473
= 4824 1286
imp 10475 89
all 10476
imp 10477 89
* 1286 17
+ 10479 1
= 10480 1287
imp 10481 89
all 10482
imp 10483 89
imp 113 10484
imp 10478 10485
all 10486
= 8165 117
imp 10488 89
all 10489
imp 10490 89
* 2035 17
+ 10492 1
= 10493 153
imp 10494 89
all 10495
imp 10496 89
imp 113 10497
imp 10491 10498
all 10499
all 10500
spec 162 638 1810
spec 10501 638 10502
spec 10487 6 10503
spec 10474 1 10504
mp 7154 10505 7192
mp 191 10506 1810
mp 10436 10468 10507
mp 10403 10430 10508
= 649 649
spec 10397 17 1810
mp 10510 10511 10156
intro 10512
mp 10399 10509 10513
mp 10277 10394 10514
mp 10232 10271 10515
= 649 646
= 10042 1
imp 10518 10246
spec 115 649 1810
spec 10519 646 10520
= 1 10027
refl 646
law 10523
subst 10522 646 272 1810 10524
subst 10518 272 646 10525 1810
mp 10517 10521 10526
mp 10228 10516 10527
mp 10222 10223 10528
intro 10529
imp 209 89
spec 636 1 1810
spec 635 5 10532
mp 10531 10533 1810
mp 191 10530 10534
intro 10535
dne 10536
intro 10537
intro 10538
intro 10539
gen 10540
gen 10541
gen 10542
gen 10543
gen 10544
gen 10545
mp 659 10216 10546
intro 10547
imp 2841 89
spec 215 1 1810
spec 214 5 10550
imp 365 357
spec 211 5 1810
spec 10552 1 10553
mp 205 10554 1810
mp 209 10551 10555
imp 2904 126
spec 115 5 1810
spec 10557 1 10558
subst 2841 1 5 1810 2843
mp 109 10559 10560
mp 113 1810 10561
intro 10562
mp 10549 10556 10563
intro 10564
gen 10565
gen 10566
mp 637 10548 10567
intro 10568
+ 5 263
= 10570 132
spec 9405 263 1810
* 5 505
+ 17 10573
= 10574 1
= 25 42
spec 15 5 1810
spec 10576 263 10577
subst 10575 264 132 9986 10578
mp 10571 10572 10579
intro 10580
mp 9407 1810 10581
intro 10582
gen 10583
mp 267 9978 10584
intro 10585
dne 10586
intro 10587
gen 10588
gen 10589
gen 10590
gen 10591
mp 634 10569 10592
intro 10593
= 7 132
imp 10595 89
all 10596
imp 10597 89
* 6 272
s 10599
* 10600 1
* 9251 17
s 10602
= 10601 10603
imp 10604 89
all 10605
imp 10606 89
imp 10598 10607
all 10608
imp 10609 89
all 10610
imp 209 445
imp 322 10612
all 10613
* 6 589
s 10615
* 10616 1
* 7865 17
s 10618
= 10617 10619
imp 10620 89
all 10621
imp 10622 89
imp 500 10623
all 10624
imp 10625 89
all 10626
imp 10627 89
imp 10614 10628
imp 437 10629
spec 519 17 1810
spec 10630 5 10631
mp 570 10632 1810
mp 577 10633 1810
+ 9256 117
= 5 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 9841 10640
imp 10641 89
imp 776 8901
imp 760 10643
all 10644
all 10645
imp 10646 89
imp 10642 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
s 9980
* 504 272
+ 10654 17
* 10653 10655
+ 272 10656
= 10657 539
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 537 10662
imp 10663 89
* 9282 117
s 10665
* 9281 596
+ 10667 132
* 10666 10668
+ 596 10669
= 10670 598
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 595 10675
imp 10676 89
imp 605 10677
imp 588 10678
all 10679
all 10680
imp 10681 89
imp 10664 10682
imp 10683 89
s 395
* 257 132
+ 10686 5
* 10685 10687
+ 132 10688
spec 10650 10689 1810
= 25 504
imp 10691 89
all 10692
imp 10693 89
imp 126 8093
spec 180 5 1810
spec 10695 257 10696
= 133 504
imp 10698 89
all 10699
imp 10700 89
imp 3004 126
imp 3845 10702
imp 113 712
imp 1319 10704
all 10705
spec 130 5 1810
spec 10706 117 10707
spec 10703 257 10708
mp 3562 10709 1810
+ 7763 1
= 10711 504
imp 10712 89
all 10713
imp 10714 89
= 133 7763
imp 10716 89
all 10717
imp 10718 89
* 51 272
= 1334 10720
imp 10721 89
all 10722
imp 10723 89
+ 10720 1
= 10725 5
imp 10726 89
all 10727
imp 10728 89
imp 10729 3004
imp 10724 10730
imp 113 8698
imp 3651 10732
all 10733
spec 130 117 1810
spec 10734 7286 10735
spec 10731 257 10736
= 117 7286
imp 3567 3004
spec 115 117 1810
spec 10739 7286 10740
= 1 7763
spec 56 117 1810
refl 7286
law 10744
subst 10742 7286 117 10743 10745
mp 10738 10741 10746
mp 10719 10737 10747
= 133 132
imp 10749 89
all 10750
imp 10751 89
= 309 376
imp 10753 89
all 10754
imp 10755 89
= 309 638
imp 10757 89
all 10758
imp 10759 89
= 10725 645
imp 10761 89
all 10762
imp 10763 89
imp 3004 10764
imp 10760 10765
= 309 640
imp 10767 89
all 10768
imp 10769 89
+ 2354 1
= 10771 1021
imp 10772 89
all 10773
imp 10774 89
imp 113 10775
imp 10770 10776
all 10777
= 10771 153
imp 10779 89
all 10780
imp 10781 89
imp 113 10782
imp 570 10783
all 10784
all 10785
spec 162 51 1810
spec 10786 173 10787
spec 10778 117 10788
spec 10766 117 10789
spec 313 17 1810
mp 10756 10790 10791
spec 97 117 1810
mp 10752 10792 10793
mp 10715 10748 10794
mp 10701 10710 10795
mp 10694 10697 10796
mp 537 1810 10797
* 1 10687
+ 10799 132
* 10800 258
+ 10801 5
= 10689 10802
spec 10659 10800 1810
s 547
* 10805 10655
+ 272 10806
* 1 10655
+ 10808 272
* 10809 505
+ 10810 17
= 10807 10811
s 9842
* 9250 589
+ 10814 5
* 10813 10815
+ 589 10816
* 1 10815
+ 10818 589
* 10819 9251
+ 10820 5
= 10817 10821
all 10822
s 9865
* 9281 17
+ 10825 5
* 10824 10826
+ 17 10827
* 1 10826
+ 10829 17
* 10830 9282
+ 10831 5
= 10828 10832
all 10833
all 10834
spec 532 257 1810
spec 10835 132 10836
spec 10823 5 10837
spec 10812 1 10838
mp 10803 10804 10839
intro 10840
mp 10661 10798 10841
intro 10842
mp 10664 1810 10843
= 9920 10669
imp 10845 89
all 10846
imp 10847 89
* 8428 1
= 10849 5
imp 10850 89
all 10851
imp 10852 89
+ 767 5
= 10854 8465
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 8464 10859
imp 10860 89
imp 10853 10861
imp 8472 10862
+ 10814 117
* 10603 10864
= 174 8474
imp 10866 89
all 10867
imp 10868 89
+ 8479 17
= 800 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10869 10875
imp 10876 89
* 8474 1
= 10878 5
imp 10879 89
all 10880
imp 10881 89
+ 800 5
= 10883 10870
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10869 10888
imp 10889 89
imp 10882 10890
imp 10877 10891
all 10892
= 174 9018
imp 10894 89
all 10895
imp 10896 89
+ 9023 17
= 1239 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10897 10903
imp 10904 89
* 9018 1
= 10906 5
imp 10907 89
all 10908
imp 10909 89
+ 1239 5
= 10911 10898
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10897 10916
imp 10917 89
imp 10910 10918
imp 10905 10919
all 10920
all 10921
= 1501 539
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 537 10927
imp 10928 89
+ 1501 5
= 10930 539
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 537 10935
imp 10936 89
imp 551 10937
imp 10929 10938
all 10939
all 10940
all 10941
spec 565 589 1810
spec 10942 272 10943
spec 10922 5 10944
spec 10893 1 10945
spec 10863 10865 10946
mp 605 10947 1810
= 9920 10666
imp 10949 89
all 10950
imp 10951 89
* 866 596
s 10953
* 10954 132
s 10955
= 10849 10956
imp 10957 89
all 10958
imp 10959 89
* 10956 5
= 10849 10961
imp 10962 89
all 10963
imp 10964 89
imp 10960 10965
= 10878 17
imp 10967 89
all 10968
imp 10969 89
= 10878 69
imp 10971 89
all 10972
imp 10973 89
imp 10970 10974
all 10975
spec 342 10600 1810
spec 10976 10603 10977
spec 10966 10864 10978
= 7 589
imp 10980 89
all 10981
imp 10982 89
* 6 596
s 10984
* 10985 1
= 10986 10956
imp 10987 89
all 10988
imp 10989 89
imp 10983 10990
spec 10991 5 1810
mp 588 10992 1810
mp 10952 10979 10993
mp 10848 10948 10994
intro 10995
intro 10996
gen 10997
gen 10998
mp 10681 10844 10999
intro 11000
mp 10684 10690 11001
intro 11002
mp 10652 1810 11003
intro 11004
gen 11005
mp 10611 10634 11006
intro 11007
dne 11008
intro 11009
intro 11010
intro 11011
gen 11012
gen 11013
gen 11014
gen 11015
mp 629 10594 11016
intro 11017
mp 537 1810 1810
intro 11019
intro 11020
mp 545 1810 11021
intro 11022
dne 11023
mp 537 1810 11024
mp 543 1810 1810
intro 11026
intro 11027
mp 545 1810 11028
intro 11029
dne 11030
+ 589 17
= 11032 10635
imp 11033 89
all 11034
imp 11035 89
= 9842 17
imp 11037 89
all 11038
+ 596 117
+ 9287 132
= 11040 11041
imp 11042 89
all 11043
imp 11044 89
* 8 9251
+ 11046 117
= 11032 11047
spec 11043 8 1810
* 18 9282
+ 11050 132
= 6171 11051
* 5 9251
+ 11053 117
= 1 596
refl 589
law 11056
subst 11055 589 11054 1810 11057
* 17 9282
+ 11059 132
+ 11060 1
= 11061 11051
* 9282 5
= 1 11063
refl 9842
law 11065
subst 11064 9842 17 1810 11066
subst 2601 17 9842 11067 2872
+ 11060 11063
= 11069 1
* 1 5270
* 5 5270
+ 273 117
+ 11072 11073
+ 5 11074
+ 3153 11075
+ 11071 11076
+ 1 11077
= 1 11051
= 11051 1
+ 11072 273
+ 5 11081
+ 3153 11082
+ 11071 11083
+ 1 11084
+ 11085 117
* 272 589
* 5 11087
* 17 11087
+ 11089 6671
+ 17 11090
+ 927 11091
+ 11088 11092
+ 5 11093
+ 11094 132
= 11095 1
+ 11084 117
+ 1 11097
+ 11093 132
+ 5 11099
= 11100 8
= 11099 1
+ 11083 117
+ 11071 11103
+ 11092 132
+ 11088 11105
+ 11088 1
= 11106 11107
= 11105 1
+ 11082 117
+ 3153 11110
+ 11091 132
+ 927 11112
+ 927 1
= 11113 11114
= 11112 1
+ 11081 117
+ 5 11117
+ 11090 132
+ 17 11119
= 11120 25
+ 11090 1
+ 6671 1
+ 11089 11123
= 11122 11124
* 589 596
* 117 11126
+ 11127 5
+ 11128 1
+ 11127 8
= 11129 11130
all 11131
spec 23 11072 1810
spec 11132 273 11133
spec 11125 117 11134
refl 11118
law 11136
subst 11121 11117 11074 11135 11137
+ 11091 1
+ 17 11122
= 11139 11140
+ 117 8
= 164 11142
all 11143
spec 23 5 1810
spec 11144 11081 11145
spec 11141 117 11146
subst 11116 11118 11075 11138 11147
refl 11111
law 11149
subst 11115 11110 11075 11148 11150
+ 11092 1
+ 927 11139
= 11152 11153
+ 4591 5
+ 11155 1
+ 4591 8
= 11156 11157
all 11158
spec 23 3153 1810
spec 11159 11082 11160
spec 11154 117 11161
subst 11109 11111 11076 11151 11162
refl 11104
law 11164
subst 11108 11103 11076 11163 11165
+ 11093 1
+ 11088 11152
= 11167 11168
* 17 11126
+ 11170 5
+ 11171 1
+ 11170 8
= 11172 11173
all 11174
spec 23 11071 1810
spec 11175 11083 11176
spec 11169 117 11177
subst 11102 11104 11077 11166 11178
refl 11098
law 11180
subst 11101 11097 11077 11179 11181
+ 11094 1
+ 5 11167
= 11183 11184
spec 23 1 1810
spec 22 11084 11186
spec 11185 117 11187
subst 11096 11098 11078 11182 11188
= 11051 10016
= 11050 1
+ 5270 272
+ 51 11192
* 13 11193
+ 5 17
+ 11087 589
+ 51 11196
* 11195 11197
= 11198 1
+ 11071 3153
+ 1 11200
+ 11201 11082
+ 11088 927
+ 5 11203
+ 11204 11091
= 11205 1
+ 11200 11082
+ 1 11207
+ 11203 11091
+ 5 11209
= 11210 8
+ 11203 1
+ 11088 11114
= 11212 11213
spec 11175 3153 11176
spec 11214 11082 11215
refl 11208
law 11217
subst 11211 11207 11084 11216 11218
+ 11204 1
+ 5 11212
= 11220 11221
spec 22 11200 11186
spec 11222 11082 11223
subst 11206 11208 11085 11219 11224
* 1 11193
* 5 11193
+ 11226 11227
* 5 11197
* 17 11197
+ 11229 11230
= 11231 1
+ 11201 11227
+ 11204 11230
= 11234 11220
= 11230 1
* 5 51
* 5 11192
+ 11237 11238
* 17 51
* 17 11196
+ 11240 11241
= 11242 1
+ 5 11238
+ 17 11241
= 11245 25
+ 11087 1
* 17 11247
+ 11089 70
= 11248 11249
* 117 8
+ 153 331
= 11251 11252
all 11253
spec 74 5 1810
spec 11254 5270 11255
spec 11250 272 11256
refl 11244
law 11258
subst 11246 11238 11081 11257 11259
+ 1 11241
= 11242 11261
refl 11239
law 11263
subst 11262 11237 5 5892 11264
subst 11243 11244 11082 11260 11265
* 17 309
+ 11240 70
= 11267 11268
spec 11254 51 11255
spec 11269 11192 11270
subst 11236 11239 11082 11266 11271
refl 11233
law 11273
subst 11235 11227 11082 11272 11274
+ 1 11230
= 11231 11276
= 11229 1
* 1 11192
+ 52 11279
* 5 11196
+ 11237 11281
= 11282 1
+ 1 11279
+ 5 11281
= 11285 8
* 5 11247
+ 11088 59
= 11287 11288
spec 74 1 1810
spec 73 5270 11290
spec 11289 272 11291
refl 11284
law 11293
subst 11286 11279 11200 11292 11294
+ 1 11281
= 11282 11296
refl 11280
law 11298
subst 11297 52 1 2857 11299
subst 11283 11284 11201 11295 11300
* 5 309
+ 11237 59
= 11302 11303
spec 73 51 11290
spec 11304 11192 11305
subst 11278 11280 11201 11301 11306
refl 11228
law 11308
subst 11277 11226 11201 11307 11309
subst 11232 11233 11202 11275 11310
* 11195 1
+ 59 70
= 11312 11313
spec 80 1 1810
spec 79 5 11315
spec 11314 11193 11316
subst 11199 11228 11202 11311 11317
subst 11199 11202 11085 11225 11318
* 13 9251
* 11195 9282
= 11321 11312
= 9282 1
+ 11192 51
+ 11196 51
= 11325 1
+ 51 272
+ 5270 11327
+ 11087 309
+ 51 11247
= 11329 11330
+ 11126 8
+ 11126 1
+ 5 11333
= 11332 11334
all 11335
spec 34 5270 1810
spec 11336 51 11337
spec 11331 272 11338
+ 5270 6214
+ 589 51
+ 11087 11341
= 11342 11247
+ 1 589
= 1493 11344
spec 15 272 1810
spec 11345 51 11346
refl 11340
law 11348
subst 11343 6214 11327 11347 11349
+ 11196 1
+ 11087 1493
= 11351 11352
+ 11126 5
+ 11354 1
= 11355 11332
all 11356
spec 23 5270 1810
spec 11357 272 11358
spec 11353 51 11359
subst 11326 11340 11328 11350 11360
subst 11326 11328 11193 11339 11361
s 11192
= 1 11325
+ 11192 0
s 11365
+ 11196 0
s 11367
= 11368 198
add0 11192
law 11370
refl 11366
law 11372
subst 11369 11365 11192 11371 11373
addS 11192 0
law 11375
subst 11326 11366 11363 11374 11376
refl 11324
law 11378
subst 11364 11324 11363 11377 11379
= 9282 198
= 9281 1
* 6200 272
* 11327 589
= 11384 1
+ 272 5270
spec 11345 5270 11346
+ 10720 5270
* 51 589
+ 11389 11087
+ 1 11087
= 11390 11391
spec 56 272 1810
refl 11388
law 11394
subst 11392 10720 272 11393 11395
* 11327 1
+ 55 1273
= 11397 11398
+ 51 5
* 11400 1
+ 55 59
= 11401 11402
all 11403
spec 80 51 1810
spec 11404 132 11405
spec 11399 272 11406
subst 11385 11388 11386 11396 11407
subst 11385 11386 11192 11387 11408
= 9281 5951
= 640 1
= 1 6214
= 6214 1
+ 132 0
s 11414
= 5817 198
add0 132
law 11417
refl 11415
law 11419
subst 11416 11414 132 11418 11420
addS 132 0
law 11422
subst 11413 11415 638 11421 11423
refl 6212
law 11425
subst 11412 6212 638 11424 11426
subst 11411 6212 6200 6217 11427
refl 9250
law 11429
subst 11410 638 6200 11428 11430
subst 11382 11383 11192 11409 11431
refl 9251
law 11433
subst 11381 9250 11192 11432 11434
subst 11323 11363 11324 11380 11435
subst 11323 11324 11193 11362 11436
refl 11320
law 11438
subst 11322 9251 11193 11437 11439
= 11050 9287
spec 10576 1 10577
refl 11046
law 11443
subst 11441 8 13 11442 11444
subst 11191 11320 11194 11440 11445
subst 11191 11194 11085 11319 11446
refl 11047
law 11448
subst 11190 11046 11085 11447 11449
subst 11080 11086 11078 11189 11450
subst 11079 11047 11078 11451 11449
+ 11075 11201
+ 6671 132
+ 11089 11454
+ 17 11455
+ 11456 11204
= 11457 1
+ 3153 11074
+ 11071 11459
+ 1 11460
+ 5 11461
+ 927 11455
+ 11088 11463
+ 5 11464
+ 17 11465
= 11466 1
+ 5 11460
+ 1 11468
+ 17 11464
+ 5 11470
= 11471 8
= 11470 1
+ 5 11459
+ 11071 11474
+ 17 11463
+ 11088 11476
= 11477 11107
+ 17 11114
+ 927 25
= 11479 11480
+ 5 118
= 11142 11482
all 11483
spec 34 5 1810
spec 11484 3153 11485
spec 11481 11074 11486
refl 11475
law 11488
subst 11478 11474 11076 11487 11489
+ 17 11107
+ 11088 25
= 11491 11492
spec 11484 11071 11485
spec 11493 11459 11494
subst 11473 11475 11077 11490 11495
refl 11469
law 11497
subst 11472 11468 11077 11496 11498
spec 11484 1 11485
spec 32 11460 11500
subst 11467 11469 11078 11499 11501
+ 11074 11201
+ 5 11503
+ 11455 11204
+ 17 11505
= 11506 25
= 11505 1
+ 3153 11073
+ 11071 11509
+ 1 11510
+ 11072 11511
+ 927 11454
+ 11088 11513
+ 5 11514
+ 11089 11515
= 11516 1
+ 11072 11510
+ 1 11518
+ 11089 11514
+ 5 11520
= 11521 8
= 11520 1
+ 11072 11509
+ 11071 11524
+ 11089 11513
+ 11088 11526
= 11527 11107
+ 11089 11114
+ 11089 1
+ 927 11530
= 11529 11531
+ 11127 1
+ 5 11533
= 11130 11534
all 11535
spec 34 11072 1810
spec 11536 3153 11537
spec 11532 11073 11538
refl 11525
law 11540
subst 11528 11524 11459 11539 11541
+ 11089 11107
+ 11088 11530
= 11543 11544
spec 11536 11071 11537
spec 11545 11509 11546
subst 11523 11525 11460 11542 11547
refl 11519
law 11549
subst 11522 11518 11460 11548 11550
+ 11089 8
+ 5 11530
= 11552 11553
spec 11536 1 11537
spec 11554 11510 11555
subst 11517 11519 11461 11551 11556
+ 11073 11201
+ 11072 11558
+ 11454 11204
+ 11089 11560
= 11561 11530
= 11560 1
+ 3153 117
+ 11071 11564
+ 1 11565
+ 273 11566
+ 927 132
+ 11088 11568
+ 5 11569
+ 6671 11570
= 11571 1
+ 273 11565
+ 1 11573
+ 6671 11569
+ 5 11575
= 11576 8
= 11575 1
+ 273 11564
+ 11071 11579
+ 6671 11568
+ 11088 11581
= 11582 11107
+ 6671 11114
+ 927 11123
= 11584 11585
+ 7485 8
+ 7485 1
+ 5 11588
= 11587 11589
all 11590
spec 34 273 1810
spec 11591 3153 11592
spec 11586 117 11593
refl 11580
law 11595
subst 11583 11579 11509 11594 11596
+ 6671 11107
+ 11088 11123
= 11598 11599
spec 11591 11071 11592
spec 11600 11564 11601
subst 11578 11580 11510 11597 11602
refl 11574
law 11604
subst 11577 11573 11510 11603 11605
+ 6671 8
+ 5 11123
= 11607 11608
spec 11591 1 11592
spec 11609 11565 11610
subst 11572 11574 11511 11606 11611
+ 117 11201
+ 273 11613
+ 132 11204
+ 6671 11615
= 11616 11123
= 11615 1
+ 117 11200
+ 1 11619
+ 132 11203
+ 5 11621
= 11622 8
= 11621 1
+ 117 3153
+ 11071 11625
+ 132 927
+ 11088 11627
= 11628 11107
= 133 10016
spec 15 117 1810
spec 11630 3153 11631
refl 11626
law 11633
subst 11629 11625 11564 11632 11634
+ 132 11107
+ 11088 133
= 11636 11637
+ 272 8
+ 5 1334
= 11639 11640
all 11641
spec 34 117 1810
spec 11642 11071 11643
spec 11638 3153 11644
subst 11624 11626 11565 11635 11645
refl 11620
law 11647
subst 11623 11619 11565 11646 11648
spec 11642 1 11643
spec 6207 11200 11650
subst 11618 11620 11566 11649 11651
refl 11614
law 11653
subst 11617 11613 11566 11652 11654
+ 11454 1
+ 6671 133
= 11656 11657
+ 7485 5
+ 11659 1
= 11660 11587
all 11661
spec 23 273 1810
spec 11662 117 11663
spec 11658 11201 11664
subst 11563 11614 11567 11655 11665
subst 11563 11567 11511 11612 11666
refl 11559
law 11668
subst 11562 11558 11511 11667 11669
+ 11455 1
+ 11089 11656
= 11671 11672
spec 11132 11073 11133
spec 11673 11201 11674
subst 11508 11559 11512 11670 11675
subst 11508 11512 11461 11557 11676
refl 11504
law 11678
subst 11507 11503 11461 11677 11679
+ 11456 1
+ 17 11671
= 11681 11682
spec 11144 11074 11145
spec 11683 11201 11684
subst 11458 11504 11462 11680 11685
subst 11458 11462 11078 11502 11686
+ 11075 9842
+ 11456 11063
= 11689 11681
= 11063 1
* 11193 1
* 11197 5
= 11693 1
* 11192 1
+ 55 11695
* 11196 5
+ 238 11697
= 11698 1
+ 1 11695
+ 5 11697
= 11701 8
= 11697 1
+ 5320 1273
* 11087 5
+ 11705 7409
= 11706 1
+ 11071 1273
+ 11088 7409
= 11709 11107
= 1544 5951
spec 66 272 1810
spec 11711 1 11712
refl 11708
law 11714
subst 11710 1273 3153 11713 11715
+ 1 7409
= 11706 11717
= 11705 1
* 132 3153
* 272 927
= 11721 1
* 3130 272
* 273 1
* 5 1273
= 11724 11725
spec 85 132 6081
spec 11726 272 11727
* 1418 272
* 5301 589
= 11730 5951
spec 5263 1 5264
refl 11729
law 11733
subst 11731 1418 3130 11732 11734
= 1 11730
spec 7413 1 7414
spec 5304 272 11737
subst 11736 11729 11720 11738 11734
subst 11722 11729 11723 11735 11739
subst 11722 11723 11071 11728 11740
* 272 7409
= 11742 1273
refl 5321
law 11744
subst 11743 1273 3153 11713 11745
* 11087 1
* 272 1544
= 11747 11748
spec 7413 272 7414
spec 11749 1 11750
subst 11719 5321 11720 11746 11751
subst 11719 11720 11071 11741 11752
refl 11704
law 11754
subst 11718 5320 11071 11753 11755
subst 11707 11708 11200 11716 11756
* 11196 1
+ 11747 1544
= 11758 11759
* 11354 1
* 11126 1
+ 11762 59
= 11761 11763
all 11764
spec 80 5270 1810
spec 11765 272 11766
spec 11760 1 11767
subst 11703 11704 11200 11757 11768
refl 11700
law 11770
subst 11702 11695 11200 11769 11771
+ 1 11697
= 11698 11773
refl 11696
law 11775
subst 11774 55 1 2544 11776
subst 11699 11700 11201 11772 11777
* 11197 1
+ 55 11758
= 11779 11780
spec 11404 11192 11405
spec 11781 1 11782
subst 11694 11696 11201 11778 11783
= 11063 64
subst 11785 9251 11193 11437 11066
subst 11691 11692 11201 11784 11786
refl 11688
law 11788
subst 11690 9842 11201 11787 11789
+ 1 11063
= 11069 11791
= 11060 1
= 11060 10016
= 11059 1
= 11059 70
refl 11053
law 11797
subst 11796 9251 11193 11437 11798
subst 11795 11227 11082 11272 11799
refl 11054
law 11801
subst 11794 11053 11082 11800 11802
subst 11793 11110 11075 11148 11803
+ 11054 9842
refl 11805
law 11806
subst 11792 11054 11075 11804 11807
subst 11070 11688 11453 11790 11808
subst 11070 11453 11078 11687 11809
subst 11070 11078 11047 11452 11810
subst 11062 9842 17 11068 11811
subst 11052 11054 589 11058 11812
mp 11048 11049 11813
intro 11814
mp 11045 1810 11815
intro 11816
gen 11817
mp 11039 1810 11818
intro 11819
dne 11820
mp 11036 1810 11821
intro 11822
gen 11823
mp 542 11031 11824
intro 11825
dne 11826
mp 556 11025 11827
intro 11828
intro 11829
intro 11830
gen 11831
gen 11832
gen 11833
gen 11834
gen 11835
mp 566 11018 11836
intro 11837
+ 5257 17
* 743 11839
+ 117 11840
= 11841 1
* 1 5278
* 1 4597
* 117 117
* 17 11845
* 1 11846
+ 17 4597
+ 5 11848
+ 11847 11849
+ 11844 11850
+ 11843 11851
+ 64 11852
* 5 11839
+ 11854 117
* 11855 638
+ 11856 17
= 1 11857
= 11857 1
+ 11847 11848
+ 11844 11860
+ 11843 11861
+ 64 11862
+ 11863 5
* 5 5259
* 132 132
* 117 11866
* 5 11867
+ 117 2545
+ 11868 11869
+ 5267 11870
+ 11865 11871
+ 4364 11872
+ 11873 17
= 11874 1
+ 11862 5
+ 64 11876
+ 11872 17
+ 4364 11878
+ 4364 1
= 11879 11880
= 11878 1
+ 11861 5
+ 11843 11883
+ 11871 17
+ 11865 11885
+ 11865 1
= 11886 11887
= 11885 1
+ 11860 5
+ 11844 11890
+ 11870 17
+ 5267 11892
+ 5267 1
= 11893 11894
= 11892 1
+ 11848 5
+ 11847 11897
+ 11869 17
+ 11868 11899
+ 11868 1
= 11900 11901
= 11899 1
+ 5 4597
+ 17 11904
+ 117 25
+ 17 118
= 11906 11907
spec 6208 5 6209
spec 11908 4597 11909
+ 4597 5
+ 17 11911
+ 2545 17
+ 117 11913
= 11914 118
+ 2545 1
+ 1 2545
= 11916 11917
spec 15 4597 1810
spec 11918 5 11919
refl 11912
law 11921
subst 11915 11911 11904 11920 11922
+ 11869 1
+ 117 11916
= 11924 11925
spec 6227 4597 6228
spec 11926 5 11927
subst 11903 11912 11905 11923 11928
subst 11903 11905 11849 11910 11929
refl 11898
law 11931
subst 11902 11897 11849 11930 11932
+ 11870 1
+ 11868 11924
= 11934 11935
* 272 272
* 132 11937
* 17 11938
+ 11939 5
+ 11940 1
+ 11939 8
= 11941 11942
all 11943
spec 23 11847 1810
spec 11944 11848 11945
spec 11936 5 11946
subst 11896 11898 11850 11933 11947
refl 11891
law 11949
subst 11895 11890 11850 11948 11950
+ 11871 1
+ 5267 11934
= 11952 11953
* 17 5270
+ 11955 5
+ 11956 1
+ 11955 8
= 11957 11958
all 11959
spec 23 11844 1810
spec 11960 11860 11961
spec 11954 5 11962
subst 11889 11891 11851 11951 11963
refl 11884
law 11965
subst 11888 11883 11851 11964 11966
+ 11872 1
+ 11865 11952
= 11968 11969
* 17 874
+ 11971 5
+ 11972 1
+ 11971 8
= 11973 11974
all 11975
spec 23 11843 1810
spec 11976 11861 11977
spec 11970 5 11978
subst 11882 11884 11852 11967 11979
refl 11877
law 11981
subst 11881 11876 11852 11980 11982
+ 11873 1
+ 4364 11968
= 11984 11985
+ 11911 1
+ 4597 8
= 11987 11988
all 11989
spec 23 64 1810
spec 11990 11862 11991
spec 11986 5 11992
subst 11875 11877 11853 11983 11993
= 11857 42
= 11856 1
+ 11844 17
+ 64 11997
* 11998 6144
+ 5267 117
+ 4364 12000
* 12001 6200
= 12002 1
+ 64 11843
+ 12004 11861
+ 4364 11865
+ 12006 1
+ 4364 11887
= 12007 12008
spec 11990 11843 11991
spec 12009 11861 12010
* 64 6144
* 11997 6144
+ 12012 12013
* 4364 6200
* 12000 6200
+ 12015 12016
= 12017 1
+ 12004 12013
+ 12006 12016
= 12020 12007
= 12016 1
+ 11844 11847
+ 12023 11848
+ 5267 11868
+ 12025 1
+ 5267 11901
= 12026 12027
spec 11960 11847 11961
spec 12028 11848 12029
* 11844 6144
* 17 6144
+ 12031 12032
* 5267 6200
* 117 6200
+ 12034 12035
= 12036 1
+ 12023 12032
+ 12025 12035
= 12039 12026
= 12035 1
+ 11240 4597
* 117 51
+ 12043 2545
= 12044 11917
spec 53 17 1810
refl 12042
law 12047
subst 12045 11240 17 12046 12048
* 117 309
+ 12043 331
= 12050 12051
* 132 8
+ 3011 1418
= 12053 12054
all 12055
spec 74 17 1810
spec 12056 51 12057
spec 12052 117 12058
subst 12041 12042 11848 12049 12059
refl 12038
law 12061
subst 12040 12032 11848 12060 12062
+ 1 12035
= 12036 12064
= 12034 1
* 11844 51
* 11844 117
+ 12067 12068
* 5267 51
* 5267 132
+ 12070 12071
= 12072 1
+ 11844 12068
+ 5267 12071
= 12075 11894
= 12071 1
* 4597 117
* 1 12078
* 2545 132
* 5 12080
= 12081 59
* 2545 1
* 117 1418
= 12083 12084
all 6092
spec 86 17 1810
spec 12086 117 12087
spec 12085 117 12088
refl 12079
law 12090
subst 12082 12078 11846 12089 12091
* 5267 1
* 5 12083
= 12093 12094
spec 85 4597 6081
spec 12095 117 12096
subst 12077 12079 11847 12092 12097
refl 12074
law 12099
subst 12076 12068 11847 12098 12100
+ 1 12071
= 12072 12102
spec 53 11844 1810
refl 12069
law 12105
subst 12103 12067 11844 12104 12106
subst 12073 12074 12023 12101 12107
* 5267 309
+ 12070 12093
= 12109 12110
* 11955 8
* 11955 5
* 11955 1
+ 12113 12114
= 12112 12115
all 12116
spec 74 11844 1810
spec 12117 51 12118
spec 12111 117 12119
subst 12066 12069 12023 12108 12120
refl 12033
law 12122
subst 12065 12031 12023 12121 12123
subst 12037 12038 12024 12063 12124
* 12000 1
+ 12093 331
= 12126 12127
* 11956 1
+ 12114 59
= 12129 12130
all 12131
spec 80 11844 1810
spec 12132 17 12133
spec 12128 6144 12134
subst 12022 12033 12024 12125 12135
subst 12022 12024 11861 12030 12136
refl 12019
law 12138
subst 12021 12013 11861 12137 12139
+ 1 12016
= 12017 12141
= 12015 1
* 64 51
* 64 117
+ 12144 12145
* 4364 51
* 4364 132
+ 12147 12148
= 12149 1
+ 64 12145
+ 4364 12148
= 12152 11880
* 4364 1
* 5 70
= 12154 12155
spec 85 5 6081
spec 12156 117 12157
refl 12151
law 12159
subst 12153 12145 11843 12158 12160
+ 1 12148
= 12149 12162
spec 53 64 1810
refl 12146
law 12165
subst 12163 12144 64 12164 12166
subst 12150 12151 12004 12161 12167
* 4364 309
+ 12147 12154
= 12169 12170
* 4597 8
* 4597 5
* 4597 1
+ 12173 12174
= 12172 12175
all 12176
spec 74 64 1810
spec 12177 51 12178
spec 12171 117 12179
subst 12143 12146 12004 12168 12180
refl 12014
law 12182
subst 12142 12012 12004 12181 12183
subst 12018 12019 12005 12140 12184
* 12001 1
+ 12154 12126
= 12186 12187
* 11911 1
+ 12174 59
= 12189 12190
all 12191
spec 80 64 1810
spec 12192 11997 12193
spec 12188 6144 12194
subst 12003 12014 12005 12185 12195
subst 12003 12005 11863 12011 12196
* 11998 376
* 12001 638
= 12199 12186
= 638 1
spec 11630 51 11631
= 1 6212
= 6212 1
= 11415 198
add0 117
law 12206
refl 6179
law 12208
subst 12205 5925 117 12207 12209
addS 117 0
law 12211
subst 12204 6179 376 12210 12212
refl 6175
law 12214
subst 12203 6175 376 12213 12215
subst 12201 6175 6144 12202 12216
refl 12198
law 12218
subst 12200 376 6144 12217 12219
* 1 638
= 11856 12221
= 11855 1
+ 64 11844
+ 12224 17
+ 4364 5267
+ 12226 1
+ 4364 11894
= 12227 12228
spec 11990 11844 11991
spec 12229 17 12230
= 11855 6171
= 11854 1
* 1 11904
* 5 25
+ 4364 59
= 12235 12236
spec 73 5 11290
spec 12237 4597 12238
= 11854 59
= 11839 1
= 11839 42
spec 5292 17 5293
refl 522
law 12244
subst 12242 426 4597 12243 12245
subst 12241 11911 11904 11920 12246
refl 525
law 12248
subst 12240 522 11904 12247 12249
subst 12233 12234 12224 12239 12250
refl 526
law 12252
subst 12232 525 12224 12251 12253
subst 12223 12225 11998 12231 12254
refl 527
law 12256
subst 12222 526 11998 12255 12257
subst 11996 12198 11999 12220 12258
subst 11996 11999 11863 12197 12259
refl 528
law 12261
subst 11995 527 11863 12260 12262
subst 11859 11864 11853 11994 12263
subst 11858 528 11853 12264 12262
+ 11847 11904
+ 11844 12266
+ 11843 12267
+ 64 12268
+ 17 12269
+ 17 2545
+ 11868 12271
+ 5267 12272
+ 11865 12273
+ 4364 12274
+ 117 12275
= 12276 1
+ 17 12268
+ 64 12278
+ 117 12274
+ 4364 12280
= 12281 11880
= 12280 1
+ 17 12267
+ 11843 12284
+ 117 12273
+ 11865 12286
= 12287 11887
= 12286 1
+ 17 12266
+ 11844 12290
+ 117 12272
+ 5267 12292
= 12293 11894
= 12292 1
+ 11847 11905
+ 117 12271
+ 11868 12297
= 12298 11901
refl 12296
law 12300
subst 12299 11905 11849 11910 12301
+ 117 11901
+ 11868 118
= 12303 12304
spec 6208 11847 6209
spec 12305 11904 12306
subst 12295 12296 11850 12302 12307
refl 12291
law 12309
subst 12294 12290 11850 12308 12310
+ 117 11894
+ 5267 118
= 12312 12313
spec 6208 11844 6209
spec 12314 12266 12315
subst 12289 12291 11851 12311 12316
refl 12285
law 12318
subst 12288 12284 11851 12317 12319
+ 117 11887
+ 11865 118
= 12321 12322
spec 6208 11843 6209
spec 12323 12267 12324
subst 12283 12285 11852 12320 12325
refl 12279
law 12327
subst 12282 12278 11852 12326 12328
+ 117 11880
+ 4364 118
= 12330 12331
spec 6208 64 6209
spec 12332 12268 12333
subst 12277 12279 11853 12329 12334
= 11841 118
= 11840 1
+ 1 1048
+ 51 12338
* 12339 11904
+ 5 5273
+ 51 12341
* 12342 12271
= 12343 1
+ 11843 12023
+ 64 12345
+ 11904 12346
+ 11865 12025
+ 4364 12348
+ 12271 12349
= 12350 1
+ 11847 4597
+ 11844 12352
+ 11843 12353
+ 64 12354
+ 5 12355
+ 11868 2545
+ 5267 12357
+ 11865 12358
+ 4364 12359
+ 17 12360
= 12361 1
+ 5 12354
+ 64 12363
+ 17 12359
+ 4364 12365
= 12366 11880
= 12365 1
+ 5 12353
+ 11843 12369
+ 17 12358
+ 11865 12371
= 12372 11887
= 12371 1
+ 5 12352
+ 11844 12375
+ 17 12357
+ 5267 12377
= 12378 11894
+ 17 11901
+ 11868 25
= 12380 12381
spec 11484 11847 11485
spec 12382 4597 12383
refl 12376
law 12385
subst 12379 12375 12266 12384 12386
+ 17 11894
+ 5267 25
= 12388 12389
spec 11484 11844 11485
spec 12390 12352 12391
subst 12374 12376 12267 12387 12392
refl 12370
law 12394
subst 12373 12369 12267 12393 12395
+ 17 11887
+ 11865 25
= 12397 12398
spec 11484 11843 11485
spec 12399 12353 12400
subst 12368 12370 12268 12396 12401
refl 12364
law 12403
subst 12367 12363 12268 12402 12404
+ 17 11880
+ 4364 25
= 12406 12407
spec 11484 64 11485
spec 12408 12354 12409
subst 12362 12364 12269 12405 12410
+ 4597 12346
+ 5 12412
+ 2545 12349
+ 17 12414
= 12415 25
= 12414 1
+ 4597 12345
+ 64 12418
+ 2545 12348
+ 4364 12420
= 12421 11880
= 12420 1
+ 4597 12023
+ 11843 12424
+ 2545 12025
+ 11865 12426
= 12427 11887
= 12426 1
+ 4597 11847
+ 11844 12430
+ 2545 11868
+ 5267 12432
= 12433 11894
spec 11918 11847 11919
refl 12431
law 12436
subst 12434 12430 12352 12435 12437
+ 2545 11894
+ 5267 11916
= 12439 12440
+ 5270 8
+ 5270 1
+ 5 12443
= 12442 12444
all 12445
spec 34 4597 1810
spec 12446 11844 12447
spec 12441 11847 12448
subst 12429 12431 12353 12438 12449
refl 12425
law 12451
subst 12428 12424 12353 12450 12452
+ 2545 11887
+ 11865 11916
= 12454 12455
spec 12446 11843 12447
spec 12456 12023 12457
subst 12423 12425 12354 12453 12458
refl 12419
law 12460
subst 12422 12418 12354 12459 12461
+ 2545 11880
+ 4364 11916
= 12463 12464
spec 12446 64 12447
spec 12465 12345 12466
subst 12417 12419 12355 12462 12467
refl 12413
law 12469
subst 12416 12412 12355 12468 12470
+ 12271 1
+ 17 11916
= 12472 12473
spec 11144 4597 11145
spec 12474 12346 12475
subst 12351 12413 12356 12471 12476
subst 12351 12356 12269 12411 12477
* 51 11904
* 12338 11904
+ 12479 12480
* 51 12271
* 12341 12271
+ 12482 12483
= 12484 1
+ 11904 12480
+ 12271 12483
= 12487 12472
= 12483 1
+ 11843 11847
+ 12224 12490
+ 11865 11868
+ 12226 12492
= 12493 1
+ 11844 12490
+ 64 12495
+ 5267 12492
+ 4364 12497
= 12498 11880
+ 5267 11887
+ 11865 11894
= 12500 12501
+ 11955 1
+ 5 12503
= 11958 12504
all 12505
spec 34 11844 1810
spec 12506 11843 12507
spec 12502 11847 12508
refl 12496
law 12510
subst 12499 12495 12345 12509 12511
spec 12229 12490 12230
subst 12494 12496 12346 12512 12513
* 1048 11904
+ 12234 12515
* 5 12271
* 5273 12271
+ 12517 12518
= 12519 1
+ 12224 12515
+ 12226 12518
= 12522 12227
= 12518 1
* 1048 5
* 1048 4597
+ 12525 12526
* 5273 17
* 5273 2545
+ 12528 12529
= 12530 1
+ 11843 12526
+ 11865 12529
= 12533 11887
= 12529 1
* 117 4597
* 1 12536
* 132 2545
* 5 12538
= 12539 59
= 12538 1
* 426 117
* 5257 132
= 12543 3130
refl 12542
law 12545
subst 12544 426 4597 12243 12546
= 1 12543
* 5257 1
* 132 331
= 12549 12550
spec 5305 17 5306
spec 12551 117 12552
subst 12548 12542 12536 12553 12546
subst 12541 12542 12078 12547 12554
subst 12541 12078 11846 12089 12555
refl 12537
law 12557
subst 12540 12536 11846 12556 12558
spec 6080 4597 6082
subst 12535 12537 11847 12559 12560
refl 12532
law 12562
subst 12534 12526 11847 12561 12563
+ 1 12529
= 12530 12565
= 12528 1
* 1 153
* 5 151
= 12569 59
refl 12568
law 12571
subst 12570 153 5278 5294 12572
spec 6080 5 6082
subst 12567 12568 11843 12573 12574
refl 12527
law 12576
subst 12566 12525 11843 12575 12577
subst 12531 12532 12490 12564 12578
* 5273 25
+ 12528 6078
= 12580 12581
* 5275 8
* 5275 5
* 5275 1
+ 12584 12585
= 12583 12586
all 12587
spec 74 1048 1810
spec 12588 5 12589
spec 12582 4597 12590
subst 12524 12527 12490 12579 12591
refl 12521
law 12593
subst 12523 12515 12490 12592 12594
+ 1 12518
= 12519 12596
refl 12516
law 12598
subst 12597 12234 12224 12239 12599
subst 12520 12521 12491 12595 12600
* 12341 1
+ 59 6078
= 12602 12603
spec 79 1048 11315
spec 12604 11904 12605
subst 12489 12516 12491 12601 12606
subst 12489 12491 12346 12514 12607
refl 12486
law 12609
subst 12488 12480 12346 12608 12610
+ 1 12483
= 12484 12612
= 12482 1
* 51 4597
+ 238 12615
* 51 2545
+ 2354 12617
= 12618 1
+ 5 12615
+ 17 12617
= 12621 25
spec 56 4597 1810
refl 12620
law 12624
subst 12622 12615 4597 12623 12625
+ 1 12617
= 12618 12627
spec 56 5 1810
refl 12616
law 12630
subst 12628 238 5 12629 12631
subst 12619 12620 11904 12626 12632
* 51 25
+ 2354 55
= 12634 12635
* 51 8
+ 238 55
= 12637 12638
all 12639
spec 74 51 1810
spec 12640 5 12641
spec 12636 4597 12642
subst 12614 12616 11904 12633 12643
refl 12481
law 12645
subst 12613 12479 11904 12644 12646
subst 12485 12486 12347 12611 12647
* 12342 1
+ 55 12602
= 12649 12650
spec 11404 12338 11405
spec 12651 11904 12652
subst 12344 12481 12347 12648 12653
subst 12344 12347 12269 12478 12654
* 12339 522
* 12342 11839
= 12657 12649
refl 12656
law 12659
subst 12658 522 11904 12247 12660
* 1 11839
= 11840 12662
= 743 1
+ 12338 51
+ 12341 51
= 12666 1
+ 51 1048
+ 1 12668
+ 5 309
+ 51 8
= 12670 12671
spec 34 1 1810
spec 33 51 12673
spec 12672 1048 12674
+ 1048 51
+ 1 12676
+ 5273 51
+ 5 12678
= 12679 8
+ 5273 1
+ 1 5273
= 12681 12682
spec 15 1048 1810
spec 12683 51 12684
refl 12677
law 12686
subst 12680 12676 12668 12685 12687
+ 12341 1
+ 5 12681
= 12689 12690
spec 22 1048 11186
spec 12691 51 12692
subst 12667 12677 12669 12688 12693
subst 12667 12669 12339 12675 12694
s 12338
= 1 12666
+ 12338 0
s 12698
+ 12341 0
s 12700
= 12701 198
add0 12338
law 12703
refl 12699
law 12705
subst 12702 12698 12338 12704 12706
addS 12338 0
law 12708
subst 12667 12699 12696 12707 12709
refl 12665
law 12711
subst 12697 12665 12696 12710 12712
= 743 198
= 645 1
* 6144 1
* 6200 5
= 12717 1
+ 55 331
+ 238 3011
= 12720 1
+ 1 331
+ 5 3011
= 12723 8
refl 12722
law 12725
subst 12724 331 1048 6085 12726
+ 1 3011
= 12720 12728
refl 12719
law 12730
subst 12729 55 1 2544 12731
subst 12721 12722 12338 12727 12732
* 6200 1
+ 55 1418
= 12734 12735
spec 11404 117 11405
spec 12736 1 12737
subst 12718 12719 12338 12733 12738
= 645 64
refl 381
law 12741
subst 12740 376 6144 12217 12742
subst 12715 12716 12338 12739 12743
refl 521
law 12745
subst 12714 381 12338 12744 12746
subst 12664 12696 12665 12713 12747
subst 12664 12665 12339 12695 12748
refl 523
law 12750
subst 12663 521 12339 12749 12751
subst 12337 12656 12340 12661 12752
subst 12337 12340 12269 12655 12753
refl 524
law 12755
subst 12336 523 12269 12754 12756
subst 11842 12270 11853 12335 12757
subst 11842 11853 528 12265 12758
gen 12759
gen 12760
gen 12761
gen 12762
mp 533 11838 12763
intro 12764
imp 500 10607
all 12766
imp 12767 89
all 12768
imp 12769 89
imp 209 12770
all 12771
spec 12771 1 1810
spec 97 1 1810
mp 97 12773 12774
intro 12775
imp 380 10607
all 12777
imp 12778 89
all 12779
imp 12780 89
imp 456 12781
imp 12771 12782
all 12783
= 7 0
imp 12785 89
all 12786
imp 12787 89
imp 12788 511
all 12789
imp 12790 89
all 12791
imp 12792 89
imp 102 12793
ind 12771
* 6 117
s 12796
* 12797 1
* 258 0
s 12799
= 12798 12800
imp 12801 89
all 12802
imp 12803 89
imp 12788 12804
all 12805
spec 12791 0 1810
spec 186 1 1810
imp 102 191
imp 256 12809
= 742 17
imp 12811 89
all 12812
imp 12813 89
imp 113 6988
imp 12814 12815
all 12816
spec 130 198 1810
spec 12817 0 12818
spec 12810 1 12819
mp 12788 12820 1810
mp 102 12821 3023
mp 185 12808 12822
intro 12823
dne 12824
intro 12825
gen 12826
mp 12806 12807 12827
intro 12828
intro 12829
mp 12794 12795 12830
spec 9801 5 9802
mp 107 12832 9804
mp 456 12833 1810
mp 209 1810 12834
= 7 638
imp 12836 89
all 12837
imp 12838 89
* 9282 17
s 12840
= 10617 12841
imp 12842 89
all 12843
imp 12844 89
imp 12839 12845
all 12846
imp 12847 89
all 12848
imp 12849 89
* 461 5
= 12851 10813
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
= 118 117
imp 12858 89
all 12859
imp 12860 89
* 591 5
= 12862 10824
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 10598 12869
imp 10752 12870
imp 9280 12871
imp 9277 12872
imp 8839 3589
imp 322 12874
all 12875
* 762 5
s 10849
= 12877 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 456 12885
imp 9407 12886
imp 12876 12887
imp 9326 12888
all 12889
= 309 596
imp 12891 89
all 12892
imp 12893 89
imp 441 3645
imp 322 12895
all 12896
* 795 5
* 8548 1
s 12899
= 12898 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 456 12907
imp 452 12908
imp 12897 12909
imp 12894 12910
all 12911
all 12912
spec 477 117 1810
spec 12913 17 12914
spec 12890 17 12915
spec 12873 5 12916
mp 437 12917 1810
mp 448 12918 1810
spec 97 17 1810
mp 12861 12919 12920
mp 817 12921 1810
= 7 640
imp 12923 89
all 12924
imp 12925 89
* 10954 17
s 12927
= 10986 12928
imp 12929 89
all 12930
imp 12931 89
imp 12926 12932
all 12933
imp 12934 89
all 12935
imp 12936 89
= 7 866
imp 12938 89
all 12939
imp 12940 89
* 9551 1
* 9582 17
s 12943
= 12942 12944
imp 12945 89
all 12946
imp 12947 89
imp 12941 12948
all 12949
imp 12950 89
all 12951
imp 12952 89
* 132 12928
+ 12954 17
* 10954 12955
s 12956
= 10986 12957
imp 12958 89
all 12959
imp 12960 89
imp 12926 12961
all 12962
* 17 10813
+ 12964 1
spec 12951 12965 1810
* 795 1
= 12967 5
imp 12968 89
all 12969
imp 12970 89
s 11063
* 10666 12972
* 117 12972
+ 12974 5
* 9282 12975
s 12976
= 1 12957
* 10954 1
s 12979
* 132 12980
+ 12981 1
* 10954 12982
s 12983
* 10956 12980
= 12984 12985
* 9582 1
s 12987
* 5 12988
+ 12989 1
* 9582 12990
s 12991
* 9582 5
s 12993
* 12994 12988
= 12992 12995
all 12996
spec 488 9282 1810
spec 12997 117 12998
spec 12986 5 12999
refl 12977
law 13001
subst 12978 12977 12973 13000 13002
imp 2674 89
* 10956 12928
= 10986 13005
imp 13006 89
all 13007
imp 13008 89
* 9582 272
s 13010
= 12967 13011
imp 13012 89
all 13013
imp 13014 89
* 13011 5
= 12967 13016
imp 13017 89
all 13018
imp 13019 89
imp 13015 13020
= 10906 17
imp 13022 89
all 13023
imp 13024 89
= 10906 69
imp 13026 89
all 13027
imp 13028 89
imp 13025 13029
all 13030
* 198 589
s 13032
spec 342 13033 1810
spec 13031 10666 13034
spec 13021 12972 13035
= 7 272
imp 13037 89
all 13038
imp 13039 89
= 12942 13011
imp 13041 89
all 13042
imp 13043 89
imp 10983 13044
spec 13045 1 1810
spec 214 132 10550
spec 345 1 1810
spec 344 132 13048
mp 12926 13049 1810
mp 3566 13047 13050
mp 13004 13051 1810
mp 13040 13046 13052
mp 10990 13036 13053
mp 13009 1810 13054
intro 13055
* 9582 117
s 13057
* 13011 13058
= 12942 13059
imp 13060 89
all 13061
imp 13062 89
subst 2841 1 132 1810 2843
* 866 767
s 13065
* 13066 1
= 13067 5
imp 13068 89
all 13069
imp 13070 89
* 12972 10666
= 1 13005
* 10956 1
* 1 10956
= 13074 13075
spec 66 10666 1810
spec 13076 12972 13077
refl 12973
law 13079
subst 13073 12973 13072 13078 13080
* 8518 1
= 13082 12928
imp 13083 89
all 13084
imp 13085 89
= 13067 13058
imp 13087 89
all 13088
imp 13089 89
* 13058 5
= 13067 13091
imp 13092 89
all 13093
imp 13094 89
imp 13090 13095
* 1286 800
s 13097
* 13098 1
= 13099 17
imp 13100 89
all 13101
imp 13102 89
= 13099 69
imp 13104 89
all 13105
imp 13106 89
imp 13103 13107
all 13108
spec 342 8489 1810
spec 13109 12972 13110
spec 13096 10666 13111
* 8489 17
= 13113 12972
spec 13084 17 1810
mp 13114 13115 1810
intro 13116
mp 13086 13112 13117
subst 13071 13072 12973 13081 13118
subst 13063 132 1 13064 13119
mp 13009 1810 13120
intro 13121
mp 13004 13056 13122
intro 13123
dne 13124
subst 12971 12973 12977 13003 13125
intro 13126
gen 13127
mp 12963 12966 13128
intro 13129
mp 12953 1810 13130
intro 13131
gen 13132
mp 12854 1810 13133
intro 13134
dne 13135
mp 12937 1810 13136
intro 13137
gen 13138
mp 12857 12922 13139
intro 13140
dne 13141
mp 12850 1810 13142
intro 13143
gen 13144
mp 12769 12835 13145
intro 13146
dne 13147
intro 13148
intro 13149
gen 13150
mp 12784 12831 13151
mp 12772 12776 13152
intro 13153
intro 13154
gen 13155
gen 13156
mp 520 12765 13157
intro 13158
s 153
* 17 13160
+ 13161 5
* 117 13162
s 13163
= 13164 1
* 17 17
* 5 13166
* 1 13167
+ 1369 4364
+ 13168 13169
+ 51 13170
s 426
* 13172 13160
= 1 13173
= 13173 1
+ 51 4364
+ 51 1369
* 13176 13177
+ 51 4597
+ 51 5278
* 13179 13180
= 13181 1
+ 13168 4364
+ 13177 13183
* 5 11846
+ 13185 4597
+ 13180 13186
= 13187 1
+ 1369 13183
+ 51 13189
+ 5278 13186
+ 51 13191
= 13192 309
+ 13185 1
+ 5278 13194
+ 5278 1
+ 13185 13196
= 13195 13197
+ 5259 8
+ 5259 1
+ 5 13200
= 13199 13201
all 13202
spec 34 1369 1810
spec 13203 13168 13204
spec 13198 4364 13205
refl 13190
law 13207
subst 13193 13189 13170 13206 13208
+ 13180 1
+ 51 13196
= 13210 13211
+ 11400 1
= 13213 12671
all 13214
spec 23 51 1810
spec 13215 1369 13216
spec 13212 13183 13217
subst 13188 13190 13171 13209 13218
* 51 13177
* 4364 13177
+ 13220 13221
* 51 13180
* 4597 13180
+ 13223 13224
= 13225 1
+ 13177 13221
+ 13180 13224
= 13228 13210
= 13224 1
+ 4364 13168
+ 4597 1
+ 1 4597
= 13232 13233
spec 15 4364 1810
spec 13234 13168 13235
* 4364 1369
+ 12147 13237
* 4597 51
* 4597 5278
+ 13239 13240
= 13241 1
+ 4364 13237
+ 4597 13240
= 13244 13232
= 13240 1
* 1 13166
* 5 13247
* 5 11845
* 17 13249
= 13250 1
* 64 13166
spec 12156 13166 12157
* 59 13166
* 69 11845
* 1 11845
= 13255 13256
= 70 1369
spec 66 5 1810
spec 13258 1 13259
refl 13254
law 13261
subst 13257 59 64 13260 13262
= 1 13255
spec 5286 1 5287
spec 84 13166 13265
subst 13264 13254 13248 13266 13262
subst 13251 13254 13252 13263 13267
subst 13251 13252 13168 13253 13268
* 17 1369
* 5 13270
* 117 5278
* 17 13272
= 13273 70
= 13272 1
* 1369 17
* 5278 1
* 5 331
= 13277 13278
spec 85 17 6081
spec 13279 17 13280
* 70 17
* 153 117
= 13283 1048
= 331 1048
spec 66 17 1810
spec 13285 1 13286
refl 13282
law 13288
subst 13284 70 1369 13287 13289
= 1 13283
spec 12086 1 12087
spec 5285 17 13292
subst 13291 13282 13270 13293 13289
subst 13275 13282 13276 13290 13294
subst 13275 13276 13247 13281 13295
refl 13271
law 13297
subst 13274 13270 13247 13296 13298
* 17 331
= 12174 13300
spec 5286 17 5287
spec 13301 1369 13302
subst 13246 13271 13248 13299 13303
subst 13246 13248 13168 13269 13304
refl 13243
law 13306
subst 13245 13237 13168 13305 13307
+ 1 13240
= 13241 13309
spec 53 4364 1810
refl 13238
law 13312
subst 13310 12147 4364 13311 13313
subst 13242 13243 13231 13308 13314
* 4597 309
+ 13239 12174
= 13316 13317
* 2545 8
+ 5269 12083
= 13319 13320
all 13321
spec 74 4364 1810
spec 13322 51 13323
spec 13318 1369 13324
subst 13230 13238 13231 13315 13325
subst 13230 13231 13183 13236 13326
refl 13227
law 13328
subst 13229 13221 13183 13327 13329
+ 1 13224
= 13225 13331
= 13223 1
* 51 51
* 51 1369
+ 13334 13335
* 51 5278
+ 13334 13337
= 13338 1
+ 51 13335
+ 51 13337
= 13341 309
spec 56 1369 1810
refl 13340
law 13344
subst 13342 13335 1369 13343 13345
+ 1 13337
= 13338 13347
spec 56 51 1810
refl 13336
law 13350
subst 13348 13334 51 13349 13351
subst 13339 13340 13177 13346 13352
* 51 309
+ 13334 55
= 13354 13355
spec 12640 51 12641
spec 13356 1369 13357
subst 13333 13336 13177 13353 13358
refl 13222
law 13360
subst 13332 13220 13177 13359 13361
subst 13226 13227 13184 13330 13362
* 13179 1
+ 55 12174
= 13364 13365
spec 11404 4364 11405
spec 13366 13177 13367
subst 13182 13222 13184 13363 13368
subst 13182 13184 13171 13219 13369
* 13176 479
* 13179 13160
= 13372 13364
= 13160 1
+ 1369 51
+ 1 5278
= 13196 13376
spec 15 1369 1810
spec 13377 51 13378
s 1369
+ 5278 51
= 1 13381
= 13381 1
+ 1369 0
s 13384
+ 5278 0
s 13386
= 13387 198
add0 1369
law 13389
refl 13385
law 13391
subst 13388 13384 1369 13390 13392
addS 1369 0
law 13394
subst 13383 13385 13380 13393 13395
refl 13375
law 13397
subst 13382 13375 13380 13396 13398
= 13160 198
refl 479
law 13401
subst 13400 70 1369 13287 13402
subst 13374 13380 13375 13399 13403
subst 13374 13375 13177 13379 13404
refl 13371
law 13406
subst 13373 479 13177 13405 13407
* 1 13160
= 13173 13409
= 13172 1
+ 4364 51
spec 13234 51 13235
s 4364
+ 4597 51
= 1 13415
= 13415 1
+ 4364 0
s 13418
+ 4597 0
s 13420
= 13421 198
add0 4364
law 13423
refl 13419
law 13425
subst 13422 13418 4364 13424 13426
addS 4364 0
law 13428
subst 13417 13419 13414 13427 13429
refl 13412
law 13431
subst 13416 13412 13414 13430 13432
= 13172 198
spec 13285 5 13286
refl 484
law 13436
subst 13434 69 4364 13435 13437
subst 13411 13414 13412 13433 13438
subst 13411 13412 13176 13413 13439
refl 485
law 13441
subst 13410 484 13176 13440 13442
subst 13175 13371 13178 13408 13443
subst 13175 13178 13171 13370 13444
subst 13174 485 13171 13445 13442
+ 13170 51
+ 5278 4597
+ 13185 13448
+ 13449 51
= 13450 1
+ 51 13169
+ 13168 13452
+ 13185 309
+ 51 13194
= 13454 13455
* 17 11867
+ 13457 8
+ 13457 1
+ 5 13459
= 13458 13460
all 13461
spec 34 13168 1810
spec 13462 51 13463
spec 13456 13169 13464
+ 13169 51
+ 13168 13466
+ 13448 51
+ 13185 13468
= 13469 13194
= 13468 1
+ 1369 13176
+ 5278 309
= 13473 13211
spec 13203 51 13204
spec 13474 4364 13475
+ 1369 13412
+ 5278 13415
= 13478 13196
refl 13477
law 13480
subst 13479 13412 13176 13413 13481
+ 13448 1
+ 5278 13232
= 13483 13484
+ 5259 5
+ 13486 1
= 13487 13199
all 13488
spec 23 1369 1810
spec 13489 4364 13490
spec 13485 51 13491
subst 13471 13477 13472 13482 13492
subst 13471 13472 13452 13476 13493
refl 13467
law 13495
subst 13470 13466 13452 13494 13496
+ 13449 1
+ 13185 13483
= 13498 13499
+ 13457 5
+ 13501 1
= 13502 13458
all 13503
spec 23 13168 1810
spec 13504 13169 13505
spec 13500 51 13506
subst 13451 13467 13453 13497 13507
subst 13451 13453 13171 13465 13508
s 13170
= 1 13450
+ 13170 0
s 13512
+ 13449 0
s 13514
= 13515 198
add0 13170
law 13517
refl 13513
law 13519
subst 13516 13512 13170 13518 13520
addS 13170 0
law 13522
subst 13451 13513 13510 13521 13523
refl 13447
law 13525
subst 13511 13447 13510 13524 13526
= 13164 198
= 13163 1
* 1 4364
+ 13530 5
+ 1 13531
* 17 13532
* 5 4597
+ 13534 17
+ 5 13535
* 117 13536
= 13537 1
* 17 13531
+ 70 13539
* 117 13535
+ 153 13541
= 13542 1
+ 1369 13539
+ 5278 13541
= 13545 13196
= 13541 1
* 17 13530
+ 13548 69
* 117 13534
+ 13550 426
= 13551 1
+ 13168 69
+ 13185 426
= 13554 13194
refl 13553
law 13556
subst 13555 69 4364 13435 13557
+ 1 426
= 13551 13559
= 13550 1
* 17 4364
* 1 13562
* 5 12536
= 13564 59
= 12536 1
* 4364 17
spec 13301 17 13302
* 69 17
= 12542 1048
refl 13569
law 13571
subst 13570 69 4364 13435 13572
= 1 12542
* 117 70
= 1225 13575
spec 12086 5 12087
spec 13576 17 13577
subst 13574 13569 13562 13578 13572
subst 13566 13569 13567 13573 13579
subst 13566 13567 13167 13568 13580
refl 13563
law 13582
subst 13565 13562 13167 13581 13583
* 1369 4364
spec 13279 4364 13280
* 70 4364
* 153 4597
= 13588 11844
refl 13587
law 13590
subst 13589 70 1369 13287 13591
= 1 13588
spec 5285 4364 13292
subst 13593 13587 13548 13594 13591
subst 13561 13587 13585 13592 13595
subst 13561 13585 13563 13586 13596
subst 13561 13563 13168 13584 13597
refl 13549
law 13599
subst 13560 13548 13168 13598 13600
subst 13552 13553 13183 13558 13601
+ 13534 1
* 117 13603
+ 13550 331
= 13604 13605
spec 12056 13530 12057
spec 13606 5 13607
subst 13547 13549 13183 13602 13608
refl 13544
law 13610
subst 13546 13539 13183 13609 13611
+ 1 13541
= 13542 13613
refl 13540
law 13615
subst 13614 70 1369 13287 13616
subst 13543 13544 13189 13612 13617
spec 12056 1 12057
spec 11253 13531 13619
subst 13538 13540 13189 13618 13620
subst 13538 13189 13170 13206 13621
= 13163 331
= 13162 1
+ 13531 1
+ 13535 5
= 13626 1
+ 13530 13
+ 13534 8
+ 5 13603
= 13629 13630
* 17 2545
+ 13632 8
+ 13632 1
+ 5 13634
= 13633 13635
all 13636
spec 34 13530 1810
spec 13637 1 13638
spec 13631 5 13639
+ 13530 8
+ 13534 18
= 13642 13603
refl 13641
law 13644
subst 13643 8 13 11442 13645
+ 13535 1
+ 13534 25
= 13647 13648
+ 13632 5
+ 13650 1
= 13651 13633
all 13652
spec 23 13530 1810
spec 13653 5 13654
spec 13649 1 13655
subst 13627 13641 13628 13646 13656
subst 13627 13628 13532 13640 13657
= 13162 13
= 13161 1
* 5 13177
* 17 13180
= 13662 1
+ 5 13530
spec 10576 13530 10577
* 5 1369
+ 11237 13666
* 17 5278
+ 11240 13668
= 13669 1
+ 5 13666
+ 17 13668
= 13672 25
= 13668 1
* 64 17
spec 12156 17 12157
* 59 17
* 69 117
= 13678 1048
refl 13677
law 13680
subst 13679 59 64 13260 13681
= 1 13678
spec 84 17 13265
subst 13683 13677 13666 13684 13681
subst 13674 13677 13675 13682 13685
subst 13674 13675 13530 13676 13686
refl 13671
law 13688
subst 13673 13666 13530 13687 13689
+ 1 13668
= 13669 13691
refl 13667
law 13693
subst 13692 11237 5 5892 13694
subst 13670 13671 13664 13690 13695
spec 11269 1369 11270
subst 13663 13667 13664 13696 13697
subst 13663 13664 13531 13665 13698
= 13161 70
refl 480
law 13701
subst 13700 479 13177 13405 13702
subst 13660 13661 13531 13699 13703
refl 481
law 13705
subst 13659 480 13531 13704 13706
subst 13624 13625 13532 13658 13707
refl 482
law 13709
subst 13623 481 13532 13708 13710
subst 13529 13533 13170 13622 13711
refl 483
law 13713
subst 13528 482 13170 13712 13714
subst 13165 13510 13447 13527 13715
subst 13165 13447 13171 13509 13716
subst 13165 13171 485 13446 13717
gen 13718
gen 13719
gen 13720
mp 489 13159 13721
intro 13722
* 7865 5
* 8489 1
s 13725
= 13724 13726
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
= 58 272
imp 13734 89
all 13735
spec 9279 198 1810
spec 313 1 1810
mp 313 13737 13738
= 118 132
imp 13740 89
all 13741
imp 13742 89
imp 712 191
imp 9130 13744
spec 12817 17 12818
spec 13745 117 13746
+ 198 5
= 13748 17
spec 498 5 1810
+ 6 17
= 13751 1
+ 51 13
+ 173 5
= 1 13754
= 13754 1
+ 6142 5
= 13757 1
+ 51 18
= 13759 309
refl 12671
law 13761
subst 13760 8 13 11442 13762
+ 6142 1
+ 51 25
= 13764 13765
spec 13215 5 13216
spec 13766 1 13767
subst 13758 12671 13753 13763 13768
= 13754 13
= 173 1
+ 5 51
spec 10576 51 10577
= 1 6170
= 6170 1
+ 5 0
s 13776
= 6178 198
add0 5
law 13779
refl 13777
law 13781
subst 13778 13776 5 13780 13782
addS 5 0
law 13784
subst 13775 13777 6 13783 13785
refl 13772
law 13787
subst 13774 13772 6 13786 13788
subst 13771 13772 11400 13773 13789
refl 7
law 13791
subst 13770 6 11400 13790 13792
subst 13756 13213 13753 13769 13793
subst 13755 7 13753 13794 13792
+ 309 5
spec 13215 1 13216
spec 13214 5 13797
= 13751 42
= 6 1
+ 1 51
spec 15 1 1810
spec 14 51 13802
= 1 13772
= 13772 1
+ 1 0
s 13806
= 13777 198
add0 1
law 13809
refl 13807
law 13811
subst 13808 13806 1 13810 13812
addS 1 0
law 13814
subst 13805 13807 198 13813 13815
refl 13801
law 13817
subst 13804 13801 198 13816 13818
subst 13800 13801 309 13803 13819
refl 13748
law 13821
subst 13799 198 309 13820 13822
subst 13752 13796 13753 13798 13823
subst 13752 13753 7 13795 13824
subst 13752 7 17 1810 13825
mp 13749 13750 13826
intro 13827
mp 500 13747 13828
mp 13743 13829 1810
mp 10598 13739 13830
* 9429 5
s 13082
= 13832 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
* 7865 1
* 7864 7864
* 7864 13842
s 13843
= 13841 13844
imp 13845 89
all 13846
= 309 7864
imp 13848 89
all 13849
imp 13850 89
spec 424 457 1810
= 309 645
imp 13853 89
all 13854
imp 13855 89
imp 322 13856
imp 10760 13857
spec 329 173 1810
spec 13858 272 13859
mp 10756 13860 10791
mp 9326 13861 1810
mp 13851 13852 13862
* 640 767
s 13864
* 13865 5
s 13067
= 13866 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
* 638 17
* 638 9428
* 13875 13876
+ 13877 5
* 9429 13878
= 13879 13833
imp 13880 89
all 13881
imp 13882 89
* 376 7864
* 5491 13884
+ 13885 1
spec 13872 13886 1810
* 7865 13886
* 8489 13885
s 13889
= 13888 13890
spec 13881 13885 1810
= 13879 1
* 7865 13885
+ 13894 13841
* 9429 13877
+ 13896 13832
= 13897 1
+ 13894 13844
* 9428 9428
* 9428 13900
s 13901
+ 13896 13902
= 13903 1
* 590 13885
s 13905
+ 13894 13906
* 8427 13877
s 13908
+ 13896 13909
= 13910 1
+ 7865 590
* 13912 13885
s 13913
+ 9429 8427
* 13915 13877
s 13916
* 1 13877
s 13918
= 13917 13919
= 1 8518
= 8518 1
+ 376 173
* 13923 589
s 13924
+ 638 376
* 13926 596
s 13927
= 13928 1
+ 7864 590
s 13930
= 1 13915
+ 9429 1
+ 9428 1
s 13934
= 13933 13935
spec 11 7864 1810
spec 13936 590 13937
refl 13912
law 13939
subst 13932 13912 13931 13938 13940
= 13928 198
* 13926 1
+ 648 381
= 13943 13944
+ 640 5
* 13946 1
+ 10030 59
= 13947 13948
all 13949
spec 80 376 1810
spec 13950 173 13951
spec 13945 589 13952
refl 13925
law 13954
subst 13942 13924 13930 13953 13955
subst 13929 13931 13912 13941 13956
s 5974
= 8518 13958
+ 376 17
s 13960
= 1 13926
addS 376 17
law 13963
refl 13923
law 13965
subst 13962 13923 13961 13964 13966
= 640 198
+ 638 117
= 1 13969
refl 13960
law 13971
subst 13970 13960 132 1810 13972
refl 638
law 13974
subst 13968 132 13960 13973 13975
subst 11411 13961 13923 13967 13976
refl 8489
law 13978
subst 13959 638 13923 13977 13979
subst 13922 13925 13912 13957 13980
subst 13921 8489 13912 13981 13979
refl 13914
law 13983
subst 13920 13912 8489 13982 13984
+ 13894 13905
s 13986
+ 13896 13908
s 13988
= 13989 198
= 1 13916
* 13915 1
* 9429 1
* 8427 1
+ 13993 13994
= 13992 13995
+ 13865 5
* 13997 1
* 13865 1
+ 13999 59
= 13998 14000
all 14001
spec 80 7865 1810
spec 14002 590 14003
spec 13996 13885 14004
refl 13913
law 14006
subst 13991 13913 13986 14005 14007
refl 13987
law 14009
subst 13990 13986 13913 14008 14010
addS 13894 13905
law 14012
subst 13911 13987 13914 14011 14013
subst 13911 13914 13890 13985 14014
+ 13896 198
= 13903 14016
= 1 13908
= 13908 1
* 173 5491
* 589 13884
* 14020 14021
* 596 13876
* 1 14023
= 14024 13901
* 376 13875
= 1 14026
= 14026 1
* 173 5
* 376 14029
* 376 17
* 638 14031
= 14032 648
refl 14030
law 14034
subst 14033 14029 589 1810 14035
+ 13534 5278
+ 4364 14037
+ 5 14038
= 1 14032
= 14032 1
+ 5 4364
* 6144 14042
* 6200 11848
= 14044 1
+ 14042 14037
+ 11848 1
+ 17 13232
= 14047 14048
spec 11144 4364 11145
spec 14049 14037 14050
* 51 14042
* 117 14042
+ 14052 14053
* 51 11848
* 132 11848
+ 14055 14056
= 14057 1
+ 14042 14053
+ 11848 14056
= 14060 14047
= 14056 1
+ 5278 13534
+ 1 5259
= 13200 14064
spec 15 5278 1810
spec 14065 13534 14066
* 117 4364
+ 153 14068
* 132 4597
+ 151 14070
= 14071 1
+ 5278 14068
+ 5259 14070
= 14074 13200
= 14070 1
* 5 426
* 17 5257
= 14078 70
refl 14077
law 14080
subst 14079 426 4597 12243 14081
* 5278 17
spec 5282 17 5288
* 153 17
* 151 117
= 14086 1048
refl 14085
law 14088
subst 14087 153 5278 5294 14089
= 1 14086
spec 5300 17 5307
subst 14091 14085 14068 14092 14089
subst 14076 14085 14083 14090 14093
subst 14076 14083 14077 14084 14094
subst 14076 14077 13534 14082 14095
refl 14073
law 14097
subst 14075 14068 13534 14096 14098
+ 1 14070
= 14071 14100
refl 14069
law 14102
subst 14101 153 5278 5294 14103
subst 14072 14073 14063 14099 14104
* 132 25
+ 151 1418
= 14106 14107
* 272 8
+ 5301 1273
= 14109 14110
all 14111
spec 74 117 1810
spec 14112 5 14113
spec 14108 4364 14114
subst 14062 14069 14063 14105 14115
subst 14062 14063 14037 14067 14116
refl 14059
law 14118
subst 14061 14053 14037 14117 14119
+ 1 14056
= 14057 14121
= 14055 1
* 51 4364
+ 238 14124
+ 2354 12615
= 14126 1
+ 5 14124
+ 17 12615
= 14129 25
spec 56 4364 1810
refl 14128
law 14132
subst 14130 14124 4364 14131 14133
+ 1 12615
= 14126 14135
refl 14125
law 14137
subst 14136 238 5 12629 14138
subst 14127 14128 14042 14134 14139
spec 12636 4364 12642
subst 14123 14125 14042 14140 14141
refl 14054
law 14143
subst 14122 14052 14042 14142 14144
subst 14058 14059 14046 14120 14145
spec 12736 14042 12737
subst 14045 14054 14046 14146 14147
subst 14045 14046 14039 14051 14148
* 6144 14029
* 6200 14031
= 14151 12734
= 14031 1
* 6142 5
* 6144 17
= 14155 1
+ 238 69
+ 2354 426
= 14158 1
+ 5 69
+ 17 426
= 14161 25
refl 14160
law 14163
subst 14162 69 4364 13435 14164
= 14158 13559
refl 14157
law 14167
subst 14166 238 5 12629 14168
subst 14159 14160 14042 14165 14169
= 12716 12719
spec 11404 17 11405
spec 14171 5 14172
subst 14156 14157 14042 14170 14173
= 14031 1369
refl 14029
law 14176
subst 14175 173 6142 6190 14177
subst 14153 14154 14042 14174 14178
refl 14150
law 14180
subst 14152 14029 14042 14179 14181
* 1 14031
= 14032 14183
subst 14184 376 6144 12217 14035
subst 14041 14150 14043 14182 14185
subst 14041 14043 14039 14149 14186
subst 14040 14030 14039 14187 14035
+ 5 5278
* 6142 14189
+ 17 5259
* 6144 14191
= 14192 1
+ 4364 13534
+ 14189 14194
+ 4597 13632
+ 14191 14196
= 14197 1
+ 5278 14194
+ 5 14199
+ 5259 14196
+ 17 14201
= 14202 25
= 14201 1
+ 4364 14063
+ 5259 13632
+ 4597 14206
= 14207 13232
refl 14205
law 14209
subst 14208 14063 14037 14067 14210
+ 5259 13232
+ 4597 13200
= 14212 14213
+ 874 8
+ 874 1
+ 5 14216
= 14215 14217
all 14218
spec 34 5278 1810
spec 14219 4364 14220
spec 14214 13534 14221
subst 14204 14205 14038 14211 14222
refl 14200
law 14224
subst 14203 14199 14038 14223 14225
+ 14191 1
+ 17 13200
= 14227 14228
spec 11144 5278 11145
spec 14229 14194 14230
subst 14198 14200 14039 14226 14231
* 51 14189
* 17 14189
+ 14233 14234
* 51 14191
* 117 14191
+ 14236 14237
= 14238 1
+ 14189 14234
+ 14191 14237
= 14241 14227
= 14237 1
+ 69 13668
* 117 5259
+ 426 14245
= 14246 1
+ 4364 13668
+ 4597 14245
= 14249 13232
= 14245 1
* 4364 117
spec 13301 117 13302
* 426 132
= 14254 3130
refl 13678
law 14256
subst 14255 69 4364 13435 14257
= 1 14254
spec 13576 117 13577
subst 14259 13678 13668 14260 14257
subst 14251 13678 14252 14258 14261
subst 14251 14252 13534 14253 14262
refl 14248
law 14264
subst 14250 13668 13534 14263 14265
+ 1 14245
= 14246 14267
refl 14244
law 14269
subst 14268 69 4364 13435 14270
subst 14247 14248 14194 14266 14271
* 117 25
+ 426 331
= 14273 14274
spec 12056 5 12057
spec 14275 5278 14276
subst 14243 14244 14194 14272 14277
refl 14240
law 14279
subst 14242 14234 14194 14278 14280
+ 1 14237
= 14238 14282
= 14236 1
+ 238 13337
* 51 5259
+ 2354 14286
= 14287 1
+ 5 13337
+ 17 14286
= 14290 25
spec 56 5278 1810
refl 14289
law 14293
subst 14291 13337 5278 14292 14294
+ 1 14286
= 14287 14296
refl 14285
law 14298
subst 14297 238 5 12629 14299
subst 14288 14289 14189 14295 14300
spec 12636 5278 12642
subst 14284 14285 14189 14301 14302
refl 14235
law 14304
subst 14283 14233 14189 14303 14305
subst 14239 14240 14195 14281 14306
spec 14171 14189 14172
subst 14193 14235 14195 14307 14308
subst 14193 14195 14039 14232 14309
* 6142 5491
* 6144 13875
= 14312 12716
= 13875 1
* 6144 5
* 6200 17
= 14316 1
+ 238 153
+ 2354 151
= 14319 1
+ 5 153
+ 17 151
= 14322 25
refl 14321
law 14324
subst 14323 153 5278 5294 14325
+ 1 151
= 14319 14327
refl 14318
law 14329
subst 14328 238 5 12629 14330
subst 14320 14321 14189 14326 14331
spec 12736 5 12737
subst 14317 14318 14189 14332 14333
= 13875 1369
refl 5491
law 14336
subst 14335 376 6144 12217 14337
subst 14314 14315 14189 14334 14338
refl 14311
law 14340
subst 14313 5491 14189 14339 14341
* 1 13875
= 14026 14343
refl 14020
law 14345
subst 14344 173 6142 6190 14346
subst 14028 14311 14190 14342 14347
subst 14028 14190 14039 14310 14348
subst 14028 14039 14030 14188 14349
subst 14028 14030 7864 14036 14350
subst 14027 14020 7864 14351 14346
* 9428 1
= 14353 13901
= 1 14023
= 14023 1
* 589 376
* 14357 7864
* 596 638
* 14359 9428
* 1 9428
= 14360 14361
= 1916 5974
spec 66 589 1810
spec 14363 376 14364
refl 14358
law 14366
subst 14362 14357 7864 14365 14367
= 1 14360
* 14359 1
* 596 648
= 14370 14371
* 767 5
* 14373 1
* 767 59
= 14374 14375
all 14376
spec 86 589 1810
spec 14377 376 14378
spec 14372 7864 14379
subst 14369 14358 14021 14380 14367
subst 14356 14358 13842 14368 14381
refl 14021
law 14383
subst 14355 14021 13842 14382 14384
refl 13843
law 14386
subst 14354 13842 14021 14385 14387
subst 14025 7864 14020 14352 14388
* 13875 1
* 8427 14390
* 14026 1916
= 14391 14392
* 8473 59
* 645 2162
= 14394 14395
all 14396
* 6792 59
* 1021 70
= 14398 14399
all 14400
all 14401
spec 432 173 1810
spec 14402 589 14403
spec 14397 5491 14404
spec 14393 13884 14405
subst 14019 14022 13843 14389 14406
refl 13905
law 14408
subst 14018 13905 13843 14407 14409
refl 13899
law 14411
subst 14017 13843 13905 14410 14412
subst 13904 13907 13890 14015 14413
+ 13896 1
= 13897 14415
refl 13895
law 14417
subst 14416 13841 13844 1810 14418
subst 13898 13899 13890 14414 14419
+ 13877 1
* 9429 14421
+ 13896 13993
= 14422 14423
* 13865 8
+ 13866 13999
= 14425 14426
all 14427
spec 74 7865 1810
spec 14428 13885 14429
spec 14424 1 14430
subst 13893 13895 13890 14420 14431
mp 13891 13892 14432
intro 14433
mp 13883 13887 14434
intro 14435
mp 13874 1810 14436
intro 14437
gen 14438
mp 13847 13863 14439
intro 14440
dne 14441
mp 13840 1810 14442
intro 14443
gen 14444
mp 13736 13831 14445
intro 14446
dne 14447
mp 13733 1810 14448
intro 14449
gen 14450
mp 455 1810 14451
intro 14452
dne 14453
intro 14454
intro 14455
intro 14456
intro 14457
gen 14458
gen 14459
gen 14460
gen 14461
mp 478 13723 14462
intro 14463
* 5257 69
= 14465 1
* 117 83
* 117 69
* 132 14468
= 14469 1
* 117 12155
* 151 153
= 1 14472
spec 5300 70 5307
refl 428
law 14475
subst 14473 428 14471 14474 14476
= 14469 1418
= 14468 1
* 17 153
= 1 14480
= 14480 1
= 14480 70
refl 12155
law 14484
subst 14483 70 1369 13287 14485
subst 14482 13666 13530 13687 14486
subst 14481 12155 13530 14487 14485
* 17 64
= 14068 1
* 1 69
= 14077 59
refl 14491
law 14493
subst 14492 69 4364 13435 14494
* 1369 5
spec 13279 5 13280
* 70 5
= 14085 1369
refl 14498
law 14500
subst 14499 70 1369 13287 14501
= 1 14085
spec 5285 5 13292
subst 14503 14498 14489 14504 14501
subst 14490 14498 14496 14502 14505
subst 14490 14496 14491 14497 14506
subst 14490 14491 13530 14495 14507
= 14468 331
refl 83
law 14510
subst 14509 59 64 13260 14511
subst 14479 14489 13530 14508 14512
subst 14479 13530 12155 14488 14513
refl 14467
law 14515
subst 14478 83 12155 14514 14516
subst 14470 14471 428 14477 14517
spec 12551 59 12552
subst 14466 14467 428 14518 14519
gen 14520
gen 14521
gen 14522
gen 14523
mp 433 14464 14524
intro 14525
spec 415 1 1810
mp 322 14527 1810
* 173 1
* 17 13166
s 14530
= 14529 14531
imp 14532 89
all 14533
imp 14534 89
s 59
* 6 14536
= 14537 419
spec 14533 14536 1810
s 64
* 198 14540
* 1 1
* 1 14542
s 14543
= 14541 14544
subst 1612 5 198 1810 2924
* 6 5
s 14547
* 8106 14548
= 14549 1
+ 14542 14543
+ 14542 14551
+ 14542 14552
+ 1 14553
+ 1 14554
+ 1 14555
+ 51 14556
+ 51 14557
* 198 198
* 198 14559
s 14560
* 6 6
* 6 14562
s 14563
= 1 14564
= 14564 1
+ 14557 51
+ 417 418
+ 417 14568
+ 417 14569
+ 5 14570
+ 5 14571
+ 5 14572
+ 51 14573
+ 14574 51
= 14575 1
+ 14556 51
+ 51 14577
+ 14573 51
+ 51 14579
= 14580 309
= 14579 1
+ 51 14555
+ 1 14583
spec 12672 14555 12674
+ 14555 51
+ 1 14586
+ 14572 51
+ 5 14588
= 14589 8
= 14588 1
+ 51 14554
+ 1 14592
spec 12672 14554 12674
+ 14554 51
+ 1 14595
+ 14571 51
+ 5 14597
= 14598 8
= 14597 1
+ 51 14553
+ 1 14601
spec 12672 14553 12674
+ 14553 51
+ 1 14604
+ 14570 51
+ 5 14606
= 14607 8
= 14606 1
+ 51 14552
+ 14542 14610
+ 417 309
+ 417 1
+ 51 14613
= 14612 14614
+ 13166 8
+ 13166 1
+ 5 14617
= 14616 14618
all 14619
spec 34 14542 1810
spec 14620 51 14621
spec 14615 14552 14622
+ 14552 51
+ 14542 14624
+ 14569 51
+ 417 14626
= 14627 14613
= 14626 1
+ 51 14551
+ 14542 14630
spec 14615 14551 14622
+ 14551 51
+ 14542 14633
+ 14568 51
+ 417 14635
= 14636 14613
= 14635 1
+ 51 14543
+ 14542 14639
spec 14615 14543 14622
+ 14543 51
+ 14542 14642
+ 418 51
+ 417 14644
= 14645 14613
+ 418 1
+ 1 418
= 14647 14648
spec 15 14543 1810
spec 14649 51 14650
refl 14643
law 14652
subst 14646 14642 14639 14651 14653
+ 14568 1
+ 417 14647
= 14655 14656
+ 13166 5
+ 14658 1
= 14659 14616
all 14660
spec 23 14542 1810
spec 14661 14543 14662
spec 14657 51 14663
subst 14638 14643 14640 14654 14664
subst 14638 14640 14630 14641 14665
refl 14634
law 14667
subst 14637 14633 14630 14666 14668
+ 14569 1
+ 417 14655
= 14670 14671
spec 14661 14551 14662
spec 14672 51 14673
subst 14629 14634 14631 14669 14674
subst 14629 14631 14610 14632 14675
refl 14625
law 14677
subst 14628 14624 14610 14676 14678
+ 14570 1
+ 417 14670
= 14680 14681
spec 14661 14552 14662
spec 14682 51 14683
subst 14609 14625 14611 14679 14684
subst 14609 14611 14601 14623 14685
refl 14605
law 14687
subst 14608 14604 14601 14686 14688
+ 14571 1
+ 5 14680
= 14690 14691
spec 22 14553 11186
spec 14692 51 14693
subst 14600 14605 14602 14689 14694
subst 14600 14602 14592 14603 14695
refl 14596
law 14697
subst 14599 14595 14592 14696 14698
+ 14572 1
+ 5 14690
= 14700 14701
spec 22 14554 11186
spec 14702 51 14703
subst 14591 14596 14593 14699 14704
subst 14591 14593 14583 14594 14705
refl 14587
law 14707
subst 14590 14586 14583 14706 14708
+ 14573 1
+ 5 14700
= 14710 14711
spec 22 14555 11186
spec 14712 51 14713
subst 14582 14587 14584 14709 14714
subst 14582 14584 14557 14585 14715
refl 14578
law 14717
subst 14581 14577 14557 14716 14718
+ 14574 1
+ 51 14710
= 14720 14721
spec 13215 14556 13216
spec 14722 51 14723
subst 14576 14578 14558 14719 14724
s 14557
= 1 14575
+ 14557 0
s 14728
+ 14574 0
s 14730
= 14731 198
add0 14557
law 14733
refl 14729
law 14735
subst 14732 14728 14557 14734 14736
addS 14557 0
law 14738
subst 14576 14729 14726 14737 14739
refl 14567
law 14741
subst 14727 14567 14726 14740 14742
= 14564 198
= 14563 1
+ 1 14542
+ 1 14746
+ 51 14747
* 309 14748
+ 5 417
+ 5 14750
+ 51 14751
* 11400 14752
= 14753 1
+ 1 14552
+ 14748 14755
+ 5 14569
+ 14752 14757
= 14758 1
+ 14747 14755
+ 51 14760
+ 14751 14757
+ 51 14762
= 14763 309
= 14762 1
+ 14746 14755
+ 1 14766
+ 14750 14757
+ 5 14768
= 14769 8
= 14768 1
+ 14542 14755
+ 1 14772
+ 417 14757
+ 5 14774
= 14775 8
+ 417 8
+ 5 14613
= 14777 14778
spec 14620 1 14621
spec 14779 14552 14780
refl 14773
law 14782
subst 14776 14772 14554 14781 14783
+ 14750 1
= 14785 14778
spec 22 14542 11186
spec 14786 14755 14787
subst 14771 14773 14555 14784 14788
refl 14767
law 14790
subst 14770 14766 14555 14789 14791
+ 14751 1
+ 5 14785
= 14793 14794
spec 22 14746 11186
spec 14795 14755 14796
subst 14765 14767 14556 14792 14797
refl 14761
law 14799
subst 14764 14760 14556 14798 14800
+ 14752 1
+ 51 14793
= 14802 14803
spec 13215 14747 13216
spec 14804 14755 14805
subst 14759 14761 14557 14801 14806
* 51 14748
* 1 14748
+ 14808 14809
* 51 14752
* 5 14752
+ 14811 14812
= 14813 1
+ 14748 14809
+ 14752 14812
= 14816 14802
= 14812 1
* 1 14747
+ 52 14819
* 5 14751
+ 11237 14821
= 14822 1
+ 1 14819
+ 5 14821
= 14825 8
= 14821 1
* 1 14746
+ 14542 14828
* 5 14750
+ 417 14830
= 14831 14613
* 5 8
+ 417 59
= 14833 14834
spec 73 1 11290
spec 14835 14542 14836
refl 14829
law 14838
subst 14832 14828 14551 14837 14839
spec 14835 14746 14836
subst 14827 14829 14552 14840 14841
refl 14824
law 14843
subst 14826 14819 14552 14842 14844
+ 1 14821
= 14822 14846
refl 14820
law 14848
subst 14847 52 1 2857 14849
subst 14823 14824 14755 14845 14850
spec 11304 14747 11305
subst 14818 14820 14755 14851 14852
refl 14815
law 14854
subst 14817 14809 14755 14853 14855
+ 1 14812
= 14813 14857
= 14811 1
* 51 14747
+ 13334 14860
* 51 14751
+ 13334 14862
= 14863 1
+ 51 14860
+ 51 14862
= 14866 309
= 14862 1
* 51 14746
+ 55 14869
* 51 14750
+ 238 14871
= 14872 1
+ 1 14869
+ 5 14871
= 14875 8
= 14871 1
* 51 14542
+ 55 14878
* 51 417
+ 238 14880
= 14881 1
+ 1 14878
+ 5 14880
= 14884 8
spec 56 14542 1810
refl 14883
law 14887
subst 14885 14878 14542 14886 14888
+ 1 14880
= 14881 14890
refl 14879
law 14892
subst 14891 55 1 2544 14893
subst 14882 14883 14746 14889 14894
spec 12640 1 12641
spec 12639 14542 14896
subst 14877 14879 14746 14895 14897
refl 14874
law 14899
subst 14876 14869 14746 14898 14900
+ 1 14871
= 14872 14902
refl 14870
law 14904
subst 14903 55 1 2544 14905
subst 14873 14874 14747 14901 14906
spec 12639 14746 14896
subst 14868 14870 14747 14907 14908
refl 14865
law 14910
subst 14867 14860 14747 14909 14911
+ 1 14862
= 14863 14913
refl 14861
law 14915
subst 14914 13334 51 13349 14916
subst 14864 14865 14748 14912 14917
spec 13356 14747 13357
subst 14859 14861 14748 14918 14919
refl 14810
law 14921
subst 14858 14808 14748 14920 14922
subst 14814 14815 14756 14856 14923
spec 11404 1 11405
spec 11403 14748 14925
subst 14754 14810 14756 14924 14926
subst 14754 14756 14557 14807 14927
* 309 14559
* 11400 14562
= 14930 11401
= 14562 1
* 309 309
* 11400 11400
= 14934 1
+ 309 14746
spec 13214 14746 13797
* 1 309
+ 13354 14938
* 51 11400
* 5 11400
+ 14940 14941
= 14942 1
+ 309 14938
+ 11400 14941
= 14945 13213
= 14941 1
+ 52 14542
+ 11237 417
+ 1 417
= 14949 14950
refl 14948
law 14952
subst 14951 52 1 2857 14953
spec 11304 1 11305
subst 14947 14948 14746 14954 14955
refl 14944
law 14957
subst 14946 14938 14746 14956 14958
+ 1 14941
= 14942 14960
= 14940 1
+ 13334 238
= 14963 1
+ 51 55
+ 51 238
= 14966 309
refl 14965
law 14968
subst 14967 55 1 2544 14969
+ 1 238
= 14963 14971
refl 13355
law 14973
subst 14972 13334 51 13349 14974
subst 14964 14965 309 14970 14975
spec 13356 1 13357
subst 14962 13355 309 14976 14977
refl 14939
law 14979
subst 14961 13354 309 14978 14980
subst 14943 14944 14936 14959 14981
spec 11403 309 14925
subst 14935 14939 14936 14982 14983
subst 14935 14936 14748 14937 14984
* 309 198
* 11400 6
= 14987 11401
refl 14986
law 14989
subst 14988 198 309 13820 14990
* 1 6
= 14562 14992
refl 14559
law 14994
subst 14993 198 309 13820 14995
subst 14932 14986 14933 14991 14996
subst 14932 14933 14748 14985 14997
refl 14929
law 14999
subst 14931 14559 14748 14998 15000
* 1 14562
= 14563 15002
refl 14560
law 15004
subst 15003 198 309 13820 15005
subst 14745 14929 14749 15001 15006
subst 14745 14749 14557 14928 15007
refl 14561
law 15009
subst 14744 14560 14557 15008 15010
subst 14566 14726 14567 14743 15011
subst 14566 14567 14558 14725 15012
subst 14565 14561 14558 15013 15010
+ 51 309
+ 51 14746
* 15015 15016
+ 51 11400
+ 51 14750
* 15018 15019
= 15020 1
+ 1 14755
+ 51 15022
+ 15016 15023
+ 5 14757
+ 51 15025
+ 15019 15026
= 15027 1
+ 14746 15023
+ 51 15029
+ 14750 15026
+ 51 15031
= 15032 309
= 15031 1
+ 14542 15023
+ 1 15035
+ 417 15026
+ 5 15037
= 15038 8
= 15037 1
+ 14542 15022
+ 51 15041
+ 417 15025
+ 51 15043
= 15044 309
= 15043 1
spec 14779 14755 14780
subst 15046 14773 14555 14784 15047
refl 15042
law 15049
subst 15045 15041 14555 15048 15050
spec 14615 15022 14622
subst 15040 15042 14583 15051 15052
refl 15036
law 15054
subst 15039 15035 14583 15053 15055
spec 14786 15023 14787
subst 15034 15036 14584 15056 15057
subst 15034 14584 14557 14585 15058
refl 15030
law 15060
subst 15033 15029 14557 15059 15061
+ 15019 1
+ 51 14785
= 15063 15064
spec 13215 14746 13216
spec 15065 15023 15066
subst 15028 15030 14558 15062 15067
* 51 15016
* 309 15016
+ 15069 15070
* 51 15019
* 11400 15019
+ 15072 15073
= 15074 1
+ 15016 15070
+ 15019 15073
= 15077 15063
= 15073 1
+ 1 14551
+ 15016 15080
+ 5 14568
+ 15019 15082
= 15083 1
+ 14746 15080
+ 51 15085
+ 14750 15082
+ 51 15087
= 15088 309
= 15087 1
+ 14542 15080
+ 1 15091
+ 417 15082
+ 5 15093
= 15094 8
spec 14779 14551 14780
refl 15092
law 15097
subst 15095 15091 14755 15096 15098
spec 14786 15080 14787
subst 15090 15092 15022 15099 15100
refl 15086
law 15102
subst 15089 15085 15022 15101 15103
spec 15065 15080 15066
subst 15084 15086 15023 15104 15105
* 1 15016
+ 15069 15107
* 5 15019
+ 15072 15109
= 15110 1
+ 15016 15107
+ 15019 15109
= 15113 15063
= 15109 1
+ 52 14828
+ 11237 14830
= 15117 1
+ 1 14828
+ 5 14830
= 15120 8
refl 15119
law 15122
subst 15121 14828 14551 14837 15123
+ 1 14830
= 15117 15125
refl 15116
law 15127
subst 15126 52 1 2857 15128
subst 15118 15119 15080 15124 15129
spec 11304 14746 11305
subst 15115 15116 15080 15130 15131
refl 15112
law 15133
subst 15114 15107 15080 15132 15134
+ 1 15109
= 15110 15136
= 15072 1
+ 13334 14869
+ 13334 14871
= 15140 1
+ 51 14869
+ 51 14871
= 15143 309
refl 15142
law 15145
subst 15144 14869 14746 14898 15146
= 15140 14902
refl 15139
law 15149
subst 15148 13334 51 13349 15150
subst 15141 15142 15016 15147 15151
spec 13356 14746 13357
subst 15138 15139 15016 15152 15153
refl 15108
law 15155
subst 15137 15069 15016 15154 15156
subst 15111 15112 15081 15135 15157
spec 11403 15016 14925
subst 15079 15108 15081 15158 15159
subst 15079 15081 15023 15106 15160
refl 15076
law 15162
subst 15078 15070 15023 15161 15163
+ 1 15073
= 15074 15165
refl 15071
law 15167
subst 15166 15069 15016 15154 15168
subst 15075 15076 15024 15164 15169
* 15018 1
+ 55 11401
= 15171 15172
spec 11404 309 11405
spec 15173 15016 15174
subst 15021 15071 15024 15170 15175
subst 15021 15024 14558 15068 15176
* 198 1
s 15178
* 15015 15179
* 15018 14548
= 15181 15171
= 14548 1
+ 14746 51
+ 14750 51
= 15185 1
+ 51 14542
+ 1 15187
spec 12672 14542 12674
+ 14542 51
+ 1 15190
+ 417 51
+ 5 15192
= 15193 8
= 14613 14950
spec 15 14542 1810
spec 15195 51 15196
refl 15191
law 15198
subst 15194 15190 15187 15197 15199
spec 14786 51 14787
subst 15186 15191 15188 15200 15201
subst 15186 15188 15016 15189 15202
s 14746
= 1 15185
+ 14746 0
s 15206
+ 14750 0
s 15208
= 15209 198
add0 14746
law 15211
refl 15207
law 15213
subst 15210 15206 14746 15212 15214
addS 14746 0
law 15216
subst 15186 15207 15204 15215 15217
refl 15184
law 15219
subst 15205 15184 15204 15218 15220
= 14548 198
= 14547 1
* 309 1
* 11400 5
= 15225 1
+ 55 14542
+ 238 417
= 15228 14950
refl 15227
law 15230
subst 15229 55 1 2544 15231
spec 11403 1 14925
subst 15226 15227 14746 15232 15233
= 14547 64
refl 15178
law 15236
subst 15235 198 309 13820 15237
subst 15223 15224 14746 15234 15238
refl 15179
law 15240
subst 15222 15178 14746 15239 15241
subst 15183 15204 15184 15221 15242
subst 15183 15184 15016 15203 15243
refl 15180
law 15245
subst 15182 15179 15016 15244 15246
* 1 14548
= 14549 15248
s 198
= 8106 1
+ 309 51
+ 11400 51
= 15253 1
+ 51 13801
+ 51 13772
= 15256 309
refl 15255
law 15258
subst 15257 13801 309 13803 15259
spec 13214 51 13797
subst 15254 15255 15015 15260 15261
s 309
= 1 15253
+ 309 0
s 15265
+ 11400 0
s 15267
= 15268 198
add0 309
law 15270
refl 15266
law 15272
subst 15269 15265 309 15271 15273
addS 309 0
law 15275
subst 15254 15266 15263 15274 15276
refl 15252
law 15278
subst 15264 15252 15263 15277 15279
= 8106 198
refl 15250
law 15282
subst 15281 198 309 13820 15283
subst 15251 15263 15252 15280 15284
subst 15251 15252 15015 15262 15285
* 15250 15179
refl 15287
law 15288
subst 15249 15250 15015 15286 15289
subst 14550 15180 15017 15247 15290
subst 14550 15017 14558 15177 15291
subst 14550 14558 14561 15014 15292
subst 14545 198 5 14546 15293
mp 14538 14539 15294
intro 15295
mp 14535 1810 15296
intro 15297
gen 15298
mp 201 14528 15299
intro 15300
dne 15301
intro 15302
gen 15303
mp 425 14526 15304
intro 15305
spec 203 1 1810
mp 322 2816 1810
mp 2812 15308 2844
intro 15309
mp 197 15307 15310
intro 15311
gen 15312
mp 416 15306 15313
intro 15314
imp 403 89
all 15316
= 9822 17
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 693 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
* 198 5
spec 393 15328 1810
spec 15327 17 15329
imp 701 89
all 15331
imp 15332 89
spec 15331 1 1810
imp 9829 701
* 458 1
+ 15336 5
= 15337 589
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 7589 15342
imp 15343 89
imp 15344 7598
all 15345
= 396 596
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 262 15351
imp 15352 89
= 596 264
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 262 15358
imp 15359 89
imp 15353 15360
all 15361
all 15362
spec 407 117 1810
spec 15363 17 15364
spec 15346 5 15365
spec 15335 1 15366
mp 403 15367 1810
mp 271 15334 15368
intro 15369
mp 15333 1810 15370
intro 15371
gen 15372
mp 15317 15330 15373
intro 15374
dne 15375
gen 15376
gen 15377
gen 15378
mp 414 15315 15379
intro 15380
mp 402 1810 9968
intro 15382
dne 15383
mp 262 1810 15384
mp 400 1810 1810
intro 15386
intro 15387
mp 402 1810 15388
intro 15389
dne 15390
spec 541 1 1810
= 1 9981
subst 15393 396 132 1810 9992
subst 4621 396 264 9993 15394
mp 265 15392 15395
intro 15396
mp 543 1810 15397
intro 15398
gen 15399
mp 399 15391 15400
intro 15401
dne 15402
mp 268 15385 15403
intro 15404
intro 15405
gen 15406
gen 15407
gen 15408
gen 15409
mp 408 15381 15410
intro 15411
= 382 173
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 380 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 392 15422
all 15423
= 7 173
imp 15425 89
all 15426
imp 15427 89
+ 14529 5
= 15429 0
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15428 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
ind 392
+ 58 0
= 15441 0
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 313 15446
imp 15447 89
spec 15437 0 1810
mp 313 1810 13738
* 198 0
+ 15451 0
= 15452 0
spec 15443 0 1810
* 6 0
+ 15455 0
= 15456 1
mul0 198
law 15458
add0 15451
law 15460
subst 15457 15451 0 15459 15461
mp 15453 15454 15462
intro 15463
mp 15445 15450 15464
intro 15465
mp 15448 15449 15466
intro 15467
mp 15439 15440 15468
+ 648 5
= 15470 376
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 12839 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
mp 386 1810 1810
intro 15481
intro 15482
mp 388 1810 15483
intro 15484
dne 15485
+ 10030 5
= 15487 638
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 12926 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
= 6 376
imp 15498 89
= 7803 638
imp 15500 89
all 15501
imp 15502 89
+ 648 173
= 15504 376
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 15503 15509
imp 15510 89
spec 15495 6 1810
imp 13771 89
= 7808 5
imp 15514 89
all 15515
imp 15516 89
imp 15513 15517
imp 6988 15518
spec 215 6 1810
spec 15519 376 15520
mp 9151 15521 1810
mp 15499 15522 1810
mp 15503 1810 15523
+ 381 6
= 15525 173
spec 15506 1 1810
+ 645 173
= 15528 1
s 382
s 10014
= 15531 198
refl 15530
law 15533
subst 15532 382 17 1810 15534
addS 381 5
law 15536
subst 15529 15530 173 15535 15537
mp 15526 15527 15538
intro 15539
mp 15508 15524 15540
intro 15541
mp 15511 15512 15542
intro 15543
mp 15497 1810 15544
intro 15545
+ 648 0
= 15547 376
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 10760 15552
imp 15553 89
spec 15495 0 1810
spec 313 117 1810
mp 10760 1810 15556
* 376 198
+ 15558 0
= 15559 173
spec 15549 198 1810
+ 10453 0
= 15562 1
+ 381 376
= 10294 1
+ 64 1
+ 64 173
= 15566 15567
= 1 638
= 1 173
refl 6
law 15571
subst 15570 6 376 1810 15572
refl 376
law 15574
subst 15569 376 6 15573 15575
+ 58 6
refl 15577
law 15578
subst 15568 6 376 15576 15579
subst 15565 15525 173 15538 15580
mulS 376 1
law 15582
add0 15558
law 15584
subst 15563 15558 15564 15583 15585
subst 15563 15564 173 15581 15586
mp 15560 15561 15587
intro 15588
mp 15551 15557 15589
intro 15590
mp 15554 15555 15591
intro 15592
mp 15497 1810 15593
intro 15594
mp 15499 15546 15595
intro 15596
dne 15597
mp 15497 1810 15598
intro 15599
gen 15600
mp 385 15486 15601
intro 15602
dne 15603
intro 15604
mp 388 1810 10184
intro 15606
dne 15607
mp 380 15605 15608
mp 15480 1810 15609
intro 15610
gen 15611
mp 391 1810 15612
intro 15613
dne 15614
intro 15615
gen 15616
mp 15424 15469 15617
gen 15618
mp 394 15412 15619
intro 15620
= 8 376
imp 15622 89
all 15623
imp 15624 89
imp 15625 361
imp 322 15626
all 15627
imp 15628 365
imp 15629 89
imp 15630 89
imp 322 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 373 15636
all 15637
imp 221 89
all 15639
imp 15640 89
imp 15641 361
imp 322 15642
all 15643
imp 15644 205
imp 15645 89
imp 15646 89
imp 322 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
ind 373
= 59 173
imp 15654 89
all 15655
imp 15656 89
imp 15641 15657
imp 322 15658
all 15659
imp 107 89
imp 15660 15661
imp 15662 89
imp 15663 89
imp 313 15664
imp 15665 89
spec 15650 198 1810
= 309 0
imp 15668 89
all 15669
imp 15670 89
spec 186 0 1810
spec 2829 1 2830
spec 2828 0 15673
mp 322 15674 1810
mp 15641 15675 1810
mp 15671 15672 15676
intro 15677
dne 15678
intro 15679
intro 15680
gen 15681
mp 15660 1810 15682
mp 107 15683 9804
intro 15684
mp 15663 15450 15685
intro 15686
mp 15666 15667 15687
intro 15688
mp 15652 15653 15689
= 8 638
imp 15691 89
all 15692
imp 15693 89
imp 15694 361
imp 322 15695
all 15696
imp 712 89
imp 15697 15698
imp 15699 89
imp 15700 89
imp 322 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
* 5 173
= 309 15707
imp 15708 89
all 15709
imp 15710 89
* 17 376
= 59 15712
imp 15713 89
all 15714
imp 15715 89
imp 15625 15716
imp 322 15717
all 15718
= 118 15707
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 15719 15724
imp 15725 89
imp 15726 89
imp 15711 15727
imp 15728 89
spec 15704 14992 1810
= 309 173
imp 15731 89
all 15732
imp 15733 89
spec 328 6 3174
mp 322 15735 1810
spec 313 5 1810
mp 15734 15736 15737
mp 15711 1810 15738
imp 15570 89
= 70 117
imp 15741 89
all 15742
imp 15743 89
= 70 153
imp 15745 89
all 15746
imp 15747 89
imp 15744 15748
spec 342 1 1810
spec 341 5 15750
spec 15749 173 15751
imp 441 493
imp 322 15753
spec 15754 1 1810
mp 322 15755 1810
spec 344 17 13048
spec 214 173 10550
mp 15625 15758 1810
mp 15740 15759 1810
mp 380 15757 15760
mp 357 15756 15761
mp 361 15752 15762
mp 15716 1810 15763
intro 15764
= 64 15707
spec 15714 5 1810
= 1369 15712
subst 2841 1 173 1810 2843
* 1 376
= 381 15770
spec 66 173 1810
spec 15771 5 15772
subst 15768 173 1 15769 15773
mp 15766 15767 15774
intro 15775
mp 15716 1810 15776
intro 15777
mp 15740 15765 15778
intro 15779
dne 15780
intro 15781
intro 15782
gen 15783
mp 15719 1810 15784
= 8 15707
imp 15786 89
all 15787
imp 15788 89
spec 3007 1 3008
spec 10705 14992 15790
mp 126 15791 1810
spec 352 1 1810
spec 351 6 15793
mp 15734 15794 15737
mp 15789 15792 15795
mp 15723 15785 15796
intro 15797
mp 15726 15739 15798
intro 15799
mp 15729 15730 15800
intro 15801
intro 15802
mp 126 1810 1810
intro 15804
intro 15805
mp 366 1810 15806
intro 15807
dne 15808
mp 126 15803 15809
intro 15810
mp 364 1810 1810
intro 15812
intro 15813
mp 366 1810 15814
intro 15815
dne 15816
mp 364 15811 15817
intro 15818
mp 367 1810 1810
intro 15820
intro 15821
mp 369 1810 15822
intro 15823
dne 15824
mp 367 15819 15825
intro 15826
mp 369 1810 9108
intro 15828
dne 15829
mp 322 15827 15830
intro 15831
mp 370 15832 1810
mp 15706 1810 15833
intro 15834
gen 15835
mp 372 1810 15836
intro 15837
dne 15838
intro 15839
gen 15840
mp 15638 15690 15841
gen 15842
mp 375 15621 15843
intro 15844
+ 11240 1
= 15846 69
imp 15847 89
all 15848
imp 15849 89
= 25 11240
imp 15851 89
all 15852
imp 15853 89
= 118 12043
imp 15855 89
all 15856
imp 15857 89
+ 12043 1
= 15859 5
imp 15860 89
all 15861
imp 15862 89
imp 15863 126
imp 15858 15864
spec 10706 11237 10707
spec 15865 59 15866
= 5 11237
spec 10557 11237 10558
= 1 11240
refl 11237
law 15871
subst 15870 11237 5 5892 15872
mp 15868 15869 15873
mp 15854 15867 15874
= 15859 153
imp 15876 89
all 15877
imp 15878 89
imp 322 15879
imp 12861 15880
= 152 3011
imp 15882 89
all 15883
imp 15884 89
imp 113 15885
imp 10752 15886
all 15887
+ 5313 1
= 15889 153
imp 15890 89
all 15891
imp 15892 89
imp 113 15893
imp 3595 15894
all 15895
all 15896
spec 162 5 1810
spec 15897 5 15898
spec 15888 51 15899
spec 15881 1 15900
mp 9143 15901 9145
mp 322 15902 1810
mp 15850 15875 15903
intro 15904
gen 15905
gen 15906
mp 353 15845 15907
intro 15908
+ 6170 1
= 15910 13772
imp 15911 89
all 15912
imp 15913 89
= 6225 18
imp 15915 89
all 15916
imp 15917 89
imp 15918 1319
all 15919
spec 171 5 1810
spec 15920 1 15921
spec 169 51 15922
= 174 13772
imp 15924 89
all 15925
imp 15926 89
= 15910 173
imp 15928 89
all 15929
imp 15930 89
+ 6175 1
= 15932 376
imp 15933 89
all 15934
imp 15935 89
= 15932 5
imp 15937 89
all 15938
imp 15939 89
imp 6988 15940
imp 15936 15941
+ 6212 1
= 15943 17
imp 15944 89
all 15945
imp 15946 89
= 15943 5
imp 15948 89
all 15949
imp 15950 89
imp 113 15951
imp 15947 15952
all 15953
spec 130 13772 1810
spec 15954 6 15955
spec 15942 13801 15956
= 13772 6
imp 13775 15940
spec 115 13772 1810
spec 15959 6 15960
subst 15570 6 11400 13790 15572
subst 13775 11400 6 15962 13773
mp 15958 15961 15963
mp 15931 15957 15964
= 7 13772
imp 15966 89
all 15967
imp 15968 89
= 742 173
imp 15970 89
all 15971
imp 15972 89
imp 191 6988
imp 15973 15974
spec 7001 198 7002
spec 15975 13801 15976
mp 178 15977 1810
= 198 13801
imp 13800 191
spec 115 198 1810
spec 15980 13801 15981
subst 13804 13801 309 13803 13818
subst 13800 309 13801 15983 13820
mp 15979 15982 15984
mp 15969 15978 15985
mp 15927 15965 15986
mp 15914 15923 15987
intro 15988
gen 15989
gen 15990
mp 346 15909 15991
intro 15992
= 1418 426
imp 15994 89
all 15995
imp 15996 89
* 117 64
= 15998 69
spec 15995 64 1810
* 132 4364
= 16001 1
* 331 5
* 3011 17
= 16004 1369
refl 16003
law 16006
subst 16005 331 17 1810 16007
= 1 16004
spec 6092 5 6093
subst 16009 16003 15998 16010 16007
subst 16002 16003 69 16008 16011
mp 15999 16000 16012
intro 16013
mp 15997 1810 16014
intro 16015
gen 16016
mp 334 1810 16017
intro 16018
dne 16019
intro 16020
gen 16021
gen 16022
gen 16023
mp 343 15993 16024
intro 16025
+ 13334 1
= 16027 69
imp 16028 89
all 16029
imp 16030 89
= 309 13334
imp 16032 89
all 16033
imp 16034 89
= 16027 5
imp 16036 89
all 16037
imp 16038 89
imp 16039 322
imp 16035 16040
spec 2829 13334 2830
spec 16041 59 16042
= 51 13334
imp 2865 322
spec 115 51 1810
spec 16045 13334 16046
= 1 13334
refl 13334
law 16049
subst 16048 13334 51 13349 16050
mp 16044 16047 16051
mp 16035 16043 16052
= 16027 153
imp 16054 89
all 16055
imp 16056 89
imp 322 16057
imp 570 16058
= 10771 3011
imp 16060 89
all 16061
imp 16062 89
imp 113 16063
imp 437 16064
all 16065
spec 10786 5 10787
spec 16066 51 16067
spec 16059 1 16068
mp 318 16069 1810
mp 322 16070 1810
mp 16031 16053 16071
intro 16072
intro 16073
gen 16074
gen 16075
mp 330 16026 16076
intro 16077
imp 102 313
spec 180 0 1810
spec 16079 1 16080
mp 102 16081 3023
gen 16082
mp 314 16078 16083
intro 16084
= 51 245
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 243 16090
imp 16091 89
= 51 264
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 262 16097
imp 16098 89
s 5273
+ 16100 1
= 16101 278
imp 16102 89
all 16103
imp 16104 89
+ 283 5273
= 51 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16105 16111
imp 16112 89
imp 16099 16113
imp 256 16114
all 16115
all 16116
imp 16092 89
imp 16117 16118
imp 16119 89
imp 16120 89
imp 16092 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
spec 305 51 1810
s 13334
= 237 16128
imp 16129 89
all 16130
imp 16131 89
* 1 16128
+ 16133 51
= 51 16134
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 16132 16139
imp 16140 89
* 173 51
s 16142
= 7 16143
imp 16144 89
all 16145
imp 16146 89
* 1 16143
+ 16148 5
= 51 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16147 16154
imp 16155 89
s 5278
+ 16157 1
* 276 51
s 16159
= 16158 16160
imp 16161 89
all 16162
imp 16163 89
* 1 16160
+ 16165 5278
= 51 16166
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16164 16171
imp 16172 89
imp 16156 16173
imp 256 16174
all 16175
all 16176
imp 16141 89
imp 16177 16178
imp 16179 89
imp 16180 89
imp 16141 16181
imp 16182 89
spec 16124 51 1810
+ 236 0
= 16185 16128
spec 16130 0 1810
= 16185 1
+ 51 51
= 1 16128
= 16128 1
= 1 16189
= 16189 1
+ 51 0
s 16194
= 16195 198
add0 51
law 16197
refl 16195
law 16199
subst 16196 16194 51 16198 16200
addS 51 0
law 16202
subst 16193 16195 236 16201 16203
refl 16189
law 16205
subst 16192 16189 236 16204 16206
= 16128 198
refl 16128
law 16209
subst 16208 13334 51 13349 16210
subst 16191 236 16189 16207 16211
subst 16190 16128 16189 16212 16210
+ 16189 0
add0 16189
law 16215
= 16185 13806
refl 16185
law 16218
subst 16217 236 16189 16207 16219
subst 16188 16214 16189 16216 16220
subst 16188 16189 16128 16213 16221
mp 16186 16187 16222
intro 16223
mp 16132 1810 16224
* 0 16128
+ 16226 51
= 51 16227
spec 16136 0 1810
= 1 16227
= 16227 1
+ 0 51
spec 3 51 1810
= 16227 13801
= 16226 1
* 0 16189
spec 49 16189 1810
= 16226 48
refl 16226
law 16239
subst 16238 16128 16189 16212 16240
subst 16235 16236 0 16237 16241
refl 16227
law 16243
subst 16234 16226 0 16242 16244
subst 16231 16232 51 16233 16245
subst 16230 16227 51 16246 16244
mp 16228 16229 16247
intro 16248
mp 16138 16225 16249
intro 16250
mp 16141 1810 16251
mp 16177 1810 9207
mp 16141 16253 16251
intro 16254
mp 16180 16252 16255
intro 16256
mp 16183 16184 16257
intro 16258
mp 16126 16127 16259
intro 16260
gen 16261
mp 308 16085 16262
intro 16263
imp 122 89
= 226 225
= 225 5242
= 17 117
imp 16267 16268
imp 13743 16269
= 5242 226
imp 16271 1600
imp 1319 16272
all 16273
spec 231 5 1810
spec 16274 17 16275
spec 16270 1 16276
imp 15698 441
spec 211 17 1810
spec 16278 5 16279
mp 16265 16280 1810
mp 452 16277 16281
* 117 6
= 1 16283
refl 225
law 16285
subst 16284 225 226 1810 16286
mp 16266 16282 16287
subst 1612 5 17 16288 2924
mp 37 1810 16289
intro 16290
= 5242 225
imp 16292 6670
imp 137 16293
* 132 198
= 16295 226
imp 16296 2106
imp 3000 16297
all 16298
spec 231 17 1810
spec 16299 5 16300
spec 16294 1 16301
mp 122 16302 1810
mp 227 16303 1810
mp 37 1810 16304
intro 16305
mp 16265 16291 16306
intro 16307
dne 16308
intro 16309
gen 16310
gen 16311
gen 16312
mp 235 16264 16313
intro 16314
= 14992 0
= 132 133
= 1 11414
refl 5925
law 16319
subst 16318 5925 117 12207 16320
subst 16317 0 1 2844 16321
subst 3567 118 17 1810 16322
intro 16323
= 15566 0
= 11880 0
imp 16326 196
spec 223 64 1810
spec 16327 1 16328
+ 4364 5
= 16330 1
= 1 15707
mulS 1 5
law 16333
refl 14992
law 16335
subst 16332 14992 15566 16334 16336
subst 16331 14992 0 1810 16337
mp 16325 16329 16338
mp 196 16324 16339
intro 16340
+ 16283 14992
+ 16283 0
= 16342 16343
+ 1 15707
= 16345 13806
= 15707 0
imp 16346 16347
+ 1 15712
= 16349 13
= 15712 5
imp 16350 16351
all 16352
spec 46 14992 1810
spec 16353 0 16354
spec 16348 16283 16355
* 132 173
+ 16357 15707
= 16358 1
* 118 6
* 6224 173
= 16361 1
* 17 6
* 117 173
= 16364 1
+ 16357 0
= 1 16366
add0 16283
law 16368
refl 16343
law 16370
subst 16367 16343 16283 16369 16371
= 1 16357
refl 16283
law 16374
subst 16373 16283 16363 1810 16375
subst 16365 16283 16343 16372 16376
* 1 173
= 16361 16378
refl 16360
law 16380
subst 16379 118 17 1810 16381
subst 16362 16363 16343 16377 16382
+ 5278 117
+ 64 16384
+ 1 16385
= 1 16361
* 6171 11400
+ 5 132
* 16389 6142
= 16390 1
+ 1 64
+ 16392 16384
+ 14042 1
+ 5 11880
= 16394 16395
spec 22 64 11186
spec 16396 16384 16397
* 1 11400
* 117 11400
+ 16399 16400
* 5 6142
* 132 6142
+ 16402 16403
= 16404 1
+ 16392 16400
+ 14042 16403
= 16407 16394
= 16403 1
+ 117 5278
spec 11630 5278 11631
+ 12043 153
* 132 51
+ 16413 151
= 16414 1
+ 117 153
+ 132 151
= 16417 133
refl 16416
law 16419
subst 16418 153 5278 5294 16420
= 16414 14327
spec 53 117 1810
refl 16412
law 16424
subst 16422 12043 117 16423 16425
subst 16415 16416 16410 16421 16426
* 132 309
+ 16413 1418
= 16428 16429
spec 14112 51 14113
spec 16430 5 16431
subst 16409 16412 16410 16427 16432
subst 16409 16410 16384 16411 16433
refl 16406
law 16435
subst 16408 16400 16384 16434 16436
+ 1 16403
= 16404 16438
= 16402 1
+ 52 64
+ 11237 4364
+ 1 4364
= 16442 16443
refl 16441
law 16445
subst 16444 52 1 2857 16446
spec 11304 5 11305
subst 16440 16441 16392 16447 16448
refl 16401
law 16450
subst 16439 16399 16392 16449 16451
subst 16405 16406 16393 16437 16452
* 16389 1
+ 59 1418
= 16454 16455
spec 79 117 11315
spec 16456 11400 16457
subst 16391 16401 16393 16453 16458
subst 16391 16393 16386 16398 16459
* 6171 6
* 16389 173
= 16462 16454
refl 16461
law 16464
subst 16463 6 11400 13790 16465
spec 11630 1 11631
subst 16379 118 6171 16467 16381
subst 16362 16461 16388 16466 16468
subst 16362 16388 16386 16460 16469
subst 16387 16360 16386 16470 16381
+ 16384 16392
+ 5259 132
+ 16473 14042
= 16474 1
+ 64 117
+ 1 16476
+ 5278 16477
+ 4364 132
+ 5 16479
+ 5259 16480
= 16481 1
+ 5278 16476
+ 1 16483
+ 5259 16479
+ 5 16485
= 16486 8
+ 5259 11880
+ 4364 13200
= 16488 16489
spec 14219 64 14220
spec 16490 117 16491
refl 16484
law 16493
subst 16487 16483 16385 16492 16494
spec 14219 1 14220
spec 13202 16476 16496
subst 16482 16484 16386 16495 16497
+ 117 16392
+ 5278 16499
+ 132 14042
+ 5259 16501
= 16502 13200
= 16501 1
+ 117 64
+ 1 16505
+ 132 4364
+ 5 16507
= 16508 8
spec 11630 64 11631
refl 16506
law 16511
subst 16509 16505 16476 16510 16512
spec 6207 64 11650
subst 16504 16506 16477 16513 16514
refl 16500
law 16516
subst 16503 16499 16477 16515 16517
+ 16473 1
+ 5259 133
= 16519 16520
+ 874 5
+ 16522 1
= 16523 14215
all 16524
spec 23 5278 1810
spec 16525 117 16526
spec 16521 16392 16527
subst 16475 16500 16478 16518 16528
subst 16475 16478 16386 16498 16529
+ 16384 14992
+ 16473 15707
= 16532 16519
= 15707 1
= 15707 59
subst 16535 6 11400 13790 16336
subst 16534 16399 16392 16449 16536
refl 16531
law 16538
subst 16533 14992 16392 16537 16539
= 16358 16345
= 16357 1
= 16357 1418
subst 16543 6 11400 13790 16375
subst 16542 16400 16384 16434 16544
refl 16342
law 16546
subst 16541 16283 16384 16545 16547
subst 16359 16531 16472 16540 16548
subst 16359 16472 16386 16530 16549
subst 16359 16386 16360 16471 16550
subst 16359 16360 16343 16383 16551
mp 16344 16356 16552
mp 16316 16341 16553
mp 6670 1810 16554
intro 16555
gen 16556
mp 121 1810 16557
intro 16558
dne 16559
intro 16560
intro 16561
gen 16562
gen 16563
gen 16564
mp 232 16315 16565
intro 16566
+ 5 198
= 16568 0
= 198 0
imp 16569 16570
imp 222 16571
all 16572
= 13806 0
imp 16574 1458
ind 222
mp 16575 16576 2337
= 9 0
nz 8
law 16579
s 18
= 16581 1
+ 17 6
= 1 16583
addS 5 1
law 16585
refl 16568
law 16587
subst 16584 16568 9 16586 16588
subst 16582 16568 0 1810 16589
mp 16578 16580 16590
intro 16591
dne 16592
intro 16593
intro 16594
gen 16595
mp 16573 16577 16596
gen 16597
mp 224 16567 16598
intro 16599
spec 7001 1 7002
spec 12816 5 16601
spec 8087 1 8088
mp 113 16603 1810
mp 192 16604 1810
mp 191 16602 16605
mp 209 16606 1810
mp 9188 9189 16607
intro 16608
dne 16609
intro 16610
intro 16611
gen 16612
gen 16613
mp 220 16600 16614
intro 16615
mp 197 15307 1810
= 639 117
imp 16618 89
all 16619
imp 16620 89
spec 16619 1 1810
+ 638 5
= 16623 1
= 1 138
refl 140
law 16626
subst 16625 140 17 1810 16627
subst 2601 17 140 16628 2872
= 16623 133
+ 51 6171
+ 117 198
+ 132 6
= 1 16633
= 16633 1
+ 132 11400
= 16636 1
+ 51 6224
= 16638 309
refl 6203
law 16640
subst 16639 118 6171 16467 16641
+ 132 309
+ 51 133
= 16643 16644
spec 11642 51 11643
spec 16645 1 16646
subst 16637 6203 16631 16642 16647
= 16633 133
refl 16632
law 16650
subst 16649 198 309 13820 16651
subst 16635 6202 16631 16648 16652
subst 16634 16632 16631 16653 16651
+ 6144 1
+ 6200 5
= 16656 1
+ 6200 1
= 16658 16644
spec 13215 117 13216
spec 16659 1 16660
subst 16657 6203 16631 16642 16661
= 16623 13
refl 742
law 16664
subst 16663 376 6144 12217 16665
subst 16624 16655 16631 16662 16666
subst 16624 16631 16632 16654 16667
subst 16630 198 5 14546 16668
subst 16624 140 17 16629 16669
mp 12811 16622 16670
intro 16671
mp 16621 1810 16672
intro 16673
gen 16674
mp 201 16617 16675
intro 16676
dne 16677
mp 12814 1810 16678
intro 16679
= 117 118
subst 16681 0 1 2844 5931
subst 7283 25 5 1810 16682
mp 37 1810 16683
intro 16684
dne 16685
mp 12814 1810 16686
intro 16687
mp 197 16680 16688
intro 16689
dne 16690
mp 12814 1810 16691
intro 16692
gen 16693
mp 112 1810 16694
intro 16695
dne 16696
intro 16697
intro 16698
gen 16699
gen 16700
mp 216 16616 16701
intro 16702
imp 191 89
= 8 173
imp 16705 89
all 16706
imp 16707 89
imp 16704 16708
all 16709
imp 211 16710
all 16711
imp 102 89
imp 16713 15641
all 16714
ind 211
mp 102 1810 3023
intro 16717
dne 16718
intro 16719
gen 16720
mp 16715 16716 16721
= 25 376
imp 16723 89
all 16724
imp 16725 89
spec 180 1 1810
spec 179 17 16727
spec 16278 1 1810
= 639 6
imp 16730 89
all 16731
imp 16732 89
imp 712 16733
spec 180 17 1810
spec 16734 1 16735
mp 126 16736 1810
subst 6998 198 5 14546 16737
mp 12814 1810 16738
intro 16739
mp 365 16729 16740
mp 357 16728 16741
subst 15694 198 5 14546 16742
mp 16726 1810 16743
intro 16744
gen 16745
mp 201 16617 16746
intro 16747
dne 16748
mp 16708 1810 16749
intro 16750
spec 102 6 1810
subst 15625 0 1 2844 16752
mp 16708 1810 16753
intro 16754
mp 197 16751 16755
intro 16756
dne 16757
intro 16758
gen 16759
intro 16760
gen 16761
mp 16712 16722 16762
mp 212 16703 16763
intro 16764
imp 16570 89
= 6 198
imp 16767 89
all 16768
imp 16769 89
imp 16766 16770
imp 203 16771
all 16772
= 0 198
imp 16774 89
all 16775
imp 16776 89
imp 1471 16777
ind 203
dne 4153
intro 16780
mp 16778 16779 16781
= 198 198
spec 16768 1 1810
refl 198
law 16785
mp 16783 16784 16786
intro 16787
intro 16788
intro 16789
gen 16790
mp 16773 16782 16791
mp 204 16765 16792
intro 16793
mp 191 16602 1810
spec 114 5 1828
subst 1612 5 1 1810 2924
mp 2841 16796 16797
mp 209 16795 16798
mp 9188 9189 16799
intro 16800
intro 16801
gen 16802
gen 16803
mp 195 16794 16804
intro 16805
nz 1
law 16807
= 16568 13776
+ 1 6
= 16810 13806
= 6 0
imp 16811 16812
+ 1 173
= 16814 13
= 173 5
imp 16815 16816
all 16817
spec 46 198 1810
spec 16818 0 16819
spec 16813 5 16820
= 16583 1
= 1 5924
refl 13776
law 16824
subst 16823 13776 5 13780 16825
subst 13756 5 13776 16826 1810
+ 17 11400
= 16828 1
+ 17 309
= 16830 13765
spec 11484 51 11485
spec 16831 1 16832
subst 16829 12671 13753 13763 16833
= 16583 25
subst 16835 198 309 13820 16588
subst 16822 12670 13753 16834 16836
subst 16822 13753 7 13795 16837
subst 16822 7 13776 16827 16838
mp 16809 16821 16839
mp 16570 16808 16840
mp 89 1810 16841
intro 16842
gen 16843
mp 184 1810 16844
intro 16845
dne 16846
intro 16847
gen 16848
mp 187 16806 16849
intro 16850
spec 15971 1 1810
+ 376 5
= 16853 198
= 1 140
refl 25
law 16856
subst 16855 25 5 1810 16857
subst 1612 5 25 16858 2924
= 16853 1
+ 51 42
s 25
s 140
= 1 16863
= 16863 1
+ 42 51
+ 5 117
+ 16867 51
= 16868 1
+ 1 6142
spec 12672 17 12674
+ 1 6170
+ 5 6175
= 16873 8
refl 16872
law 16875
subst 16874 6170 6142 6174 16876
+ 16867 1
= 16878 11482
spec 22 17 11186
spec 16879 51 16880
subst 16869 16872 16870 16877 16881
subst 16869 16870 16861 16871 16882
s 42
= 1 16868
+ 42 0
s 16886
+ 16867 0
s 16888
= 16889 198
add0 42
law 16891
refl 16887
law 16893
subst 16890 16886 42 16892 16894
addS 42 0
law 16896
subst 16869 16887 16884 16895 16897
refl 16866
law 16899
subst 16885 16866 16884 16898 16900
= 16863 198
spec 6172 1 6173
refl 16862
law 16904
subst 16902 25 42 16903 16905
subst 16865 16884 16866 16901 16906
subst 16865 16866 16861 16883 16907
subst 16864 16862 16861 16908 16905
+ 6144 5
= 16910 1
+ 51 140
= 16912 309
refl 13765
law 16914
subst 16913 25 42 16903 16915
= 16655 6203
spec 13215 17 13216
spec 16917 1 16918
subst 16911 13765 16861 16916 16919
= 16853 13
refl 174
law 16922
subst 16921 173 6142 6190 16923
subst 16860 13764 16861 16920 16924
subst 16860 16861 16862 16909 16925
subst 16854 25 5 16859 16926
mp 175 16852 16927
intro 16928
mp 15973 1810 16929
intro 16930
gen 16931
mp 112 1810 16932
intro 16933
dne 16934
intro 16935
gen 16936
gen 16937
mp 181 16851 16938
intro 16939
spec 135 1 1810
+ 118 5
= 16942 18
= 6225 118
= 6224 117
imp 16944 16945
= 8643 8
= 8642 5
imp 16947 16948
all 16949
spec 40 118 1810
spec 16950 17 16951
spec 16946 5 16952
+ 6224 17
= 16954 1
+ 1 16867
+ 138 5
= 1 16957
= 16957 1
+ 6137 5
= 16960 1
+ 5 6171
spec 32 117 11500
+ 17 6224
= 16964 25
refl 11482
law 16966
subst 16965 118 6171 16467 16967
+ 6137 1
+ 17 133
= 16969 16970
spec 11144 117 11145
spec 16971 1 16972
subst 16961 11482 16962 16968 16973
subst 16961 16962 16956 16963 16974
= 16957 13
spec 11630 5 11631
refl 164
law 16978
subst 16976 140 16867 16977 16979
subst 16959 16878 16956 16975 16980
subst 16958 164 16956 16981 16979
+ 6171 5
+ 16389 17
= 16984 1
+ 1 140
+ 5 138
= 16987 8
refl 16986
law 16989
subst 16988 140 16867 16977 16990
+ 16389 1
= 16992 6206
spec 22 117 11186
spec 16993 5 16994
subst 16985 16986 16956 16991 16995
= 16954 42
refl 16942
law 16998
subst 16997 118 6171 16467 16999
subst 16955 16983 16956 16996 17000
subst 16955 16956 164 16982 17001
subst 16955 164 18 1810 17002
mp 16943 16953 17003
mp 119 16941 17004
intro 17005
mp 137 1810 17006
intro 17007
gen 17008
mp 167 1810 17009
intro 17010
dne 17011
intro 17012
gen 17013
gen 17014
gen 17015
mp 172 16940 17016
intro 17017
+ 1128 1
= 17019 151
imp 17020 89
all 17021
imp 17022 89
+ 5996 1
= 17024 1128
imp 17025 89
all 17026
imp 17027 89
+ 5278 1418
+ 1128 17029
= 17030 151
spec 17026 17029 1810
+ 5259 64
+ 5996 17033
= 17034 1048
= 1 11032
refl 552
law 17037
subst 17036 552 132 1810 17038
subst 9983 132 552 17039 9985
* 11032 5
+ 5259 17041
+ 5996 17042
* 11032 1
= 17043 17044
= 1 6224
refl 118
law 17047
subst 17046 118 17 1810 17048
subst 2601 17 118 17049 2872
= 17043 1
+ 5278 874
+ 3153 17052
+ 64 17053
* 552 118
* 11032 6224
= 1 17056
= 17056 1
+ 5 272
* 17059 6171
+ 17 589
* 17061 16389
= 17062 1
+ 64 5278
+ 3153 874
+ 17064 17065
+ 4364 5259
+ 927 7532
+ 17067 17068
= 17069 1
+ 5278 17065
+ 64 17071
+ 5259 17068
+ 4364 17073
= 17074 11880
+ 5259 11114
+ 927 13200
= 17076 17077
spec 14219 3153 14220
spec 17078 874 17079
refl 17072
law 17081
subst 17075 17071 17053 17080 17082
+ 17067 1
= 17084 16489
spec 11990 5278 11991
spec 17085 17065 17086
subst 17070 17072 17054 17083 17087
* 5 6171
* 272 6171
+ 17089 17090
* 17 16389
* 589 16389
+ 17092 17093
= 17094 1
+ 17064 17090
+ 17067 17093
= 17097 17084
= 17093 1
+ 1273 1128
+ 7409 5996
= 17101 1
+ 3153 1128
+ 927 5996
= 17104 11114
spec 11711 117 11712
refl 17103
law 17107
subst 17105 1128 874 17106 17108
+ 1 5996
= 17101 17110
refl 17100
law 17112
subst 17111 1273 3153 11713 17113
subst 17102 17103 17065 17109 17114
* 589 8
+ 7409 1544
= 17116 17117
* 596 8
* 596 5
+ 17120 1916
= 17119 17121
all 17122
spec 74 272 1810
spec 17123 1 17124
spec 17118 117 17125
subst 17099 17100 17065 17115 17126
refl 17096
law 17128
subst 17098 17090 17065 17127 17129
+ 1 17093
= 17094 17131
= 17092 1
+ 59 5278
+ 69 5259
= 17135 14064
refl 17134
law 17137
subst 17136 59 64 13260 17138
spec 11254 1 11255
spec 72 117 17140
subst 17133 17134 17064 17139 17141
refl 17091
law 17143
subst 17132 17089 17064 17142 17144
subst 17095 17096 17066 17130 17145
* 17061 1
+ 70 1544
= 17147 17148
* 140 1
+ 331 59
= 17150 17151
all 17152
spec 80 5 1810
spec 17153 272 17154
spec 17149 6171 17155
subst 17063 17091 17066 17146 17156
subst 17063 17066 17054 17088 17157
* 17059 118
* 17061 6224
= 17160 17147
refl 17159
law 17162
subst 17161 118 6171 16467 17163
* 1 6224
= 17056 17165
spec 11345 5 11346
refl 17055
law 17168
subst 17166 552 17059 17167 17169
subst 17058 17159 17060 17164 17170
subst 17058 17060 17054 17158 17171
subst 17057 17055 17054 17172 17169
+ 3153 5278
+ 64 17174
+ 874 17175
+ 927 5259
+ 4364 17177
+ 7532 17178
= 17179 1
+ 874 17174
+ 64 17181
+ 7532 17177
+ 4364 17183
= 17184 11880
= 17183 1
+ 874 5278
+ 3153 17187
+ 7532 5259
+ 927 17189
= 17190 11114
+ 7532 1
+ 1 7532
= 17192 17193
spec 15 874 1810
spec 17194 5278 17195
refl 17188
law 17197
subst 17191 17187 17052 17196 17198
+ 7532 11114
+ 927 17192
= 17200 17201
+ 7559 8
+ 7559 1
+ 5 17204
= 17203 17205
all 17206
spec 34 874 1810
spec 17207 3153 17208
spec 17202 5278 17209
subst 17186 17188 17053 17199 17210
refl 17182
law 17212
subst 17185 17181 17053 17211 17213
+ 7532 11880
+ 4364 17192
= 17215 17216
spec 17207 64 17208
spec 17217 17174 17218
subst 17180 17182 17054 17214 17219
* 552 1
+ 5278 17221
+ 874 17222
+ 7532 17042
= 17224 17192
= 17042 1
+ 64 3153
+ 5278 17227
+ 4364 927
+ 5259 17229
= 17230 1
+ 5278 3153
+ 64 17232
+ 5259 927
+ 4364 17234
= 17235 11880
spec 14065 3153 14066
refl 17233
law 17238
subst 17236 17232 17174 17237 17239
spec 16490 3153 16491
subst 17231 17233 17175 17240 17241
= 17042 13200
= 17041 1
* 17059 1
* 17061 5
= 17246 1
+ 59 1273
+ 69 7409
= 17249 1
+ 64 1273
+ 4364 7409
= 17252 11880
refl 17251
law 17254
subst 17253 1273 3153 11713 17255
= 17249 11717
refl 17248
law 17258
subst 17257 59 64 13260 17259
subst 17250 17251 17227 17256 17260
spec 17149 1 17155
subst 17247 17248 17227 17261 17262
= 17041 64
refl 17221
law 17265
subst 17264 552 17059 17167 17266
subst 17244 17245 17227 17263 17267
refl 17222
law 17269
subst 17243 17221 17227 17268 17270
subst 17226 17228 17175 17242 17271
refl 17223
law 17273
subst 17225 17222 17175 17272 17274
+ 1 17042
= 17043 17276
+ 1128 17222
refl 17278
law 17279
subst 17277 1128 874 17106 17280
subst 17051 17223 17176 17275 17281
subst 17051 17176 17054 17220 17282
subst 17051 17054 17055 17173 17283
subst 17045 118 17 17050 17284
subst 17035 552 132 17040 17285
mp 17031 17032 17286
intro 17287
mp 17028 1810 17288
intro 17289
gen 17290
mp 121 1810 17291
intro 17292
dne 17293
mp 17023 1810 17294
intro 17295
gen 17296
mp 136 1810 17297
intro 17298
dne 17299
intro 17300
intro 17301
gen 17302
gen 17303
gen 17304
gen 17305
mp 163 17018 17306
intro 17307
+ 6134 1
= 17309 138
imp 17310 89
all 17311
imp 17312 89
+ 1131 1
= 17314 6134
imp 17315 89
all 17316
imp 17317 89
+ 6134 8
= 17319 138
spec 17316 8 1810
+ 1131 18
= 17322 6171
+ 11032 1
= 17322 17324
= 17322 1
+ 5 6197
+ 1 17327
+ 552 118
+ 11032 6224
= 1 17330
= 17330 1
+ 17059 6171
+ 17061 16389
= 17334 1
+ 1 6197
+ 5 17336
spec 32 6197 11500
+ 272 6171
+ 5 17339
+ 589 16389
+ 17 17341
= 17342 25
= 17341 1
+ 1 6134
+ 5 1131
= 17346 8
spec 11345 117 11346
refl 17345
law 17349
subst 17347 6134 6197 17348 17350
+ 596 8
+ 5 1870
= 17352 17353
all 17354
spec 34 272 1810
spec 17355 1 17356
spec 6162 117 17357
subst 17344 17345 17336 17351 17358
refl 17340
law 17360
subst 17343 17339 17336 17359 17361
+ 17061 1
+ 17 1493
= 17363 17364
spec 11144 272 11145
spec 17365 6171 17366
subst 17335 17340 17337 17362 17367
subst 17335 17337 17328 17338 17368
+ 17059 118
+ 17061 6224
= 17371 17363
refl 17370
law 17373
subst 17372 118 6171 16467 17374
+ 1 6224
= 17330 17376
refl 17329
law 17378
subst 17377 552 17059 17167 17379
subst 17332 17370 17333 17375 17380
subst 17332 17333 17328 17369 17381
subst 17331 17329 17328 17382 17379
+ 6197 13
+ 132 589
+ 17385 11195
= 17386 1
+ 1 17059
+ 117 17388
+ 5 17061
+ 132 17390
= 17391 1
+ 117 17059
+ 1 17393
+ 132 17061
+ 5 17395
= 17396 8
+ 132 25
= 17398 16970
spec 11642 5 11643
spec 17399 272 17400
refl 17394
law 17402
subst 17397 17393 17327 17401 17403
spec 6207 17059 11650
subst 17392 17394 17328 17404 17405
+ 272 13
+ 117 17407
+ 589 11195
+ 132 17409
= 17410 133
= 17409 1
+ 1 552
+ 5 11032
= 17414 8
refl 17413
law 17416
subst 17415 552 17059 17167 17417
spec 6162 5 17357
subst 17412 17413 17388 17418 17419
refl 17408
law 17421
subst 17411 17407 17388 17420 17422
+ 17385 1
+ 132 1493
= 17424 17425
+ 552 1
= 17427 11639
all 17428
spec 23 117 1810
spec 17429 272 17430
spec 17426 13 17431
subst 17387 17408 17389 17423 17432
subst 17387 17389 17328 17406 17433
+ 6197 8
+ 17385 18
= 17436 17424
refl 17435
law 17438
subst 17437 8 13 11442 17439
+ 1 18
= 17322 17441
refl 17319
law 17443
subst 17442 6134 6197 17348 17444
subst 17326 17435 17384 17440 17445
subst 17326 17384 17328 17434 17446
subst 17326 17328 17329 17383 17447
subst 17325 118 17 17050 17448
subst 17323 552 132 17040 17449
mp 17320 17321 17450
intro 17451
mp 17318 1810 17452
intro 17453
gen 17454
mp 121 1810 17455
intro 17456
dne 17457
mp 17313 1810 17458
intro 17459
gen 17460
mp 136 1810 17461
intro 17462
dne 17463
intro 17464
intro 17465
gen 17466
gen 17467
gen 17468
gen 17469
mp 150 17308 17470
intro 17471
= 6205 17
spec 3593 8 1810
+ 272 18
= 17475 1
= 17475 13
= 1 8642
subst 17478 6224 117 1810 8764
refl 117
law 17480
subst 2674 117 6224 17479 17481
+ 1 16389
+ 8642 5
= 1 17484
= 17484 1
+ 8944 5
= 17487 1
+ 5 10016
spec 32 132 11500
+ 17 552
= 17491 25
spec 6151 1 6152
refl 6206
law 17494
subst 17492 133 10016 17493 17495
+ 8944 1
+ 17 1334
= 17497 17498
spec 11144 132 11145
spec 17499 1 17500
subst 17488 6206 17489 17496 17501
subst 17488 17489 17483 17490 17502
= 17484 13
spec 6151 5 6152
refl 6225
law 17506
subst 17504 6224 16389 17505 17507
subst 17486 16992 17483 17503 17508
subst 17485 6225 17483 17509 17507
+ 132 13
+ 272 11195
= 17512 1
+ 5 8642
= 17514 8
refl 17376
law 17516
subst 17515 6224 16389 17505 17517
spec 6163 1 6164
spec 11641 5 17519
subst 17513 17376 17483 17518 17520
= 17475 1334
refl 6205
law 17523
subst 17522 8 13 11442 17524
subst 17476 17511 17483 17521 17525
subst 17476 17483 6225 17510 17526
subst 17477 6224 117 17482 17527
subst 17476 118 17 17050 17528
mp 17473 17474 17529
intro 17530
mp 3595 1810 17531
intro 17532
gen 17533
mp 121 1810 17534
intro 17535
dne 17536
mp 1319 1810 17537
intro 17538
gen 17539
mp 121 1810 17540
intro 17541
dne 17542
intro 17543
intro 17544
gen 17545
gen 17546
gen 17547
mp 131 17472 17548
intro 17549
= 13776 1
spec 111 0 1810
= 5924 1
subst 17553 5 1 1810 13780
mp 17551 17552 17554
intro 17555
intro 17556
gen 17557
gen 17558
mp 116 17550 17559
intro 17560
= 13801 198
spec 105 51 1810
= 1 6
subst 17564 198 309 13820 16786
subst 13805 309 198 17565 13803
mp 17562 17563 17566
intro 17567
gen 17568
mp 108 17561 17569
intro 17570
spec 100 1 1810
spec 3 1 1810
mp 3 17572 17573
intro 17574
gen 17575
mp 103 17571 17576
intro 17577
= 13806 1
spec 95 0 1810
mp 17579 17580 13810
intro 17581
gen 17582
mp 98 17578 17583
intro 17584
spec 90 1 1810
mp 56 17586 2544
intro 17587
gen 17588
mp 93 17585 17589
intro 17590
* 69 198
* 17 226
= 17592 17593
imp 84 17594
all 17595
* 59 0
* 1 0
* 5 17598
= 17597 17599
ind 84
* 69 0
= 17602 1
* 5 0
= 3038 70
= 1 17604
mul0 1
law 17607
refl 17598
law 17609
subst 17606 17598 0 17608 17610
refl 17604
law 17612
subst 17605 0 17598 17611 17613
= 1 3038
mul0 5
law 17616
subst 17615 17604 0 17617 17613
subst 2812 17604 17599 17614 17618
mul0 59
law 17620
subst 17603 0 17599 17619 17621
mp 17600 17601 17622
* 426 6
= 17624 1
+ 82 69
* 426 5
+ 17627 426
= 17628 1
+ 83 69
+ 14468 426
= 17631 1
+ 59 5
* 17 17633
+ 69 17
* 117 17635
= 17636 331
= 1 16363
mulS 5 1
law 17639
refl 226
law 17641
subst 17638 226 17633 17640 17642
refl 17634
law 17644
subst 17637 17633 226 17643 17645
= 1 17636
+ 69 1
* 117 17648
+ 14468 331
= 17649 17650
spec 12056 59 12057
spec 17651 5 17652
subst 17647 17634 17630 17653 17645
subst 17632 17634 17593 17646 17654
= 17628 13559
refl 17626
law 17657
subst 17656 82 83 1810 17658
subst 17629 17630 17593 17655 17659
mulS 69 1
law 17661
subst 17625 17626 17593 17660 17662
intro 17663
gen 17664
mp 17596 17623 17665
gen 17666
gen 17667
mp 87 17591 17668
intro 17669
+ 117 17
* 17671 5
= 17672 1
* 1 18
* 5 17671
= 17675 1
+ 1369 64
+ 5278 4364
= 17678 1
+ 70 64
+ 153 4364
= 17681 2978
spec 66 1 1810
spec 65 5 17683
refl 17680
law 17685
subst 17682 64 59 17684 17686
= 17678 16443
spec 65 17 17683
refl 17677
law 17690
subst 17688 1369 70 17689 17691
subst 17679 17680 77 17687 17692
* 5 118
+ 5278 59
= 17694 17695
spec 73 17 11290
spec 17696 5 17697
subst 17676 17677 77 17693 17698
* 17671 1
* 1 17671
= 17700 17701
spec 66 18 1810
spec 17702 1 17703
subst 17673 17674 77 17699 17704
gen 17705
gen 17706
gen 17707
mp 81 17670 17708
intro 17709
* 17 16568
+ 69 225
= 17711 17712
imp 72 17713
all 17714
* 5 13806
+ 59 17604
= 17716 17717
ind 72
* 17 13776
= 17720 1
= 69 1
+ 59 0
+ 69 0
= 17724 17648
refl 17723
law 17726
subst 17725 0 17604 17618 17727
= 1 17724
add0 59
law 17730
subst 17729 17723 59 17731 17727
subst 17722 17723 17717 17728 17732
= 17720 70
refl 17716
law 17735
subst 17734 13806 1 13810 17736
subst 17721 59 17717 17733 17737
mp 17718 17719 17738
* 117 16583
= 17740 1
* 17 9
* 117 16581
= 17743 1
+ 68 17
* 117 18
+ 17746 117
= 17747 1
+ 71 17
+ 426 153
+ 17750 117
= 17751 1
+ 70 17
+ 69 17753
+ 153 117
+ 426 17755
+ 426 1
= 17756 17757
mulS 17 1
law 17759
subst 16284 225 17753 17760 16286
refl 17754
law 17762
subst 17758 17753 225 17761 17763
+ 17750 1
+ 426 2978
= 17765 17766
+ 5257 5
+ 17768 1
+ 5257 8
= 17769 17770
all 17771
spec 23 69 1810
spec 17772 70 17773
spec 17767 17 17774
subst 17752 17754 17712 17764 17775
= 17747 6171
refl 17745
law 17778
subst 17777 68 71 1810 17779
subst 17748 17749 17712 17776 17780
mulS 17 8
law 17782
subst 17744 17745 17712 17781 17783
= 17740 331
refl 17711
law 17786
subst 17785 16568 9 16586 17787
subst 17741 17742 17712 17784 17788
intro 17789
gen 17790
mp 17715 17739 17791
gen 17792
gen 17793
mp 75 17710 17794
intro 17795
= 226 15328
imp 65 17797
all 17798
= 17598 48
ind 65
= 17604 1
subst 2963 48 0 2961 2965
subst 17802 0 48 17803 17608
mp 17800 17801 17804
= 16363 1
= 17635 1
+ 64 5
* 6 17
= 1 17809
spec 62 1 1810
spec 61 5 17811
refl 15328
law 17813
subst 17810 15328 17808 17812 17814
= 17635 42
refl 17633
law 17817
subst 17816 59 64 1810 17818
subst 17807 17808 15328 17815 17819
subst 17806 17633 15328 17820 17640
intro 17821
gen 17822
mp 17799 17805 17823
gen 17824
mp 67 17796 17825
intro 17826
* 6 198
+ 226 198
= 17828 17829
imp 61 17830
all 17831
+ 17598 0
= 15451 17833
ind 61
= 15455 1
+ 17604 0
= 1 17837
add0 17598
law 17839
refl 17833
law 17841
subst 17838 17833 17598 17840 17842
subst 2812 17598 17833 17843 17611
subst 17836 0 17833 17844 15459
mp 17834 17835 17845
* 173 6
= 17847 1
+ 14029 173
= 17849 1
+ 60 6
+ 69 5
+ 17852 173
= 17853 1
+ 60 5
s 17855
+ 17852 17
s 17857
= 17858 1
+ 17633 1
s 17860
+ 17635 5
s 17862
= 17863 1
+ 17633 198
+ 17635 6
= 17866 16810
refl 17865
law 17868
subst 17867 17633 226 17643 17869
= 1 17866
addS 17633 1
law 17872
subst 17871 17865 17861 17873 17869
subst 17864 17865 17829 17870 17874
= 17858 198
+ 17852 1
+ 17648 5
= 17877 17878
+ 522 1
+ 17757 5
= 17880 17881
all 17882
spec 29 59 1810
spec 17883 1 17884
spec 17879 5 17885
refl 17856
law 17887
subst 17876 17855 17860 17886 17888
subst 17859 17861 17829 17875 17889
addS 60 5
law 17891
subst 17854 17856 17829 17890 17892
= 17849 16814
subst 17894 58 60 1810 15579
subst 17850 17851 17829 17893 17895
mulS 6 1
law 17897
subst 17848 15577 17829 17896 17898
intro 17899
gen 17900
mp 17832 17846 17901
gen 17902
mp 63 17827 17903
intro 17904
* 51 198
= 17906 198
imp 56 17907
all 17908
* 51 0
= 17910 0
ind 56
mul0 51
law 17913
mp 17911 17912 17914
* 51 6
= 17916 1
+ 55 51
+ 238 51
= 17919 1
+ 55 0
s 17921
+ 238 0
s 17923
= 17924 1
s 55
= 239 198
refl 17926
law 17928
subst 17927 55 1 1810 17929
= 17924 198
add0 55
law 17932
refl 17922
law 17934
subst 17931 17921 55 17933 17935
subst 17925 17926 198 17930 17936
addS 55 0
law 17938
subst 17920 17922 198 17937 17939
mulS 51 1
law 17941
subst 17917 17918 198 17940 17942
intro 17943
gen 17944
mp 17909 17915 17945
mp 57 17905 17946
intro 17947
= 11237 1
+ 17598 1
+ 17604 5
= 17951 1
= 17951 13
refl 17950
law 17954
subst 17953 17598 0 17608 17955
subst 17952 2 1 17573 17956
mulS 1 0
law 17958
subst 17949 17950 1 17957 17959
gen 17960
mp 54 17948 17961
intro 17962
* 0 198
= 17964 0
imp 49 17965
all 17966
* 0 0
= 17968 0
ind 49
mul0 0
law 17971
mp 17969 17970 17972
* 0 6
= 17974 1
+ 48 0
+ 2962 0
= 17977 1
add0 48
law 17979
subst 17978 48 0 1810 17980
mulS 0 1
law 17982
subst 17975 17976 0 17981 17983
intro 17984
gen 17985
mp 17967 17973 17986
mp 50 17963 17987
intro 17988
= 118 25
imp 17990 6670
= 133 8
imp 17992 2106
all 17993
spec 40 17 1810
spec 17994 5 17995
spec 17991 1 17996
= 140 1
= 16867 1
spec 14 5 13802
subst 17999 13 8 18000 1810
subst 17998 42 8 18001 16903
mp 36 17997 18002
intro 18003
gen 18004
gen 18005
gen 18006
mp 47 17989 18007
intro 18008
+ 17 198
= 18010 16568
imp 18011 37
imp 38 18012
all 18013
= 13776 13806
imp 18015 109
ind 38
subst 17553 13806 1 13810 1810
subst 2904 13776 1 18018 16826
intro 18019
mp 18016 18017 18020
= 16862 9
inj 25 8
law 18023
+ 117 6
= 18025 1
subst 18026 16568 9 16586 1810
= 1 18025
addS 17 1
law 18029
refl 18010
law 18031
subst 18028 18010 16862 18030 18032
subst 16865 18010 9 18027 18033
mp 18022 18024 18034
mp 36 1810 18035
intro 18036
intro 18037
gen 18038
mp 18014 18021 18039
gen 18040
gen 18041
mp 41 18009 18042
intro 18043
+ 117 18
= 18045 1
+ 17671 5
= 18047 1
+ 11195 1
+ 17 117
+ 18050 1
= 18051 11907
spec 11144 17 11145
spec 18052 1 18053
= 18047 13
spec 6172 5 6173
refl 19
law 18057
subst 18055 18 11195 18056 18058
subst 18048 18049 31 18054 18059
= 1 18047
+ 17671 1
= 18062 11906
spec 6227 5 6228
spec 18063 1 18064
subst 18061 19 20 18065 18058
subst 18046 19 31 18060 18066
gen 18067
gen 18068
gen 18069
mp 35 18044 18070
intro 18071
+ 17 13
+ 140 17
= 1 18074
spec 6227 1 6228
spec 11143 5 18076
refl 26
law 18078
subst 18075 26 18073 18077 18079
= 18045 118
refl 20
law 18082
subst 18081 8 13 11442 18083
subst 18046 18073 26 18080 18084
subst 18048 20 26 18085 18065
gen 18086
gen 18087
gen 18088
mp 30 18072 18089
intro 18090
+ 18 198
+ 17 16568
= 18092 18093
imp 21 18094
all 18095
+ 8 0
+ 5 13806
= 18097 18098
ind 21
+ 18 0
= 18101 1
= 18 25
= 1 13776
refl 13806
law 18105
subst 18104 13806 1 13810 18106
refl 8
law 18108
subst 18103 1 13806 18107 18109
add0 8
law 18111
subst 18102 8 18098 18110 18112
mp 18099 18100 18113
+ 17671 6
= 18115 1
s 19
s 18047
= 18118 1
s 20
s 18045
= 18121 1
+ 17 9
+ 117 16581
= 18124 118
refl 18123
law 18126
subst 18125 9 16568 16589 18127
= 1 18124
addS 17 8
law 18130
subst 18129 18123 18120 18131 18127
subst 18122 18123 18093 18128 18132
= 18118 198
refl 18117
law 18135
subst 18134 19 20 1810 18136
subst 18119 18120 18093 18133 18137
addS 18 1
law 18139
subst 18116 18117 18093 18138 18140
intro 18141
gen 18142
mp 18096 18114 18143
gen 18144
gen 18145
mp 24 18091 18146
intro 18147
= 16568 13748
imp 14 18149
all 18150
= 13806 2
ind 14
+ 0 5
= 1 18154
refl 2
law 18156
subst 18155 2 1 17573 18157
subst 17551 1 2 18158 13810
mp 18152 18153 18159
s 13
= 1 13751
spec 11 1 1810
spec 10 5 18163
subst 18162 13748 18161 18164 13822
= 16581 198
refl 9
law 18167
subst 18166 8 13 1810 18168
subst 16582 18161 13748 18165 18169
subst 16822 9 13748 18170 16586
intro 18171
gen 18172
mp 18151 18160 18173
gen 18174
mp 16 18148 18175
intro 18176
+ 6 198
s 16568
= 18178 18179
imp 10 18180
all 18181
+ 198 0
= 18183 13807
ind 10
+ 6 0
= 18186 1
subst 16767 1 13806 18107 16786
add0 198
law 18189
subst 18187 198 13807 18188 18190
mp 18184 18185 18191
+ 173 6
= 18193 1
s 7
s 13754
= 18196 1
s 9
s 16581
= 18199 198
refl 18198
law 18201
subst 18200 9 16568 16589 18202
= 18196 198
refl 18195
law 18205
subst 18204 7 9 1810 18206
subst 18197 18198 18179 18203 18207
addS 6 1
law 18209
subst 18194 18195 18179 18208 18210
intro 18211
gen 18212
mp 18182 18192 18213
gen 18214
mp 12 18177 18215
intro 18216
+ 0 198
= 18218 198
imp 3 18219
all 18220
+ 0 0
= 18222 0
ind 3
add0 0
law 18225
mp 18223 18224 18226
+ 0 6
= 18228 1
s 2
s 18154
= 18231 198
refl 18230
law 18233
subst 18232 2 1 1810 18234
addS 0 1
law 18236
subst 18229 18230 198 18235 18237
intro 18238
gen 18239
mp 18221 18227 18240
mp 4 18217 18241"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0)))))) :=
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
