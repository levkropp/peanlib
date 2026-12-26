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
hyp
intro 717
imp 363 268
imp 229 719
all 720
+ 364 17
+ 722 1
= 723 5
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 730 89
imp 229 731
imp 732 89
imp 733 89
all 734
+ 512 112
+ 736 1
= 737 5
imp 738 89
all 739
imp 740 89
imp 741 89
imp 271 742
imp 743 89
imp 744 89
imp 229 745
imp 746 89
imp 747 89
all 748
imp 749 89
spec 281 113 717
spec 750 5 751
* 563 5
s 753
= 562 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 127
= 17 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
= 169 519
imp 768 89
all 769
imp 770 89
* 168 690
s 772
= 7 773
imp 774 89
all 775
imp 776 89
v n9
* 1 773
+ 779 5
= 778 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 777 785
imp 786 89
imp 787 325
imp 771 788
all 789
all 790
imp 791 89
imp 767 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 699 650
imp 683 801
all 802
all 803
imp 804 89
all 805
+ 364 1
= 807 5
imp 808 89
all 809
imp 810 89
= 8 364
imp 812 89
all 813
imp 814 89
imp 815 268
imp 229 816
all 817
+ 512 1
= 819 5
imp 820 89
all 821
imp 822 89
imp 787 650
imp 771 824
all 825
all 826
imp 827 89
all 828
imp 829 89
imp 823 830
imp 818 831
imp 229 832
+ 519 1
= 834 5
imp 835 89
all 836
imp 837 89
* 168 778
s 839
= 7 840
imp 841 89
all 842
imp 843 89
v n10
* 1 840
+ 846 5
= 845 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 844 852
imp 853 89
imp 854 650
imp 511 855
all 856
all 857
imp 858 89
all 859
imp 860 89
imp 838 861
imp 271 862
imp 229 863
all 864
+ 690 1
= 866 5
imp 867 89
all 868
imp 869 89
v n11
= 871 521
imp 872 89
all 873
imp 874 89
imp 875 89
imp 518 876
imp 877 89
imp 878 650
imp 511 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 870 885
imp 271 886
imp 229 887
all 888
all 889
spec 663 127 717
spec 890 112 891
spec 865 17 892
spec 833 1 893
mp 229 894 717
mp 721 895 717
= 807 722
imp 897 89
all 898
imp 899 89
= 819 736
imp 901 89
all 902
imp 903 89
imp 741 823
imp 904 905
= 834 17
imp 907 89
all 908
imp 909 89
imp 108 838
imp 910 911
all 912
+ 127 5
spec 125 127 717
spec 913 914 915
spec 906 1 916
= 914 914
spec 898 5 717
refl 914
law 920
mp 918 919 921
intro 922
mp 900 917 923
mp 727 924 717
mp 811 896 925
+ 563 1
s 512
* 928 5
s 929
= 927 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 364
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
= 169 690
imp 944 89
all 945
imp 946 89
imp 854 325
imp 947 948
all 949
all 950
imp 951 89
imp 943 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
* 563 112
s 961
= 562 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 127
= 5 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
= 7 381
imp 976 89
all 977
imp 978 89
* 1 381
+ 980 5
= 127 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
= 112 981
imp 989 89
all 990
imp 991 89
imp 992 89
imp 979 993
imp 994 89
imp 988 995
imp 771 996
all 997
all 998
imp 999 89
imp 975 1000
imp 1001 89
imp 1002 89
all 1003
imp 815 416
imp 229 1005
all 1006
= 8 512
imp 1008 89
all 1009
imp 1010 89
imp 1011 497
imp 229 1012
all 1013
* 928 127
s 1015
= 169 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 17
= 5 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
= 364 521
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 518 1034
imp 1035 89
imp 1036 535
imp 947 1037
all 1038
all 1039
imp 1040 89
imp 1029 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 264 1046
imp 1014 1047
imp 493 1048
imp 264 368
imp 229 1050
all 1051
= 169 384
imp 1053 89
all 1054
imp 1055 89
* 1 384
+ 1057 17
= 5 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
= 512 692
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 689 1070
imp 1071 89
= 112 692
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 689 1077
imp 1078 89
imp 1072 1079
imp 511 1080
all 1081
all 1082
imp 1083 89
imp 1065 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 363 1089
imp 1052 1090
imp 359 1091
all 1092
spec 551 1 717
spec 550 5 1094
spec 1093 112 1095
spec 1049 17 1096
mp 225 1097 717
mp 1007 1098 717
= 737 17
imp 1100 89
all 1101
imp 1102 89
= 113 736
imp 1104 89
all 1105
imp 1106 89
+ 519 127
= 128 1108
imp 1109 89
all 1110
imp 1111 89
+ 1108 1
= 1113 5
imp 1114 89
all 1115
imp 1116 89
imp 1117 635
imp 1112 1118
= 807 17
imp 1120 89
all 1121
imp 1122 89
imp 108 811
imp 1123 1124
all 1125
spec 125 17 717
spec 1126 722 1127
spec 1119 5 1128
+ 17 364
= 1130 722
spec 1105 364 717
+ 1 112
= 113 1133
spec 15 17 717
spec 1134 364 1135
mp 1131 1132 1136
intro 1137
mp 1107 1129 1138
mp 1103 1139 717
mp 117 1099 1140
+ 928 1
s 519
* 1143 5
s 1144
= 1142 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 512
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
= 169 778
imp 1159 89
all 1160
imp 1161 89
* 168 845
s 1163
= 7 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 5
= 871 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 325
imp 1162 1178
all 1179
all 1180
imp 1181 89
imp 1158 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
spec 1188 1 717
imp 787 995
imp 771 1192
all 1193
all 1194
imp 1195 89
imp 975 1196
imp 1197 89
spec 955 17 717
mp 975 717 717
= 665 690
imp 1201 89
all 1202
imp 1203 89
* 283 512
s 1205
= 7 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 5
= 364 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
= 127 1212
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1210 1224
imp 1225 89
imp 1219 1226
imp 1204 1227
= 364 692
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 689 1233
imp 1234 89
imp 1072 1235
imp 1162 1236
all 1237
spec 1238 5 717
spec 1228 1 1239
mp 771 1240 717
* 283 778
s 1242
= 7 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 5
= 845 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 1219
imp 1204 1257
imp 1177 1072
imp 1162 1259
all 1260
spec 1261 5 717
spec 1258 1 1262
mp 771 1263 717
mp 787 1264 717
mp 988 1241 1265
intro 1266
intro 1267
gen 1268
gen 1269
mp 1195 1200 1270
intro 1271
mp 1198 1199 1272
intro 1273
mp 957 1191 1274
intro 1275
intro 1276
mp 999 717 717
intro 1278
intro 1279
mp 1001 717 1280
intro 1281
dne 1282
mp 999 1277 1283
intro 1284
intro 1200
intro 1286
mp 1001 717 1287
intro 1288
dne 1289
mp 975 1285 1290
intro 1291
mp 1002 1292 717
mp 1190 717 1293
intro 1294
gen 1295
mp 1004 1141 1296
intro 1297
dne 1298
mp 960 717 1299
intro 1300
gen 1301
mp 806 926 1302
intro 1303
dne 1304
intro 1305
mp 727 717 717
intro 1307
intro 1308
mp 729 717 1309
intro 1310
dne 1311
mp 727 1306 1312
intro 1313
mp 721 717 717
intro 1315
intro 1316
mp 729 717 1317
intro 1318
dne 1319
mp 721 1314 1320
intro 1321
mp 730 717 717
intro 1323
intro 1324
mp 732 717 1325
intro 1326
dne 1327
mp 730 1322 1328
intro 1329
mp 229 717 717
intro 1331
intro 1332
mp 732 717 1333
intro 1334
dne 1335
mp 229 1330 1336
intro 1337
mp 733 1338 717
mp 800 717 1339
intro 1340
gen 1341
mp 735 752 1342
intro 1343
dne 1344
gen 1345
gen 1346
gen 1347
gen 1348
mp 716 718 1349
intro 1350
= 169 127
imp 1352 89
all 1353
imp 1354 89
imp 699 995
imp 1355 1356
all 1357
all 1358
imp 1359 89
all 1360
imp 1361 89
imp 264 1362
all 1363
= 25 17
imp 1365 89
all 1366
imp 1367 89
spec 1363 5 717
spec 92 5 717
mp 1368 1369 1370
intro 1371
= 169 561
imp 1373 89
all 1374
imp 1375 89
imp 1376 1356
all 1377
all 1378
imp 1379 89
all 1380
imp 1381 89
imp 423 1382
imp 1363 1383
all 1384
= 2 17
imp 1386 89
all 1387
imp 1388 89
= 169 0
imp 1390 89
all 1391
imp 1392 89
imp 1393 651
all 1394
all 1395
imp 1396 89
all 1397
imp 1398 89
imp 1389 1399
ind 1363
= 512 981
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 979 1406
imp 1407 89
= 0 318
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 307 1413
imp 1414 89
imp 1408 1415
imp 1393 1416
all 1417
all 1418
spec 1397 0 717
= 169 17
imp 1421 89
all 1422
imp 1423 89
spec 181 5 717
= 665 0
imp 1426 89
all 1427
imp 1428 89
= 665 5
imp 1430 89
all 1431
imp 1432 89
imp 97 1433
imp 1429 1434
= 562 17
imp 1436 89
all 1437
imp 1438 89
= 562 5
imp 1440 89
all 1441
imp 1442 89
imp 108 1443
imp 1439 1444
all 1445
spec 125 6 717
spec 1446 0 1447
spec 1435 5 1448
mp 1393 1449 717
spec 97 5 717
mp 1389 1450 1451
mp 1424 1425 1452
intro 1453
dne 1454
intro 1455
intro 1456
gen 1457
gen 1458
mp 1419 1420 1459
intro 1460
intro 1461
mp 1400 1401 1462
mp 264 717 717
= 169 563
imp 1465 89
all 1466
imp 1467 89
imp 787 535
imp 1468 1469
all 1470
all 1471
imp 1472 89
all 1473
imp 1474 89
= 519 1212
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1210 1480
imp 1481 89
imp 1482 89
all 1483
imp 699 89
all 1485
imp 1486 89
= 778 318
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 307 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
all 1497
spec 335 364 717
spec 1498 127 1499
spec 1487 5 1500
= 169 928
imp 1502 89
all 1503
imp 1504 89
imp 854 1079
imp 1505 1506
all 1507
all 1508
imp 1509 89
all 1510
imp 1511 89
* 561 364
s 1513
= 169 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 17
= 5 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1235 1079
imp 683 1528
all 1529
all 1530
imp 1531 89
imp 1527 1532
imp 1533 89
imp 1534 89
all 1535
= 216 364
imp 1537 89
all 1538
imp 1539 89
= 59 512
imp 1541 89
all 1542
imp 1543 89
imp 815 1544
imp 229 1545
all 1546
* 563 512
s 1548
= 169 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 17
= 5 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
= 512 780
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 777 1567
imp 1568 89
= 112 780
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 777 1574
imp 1575 89
imp 1569 1576
imp 771 1577
all 1578
all 1579
imp 1580 89
imp 1562 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 815 1586
imp 1547 1587
imp 1540 1588
= 216 512
imp 1590 89
all 1591
imp 1592 89
= 59 519
imp 1594 89
all 1595
imp 1596 89
imp 264 1597
imp 229 1598
all 1599
* 283 519
s 1601
= 169 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 17
= 5 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
= 519 847
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 844 1620
imp 1621 89
= 112 847
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 844 1627
imp 1628 89
imp 1622 1629
imp 511 1630
all 1631
all 1632
imp 1633 89
imp 1615 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1011 1639
imp 1600 1640
imp 1593 1641
all 1642
= 690 521
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 518 1648
imp 1649 89
imp 1650 535
imp 511 1651
all 1652
all 1653
imp 1654 89
imp 507 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 264 1660
imp 500 1661
imp 493 1662
all 1663
all 1664
spec 551 5 717
spec 1665 112 1666
spec 1643 17 1667
spec 1589 1 1668
mp 359 1669 717
= 8 519
imp 1671 89
all 1672
imp 1673 89
imp 1674 1544
imp 229 1675
spec 1676 1 717
mp 229 1677 717
= 128 512
imp 1679 89
all 1680
imp 1681 89
= 25 364
imp 1683 89
all 1684
imp 1685 89
imp 811 108
imp 1686 1687
spec 125 1 717
spec 124 112 1689
spec 1688 364 1690
mp 363 1691 717
mp 1682 1692 717
mp 1011 1678 1693
intro 1694
intro 1695
gen 1696
mp 371 1670 1697
= 834 127
imp 1699 89
all 1700
imp 1701 89
= 25 690
imp 1703 89
all 1704
imp 1705 89
imp 870 108
imp 1706 1707
spec 124 512 1689
spec 1708 112 1709
* 561 519
s 1711
= 7 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 5
= 690 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
= 8 690
imp 1726 89
all 1727
imp 1728 89
imp 1725 1729
= 8 778
imp 1731 89
all 1732
imp 1733 89
imp 787 1734
all 1735
= 845 318
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 307 1741
imp 1742 89
= 8 845
imp 1744 89
all 1745
imp 1746 89
imp 1743 1747
all 1748
all 1749
spec 556 512 717
spec 1750 364 1751
spec 1736 17 1752
spec 1730 1 1753
mp 1482 1754 717
mp 1674 1710 1755
mp 1702 1756 717
mp 363 1698 1757
= 169 1143
imp 1759 89
all 1760
imp 1761 89
imp 1177 1576
imp 1762 1763
all 1764
all 1765
imp 1766 89
all 1767
imp 1768 89
spec 1767 1 717
= 5 364
imp 1771 89
= 665 519
imp 1773 89
all 1774
imp 1775 89
* 283 690
s 1777
= 7 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 5
= 512 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
= 127 1784
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1782 1796
imp 1797 89
imp 1791 1798
imp 1776 1799
= 364 847
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 844 1805
imp 1806 89
imp 1622 1807
imp 947 1808
all 1809
spec 1810 5 717
spec 1800 1 1811
mp 683 1812 717
* 283 845
s 1814
= 7 1815
imp 1816 89
all 1817
imp 1818 89
* 1 1815
+ 1820 5
= 871 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1819 1826
imp 1827 89
imp 1828 1791
imp 1776 1829
* 168 871
s 1831
= 7 1832
imp 1833 89
all 1834
imp 1835 89
v n12
* 1 1832
+ 1838 5
= 1837 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1836 1844
imp 1845 89
imp 1846 1622
imp 947 1847
all 1848
spec 1849 5 717
spec 1830 1 1850
mp 683 1851 717
mp 854 1852 717
mp 1235 1813 1853
intro 1854
= 25 512
imp 1856 89
all 1857
imp 1858 89
= 17 1
imp 1860 89
imp 1861 1433
imp 121 1862
spec 210 5 717
spec 1863 364 1864
= 665 6
imp 1866 89
all 1867
imp 1868 89
imp 1869 121
spec 252 5 717
spec 1870 364 1871
mp 1505 1872 717
mp 1859 1865 1873
mp 1772 1874 717
mp 683 1855 1875
mp 1079 717 1876
intro 1877
* 6 690
s 1879
= 169 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 17
= 127 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
= 1 17
refl 5
law 1895
subst 1894 5 364 717 1896
* 928 778
s 1898
= 7 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 5
= 845 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
* 1143 690
s 1913
= 7 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 5
= 127 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
= 562 1899
imp 1928 89
all 1929
imp 1930 89
+ 1904 127
= 845 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
* 1143 845
s 1940
= 927 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 364
= 871 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 7 1941
imp 1955 89
all 1956
imp 1957 89
+ 1946 5
= 871 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1958 1964
imp 1965 89
= 127 1
imp 1966 1967
imp 1954 1968
s 690
* 1970 871
s 1971
= 169 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 17
= 1837 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
= 7 1972
imp 1986 89
all 1987
imp 1988 89
+ 1977 5
= 1837 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
imp 1997 104
imp 1985 1998
all 1999
* 283 1837
s 2001
= 169 2002
imp 2003 89
all 2004
imp 2005 89
v n13
* 1 2002
+ 2008 17
= 2007 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2006 2014
imp 2015 89
= 7 2002
imp 2017 89
all 2018
imp 2019 89
+ 2008 5
= 2007 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 104
imp 2016 2029
all 2030
all 2031
v n14
= 2033 462
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 460 2038
imp 2039 89
= 2033 617
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 616 2045
imp 2046 89
imp 2047 104
imp 2040 2048
all 2049
all 2050
all 2051
spec 630 778 717
spec 2052 690 2053
spec 2032 364 2054
spec 2000 112 2055
spec 1969 1 2056
mp 1939 2057 717
mp 1912 2058 717
subst 1927 112 1 2059 717
intro 2060
* 6 845
s 2062
= 169 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 17
= 871 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
= 1 512
refl 364
law 2078
subst 2077 364 5 1897 2079
subst 2076 5 364 2080 717
mp 1912 2061 2081
subst 1893 364 5 1897 2082
mp 1079 717 2083
intro 2084
mp 1772 1878 2085
intro 2086
dne 2087
intro 2088
intro 2089
gen 2090
gen 2091
mp 1509 1770 2092
intro 2093
intro 2094
mp 1531 717 717
intro 2096
intro 2097
mp 1533 717 2098
intro 2099
dne 2100
mp 1531 2095 2101
intro 2102
mp 1527 717 717
intro 2104
intro 2105
mp 1533 717 2106
intro 2107
dne 2108
mp 1527 2103 2109
intro 2110
mp 1534 2111 717
mp 1769 717 2112
intro 2113
gen 2114
mp 1536 1758 2115
intro 2116
dne 2117
mp 1512 717 2118
intro 2119
gen 2120
mp 1484 1501 2121
intro 2122
dne 2123
mp 1475 717 2124
intro 2125
gen 2126
mp 1361 1464 2127
intro 2128
dne 2129
intro 2130
= 25 168
imp 2132 89
all 2133
imp 2134 89
imp 186 108
imp 2135 2136
spec 124 193 1689
spec 2137 17 2138
spec 102 1 717
mp 102 2139 2140
mp 423 2141 717
mp 264 2131 2142
intro 2143
intro 2144
gen 2145
mp 1385 1463 2146
mp 1364 1372 2147
intro 2148
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
gen 2154
mp 664 1351 2155
intro 2156
+ 470 5
= 2158 364
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 616 2163
imp 2164 89
+ 470 17
= 2166 364
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 460 2171
imp 2172 89
= 665 1514
imp 2174 89
all 2175
imp 2176 89
* 1514 1
+ 2178 112
= 2179 512
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
= 7 1514
imp 2187 89
all 2188
imp 2189 89
+ 2178 5
= 2191 512
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 2198 1860
imp 2186 2199
* 1549 1
+ 2201 17
= 2202 519
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 1553 2207
imp 2208 89
= 7 1549
imp 2210 89
all 2211
imp 2212 89
+ 2201 5
= 2214 519
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2221 104
imp 2209 2222
all 2223
= 587 690
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 586 2229
imp 2230 89
= 289 690
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 287 2236
imp 2237 89
imp 2238 104
imp 2231 2239
all 2240
all 2241
spec 606 127 717
spec 2242 302 2243
spec 2224 5 2244
spec 2200 1 2245
+ 1519 5
= 512 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2190 2252
imp 2253 89
imp 2254 2198
* 514 1
+ 2256 5
= 2257 519
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 518 2262
imp 2263 89
imp 528 2264
all 2265
= 690 318
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 307 2271
imp 2272 89
= 309 690
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 307 2278
imp 2279 89
imp 2273 2280
all 2281
all 2282
spec 611 127 717
spec 2283 112 2284
spec 2266 17 2285
spec 2255 5 2286
mp 469 2287 717
mp 2173 2246 2288
spec 2255 1 2286
mp 624 2290 717
mp 2165 2289 2291
intro 2292
intro 2293
gen 2294
gen 2295
gen 2296
gen 2297
gen 2298
mp 631 2157 2299
intro 2300
mp 307 717 717
intro 2302
intro 2303
mp 324 717 2304
intro 2305
dne 2306
mp 307 717 2307
mp 322 717 717
intro 2309
intro 2310
mp 324 717 2311
intro 2312
dne 2313
spec 2168 1 717
* 428 5
+ 2316 17
= 2317 1
= 1 364
refl 127
law 2320
subst 2319 127 318 717 2321
= 2317 42
= 470 461
spec 66 303 717
spec 2324 1 2325
refl 309
law 2327
subst 2323 308 317 2326 2328
subst 2318 318 127 2322 2329
mp 310 2315 2330
intro 2331
mp 2170 717 2332
intro 2333
gen 2334
mp 321 2314 2335
intro 2336
dne 2337
mp 313 2308 2338
intro 2339
intro 2340
gen 2341
gen 2342
gen 2343
gen 2344
mp 612 2301 2345
intro 2346
imp 573 89
all 2348
= 112 17
+ 568 17
= 569 2351
+ 1 127
= 2353 1133
= 127 112
imp 2354 2355
+ 1 364
= 2357 13
= 364 5
imp 2358 2359
all 2360
spec 46 112 717
spec 2361 17 2362
spec 2356 568 2363
* 563 17
+ 2365 127
= 2366 1
= 512 1
* 563 1
+ 2369 112
+ 2365 112
= 2370 2371
= 1 5
imp 264 1860
imp 121 2374
spec 214 5 717
spec 2375 1 2376
= 665 563
imp 2378 89
all 2379
imp 2380 89
= 562 928
imp 2382 89
all 2383
imp 2384 89
+ 753 112
= 2386 512
+ 2369 127
= 2388 512
imp 2389 204
imp 2387 2390
imp 2385 2391
= 927 1143
imp 2393 89
all 2394
imp 2395 89
+ 929 127
= 2397 519
* 928 1
+ 2399 364
= 2400 519
imp 2401 204
imp 2398 2402
imp 2396 2403
all 2404
= 1142 1970
imp 2406 89
all 2407
imp 2408 89
+ 1144 364
= 2410 690
* 1143 1
+ 2412 17
= 2413 690
imp 2414 204
imp 2411 2415
imp 2409 2416
all 2417
all 2418
s 778
= 562 2420
imp 2421 89
all 2422
imp 2423 89
* 1970 5
+ 2425 112
= 2426 778
* 1970 1
+ 2428 17
= 2429 778
imp 2430 204
imp 2427 2431
imp 2424 2432
all 2433
all 2434
all 2435
= 569 845
= 572 845
imp 2438 204
imp 2437 2439
imp 567 2440
all 2441
all 2442
all 2443
all 2444
spec 581 364 717
spec 2445 127 2446
spec 2436 17 2447
spec 2419 112 2448
spec 2405 1 2449
spec 2392 5 2450
mp 2381 2451 717
mp 573 2452 717
mp 570 2453 717
mp 108 2377 2454
= 927 928
imp 2456 89
all 2457
imp 2458 89
= 2366 512
= 2370 512
imp 2461 264
imp 2460 2462
imp 2459 2463
= 1142 1143
imp 2465 89
all 2466
imp 2467 89
+ 929 364
= 2469 519
+ 2399 127
= 2471 519
imp 2472 204
imp 2470 2473
imp 2468 2474
all 2475
+ 1143 1
= 2477 1970
imp 2478 89
all 2479
imp 2480 89
+ 1144 512
= 2482 690
imp 2483 2415
imp 2481 2484
all 2485
all 2486
spec 2436 112 2447
spec 2487 17 2488
spec 2476 5 2489
spec 2464 1 2490
mp 567 2491 717
mp 570 2492 717
mp 573 2493 717
mp 204 2455 2494
subst 1894 5 1 2495 1896
refl 1
law 2497
subst 2373 1 5 2496 2498
refl 2351
law 2500
subst 2372 5 1 2499 2501
= 1 2386
refl 572
law 2504
subst 2503 572 364 717 2505
subst 2368 572 2351 2502 2506
subst 2367 364 2351 2507 717
mp 2352 2364 2508
mp 2350 717 2509
intro 2510
gen 2511
mp 2349 717 2512
intro 2513
dne 2514
mp 37 717 2515
intro 2516
gen 2517
mp 590 717 2518
intro 2519
dne 2520
intro 2521
mp 598 717 717
intro 2523
intro 2524
mp 600 717 2525
intro 2526
dne 2527
mp 598 2522 2528
intro 2529
mp 287 717 717
intro 2531
intro 2532
mp 600 717 2533
intro 2534
dne 2535
mp 287 2530 2536
intro 2537
mp 601 2538 717
intro 2539
mp 591 717 717
intro 2541
intro 2542
mp 593 717 2543
intro 2544
dne 2545
mp 591 2540 2546
intro 2547
mp 586 717 717
intro 2549
intro 2550
mp 593 717 2551
intro 2552
dne 2553
mp 586 2548 2554
intro 2555
mp 594 2556 717
intro 2557
intro 2558
gen 2559
gen 2560
gen 2561
gen 2562
mp 607 2347 2563
intro 2564
s 2366
+ 2566 1
= 2567 2366
imp 2568 89
all 2569
imp 2570 89
spec 181 569 717
+ 2386 1
= 2573 2366
imp 2574 89
all 2575
imp 2576 89
= 2567 2386
imp 2578 89
all 2579
imp 2580 89
* 928 112
+ 2582 364
s 2583
+ 2584 1
* 928 17
+ 2586 127
= 2585 2587
imp 2588 89
all 2589
imp 2590 89
+ 2587 1
= 2592 5
imp 2593 89
all 2594
imp 2595 89
= 2585 5
imp 2597 89
all 2598
imp 2599 89
imp 2596 2600
imp 2591 2601
* 1143 127
+ 2603 512
s 2604
+ 2605 1
= 2606 17
imp 2607 89
all 2608
imp 2609 89
= 2606 5
imp 2611 89
all 2612
imp 2613 89
imp 108 2614
imp 2610 2615
all 2616
s 569
spec 125 2618 717
spec 2617 572 2619
spec 2602 569 2620
+ 2365 563
+ 2622 1
= 2623 2386
imp 2624 89
all 2625
imp 2626 89
= 2567 2622
imp 2628 89
all 2629
imp 2630 89
+ 2582 928
= 2585 2632
imp 2633 89
all 2634
imp 2635 89
+ 2632 1
= 2637 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 2600
imp 2636 2642
+ 568 561
spec 2617 2644 2619
spec 2643 572 2645
+ 2365 561
+ 2647 1
= 2648 2622
imp 2649 89
all 2650
imp 2651 89
= 2567 2647
imp 2653 89
all 2654
imp 2655 89
+ 2582 563
= 2585 2657
imp 2658 89
all 2659
imp 2660 89
+ 2657 1
= 2662 5
imp 2663 89
all 2664
imp 2665 89
imp 2666 2600
imp 2661 2667
+ 568 283
spec 2617 2669 2619
spec 2668 2644 2670
= 2618 2669
= 2566 1
imp 2673 2600
spec 110 2618 717
spec 2674 2669 2675
= 1 2647
addS 568 112
law 2678
refl 2669
law 2680
subst 2677 2669 2618 2679 2681
mp 2672 2676 2682
mp 2656 2671 2683
+ 2365 1
= 2685 2365
imp 2686 89
all 2687
imp 2688 89
+ 2582 1
= 2690 2582
imp 2691 89
all 2692
imp 2693 89
= 927 5
imp 2695 89
all 2696
imp 2697 89
+ 2582 5
= 2662 2699
imp 2700 89
all 2701
imp 2702 89
imp 2698 2703
imp 2694 2704
+ 2603 1
= 2706 2603
imp 2707 89
all 2708
imp 2709 89
+ 2603 17
+ 2711 1
+ 2603 5
= 2712 2713
imp 2714 89
all 2715
imp 2716 89
imp 108 2717
imp 2710 2718
all 2719
* 1970 364
+ 2721 1
= 2722 112
imp 2723 89
all 2724
imp 2725 89
+ 2721 17
+ 2727 1
= 2728 135
imp 2729 89
all 2730
imp 2731 89
imp 108 2732
imp 2726 2733
all 2734
all 2735
spec 144 568 717
spec 2736 568 2737
spec 2720 283 2738
spec 2705 561 2739
spec 92 568 717
mp 2689 2740 2741
mp 567 2742 717
mp 2652 2684 2743
mp 2631 2646 2744
+ 753 1
= 2746 2386
imp 2747 89
all 2748
imp 2749 89
= 2623 753
imp 2751 89
all 2752
imp 2753 89
= 2637 2586
imp 2755 89
all 2756
imp 2757 89
+ 2586 1
= 2759 5
imp 2760 89
all 2761
imp 2762 89
imp 2763 2641
imp 2758 2764
+ 2603 1143
+ 2766 1
= 2767 17
imp 2768 89
all 2769
imp 2770 89
= 2767 5
imp 2772 89
all 2773
imp 2774 89
imp 108 2775
imp 2771 2776
all 2777
spec 125 2644 717
spec 2778 571 2779
spec 2765 572 2780
* 563 168
+ 2782 1
= 2783 753
imp 2784 89
all 2785
imp 2786 89
= 2623 2782
imp 2788 89
all 2789
imp 2790 89
* 928 283
= 2637 2792
imp 2793 89
all 2794
imp 2795 89
+ 2792 1
= 2797 5
imp 2798 89
all 2799
imp 2800 89
imp 2801 2641
imp 2796 2802
* 561 6
spec 2778 2804 2779
spec 2803 571 2805
= 2644 2804
= 2622 1
imp 2808 2641
spec 110 2644 717
spec 2809 2804 2810
= 1 2782
mulS 561 5
law 2813
refl 2804
law 2815
subst 2812 2804 2644 2814 2816
mp 2807 2811 2817
mp 2791 2806 2818
= 927 563
imp 2820 89
all 2821
imp 2822 89
= 1142 928
imp 2824 89
all 2825
imp 2826 89
= 2797 929
imp 2828 89
all 2829
imp 2830 89
imp 1433 2831
imp 2827 2832
= 2477 1143
imp 2834 89
all 2835
imp 2836 89
* 1143 17
+ 2838 1
= 2839 1144
imp 2840 89
all 2841
imp 2842 89
imp 108 2843
imp 2837 2844
all 2845
+ 1970 1
= 2847 112
imp 2848 89
all 2849
imp 2850 89
* 1970 17
+ 2852 1
= 2853 148
imp 2854 89
all 2855
imp 2856 89
imp 108 2857
imp 2851 2858
all 2859
all 2860
spec 157 561 717
spec 2861 561 2862
spec 2846 6 2863
spec 2833 1 2864
spec 92 561 717
mp 2823 2865 2866
mp 186 2867 717
mp 2787 2819 2868
mp 2754 2781 2869
= 572 572
spec 2748 17 717
mp 2871 2872 2505
intro 2873
mp 2750 2870 2874
mp 2627 2745 2875
mp 2581 2621 2876
= 572 569
= 2386 1
imp 2879 2596
spec 110 572 717
spec 2880 569 2881
= 1 2366
refl 569
law 2884
subst 2883 569 364 717 2885
subst 2879 364 569 2886 717
mp 2878 2882 2887
mp 2577 2877 2888
mp 2571 2572 2889
intro 2890
imp 204 89
spec 559 1 717
spec 558 5 2893
mp 2892 2894 717
mp 186 2891 2895
intro 2896
dne 2897
intro 2898
intro 2899
intro 2900
gen 2901
gen 2902
gen 2903
gen 2904
gen 2905
gen 2906
mp 582 2565 2907
intro 2908
imp 2373 89
spec 210 1 717
spec 209 5 2911
imp 272 264
spec 206 5 717
spec 2913 1 2914
mp 200 2915 717
mp 204 2912 2916
imp 1860 121
spec 110 5 717
spec 2918 1 2919
subst 2373 1 5 717 2498
mp 104 2920 2921
mp 108 717 2922
intro 2923
mp 2910 2917 2924
intro 2925
gen 2926
gen 2927
mp 560 2909 2928
intro 2929
+ 5 317
= 2931 127
spec 1684 317 717
* 5 428
+ 17 2934
= 2935 1
= 25 42
spec 15 5 717
spec 2937 317 2938
subst 2936 318 127 2322 2939
mp 2932 2933 2940
intro 2941
mp 1686 717 2942
intro 2943
gen 2944
mp 321 2314 2945
intro 2946
dne 2947
intro 2948
gen 2949
gen 2950
gen 2951
gen 2952
mp 557 2930 2953
intro 2954
= 7 127
imp 2956 89
all 2957
imp 2958 89
* 6 364
s 2960
* 2961 1
* 1514 17
s 2963
= 2962 2964
imp 2965 89
all 2966
imp 2967 89
imp 2959 2968
all 2969
imp 2970 89
all 2971
imp 204 368
imp 229 2973
all 2974
* 6 512
s 2976
* 2977 1
* 1206 17
s 2979
= 2978 2980
imp 2981 89
all 2982
imp 2983 89
imp 423 2984
all 2985
imp 2986 89
all 2987
imp 2988 89
imp 2975 2989
imp 359 2990
spec 442 17 717
spec 2991 5 2992
mp 493 2993 717
mp 500 2994 717
+ 1519 112
= 5 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2177 3001
imp 3002 89
imp 699 1079
imp 683 3004
all 3005
all 3006
imp 3007 89
imp 3003 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
s 2316
* 427 364
+ 3015 17
* 3014 3016
+ 364 3017
= 3018 462
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 460 3023
imp 3024 89
* 1549 112
s 3026
* 1548 519
+ 3028 127
* 3027 3029
+ 519 3030
= 3031 521
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 518 3036
imp 3037 89
imp 528 3038
imp 511 3039
all 3040
all 3041
imp 3042 89
imp 3025 3043
imp 3044 89
s 308
* 302 127
+ 3047 5
* 3046 3048
+ 127 3049
spec 3011 3050 717
= 25 427
imp 3052 89
all 3053
imp 3054 89
imp 121 1869
spec 175 5 717
spec 3056 302 3057
= 128 427
imp 3059 89
all 3060
imp 3061 89
= 25 127
imp 3063 89
all 3064
imp 3065 89
= 113 364
imp 3067 89
all 3068
imp 3069 89
imp 811 121
imp 3070 3071
= 128 17
imp 3073 89
all 3074
imp 3075 89
imp 108 635
imp 3076 3077
all 3078
spec 125 5 717
spec 3079 112 3080
spec 3072 302 3081
mp 3066 3082 717
* 51 127
+ 3084 1
= 3085 427
imp 3086 89
all 3087
imp 3088 89
= 128 3084
imp 3090 89
all 3091
imp 3092 89
* 51 364
= 807 3094
imp 3095 89
all 3096
imp 3097 89
+ 3094 1
= 3099 5
imp 3100 89
all 3101
imp 3102 89
imp 3103 811
imp 3098 3104
= 819 17
imp 3106 89
all 3107
imp 3108 89
imp 108 823
imp 3109 3110
all 3111
* 51 112
spec 125 112 717
spec 3112 3113 3114
spec 3105 302 3115
= 112 3113
imp 1967 811
spec 110 112 717
spec 3118 3113 3119
= 1 3084
spec 56 112 717
refl 3113
law 3123
subst 3121 3113 112 3122 3124
mp 3117 3120 3125
mp 3093 3116 3126
= 128 127
imp 3128 89
all 3129
imp 3130 89
= 216 283
imp 3132 89
all 3133
imp 3134 89
= 216 561
imp 3136 89
all 3137
imp 3138 89
= 3099 568
imp 3140 89
all 3141
imp 3142 89
imp 811 3143
imp 3139 3144
= 216 563
imp 3146 89
all 3147
imp 3148 89
* 51 17
+ 3150 1
= 3151 753
imp 3152 89
all 3153
imp 3154 89
imp 108 3155
imp 3149 3156
all 3157
= 3151 148
imp 3159 89
all 3160
imp 3161 89
imp 108 3162
imp 493 3163
all 3164
all 3165
spec 157 51 717
spec 3166 168 3167
spec 3158 112 3168
spec 3145 112 3169
spec 220 17 717
mp 3135 3170 3171
spec 92 112 717
mp 3131 3172 3173
mp 3089 3127 3174
mp 3062 3083 3175
mp 3055 3058 3176
mp 460 717 3177
* 1 3048
+ 3179 127
* 3180 303
+ 3181 5
= 3050 3182
spec 3020 3180 717
s 470
* 3185 3016
+ 364 3186
* 1 3016
+ 3188 364
* 3189 428
+ 3190 17
= 3187 3191
s 2178
* 1513 512
+ 3194 5
* 3193 3195
+ 512 3196
* 1 3195
+ 3198 512
* 3199 1514
+ 3200 5
= 3197 3201
all 3202
s 2201
* 1548 17
+ 3205 5
* 3204 3206
+ 17 3207
* 1 3206
+ 3209 17
* 3210 1549
+ 3211 5
= 3208 3212
all 3213
all 3214
spec 455 302 717
spec 3215 127 3216
spec 3203 5 3217
spec 3192 1 3218
mp 3183 3184 3219
intro 3220
mp 3022 3178 3221
intro 3222
mp 3025 717 3223
= 2256 3030
imp 3225 89
all 3226
imp 3227 89
= 690 1608
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1606 3233
imp 3234 89
* 1602 1
= 3236 5
imp 3237 89
all 3238
imp 3239 89
+ 690 5
= 3241 1608
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 1606 3246
imp 3247 89
imp 3240 3248
imp 3235 3249
+ 3194 112
* 2964 3251
* 561 690
s 3253
= 169 3254
imp 3255 89
all 3256
imp 3257 89
* 1 3254
+ 3259 17
= 778 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3258 3265
imp 3266 89
* 3254 1
= 3268 5
imp 3269 89
all 3270
imp 3271 89
+ 778 5
= 3273 3260
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3258 3278
imp 3279 89
imp 3272 3280
imp 3267 3281
all 3282
= 169 1243
imp 3284 89
all 3285
imp 3286 89
+ 1248 17
= 845 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
* 1243 1
= 3296 5
imp 3297 89
all 3298
imp 3299 89
+ 845 5
= 3301 3288
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3287 3306
imp 3307 89
imp 3300 3308
imp 3295 3309
all 3310
all 3311
= 871 462
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 460 3317
imp 3318 89
+ 871 5
= 3320 462
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 460 3325
imp 3326 89
imp 474 3327
imp 3319 3328
all 3329
all 3330
all 3331
spec 488 512 717
spec 3332 364 3333
spec 3312 5 3334
spec 3283 1 3335
spec 3250 3252 3336
mp 528 3337 717
= 2256 3027
imp 3339 89
all 3340
imp 3341 89
* 928 519
s 3343
* 3344 127
s 3345
= 3236 3346
imp 3347 89
all 3348
imp 3349 89
* 3346 5
= 3236 3351
imp 3352 89
all 3353
imp 3354 89
imp 3350 3355
= 3268 17
imp 3357 89
all 3358
imp 3359 89
= 3268 69
imp 3361 89
all 3362
imp 3363 89
imp 3360 3364
all 3365
spec 249 2961 717
spec 3366 2964 3367
spec 3356 3251 3368
= 7 512
imp 3370 89
all 3371
imp 3372 89
* 6 519
s 3374
* 3375 1
= 3376 3346
imp 3377 89
all 3378
imp 3379 89
imp 3373 3380
spec 3381 5 717
mp 511 3382 717
mp 3342 3369 3383
mp 3228 3338 3384
intro 3385
intro 3386
gen 3387
gen 3388
mp 3042 3224 3389
intro 3390
mp 3045 3051 3391
intro 3392
mp 3013 717 3393
intro 3394
gen 3395
mp 2972 2995 3396
intro 3397
dne 3398
intro 3399
intro 3400
intro 3401
gen 3402
gen 3403
gen 3404
gen 3405
mp 552 2955 3406
intro 3407
mp 460 717 717
intro 3409
intro 3410
mp 468 717 3411
intro 3412
dne 3413
mp 460 717 3414
mp 466 717 717
intro 3416
intro 3417
mp 468 717 3418
intro 3419
dne 3420
+ 512 17
= 3422 2996
imp 3423 89
all 3424
imp 3425 89
= 2178 17
imp 3427 89
all 3428
+ 519 112
+ 1554 127
= 3430 3431
imp 3432 89
all 3433
imp 3434 89
* 8 1514
+ 3436 112
= 3422 3437
spec 3433 8 717
* 18 1549
+ 3440 127
= 1133 3441
* 5 1514
+ 3443 112
= 1 519
refl 512
law 3446
subst 3445 512 3444 717 3447
* 17 1549
+ 3449 127
+ 3450 1
= 3451 3441
= 1 112
* 1549 5
= 1 3454
refl 2178
law 3456
subst 3455 2178 17 717 3457
refl 17
law 3459
subst 3453 17 2178 3458 3460
+ 3450 3454
= 3462 1
* 127 364
* 1 3464
* 1 364
* 5 3464
* 5 364
+ 3468 112
+ 3467 3469
+ 5 3470
+ 3466 3471
+ 3465 3472
+ 1 3473
= 1 3441
= 3441 1
+ 3467 3468
+ 5 3477
+ 3466 3478
+ 3465 3479
+ 1 3480
+ 3481 112
* 364 512
* 5 3483
* 5 512
* 17 3483
* 17 512
+ 3486 3487
+ 17 3488
+ 3485 3489
+ 3484 3490
+ 5 3491
+ 3492 127
= 3493 1
+ 3480 112
+ 1 3495
+ 3491 127
+ 5 3497
= 3498 8
= 3497 1
+ 3479 112
+ 3465 3501
+ 3490 127
+ 3484 3503
+ 3484 1
= 3504 3505
= 3503 1
+ 3478 112
+ 3466 3508
+ 3489 127
+ 3485 3510
+ 3485 1
= 3511 3512
= 3510 1
+ 3477 112
+ 5 3515
+ 3488 127
+ 17 3517
= 3518 25
+ 3488 1
+ 3487 1
+ 3486 3521
= 3520 3522
* 512 519
* 112 3524
+ 3525 5
+ 3526 1
+ 3525 8
= 3527 3528
all 3529
spec 23 3467 717
spec 3530 3468 3531
spec 3523 112 3532
refl 3516
law 3534
subst 3519 3515 3470 3533 3535
+ 3489 1
+ 17 3520
= 3537 3538
+ 112 8
= 159 3540
all 3541
spec 23 5 717
spec 3542 3477 3543
spec 3539 112 3544
subst 3514 3516 3471 3536 3545
refl 3509
law 3547
subst 3513 3508 3471 3546 3548
+ 3490 1
+ 3485 3537
= 3550 3551
* 17 519
+ 3553 5
+ 3554 1
+ 3553 8
= 3555 3556
all 3557
spec 23 3466 717
spec 3558 3478 3559
spec 3552 112 3560
subst 3507 3509 3472 3549 3561
refl 3502
law 3563
subst 3506 3501 3472 3562 3564
+ 3491 1
+ 3484 3550
= 3566 3567
* 17 3524
+ 3569 5
+ 3570 1
+ 3569 8
= 3571 3572
all 3573
spec 23 3465 717
spec 3574 3479 3575
spec 3568 112 3576
subst 3500 3502 3473 3565 3577
refl 3496
law 3579
subst 3499 3495 3473 3578 3580
+ 3492 1
+ 5 3566
= 3582 3583
spec 23 1 717
spec 22 3480 3585
spec 3584 112 3586
subst 3494 3496 3474 3581 3587
= 3441 2353
= 3440 1
+ 3464 364
+ 51 3591
* 13 3592
+ 5 17
+ 3483 512
+ 51 3595
* 3594 3596
= 3597 1
+ 3465 3466
+ 1 3599
+ 3600 3478
+ 3484 3485
+ 5 3602
+ 3603 3489
= 3604 1
+ 3599 3478
+ 1 3606
+ 3602 3489
+ 5 3608
= 3609 8
+ 3602 1
+ 3484 3512
= 3611 3612
spec 3574 3466 3575
spec 3613 3478 3614
refl 3607
law 3616
subst 3610 3606 3480 3615 3617
+ 3603 1
+ 5 3611
= 3619 3620
spec 22 3599 3585
spec 3621 3478 3622
subst 3605 3607 3481 3618 3623
* 1 3592
* 5 3592
+ 3625 3626
* 5 3596
* 17 3596
+ 3628 3629
= 3630 1
+ 3600 3626
+ 3603 3629
= 3633 3619
= 3629 1
* 5 51
* 5 3591
+ 3636 3637
* 17 51
* 17 3595
+ 3639 3640
= 3641 1
+ 5 3637
+ 17 3640
= 3644 25
+ 3483 1
* 17 3646
+ 3486 70
= 3647 3648
* 112 8
+ 148 238
= 3650 3651
all 3652
spec 74 5 717
spec 3653 3464 3654
spec 3649 364 3655
refl 3643
law 3657
subst 3645 3637 3477 3656 3658
+ 1 3640
= 3641 3660
spec 53 5 717
refl 3638
law 3663
subst 3661 3636 5 3662 3664
subst 3642 3643 3478 3659 3665
* 17 216
+ 3639 70
= 3667 3668
spec 3653 51 3654
spec 3669 3591 3670
subst 3635 3638 3478 3666 3671
refl 3632
law 3673
subst 3634 3626 3478 3672 3674
+ 1 3629
= 3630 3676
= 3628 1
* 1 3591
+ 52 3679
* 5 3595
+ 3636 3681
= 3682 1
+ 1 3679
+ 5 3681
= 3685 8
* 5 3646
+ 3484 59
= 3687 3688
spec 74 1 717
spec 73 3464 3690
spec 3689 364 3691
refl 3684
law 3693
subst 3686 3679 3599 3692 3694
+ 1 3681
= 3682 3696
spec 53 1 717
refl 3680
law 3699
subst 3697 52 1 3698 3700
subst 3683 3684 3600 3695 3701
* 5 216
+ 3636 59
= 3703 3704
spec 73 51 3690
spec 3705 3591 3706
subst 3678 3680 3600 3702 3707
refl 3627
law 3709
subst 3677 3625 3600 3708 3710
subst 3631 3632 3601 3675 3711
* 3594 1
+ 59 70
= 3713 3714
spec 80 1 717
spec 79 5 3716
spec 3715 3592 3717
subst 3598 3627 3601 3712 3718
subst 3598 3601 3481 3624 3719
* 13 1514
* 3594 1549
= 3722 3713
= 1549 1
+ 3591 51
+ 3595 51
= 3726 1
+ 51 364
+ 3464 3728
+ 3483 216
+ 51 3646
= 3730 3731
+ 3524 8
+ 3524 1
+ 5 3734
= 3733 3735
all 3736
spec 34 3464 717
spec 3737 51 3738
spec 3732 364 3739
+ 364 51
+ 3464 3741
+ 512 51
+ 3483 3743
= 3744 3646
+ 1 512
= 819 3746
spec 15 364 717
spec 3747 51 3748
refl 3742
law 3750
subst 3745 3741 3728 3749 3751
+ 3595 1
+ 3483 819
= 3753 3754
+ 3524 5
+ 3756 1
= 3757 3733
all 3758
spec 23 3464 717
spec 3759 364 3760
spec 3755 51 3761
subst 3727 3742 3729 3752 3762
subst 3727 3729 3592 3740 3763
s 3591
= 1 3726
+ 3591 0
s 3767
+ 3595 0
s 3769
= 3770 193
add0 3591
law 3772
refl 3768
law 3774
subst 3771 3767 3591 3773 3775
addS 3591 0
law 3777
subst 3727 3768 3765 3776 3778
refl 3725
law 3780
subst 3766 3725 3765 3779 3781
= 1549 193
= 1548 1
+ 51 127
* 3785 364
* 3728 512
= 3787 1
+ 364 3464
spec 3747 3464 3748
+ 3094 3464
* 51 512
+ 3792 3483
+ 1 3483
= 3793 3794
spec 56 364 717
refl 3791
law 3797
subst 3795 3094 364 3796 3798
* 3728 1
* 364 1
+ 55 3801
= 3800 3802
+ 51 5
* 3804 1
+ 55 59
= 3805 3806
all 3807
spec 80 51 717
spec 3808 127 3809
spec 3803 364 3810
subst 3788 3791 3789 3799 3811
subst 3788 3789 3591 3790 3812
* 1 512
= 1548 3814
= 563 1
+ 127 51
= 807 2357
spec 15 127 717
spec 3818 51 3819
= 1 3741
= 3741 1
+ 127 0
s 3823
+ 364 0
s 3825
= 3826 193
add0 127
law 3828
refl 3824
law 3830
subst 3827 3823 127 3829 3831
addS 127 0
law 3833
subst 3822 3824 561 3832 3834
refl 3817
law 3836
subst 3821 3817 561 3835 3837
subst 3816 3817 3785 3820 3838
refl 1513
law 3840
subst 3815 561 3785 3839 3841
subst 3784 3786 3591 3813 3842
refl 1514
law 3844
subst 3783 1513 3591 3843 3845
subst 3724 3765 3725 3782 3846
subst 3724 3725 3592 3764 3847
refl 3721
law 3849
subst 3723 1514 3592 3848 3850
= 3440 1554
spec 2937 1 2938
refl 3436
law 3854
subst 3852 8 13 3853 3855
subst 3590 3721 3593 3851 3856
subst 3590 3593 3481 3720 3857
refl 3437
law 3859
subst 3589 3436 3481 3858 3860
subst 3476 3482 3474 3588 3861
subst 3475 3437 3474 3862 3860
+ 3471 3600
+ 3487 127
+ 3486 3865
+ 17 3866
+ 3867 3603
= 3868 1
+ 3466 3470
+ 3465 3870
+ 1 3871
+ 5 3872
+ 3485 3866
+ 3484 3874
+ 5 3875
+ 17 3876
= 3877 1
+ 5 3871
+ 1 3879
+ 17 3875
+ 5 3881
= 3882 8
= 3881 1
+ 5 3870
+ 3465 3885
+ 17 3874
+ 3484 3887
= 3888 3505
+ 17 3512
+ 3485 25
= 3890 3891
+ 5 113
= 3540 3893
all 3894
spec 34 5 717
spec 3895 3466 3896
spec 3892 3470 3897
refl 3886
law 3899
subst 3889 3885 3472 3898 3900
+ 17 3505
+ 3484 25
= 3902 3903
spec 3895 3465 3896
spec 3904 3870 3905
subst 3884 3886 3473 3901 3906
refl 3880
law 3908
subst 3883 3879 3473 3907 3909
spec 3895 1 3896
spec 32 3871 3911
subst 3878 3880 3474 3910 3912
+ 3470 3600
+ 5 3914
+ 3866 3603
+ 17 3916
= 3917 25
= 3916 1
+ 3466 3469
+ 3465 3920
+ 1 3921
+ 3467 3922
+ 3485 3865
+ 3484 3924
+ 5 3925
+ 3486 3926
= 3927 1
+ 3467 3921
+ 1 3929
+ 3486 3925
+ 5 3931
= 3932 8
= 3931 1
+ 3467 3920
+ 3465 3935
+ 3486 3924
+ 3484 3937
= 3938 3505
+ 3486 3512
+ 3486 1
+ 3485 3941
= 3940 3942
+ 3525 1
+ 5 3944
= 3528 3945
all 3946
spec 34 3467 717
spec 3947 3466 3948
spec 3943 3469 3949
refl 3936
law 3951
subst 3939 3935 3870 3950 3952
+ 3486 3505
+ 3484 3941
= 3954 3955
spec 3947 3465 3948
spec 3956 3920 3957
subst 3934 3936 3871 3953 3958
refl 3930
law 3960
subst 3933 3929 3871 3959 3961
+ 3486 8
+ 5 3941
= 3963 3964
spec 3947 1 3948
spec 3965 3921 3966
subst 3928 3930 3872 3962 3967
+ 3469 3600
+ 3467 3969
+ 3865 3603
+ 3486 3971
= 3972 3941
= 3971 1
+ 3466 112
+ 3465 3975
+ 1 3976
+ 3468 3977
+ 3485 127
+ 3484 3979
+ 5 3980
+ 3487 3981
= 3982 1
+ 3468 3976
+ 1 3984
+ 3487 3980
+ 5 3986
= 3987 8
= 3986 1
+ 3468 3975
+ 3465 3990
+ 3487 3979
+ 3484 3992
= 3993 3505
+ 3487 3512
+ 3485 3521
= 3995 3996
* 112 519
+ 3998 8
+ 3998 1
+ 5 4000
= 3999 4001
all 4002
spec 34 3468 717
spec 4003 3466 4004
spec 3997 112 4005
refl 3991
law 4007
subst 3994 3990 3920 4006 4008
+ 3487 3505
+ 3484 3521
= 4010 4011
spec 4003 3465 4004
spec 4012 3975 4013
subst 3989 3991 3921 4009 4014
refl 3985
law 4016
subst 3988 3984 3921 4015 4017
+ 3487 8
+ 5 3521
= 4019 4020
spec 4003 1 4004
spec 4021 3976 4022
subst 3983 3985 3922 4018 4023
+ 112 3600
+ 3468 4025
+ 127 3603
+ 3487 4027
= 4028 3521
= 4027 1
+ 112 3599
+ 1 4031
+ 127 3602
+ 5 4033
= 4034 8
= 4033 1
+ 112 3466
+ 3465 4037
+ 127 3485
+ 3484 4039
= 4040 3505
= 128 2353
spec 15 112 717
spec 4042 3466 4043
refl 4038
law 4045
subst 4041 4037 3975 4044 4046
+ 127 3505
+ 3484 128
= 4048 4049
+ 364 8
+ 5 807
= 4051 4052
all 4053
spec 34 112 717
spec 4054 3465 4055
spec 4050 3466 4056
subst 4036 4038 3976 4047 4057
refl 4032
law 4059
subst 4035 4031 3976 4058 4060
+ 127 8
+ 5 128
= 4062 4063
spec 4054 1 4055
spec 4064 3599 4065
subst 4030 4032 3977 4061 4066
refl 4026
law 4068
subst 4029 4025 3977 4067 4069
+ 3865 1
+ 3487 128
= 4071 4072
+ 3998 5
+ 4074 1
= 4075 3999
all 4076
spec 23 3468 717
spec 4077 112 4078
spec 4073 3600 4079
subst 3974 4026 3978 4070 4080
subst 3974 3978 3922 4024 4081
refl 3970
law 4083
subst 3973 3969 3922 4082 4084
+ 3866 1
+ 3486 4071
= 4086 4087
spec 3530 3469 3531
spec 4088 3600 4089
subst 3919 3970 3923 4085 4090
subst 3919 3923 3872 3968 4091
refl 3915
law 4093
subst 3918 3914 3872 4092 4094
+ 3867 1
+ 17 4086
= 4096 4097
spec 3542 3470 3543
spec 4098 3600 4099
subst 3869 3915 3873 4095 4100
subst 3869 3873 3474 3913 4101
+ 3471 2178
+ 3867 3454
= 4104 4096
= 3454 1
* 3592 1
* 3596 5
= 4108 1
* 3591 1
+ 55 4110
* 51 5
* 3595 5
+ 4112 4113
= 4114 1
+ 1 4110
+ 5 4113
= 4117 8
= 4113 1
* 3464 1
+ 4120 3801
* 3483 5
* 512 5
+ 4122 4123
= 4124 1
+ 3465 3801
+ 3484 4123
= 4127 3505
* 512 1
= 4129 3814
spec 66 364 717
spec 4130 1 4131
refl 4126
law 4133
subst 4128 3801 3466 4132 4134
+ 1 4123
= 4124 4136
= 4122 1
* 127 3466
* 364 3485
= 4140 1
* 1 127
* 4142 364
* 3468 1
* 5 3801
= 4144 4145
spec 86 1 717
spec 85 127 4147
spec 4146 364 4148
* 127 1
* 4150 364
* 364 5
* 4152 512
= 4153 3814
= 3801 3466
spec 66 127 717
spec 4155 1 4156
refl 4151
law 4158
subst 4154 4150 4142 4157 4159
= 1 4153
* 4152 1
* 364 59
= 4162 4163
* 4123 1
* 512 59
= 4165 4166
all 4167
spec 86 127 717
spec 4168 1 4169
spec 4164 364 4170
subst 4161 4151 4139 4171 4159
subst 4141 4151 4143 4160 4172
subst 4141 4143 3465 4149 4173
* 127 3801
* 364 4123
= 4176 3801
refl 4175
law 4178
subst 4177 3801 3466 4132 4179
* 3483 1
* 364 4129
= 4181 4182
spec 4168 364 4169
spec 4183 1 4184
subst 4138 4175 4139 4180 4185
subst 4138 4139 3465 4174 4186
refl 4121
law 4188
subst 4137 4120 3465 4187 4189
subst 4125 4126 3599 4135 4190
* 3595 1
+ 4181 4129
= 4192 4193
* 3756 1
* 3524 1
+ 4196 59
= 4195 4197
all 4198
spec 80 3464 717
spec 4199 364 4200
spec 4194 1 4201
subst 4119 4121 3599 4191 4202
refl 4116
law 4204
subst 4118 4110 3599 4203 4205
+ 1 4113
= 4114 4207
spec 56 1 717
refl 4111
law 4210
subst 4208 55 1 4209 4211
subst 4115 4116 3600 4206 4212
* 3596 1
+ 55 4192
= 4214 4215
spec 3808 3591 3809
spec 4216 1 4217
subst 4109 4111 3600 4213 4218
= 3454 64
subst 4220 1514 3592 3848 3457
subst 4106 4107 3600 4219 4221
refl 4103
law 4223
subst 4105 2178 3600 4222 4224
+ 1 3454
= 3462 4226
= 3450 1
= 3450 2353
= 3449 1
= 3449 70
refl 3443
law 4232
subst 4231 1514 3592 3848 4233
subst 4230 3626 3478 3672 4234
refl 3444
law 4236
subst 4229 3443 3478 4235 4237
subst 4228 3508 3471 3546 4238
+ 3444 2178
refl 4240
law 4241
subst 4227 3444 3471 4239 4242
subst 3463 4103 3864 4225 4243
subst 3463 3864 3474 4102 4244
subst 3463 3474 3437 3863 4245
subst 3452 2178 17 3461 4246
subst 3442 3444 512 3448 4247
mp 3438 3439 4248
intro 4249
mp 3435 717 4250
intro 4251
gen 4252
mp 3429 717 4253
intro 4254
dne 4255
mp 3426 717 4256
intro 4257
gen 4258
mp 465 3421 4259
intro 4260
dne 4261
mp 479 3415 4262
intro 4263
intro 4264
intro 4265
gen 4266
gen 4267
gen 4268
gen 4269
gen 4270
mp 489 3408 4271
intro 4272
* 127 112
+ 4274 17
* 666 4275
+ 112 4276
= 4277 1
* 5 112
* 1 4279
* 17 112
* 1 4281
* 112 112
* 17 4283
* 1 4284
+ 17 4281
+ 5 4286
+ 4285 4287
+ 4282 4288
+ 4280 4289
+ 64 4290
* 5 4275
+ 4292 112
* 4293 561
+ 4294 17
= 1 4295
= 4295 1
+ 4285 4286
+ 4282 4298
+ 4280 4299
+ 64 4300
+ 4301 5
* 5 17
* 17 127
* 5 4304
* 112 127
* 5 4306
* 127 127
* 112 4308
* 5 4309
+ 112 4306
+ 4310 4311
+ 4307 4312
+ 4305 4313
+ 4303 4314
+ 4315 17
= 4316 1
+ 4300 5
+ 64 4318
+ 4314 17
+ 4303 4320
+ 4303 1
= 4321 4322
= 4320 1
+ 4299 5
+ 4280 4325
+ 4313 17
+ 4305 4327
+ 4305 1
= 4328 4329
= 4327 1
+ 4298 5
+ 4282 4332
+ 4312 17
+ 4307 4334
+ 4307 1
= 4335 4336
= 4334 1
+ 4286 5
+ 4285 4339
+ 4311 17
+ 4310 4341
+ 4310 1
= 4342 4343
= 4341 1
+ 5 4281
+ 17 4346
+ 112 25
+ 17 113
= 4348 4349
all 4064
spec 34 17 717
spec 4351 5 4352
spec 4350 4281 4353
+ 4281 5
+ 17 4355
+ 4306 17
+ 112 4357
= 4358 113
+ 4306 1
+ 1 4306
= 4360 4361
spec 15 4281 717
spec 4362 5 4363
refl 4356
law 4365
subst 4359 4355 4346 4364 4366
+ 4311 1
+ 112 4360
= 4368 4369
+ 914 1
= 4371 4062
all 4372
spec 23 17 717
spec 4373 4281 4374
spec 4370 5 4375
subst 4345 4356 4347 4367 4376
subst 4345 4347 4287 4354 4377
refl 4340
law 4379
subst 4344 4339 4287 4378 4380
+ 4312 1
+ 4310 4368
= 4382 4383
* 364 364
* 127 4385
* 17 4386
+ 4387 5
+ 4388 1
+ 4387 8
= 4389 4390
all 4391
spec 23 4285 717
spec 4392 4286 4393
spec 4384 5 4394
subst 4338 4340 4288 4381 4395
refl 4333
law 4397
subst 4337 4332 4288 4396 4398
+ 4313 1
+ 4307 4382
= 4400 4401
* 17 3464
+ 4403 5
+ 4404 1
+ 4403 8
= 4405 4406
all 4407
spec 23 4282 717
spec 4408 4298 4409
spec 4402 5 4410
subst 4331 4333 4289 4399 4411
refl 4326
law 4413
subst 4330 4325 4289 4412 4414
+ 4314 1
+ 4305 4400
= 4416 4417
* 112 364
* 17 4419
+ 4420 5
+ 4421 1
+ 4420 8
= 4422 4423
all 4424
spec 23 4280 717
spec 4425 4299 4426
spec 4418 5 4427
subst 4324 4326 4290 4415 4428
refl 4319
law 4430
subst 4323 4318 4290 4429 4431
+ 4315 1
+ 4303 4416
= 4433 4434
+ 4355 1
+ 4281 8
= 4436 4437
all 4438
spec 23 64 717
spec 4439 4300 4440
spec 4435 5 4441
subst 4317 4319 4291 4432 4442
= 4295 42
= 4294 1
+ 4282 17
+ 64 4446
+ 51 112
* 4447 4448
+ 4307 112
+ 4303 4450
* 4451 3785
= 4452 1
+ 64 4280
+ 4454 4299
+ 4303 4305
+ 4456 1
+ 4303 4329
= 4457 4458
spec 4439 4280 4440
spec 4459 4299 4460
* 64 4448
* 4446 4448
+ 4462 4463
* 4303 3785
* 4450 3785
+ 4465 4466
= 4467 1
+ 4454 4463
+ 4456 4466
= 4470 4457
= 4466 1
+ 4282 4285
+ 4473 4286
+ 4307 4310
+ 4475 1
+ 4307 4343
= 4476 4477
spec 4408 4285 4409
spec 4478 4286 4479
* 4282 4448
* 17 4448
+ 4481 4482
* 4307 3785
* 112 3785
+ 4484 4485
= 4486 1
+ 4473 4482
+ 4475 4485
= 4489 4476
= 4485 1
+ 3639 4281
* 112 51
+ 4493 4306
= 4494 4361
spec 53 17 717
refl 4492
law 4497
subst 4495 3639 17 4496 4498
* 112 216
+ 4493 238
= 4500 4501
* 127 8
* 127 5
+ 4504 4150
= 4503 4505
all 4506
spec 74 17 717
spec 4507 51 4508
spec 4502 112 4509
subst 4491 4492 4286 4499 4510
refl 4488
law 4512
subst 4490 4482 4286 4511 4513
+ 1 4485
= 4486 4515
= 4484 1
* 4282 51
* 4282 112
+ 4518 4519
* 4307 51
* 4307 127
+ 4521 4522
= 4523 1
+ 4282 4519
+ 4307 4522
= 4526 4336
= 4522 1
* 4281 112
* 1 4529
* 4306 127
* 5 4531
= 4532 59
* 4306 1
* 112 4150
= 4534 4535
* 4504 1
* 127 59
= 4537 4538
all 4539
spec 86 17 717
spec 4540 112 4541
spec 4536 112 4542
refl 4530
law 4544
subst 4533 4529 4284 4543 4545
* 4307 1
* 5 4534
= 4547 4548
spec 85 4281 4147
spec 4549 112 4550
subst 4528 4530 4285 4546 4551
refl 4525
law 4553
subst 4527 4519 4285 4552 4554
+ 1 4522
= 4523 4556
spec 53 4282 717
refl 4520
law 4559
subst 4557 4518 4282 4558 4560
subst 4524 4525 4473 4555 4561
* 4307 216
+ 4521 4547
= 4563 4564
* 4403 8
* 4403 5
* 4403 1
+ 4567 4568
= 4566 4569
all 4570
spec 74 4282 717
spec 4571 51 4572
spec 4565 112 4573
subst 4517 4520 4473 4562 4574
refl 4483
law 4576
subst 4516 4481 4473 4575 4577
subst 4487 4488 4474 4514 4578
* 4450 1
+ 4547 238
= 4580 4581
* 4404 1
+ 4568 59
= 4583 4584
all 4585
spec 80 4282 717
spec 4586 17 4587
spec 4582 4448 4588
subst 4472 4483 4474 4579 4589
subst 4472 4474 4299 4480 4590
refl 4469
law 4592
subst 4471 4463 4299 4591 4593
+ 1 4466
= 4467 4595
= 4465 1
* 64 51
* 64 112
+ 4598 4599
* 4303 51
* 4303 127
+ 4601 4602
= 4603 1
+ 64 4599
+ 4303 4602
= 4606 4322
* 4303 1
* 5 70
= 4608 4609
spec 85 5 4147
spec 4610 112 4611
refl 4605
law 4613
subst 4607 4599 4280 4612 4614
+ 1 4602
= 4603 4616
spec 53 64 717
refl 4600
law 4619
subst 4617 4598 64 4618 4620
subst 4604 4605 4454 4615 4621
* 4303 216
+ 4601 4608
= 4623 4624
* 4281 8
* 4281 5
* 4281 1
+ 4627 4628
= 4626 4629
all 4630
spec 74 64 717
spec 4631 51 4632
spec 4625 112 4633
subst 4597 4600 4454 4622 4634
refl 4464
law 4636
subst 4596 4462 4454 4635 4637
subst 4468 4469 4455 4594 4638
* 4451 1
+ 4608 4580
= 4640 4641
* 4355 1
+ 4628 59
= 4643 4644
all 4645
spec 80 64 717
spec 4646 4446 4647
spec 4642 4448 4648
subst 4453 4464 4455 4639 4649
subst 4453 4455 4301 4461 4650
* 4447 283
* 4451 561
= 4653 4640
= 561 1
+ 112 51
spec 4042 51 4043
= 1 3817
= 3817 1
+ 112 0
s 4660
= 3824 193
add0 112
law 4663
refl 4661
law 4665
subst 4662 4660 112 4664 4666
addS 112 0
law 4668
subst 4659 4661 283 4667 4669
refl 4656
law 4671
subst 4658 4656 283 4670 4672
subst 4655 4656 4448 4657 4673
refl 4652
law 4675
subst 4654 283 4448 4674 4676
* 1 561
= 4294 4678
= 4293 1
+ 64 4282
+ 4681 17
+ 4303 4307
+ 4683 1
+ 4303 4336
= 4684 4685
spec 4439 4282 4440
spec 4686 17 4687
= 4293 1133
= 4292 1
* 1 4346
* 5 25
+ 4303 59
= 4692 4693
spec 73 5 3690
spec 4694 4281 4695
= 4292 59
= 4275 1
= 4275 42
= 4150 4142
spec 66 112 717
spec 4700 17 4701
refl 445
law 4703
subst 4699 348 4281 4702 4704
subst 4698 4355 4346 4364 4705
refl 448
law 4707
subst 4697 445 4346 4706 4708
subst 4690 4691 4681 4696 4709
refl 449
law 4711
subst 4689 448 4681 4710 4712
subst 4680 4682 4447 4688 4713
refl 450
law 4715
subst 4679 449 4447 4714 4716
subst 4445 4652 4449 4677 4717
subst 4445 4449 4301 4651 4718
refl 451
law 4720
subst 4444 450 4301 4719 4721
subst 4297 4302 4291 4443 4722
subst 4296 451 4291 4723 4721
+ 4285 4346
+ 4282 4725
+ 4280 4726
+ 64 4727
+ 17 4728
+ 17 4306
+ 4310 4730
+ 4307 4731
+ 4305 4732
+ 4303 4733
+ 112 4734
= 4735 1
+ 17 4727
+ 64 4737
+ 112 4733
+ 4303 4739
= 4740 4322
= 4739 1
+ 17 4726
+ 4280 4743
+ 112 4732
+ 4305 4745
= 4746 4329
= 4745 1
+ 17 4725
+ 4282 4749
+ 112 4731
+ 4307 4751
= 4752 4336
= 4751 1
+ 4285 4347
+ 112 4730
+ 4310 4756
= 4757 4343
refl 4755
law 4759
subst 4758 4347 4287 4354 4760
+ 112 4343
+ 4310 113
= 4762 4763
spec 4351 4285 4352
spec 4764 4346 4765
subst 4754 4755 4288 4761 4766
refl 4750
law 4768
subst 4753 4749 4288 4767 4769
+ 112 4336
+ 4307 113
= 4771 4772
spec 4351 4282 4352
spec 4773 4725 4774
subst 4748 4750 4289 4770 4775
refl 4744
law 4777
subst 4747 4743 4289 4776 4778
+ 112 4329
+ 4305 113
= 4780 4781
spec 4351 4280 4352
spec 4782 4726 4783
subst 4742 4744 4290 4779 4784
refl 4738
law 4786
subst 4741 4737 4290 4785 4787
+ 112 4322
+ 4303 113
= 4789 4790
spec 4351 64 4352
spec 4791 4727 4792
subst 4736 4738 4291 4788 4793
= 4277 113
= 4276 1
* 1 112
+ 1 4797
+ 51 4798
* 4799 4346
* 5 127
+ 5 4801
+ 51 4802
* 4803 4730
= 4804 1
+ 4280 4473
+ 64 4806
+ 4346 4807
+ 4305 4475
+ 4303 4809
+ 4730 4810
= 4811 1
+ 4285 4281
+ 4282 4813
+ 4280 4814
+ 64 4815
+ 5 4816
+ 4310 4306
+ 4307 4818
+ 4305 4819
+ 4303 4820
+ 17 4821
= 4822 1
+ 5 4815
+ 64 4824
+ 17 4820
+ 4303 4826
= 4827 4322
= 4826 1
+ 5 4814
+ 4280 4830
+ 17 4819
+ 4305 4832
= 4833 4329
= 4832 1
+ 5 4813
+ 4282 4836
+ 17 4818
+ 4307 4838
= 4839 4336
+ 17 4343
+ 4310 25
= 4841 4842
spec 3895 4285 3896
spec 4843 4281 4844
refl 4837
law 4846
subst 4840 4836 4725 4845 4847
+ 17 4336
+ 4307 25
= 4849 4850
spec 3895 4282 3896
spec 4851 4813 4852
subst 4835 4837 4726 4848 4853
refl 4831
law 4855
subst 4834 4830 4726 4854 4856
+ 17 4329
+ 4305 25
= 4858 4859
spec 3895 4280 3896
spec 4860 4814 4861
subst 4829 4831 4727 4857 4862
refl 4825
law 4864
subst 4828 4824 4727 4863 4865
+ 17 4322
+ 4303 25
= 4867 4868
spec 3895 64 3896
spec 4869 4815 4870
subst 4823 4825 4728 4866 4871
+ 4281 4807
+ 5 4873
+ 4306 4810
+ 17 4875
= 4876 25
= 4875 1
+ 4281 4806
+ 64 4879
+ 4306 4809
+ 4303 4881
= 4882 4322
= 4881 1
+ 4281 4473
+ 4280 4885
+ 4306 4475
+ 4305 4887
= 4888 4329
= 4887 1
+ 4281 4285
+ 4282 4891
+ 4306 4310
+ 4307 4893
= 4894 4336
spec 4362 4285 4363
refl 4892
law 4897
subst 4895 4891 4813 4896 4898
+ 4306 4336
+ 4307 4360
= 4900 4901
+ 3464 8
+ 3464 1
+ 5 4904
= 4903 4905
all 4906
spec 34 4281 717
spec 4907 4282 4908
spec 4902 4285 4909
subst 4890 4892 4814 4899 4910
refl 4886
law 4912
subst 4889 4885 4814 4911 4913
+ 4306 4329
+ 4305 4360
= 4915 4916
spec 4907 4280 4908
spec 4917 4473 4918
subst 4884 4886 4815 4914 4919
refl 4880
law 4921
subst 4883 4879 4815 4920 4922
+ 4306 4322
+ 4303 4360
= 4924 4925
spec 4907 64 4908
spec 4926 4806 4927
subst 4878 4880 4816 4923 4928
refl 4874
law 4930
subst 4877 4873 4816 4929 4931
+ 4730 1
+ 17 4360
= 4933 4934
spec 3542 4281 3543
spec 4935 4807 4936
subst 4812 4874 4817 4932 4937
subst 4812 4817 4728 4872 4938
* 51 4346
* 4798 4346
+ 4940 4941
* 51 4730
* 4802 4730
+ 4943 4944
= 4945 1
+ 4346 4941
+ 4730 4944
= 4948 4933
= 4944 1
+ 4280 4285
+ 4681 4951
+ 4305 4310
+ 4683 4953
= 4954 1
+ 4282 4951
+ 64 4956
+ 4307 4953
+ 4303 4958
= 4959 4322
+ 4307 4329
+ 4305 4336
= 4961 4962
+ 4403 1
+ 5 4964
= 4406 4965
all 4966
spec 34 4282 717
spec 4967 4280 4968
spec 4963 4285 4969
refl 4957
law 4971
subst 4960 4956 4806 4970 4972
spec 4686 4951 4687
subst 4955 4957 4807 4973 4974
* 4797 4346
+ 4691 4976
* 5 4730
* 4801 4730
+ 4978 4979
= 4980 1
+ 4681 4976
+ 4683 4979
= 4983 4684
= 4979 1
* 4797 5
* 4797 4281
+ 4986 4987
* 4801 17
* 4801 4306
+ 4989 4990
= 4991 1
+ 4280 4987
+ 4305 4990
= 4994 4329
= 4990 1
* 112 4281
* 1 4997
* 127 4306
* 5 4999
= 5000 59
= 4999 1
* 348 112
* 4274 127
= 5004 4142
refl 5003
law 5006
subst 5005 348 4281 4702 5007
= 1 5004
* 4274 1
* 127 238
= 5010 5011
all 4164
spec 86 112 717
spec 5013 17 5014
spec 5012 112 5015
subst 5009 5003 4997 5016 5007
subst 5002 5003 4529 5008 5017
subst 5002 4529 4284 4543 5018
refl 4998
law 5020
subst 5001 4997 4284 5019 5021
* 4801 1
* 5 4150
= 5023 5024
spec 85 112 4147
spec 5025 4281 5026
subst 4996 4998 4285 5022 5027
refl 4993
law 5029
subst 4995 4987 4285 5028 5030
+ 1 4990
= 4991 5032
= 4989 1
* 1 148
* 5 146
= 5036 59
spec 4700 5 4701
refl 5035
law 5039
subst 5037 148 4279 5038 5040
spec 5025 5 5026
subst 5034 5035 4280 5041 5042
refl 4988
law 5044
subst 5033 4986 4280 5043 5045
subst 4992 4993 4951 5031 5046
* 4801 25
+ 4989 5023
= 5048 5049
* 17 364
* 5051 8
* 5051 5
* 5051 1
+ 5053 5054
= 5052 5055
all 5056
spec 74 4797 717
spec 5057 5 5058
spec 5050 4281 5059
subst 4985 4988 4951 5047 5060
refl 4982
law 5062
subst 4984 4976 4951 5061 5063
+ 1 4979
= 4980 5065
refl 4977
law 5067
subst 5066 4691 4681 4696 5068
subst 4981 4982 4952 5064 5069
* 4802 1
+ 59 5023
= 5071 5072
spec 79 4797 3716
spec 5073 4346 5074
subst 4950 4977 4952 5070 5075
subst 4950 4952 4807 4975 5076
refl 4947
law 5078
subst 4949 4941 4807 5077 5079
+ 1 4944
= 4945 5081
= 4943 1
* 51 4281
+ 4112 5084
* 51 4306
+ 3150 5086
= 5087 1
+ 5 5084
+ 17 5086
= 5090 25
spec 56 4281 717
refl 5089
law 5093
subst 5091 5084 4281 5092 5094
+ 1 5086
= 5087 5096
spec 56 5 717
refl 5085
law 5099
subst 5097 4112 5 5098 5100
subst 5088 5089 4346 5095 5101
* 51 25
+ 3150 55
= 5103 5104
* 51 8
+ 4112 55
= 5106 5107
all 5108
spec 74 51 717
spec 5109 5 5110
spec 5105 4281 5111
subst 5083 5085 4346 5102 5112
refl 4942
law 5114
subst 5082 4940 4346 5113 5115
subst 4946 4947 4808 5080 5116
* 4803 1
+ 55 5071
= 5118 5119
spec 3808 4798 3809
spec 5120 4346 5121
subst 4805 4942 4808 5117 5122
subst 4805 4808 4728 4939 5123
* 4799 445
* 4803 4275
= 5126 5118
refl 5125
law 5128
subst 5127 445 4346 4706 5129
* 1 4275
= 4276 5131
= 666 1
+ 4798 51
+ 4802 51
= 5135 1
+ 51 4797
+ 1 5137
+ 5 216
+ 51 8
= 5139 5140
spec 34 1 717
spec 33 51 5142
spec 5141 4797 5143
+ 4797 51
+ 1 5145
+ 4801 51
+ 5 5147
= 5148 8
+ 4801 1
+ 1 4801
= 5150 5151
spec 15 4797 717
spec 5152 51 5153
refl 5146
law 5155
subst 5149 5145 5137 5154 5156
+ 4802 1
+ 5 5150
= 5158 5159
spec 22 4797 3585
spec 5160 51 5161
subst 5136 5146 5138 5157 5162
subst 5136 5138 4799 5144 5163
s 4798
= 1 5135
+ 4798 0
s 5167
+ 4802 0
s 5169
= 5170 193
add0 4798
law 5172
refl 5168
law 5174
subst 5171 5167 4798 5173 5175
addS 4798 0
law 5177
subst 5136 5168 5165 5176 5178
refl 5134
law 5180
subst 5166 5134 5165 5179 5181
= 666 193
= 568 1
* 4448 1
* 3785 5
= 5186 1
+ 55 238
+ 4112 4504
= 5189 1
+ 1 238
+ 5 4504
= 5192 8
spec 4700 1 4701
refl 5191
law 5195
subst 5193 238 4797 5194 5196
+ 1 4504
= 5189 5198
refl 5188
law 5200
subst 5199 55 1 4209 5201
subst 5190 5191 4798 5197 5202
* 3785 1
+ 55 4150
= 5204 5205
spec 3808 112 3809
spec 5206 1 5207
subst 5187 5188 4798 5203 5208
= 568 64
refl 288
law 5211
subst 5210 283 4448 4674 5212
subst 5184 5185 4798 5209 5213
refl 444
law 5215
subst 5183 288 4798 5214 5216
subst 5133 5165 5134 5182 5217
subst 5133 5134 4799 5164 5218
refl 446
law 5220
subst 5132 444 4799 5219 5221
subst 4796 5125 4800 5130 5222
subst 4796 4800 4728 5124 5223
refl 447
law 5225
subst 4795 446 4728 5224 5226
subst 4278 4729 4291 4794 5227
subst 4278 4291 451 4724 5228
gen 5229
gen 5230
gen 5231
gen 5232
mp 456 4273 5233
intro 5234
imp 423 2968
all 5236
imp 5237 89
all 5238
imp 5239 89
imp 204 5240
all 5241
spec 5241 1 717
spec 92 1 717
mp 92 5243 5244
intro 5245
imp 287 2968
all 5247
imp 5248 89
all 5249
imp 5250 89
imp 379 5251
imp 5241 5252
all 5253
= 7 0
imp 5255 89
all 5256
imp 5257 89
imp 5258 434
all 5259
imp 5260 89
all 5261
imp 5262 89
imp 97 5263
ind 5241
* 6 112
s 5266
* 5267 1
* 303 0
s 5269
= 5268 5270
imp 5271 89
all 5272
imp 5273 89
imp 5258 5274
all 5275
spec 5261 0 717
spec 181 1 717
imp 97 186
imp 1393 5279
= 665 17
imp 5281 89
all 5282
imp 5283 89
imp 108 1433
imp 5284 5285
all 5286
spec 125 193 717
spec 5287 0 5288
spec 5280 1 5289
mp 5258 5290 717
spec 97 1 717
mp 97 5291 5292
mp 180 5278 5293
intro 5294
dne 5295
intro 5296
gen 5297
mp 5276 5277 5298
intro 5299
intro 5300
mp 5264 5265 5301
spec 2137 5 2138
mp 102 5303 2140
mp 379 5304 717
mp 204 717 5305
= 7 561
imp 5307 89
all 5308
imp 5309 89
* 1549 17
s 5311
= 2978 5312
imp 5313 89
all 5314
imp 5315 89
imp 5310 5316
all 5317
imp 5318 89
all 5319
imp 5320 89
* 384 5
= 5322 3193
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
= 169 112
imp 5329 89
all 5330
imp 5331 89
= 113 112
imp 5333 89
all 5334
imp 5335 89
* 514 5
= 5337 3204
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 2959 5344
imp 3131 5345
imp 1547 5346
imp 1540 5347
imp 1011 1597
imp 229 5349
all 5350
* 685 5
s 3236
= 5352 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 379 5360
imp 1686 5361
imp 5351 5362
imp 1593 5363
all 5364
= 216 519
imp 5366 89
all 5367
imp 5368 89
= 59 690
imp 5370 89
all 5371
imp 5372 89
imp 363 5373
imp 229 5374
all 5375
* 773 5
* 1778 1
s 5378
= 5377 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 379 5386
imp 375 5387
imp 5376 5388
imp 5369 5389
all 5390
all 5391
spec 400 112 717
spec 5392 17 5393
spec 5365 17 5394
spec 5348 5 5395
mp 359 5396 717
mp 371 5397 717
spec 92 17 717
mp 5336 5398 5399
mp 5332 5400 717
= 7 563
imp 5402 89
all 5403
imp 5404 89
* 3344 17
s 5406
= 3376 5407
imp 5408 89
all 5409
imp 5410 89
imp 5405 5411
all 5412
imp 5413 89
all 5414
imp 5415 89
= 7 928
imp 5417 89
all 5418
imp 5419 89
* 1880 1
* 1914 17
s 5422
= 5421 5423
imp 5424 89
all 5425
imp 5426 89
imp 5420 5427
all 5428
imp 5429 89
all 5430
imp 5431 89
* 127 5407
+ 5433 17
* 3344 5434
s 5435
= 3376 5436
imp 5437 89
all 5438
imp 5439 89
imp 5405 5440
all 5441
* 17 3193
+ 5443 1
spec 5430 5444 717
* 773 1
= 5446 5
imp 5447 89
all 5448
imp 5449 89
s 3454
* 3027 5451
* 112 5451
+ 5453 5
* 1549 5454
s 5455
= 1 5436
* 3344 1
s 5458
* 127 5459
+ 5460 1
* 3344 5461
s 5462
* 3346 5459
= 5463 5464
* 1914 1
s 5466
* 5 5467
+ 5468 1
* 1914 5469
s 5470
* 1914 5
s 5472
* 5473 5467
= 5471 5474
all 5475
spec 411 1549 717
spec 5476 112 5477
spec 5465 5 5478
refl 5456
law 5480
subst 5457 5456 5452 5479 5481
= 1 127
imp 5483 89
* 3346 5407
= 3376 5485
imp 5486 89
all 5487
imp 5488 89
* 1914 364
s 5490
= 5446 5491
imp 5492 89
all 5493
imp 5494 89
* 5491 5
= 5446 5496
imp 5497 89
all 5498
imp 5499 89
imp 5495 5500
= 3296 17
imp 5502 89
all 5503
imp 5504 89
= 3296 69
imp 5506 89
all 5507
imp 5508 89
imp 5505 5509
all 5510
* 193 512
s 5512
spec 249 5513 717
spec 5511 3027 5514
spec 5501 5451 5515
= 7 364
imp 5517 89
all 5518
imp 5519 89
= 5421 5491
imp 5521 89
all 5522
imp 5523 89
imp 3373 5524
spec 5525 1 717
spec 209 127 2911
spec 252 1 717
spec 251 127 5528
mp 5405 5529 717
mp 815 5527 5530
mp 5484 5531 717
mp 5520 5526 5532
mp 3380 5516 5533
mp 5489 717 5534
intro 5535
* 1914 112
s 5537
* 5491 5538
= 5421 5539
imp 5540 89
all 5541
imp 5542 89
subst 2373 1 127 717 2498
* 928 690
s 5545
* 5546 1
= 5547 5
imp 5548 89
all 5549
imp 5550 89
* 5451 3027
= 1 5485
* 3346 1
* 1 3346
= 5554 5555
spec 66 3027 717
spec 5556 5451 5557
refl 5452
law 5559
subst 5553 5452 5552 5558 5560
* 563 519
s 5562
* 5563 1
= 5564 5407
imp 5565 89
all 5566
imp 5567 89
= 5547 5538
imp 5569 89
all 5570
imp 5571 89
* 5538 5
= 5547 5573
imp 5574 89
all 5575
imp 5576 89
imp 5572 5577
* 1143 778
s 5579
* 5580 1
= 5581 17
imp 5582 89
all 5583
imp 5584 89
= 5581 69
imp 5586 89
all 5587
imp 5588 89
imp 5585 5589
all 5590
* 561 512
s 5592
spec 249 5593 717
spec 5591 5451 5594
spec 5578 3027 5595
* 5593 17
= 5597 5451
spec 5566 17 717
mp 5598 5599 717
intro 5600
mp 5568 5596 5601
subst 5551 5552 5452 5561 5602
subst 5543 127 1 5544 5603
mp 5489 717 5604
intro 5605
mp 5484 5536 5606
intro 5607
dne 5608
subst 5450 5452 5456 5482 5609
intro 5610
gen 5611
mp 5442 5445 5612
intro 5613
mp 5432 717 5614
intro 5615
gen 5616
mp 5325 717 5617
intro 5618
dne 5619
mp 5416 717 5620
intro 5621
gen 5622
mp 5328 5401 5623
intro 5624
dne 5625
mp 5321 717 5626
intro 5627
gen 5628
mp 5239 5306 5629
intro 5630
dne 5631
intro 5632
intro 5633
gen 5634
mp 5254 5302 5635
mp 5242 5246 5636
intro 5637
intro 5638
gen 5639
gen 5640
mp 443 5235 5641
intro 5642
s 148
* 17 5644
+ 5645 5
* 112 5646
s 5647
= 5648 1
* 17 17
* 5 5650
* 1 5651
* 1 17
+ 5653 4303
+ 5652 5654
+ 51 5655
s 348
* 5657 5644
= 1 5658
= 5658 1
+ 51 4303
+ 51 5653
* 5661 5662
+ 51 4281
+ 51 4279
* 5664 5665
= 5666 1
+ 5652 4303
+ 5662 5668
* 5 4284
+ 5670 4281
+ 5665 5671
= 5672 1
+ 5653 5668
+ 51 5674
+ 4279 5671
+ 51 5676
= 5677 216
+ 5670 1
+ 4279 5679
+ 4279 1
+ 5670 5681
= 5680 5682
+ 4304 8
+ 4304 1
+ 5 5685
= 5684 5686
all 5687
spec 34 5653 717
spec 5688 5652 5689
spec 5683 4303 5690
refl 5675
law 5692
subst 5678 5674 5655 5691 5693
+ 5665 1
+ 51 5681
= 5695 5696
+ 3804 1
= 5698 5140
all 5699
spec 23 51 717
spec 5700 5653 5701
spec 5697 5668 5702
subst 5673 5675 5656 5694 5703
* 51 5662
* 4303 5662
+ 5705 5706
* 51 5665
* 4281 5665
+ 5708 5709
= 5710 1
+ 5662 5706
+ 5665 5709
= 5713 5695
= 5709 1
+ 4303 5652
+ 4281 1
+ 1 4281
= 5717 5718
spec 15 4303 717
spec 5719 5652 5720
* 4303 5653
+ 4601 5722
* 4281 51
* 4281 4279
+ 5724 5725
= 5726 1
+ 4303 5722
+ 4281 5725
= 5729 5717
= 5725 1
* 1 5650
* 5 5732
* 5 4283
* 17 5734
= 5735 1
* 64 5650
spec 4610 5650 4611
* 59 5650
* 69 4283
* 1 4283
= 5740 5741
= 70 5653
spec 66 5 717
spec 5743 1 5744
refl 5739
law 5746
subst 5742 59 64 5745 5747
= 1 5740
* 148 1
* 112 59
= 5750 5751
all 5752
spec 86 5 717
spec 5753 1 5754
spec 84 5650 5755
subst 5749 5739 5733 5756 5747
subst 5736 5739 5737 5748 5757
subst 5736 5737 5652 5738 5758
* 17 5653
* 5 5760
* 112 4279
* 17 5762
= 5763 70
= 5762 1
* 5653 17
* 4279 1
* 5 238
= 5767 5768
spec 85 17 4147
spec 5769 17 5770
* 70 17
* 148 112
= 5773 4797
= 238 4797
spec 66 17 717
spec 5775 1 5776
refl 5772
law 5778
subst 5774 70 5653 5777 5779
= 1 5773
spec 4540 1 4541
spec 5752 17 5782
subst 5781 5772 5760 5783 5779
subst 5765 5772 5766 5780 5784
subst 5765 5766 5732 5771 5785
refl 5761
law 5787
subst 5764 5760 5732 5786 5788
* 17 238
= 4628 5790
spec 5753 17 5754
spec 5791 5653 5792
subst 5731 5761 5733 5789 5793
subst 5731 5733 5652 5759 5794
refl 5728
law 5796
subst 5730 5722 5652 5795 5797
+ 1 5725
= 5726 5799
spec 53 4303 717
refl 5723
law 5802
subst 5800 4601 4303 5801 5803
subst 5727 5728 5716 5798 5804
* 4281 216
+ 5724 4628
= 5806 5807
* 4306 8
* 4306 5
+ 5810 4534
= 5809 5811
all 5812
spec 74 4303 717
spec 5813 51 5814
spec 5808 5653 5815
subst 5715 5723 5716 5805 5816
subst 5715 5716 5668 5721 5817
refl 5712
law 5819
subst 5714 5706 5668 5818 5820
+ 1 5709
= 5710 5822
= 5708 1
* 51 51
* 51 5653
+ 5825 5826
* 51 4279
+ 5825 5828
= 5829 1
+ 51 5826
+ 51 5828
= 5832 216
spec 56 5653 717
refl 5831
law 5835
subst 5833 5826 5653 5834 5836
+ 1 5828
= 5829 5838
spec 56 51 717
refl 5827
law 5841
subst 5839 5825 51 5840 5842
subst 5830 5831 5662 5837 5843
* 51 216
+ 5825 55
= 5845 5846
spec 5109 51 5110
spec 5847 5653 5848
subst 5824 5827 5662 5844 5849
refl 5707
law 5851
subst 5823 5705 5662 5850 5852
subst 5711 5712 5669 5821 5853
* 5664 1
+ 55 4628
= 5855 5856
spec 3808 4303 3809
spec 5857 5662 5858
subst 5667 5707 5669 5854 5859
subst 5667 5669 5656 5704 5860
* 5661 402
* 5664 5644
= 5863 5855
= 5644 1
+ 5653 51
+ 1 4279
= 5681 5867
spec 15 5653 717
spec 5868 51 5869
s 5653
+ 4279 51
= 1 5872
= 5872 1
+ 5653 0
s 5875
+ 4279 0
s 5877
= 5878 193
add0 5653
law 5880
refl 5876
law 5882
subst 5879 5875 5653 5881 5883
addS 5653 0
law 5885
subst 5874 5876 5871 5884 5886
refl 5866
law 5888
subst 5873 5866 5871 5887 5889
= 5644 193
refl 402
law 5892
subst 5891 70 5653 5777 5893
subst 5865 5871 5866 5890 5894
subst 5865 5866 5662 5870 5895
refl 5862
law 5897
subst 5864 402 5662 5896 5898
* 1 5644
= 5658 5900
= 5657 1
+ 4303 51
spec 5719 51 5720
s 4303
+ 4281 51
= 1 5906
= 5906 1
+ 4303 0
s 5909
+ 4281 0
s 5911
= 5912 193
add0 4303
law 5914
refl 5910
law 5916
subst 5913 5909 4303 5915 5917
addS 4303 0
law 5919
subst 5908 5910 5905 5918 5920
refl 5903
law 5922
subst 5907 5903 5905 5921 5923
= 5657 193
spec 5775 5 5776
refl 407
law 5927
subst 5925 69 4303 5926 5928
subst 5902 5905 5903 5924 5929
subst 5902 5903 5661 5904 5930
refl 408
law 5932
subst 5901 407 5661 5931 5933
subst 5660 5862 5663 5899 5934
subst 5660 5663 5656 5861 5935
subst 5659 408 5656 5936 5933
+ 5655 51
+ 4279 4281
+ 5670 5939
+ 5940 51
= 5941 1
+ 51 5654
+ 5652 5943
+ 5670 216
+ 51 5679
= 5945 5946
* 17 4309
+ 5948 8
+ 5948 1
+ 5 5950
= 5949 5951
all 5952
spec 34 5652 717
spec 5953 51 5954
spec 5947 5654 5955
+ 5654 51
+ 5652 5957
+ 5939 51
+ 5670 5959
= 5960 5679
= 5959 1
+ 5653 5661
+ 4279 216
= 5964 5696
spec 5688 51 5689
spec 5965 4303 5966
+ 5653 5903
+ 4279 5906
= 5969 5681
refl 5968
law 5971
subst 5970 5903 5661 5904 5972
+ 5939 1
+ 4279 5717
= 5974 5975
+ 4304 5
+ 5977 1
= 5978 5684
all 5979
spec 23 5653 717
spec 5980 4303 5981
spec 5976 51 5982
subst 5962 5968 5963 5973 5983
subst 5962 5963 5943 5967 5984
refl 5958
law 5986
subst 5961 5957 5943 5985 5987
+ 5940 1
+ 5670 5974
= 5989 5990
+ 5948 5
+ 5992 1
= 5993 5949
all 5994
spec 23 5652 717
spec 5995 5654 5996
spec 5991 51 5997
subst 5942 5958 5944 5988 5998
subst 5942 5944 5656 5956 5999
s 5655
= 1 5941
+ 5655 0
s 6003
+ 5940 0
s 6005
= 6006 193
add0 5655
law 6008
refl 6004
law 6010
subst 6007 6003 5655 6009 6011
addS 5655 0
law 6013
subst 5942 6004 6001 6012 6014
refl 5938
law 6016
subst 6002 5938 6001 6015 6017
= 5648 193
= 5647 1
* 1 4303
+ 6021 5
+ 1 6022
* 17 6023
* 5 4281
+ 6025 17
+ 5 6026
* 112 6027
= 6028 1
* 17 6022
+ 70 6030
* 112 6026
+ 148 6032
= 6033 1
+ 5653 6030
+ 4279 6032
= 6036 5681
= 6032 1
* 17 6021
+ 6039 69
* 112 6025
+ 6041 348
= 6042 1
+ 5652 69
+ 5670 348
= 6045 5679
refl 6044
law 6047
subst 6046 69 4303 5926 6048
+ 1 348
= 6042 6050
= 6041 1
* 17 4303
* 1 6053
* 5 4997
= 6055 59
= 4997 1
* 4303 17
spec 5791 17 5792
* 69 17
= 5003 4797
refl 6060
law 6062
subst 6061 69 4303 5926 6063
= 1 5003
* 348 1
* 112 70
= 6066 6067
spec 4540 5 4541
spec 6068 17 6069
subst 6065 6060 6053 6070 6063
subst 6057 6060 6058 6064 6071
subst 6057 6058 5651 6059 6072
refl 6054
law 6074
subst 6056 6053 5651 6073 6075
* 5653 4303
spec 5769 4303 5770
* 70 4303
* 148 4281
= 6080 4282
refl 6079
law 6082
subst 6081 70 5653 5777 6083
= 1 6080
spec 5752 4303 5782
subst 6085 6079 6039 6086 6083
subst 6052 6079 6077 6084 6087
subst 6052 6077 6054 6078 6088
subst 6052 6054 5652 6076 6089
refl 6040
law 6091
subst 6051 6039 5652 6090 6092
subst 6043 6044 5668 6049 6093
+ 6025 1
* 112 6095
+ 6041 238
= 6096 6097
spec 4507 6021 4508
spec 6098 5 6099
subst 6038 6040 5668 6094 6100
refl 6035
law 6102
subst 6037 6030 5668 6101 6103
+ 1 6032
= 6033 6105
refl 6031
law 6107
subst 6106 70 5653 5777 6108
subst 6034 6035 5674 6104 6109
spec 4507 1 4508
spec 3652 6022 6111
subst 6029 6031 5674 6110 6112
subst 6029 5674 5655 5691 6113
= 5647 238
= 5646 1
+ 6022 1
+ 6026 5
= 6118 1
+ 6021 13
+ 6025 8
+ 5 6095
= 6121 6122
* 17 4306
+ 6124 8
+ 6124 1
+ 5 6126
= 6125 6127
all 6128
spec 34 6021 717
spec 6129 1 6130
spec 6123 5 6131
+ 6021 8
+ 6025 18
= 6134 6095
refl 6133
law 6136
subst 6135 8 13 3853 6137
+ 6026 1
+ 6025 25
= 6139 6140
+ 6124 5
+ 6142 1
= 6143 6125
all 6144
spec 23 6021 717
spec 6145 5 6146
spec 6141 1 6147
subst 6119 6133 6120 6138 6148
subst 6119 6120 6023 6132 6149
= 5646 13
= 5645 1
* 5 5662
* 17 5665
= 6154 1
+ 5 6021
spec 2937 6021 2938
* 5 5653
+ 3636 6158
* 17 4279
+ 3639 6160
= 6161 1
+ 5 6158
+ 17 6160
= 6164 25
= 6160 1
* 64 17
spec 4610 17 4611
* 59 17
* 69 112
= 6170 4797
refl 6169
law 6172
subst 6171 59 64 5745 6173
= 1 6170
spec 84 17 5755
subst 6175 6169 6158 6176 6173
subst 6166 6169 6167 6174 6177
subst 6166 6167 6021 6168 6178
refl 6163
law 6180
subst 6165 6158 6021 6179 6181
+ 1 6160
= 6161 6183
refl 6159
law 6185
subst 6184 3636 5 3662 6186
subst 6162 6163 6156 6182 6187
spec 3669 5653 3670
subst 6155 6159 6156 6188 6189
subst 6155 6156 6022 6157 6190
= 5645 70
refl 403
law 6193
subst 6192 402 5662 5896 6194
subst 6152 6153 6022 6191 6195
refl 404
law 6197
subst 6151 403 6022 6196 6198
subst 6116 6117 6023 6150 6199
refl 405
law 6201
subst 6115 404 6023 6200 6202
subst 6020 6024 5655 6114 6203
refl 406
law 6205
subst 6019 405 5655 6204 6206
subst 5649 6001 5938 6018 6207
subst 5649 5938 5656 6000 6208
subst 5649 5656 408 5937 6209
gen 6210
gen 6211
gen 6212
mp 412 5643 6213
intro 6214
* 1206 5
* 5593 1
s 6217
= 6216 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
= 58 364
imp 6226 89
all 6227
spec 1546 193 717
spec 220 1 717
mp 220 6229 6230
= 113 127
imp 6232 89
all 6233
imp 6234 89
imp 635 186
imp 1355 6236
spec 5287 17 5288
spec 6237 112 6238
+ 193 5
= 6240 17
spec 421 5 717
+ 6 17
= 6243 1
+ 51 13
+ 168 5
= 1 6246
= 6246 1
+ 51 17
+ 6249 5
= 6250 1
+ 51 18
= 6252 216
refl 5140
law 6254
subst 6253 8 13 3853 6255
+ 6249 1
+ 51 25
= 6257 6258
spec 5700 5 5701
spec 6259 1 6260
subst 6251 5140 6245 6256 6261
= 6246 13
= 168 1
+ 5 51
spec 2937 51 2938
+ 17 51
= 1 6267
= 6267 1
+ 5 0
s 6270
+ 17 0
s 6272
= 6273 193
add0 5
law 6275
refl 6271
law 6277
subst 6274 6270 5 6276 6278
addS 5 0
law 6280
subst 6269 6271 6 6279 6281
refl 6265
law 6283
subst 6268 6265 6 6282 6284
subst 6264 6265 3804 6266 6285
refl 7
law 6287
subst 6263 6 3804 6286 6288
subst 6248 5698 6245 6262 6289
subst 6247 7 6245 6290 6288
+ 216 5
spec 5700 1 5701
spec 5699 5 6293
= 6243 42
= 6 1
+ 1 51
spec 15 1 717
spec 14 51 6298
= 1 6265
= 6265 1
+ 1 0
s 6302
= 6271 193
add0 1
law 6305
refl 6303
law 6307
subst 6304 6302 1 6306 6308
addS 1 0
law 6310
subst 6301 6303 193 6309 6311
refl 6297
law 6313
subst 6300 6297 193 6312 6314
subst 6296 6297 216 6299 6315
refl 6240
law 6317
subst 6295 193 216 6316 6318
subst 6244 6292 6245 6294 6319
subst 6244 6245 7 6291 6320
subst 6244 7 17 717 6321
mp 6241 6242 6322
intro 6323
mp 423 6239 6324
mp 6235 6325 717
mp 2959 6231 6326
* 1712 5
s 5564
= 6328 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
* 1206 1
* 1205 1205
* 1205 6338
s 6339
= 6337 6340
imp 6341 89
all 6342
= 216 1205
imp 6344 89
all 6345
imp 6346 89
spec 346 380 717
= 216 568
imp 6349 89
all 6350
imp 6351 89
imp 229 6352
imp 3139 6353
spec 236 168 717
spec 6354 364 6355
mp 3135 6356 3171
mp 1593 6357 717
mp 6347 6348 6358
* 563 690
s 6360
* 6361 5
s 5547
= 6362 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
* 561 17
* 561 1711
* 6371 6372
+ 6373 5
* 1712 6374
= 6375 6329
imp 6376 89
all 6377
imp 6378 89
* 283 5
* 283 1205
* 6380 6381
+ 6382 1
spec 6368 6383 717
* 1206 6383
* 5593 6382
s 6386
= 6385 6387
spec 6377 6382 717
= 6375 1
* 1206 6382
+ 6391 6337
* 1712 6373
+ 6393 6328
= 6394 1
+ 6391 6340
* 1711 1711
* 1711 6397
s 6398
+ 6393 6399
= 6400 1
* 513 6382
s 6402
+ 6391 6403
* 1601 6373
s 6405
+ 6393 6406
= 6407 1
+ 1206 513
* 6409 6382
s 6410
+ 1712 1601
* 6412 6373
s 6413
* 1 6373
s 6415
= 6414 6416
= 1 5563
= 5563 1
+ 283 168
* 6420 512
s 6421
+ 561 283
* 6423 519
s 6424
= 6425 1
+ 1205 513
s 6427
= 1 6412
+ 1712 1
+ 1711 1
s 6431
= 6430 6432
spec 11 1205 717
spec 6433 513 6434
refl 6409
law 6436
subst 6429 6409 6428 6435 6437
= 6425 193
* 6423 1
+ 571 288
= 6440 6441
+ 563 5
* 6443 1
+ 2369 59
= 6444 6445
all 6446
spec 80 283 717
spec 6447 168 6448
spec 6442 512 6449
refl 6422
law 6451
subst 6439 6421 6427 6450 6452
subst 6426 6428 6409 6438 6453
* 1 519
s 6455
= 5563 6456
+ 283 17
s 6458
= 1 6423
addS 283 17
law 6461
refl 6420
law 6463
subst 6460 6420 6459 6462 6464
= 563 193
+ 561 112
= 1 6467
refl 6458
law 6469
subst 6468 6458 127 717 6470
refl 561
law 6472
subst 6466 127 6458 6471 6473
subst 3816 6459 6420 6465 6474
refl 5593
law 6476
subst 6457 561 6420 6475 6477
subst 6419 6422 6409 6454 6478
subst 6418 5593 6409 6479 6477
refl 6411
law 6481
subst 6417 6409 5593 6480 6482
+ 6391 6402
s 6484
+ 6393 6405
s 6486
= 6487 193
= 1 6413
* 6412 1
* 1712 1
* 1601 1
+ 6491 6492
= 6490 6493
+ 6361 5
* 6495 1
* 6361 1
+ 6497 59
= 6496 6498
all 6499
spec 80 1206 717
spec 6500 513 6501
spec 6494 6382 6502
refl 6410
law 6504
subst 6489 6410 6484 6503 6505
refl 6485
law 6507
subst 6488 6484 6410 6506 6508
addS 6391 6402
law 6510
subst 6408 6485 6411 6509 6511
subst 6408 6411 6387 6483 6512
+ 6393 193
= 6400 6514
= 1 6405
= 6405 1
* 168 6380
* 512 6381
* 6518 6519
* 519 6372
* 1 6521
= 6522 6398
* 283 6371
= 1 6524
= 6524 1
* 168 5
* 283 6527
* 283 17
* 561 6529
= 6530 571
refl 6528
law 6532
subst 6531 6527 512 717 6533
+ 6025 4279
+ 4303 6535
+ 5 6536
= 1 6530
= 6530 1
+ 5 4303
* 4448 6540
* 3785 4286
= 6542 1
+ 6540 6535
+ 4286 1
+ 17 5717
= 6545 6546
spec 3542 4303 3543
spec 6547 6535 6548
* 51 6540
* 112 6540
+ 6550 6551
* 51 4286
* 127 4286
+ 6553 6554
= 6555 1
+ 6540 6551
+ 4286 6554
= 6558 6545
= 6554 1
+ 4279 6025
+ 1 4304
= 5685 6562
spec 15 4279 717
spec 6563 6025 6564
* 112 4303
+ 148 6566
* 127 4281
+ 146 6568
= 6569 1
+ 4279 6566
+ 4304 6568
= 6572 5685
= 6568 1
* 5 348
* 17 4274
= 6576 70
refl 6575
law 6578
subst 6577 348 4281 4702 6579
* 4279 17
* 4304 1
* 17 4150
= 6582 6583
spec 5753 112 5754
spec 6584 17 6585
* 148 17
* 146 112
= 6588 4797
refl 6587
law 6590
subst 6589 148 4279 5038 6591
= 1 6588
* 146 1
* 127 70
= 6594 6595
spec 5013 5 5014
spec 6596 17 6597
subst 6593 6587 6566 6598 6591
subst 6574 6587 6581 6592 6599
subst 6574 6581 6575 6586 6600
subst 6574 6575 6025 6580 6601
refl 6571
law 6603
subst 6573 6566 6025 6602 6604
+ 1 6568
= 6569 6606
refl 6567
law 6608
subst 6607 148 4279 5038 6609
subst 6570 6571 6561 6605 6610
* 127 25
+ 146 4150
= 6612 6613
* 364 8
+ 4152 3801
= 6615 6616
all 6617
spec 74 112 717
spec 6618 5 6619
spec 6614 4303 6620
subst 6560 6567 6561 6611 6621
subst 6560 6561 6535 6565 6622
refl 6557
law 6624
subst 6559 6551 6535 6623 6625
+ 1 6554
= 6555 6627
= 6553 1
* 51 4303
+ 4112 6630
+ 3150 5084
= 6632 1
+ 5 6630
+ 17 5084
= 6635 25
spec 56 4303 717
refl 6634
law 6638
subst 6636 6630 4303 6637 6639
+ 1 5084
= 6632 6641
refl 6631
law 6643
subst 6642 4112 5 5098 6644
subst 6633 6634 6540 6640 6645
spec 5105 4303 5111
subst 6629 6631 6540 6646 6647
refl 6552
law 6649
subst 6628 6550 6540 6648 6650
subst 6556 6557 6544 6626 6651
spec 5206 6540 5207
subst 6543 6552 6544 6652 6653
subst 6543 6544 6537 6549 6654
* 4448 6527
* 3785 6529
= 6657 5204
= 6529 1
* 6249 5
* 4448 17
= 6661 1
+ 4112 69
+ 3150 348
= 6664 1
+ 5 69
+ 17 348
= 6667 25
refl 6666
law 6669
subst 6668 69 4303 5926 6670
= 6664 6050
refl 6663
law 6673
subst 6672 4112 5 5098 6674
subst 6665 6666 6540 6671 6675
= 5185 5188
spec 3808 17 3809
spec 6677 5 6678
subst 6662 6663 6540 6676 6679
= 6529 5653
= 283 1
spec 1134 51 1135
= 1 4656
= 4656 1
= 4661 193
add0 17
law 6687
refl 6273
law 6689
subst 6686 6272 17 6688 6690
addS 17 0
law 6692
subst 6685 6273 168 6691 6693
refl 6267
law 6695
subst 6684 6267 168 6694 6696
subst 6682 6267 6249 6683 6697
refl 6527
law 6699
subst 6681 168 6249 6698 6700
subst 6659 6660 6540 6680 6701
refl 6656
law 6703
subst 6658 6527 6540 6702 6704
* 1 6529
= 6530 6706
subst 6707 283 4448 4674 6533
subst 6539 6656 6541 6705 6708
subst 6539 6541 6537 6655 6709
subst 6538 6528 6537 6710 6533
+ 5 4279
* 6249 6712
+ 17 4304
* 4448 6714
= 6715 1
+ 4303 6025
+ 6712 6717
+ 4281 6124
+ 6714 6719
= 6720 1
+ 4279 6717
+ 5 6722
+ 4304 6719
+ 17 6724
= 6725 25
= 6724 1
+ 4303 6561
+ 4304 6124
+ 4281 6729
= 6730 5717
refl 6728
law 6732
subst 6731 6561 6535 6565 6733
+ 4304 5717
+ 4281 5685
= 6735 6736
+ 4419 8
+ 4419 1
+ 5 6739
= 6738 6740
all 6741
spec 34 4279 717
spec 6742 4303 6743
spec 6737 6025 6744
subst 6727 6728 6536 6734 6745
refl 6723
law 6747
subst 6726 6722 6536 6746 6748
+ 6714 1
+ 17 5685
= 6750 6751
spec 3542 4279 3543
spec 6752 6717 6753
subst 6721 6723 6537 6749 6754
* 51 6712
* 17 6712
+ 6756 6757
* 51 6714
* 112 6714
+ 6759 6760
= 6761 1
+ 6712 6757
+ 6714 6760
= 6764 6750
= 6760 1
+ 69 6160
* 112 4304
+ 348 6768
= 6769 1
+ 4303 6160
+ 4281 6768
= 6772 5717
= 6768 1
* 4303 112
spec 5791 112 5792
* 348 127
= 6777 4142
refl 6170
law 6779
subst 6778 69 4303 5926 6780
= 1 6777
spec 6068 112 6069
subst 6782 6170 6160 6783 6780
subst 6774 6170 6775 6781 6784
subst 6774 6775 6025 6776 6785
refl 6771
law 6787
subst 6773 6160 6025 6786 6788
+ 1 6768
= 6769 6790
refl 6767
law 6792
subst 6791 69 4303 5926 6793
subst 6770 6771 6717 6789 6794
* 112 25
+ 348 238
= 6796 6797
spec 4507 5 4508
spec 6798 4279 6799
subst 6766 6767 6717 6795 6800
refl 6763
law 6802
subst 6765 6757 6717 6801 6803
+ 1 6760
= 6761 6805
= 6759 1
+ 4112 5828
* 51 4304
+ 3150 6809
= 6810 1
+ 5 5828
+ 17 6809
= 6813 25
spec 56 4279 717
refl 6812
law 6816
subst 6814 5828 4279 6815 6817
+ 1 6809
= 6810 6819
refl 6808
law 6821
subst 6820 4112 5 5098 6822
subst 6811 6812 6712 6818 6823
spec 5105 4279 5111
subst 6807 6808 6712 6824 6825
refl 6758
law 6827
subst 6806 6756 6712 6826 6828
subst 6762 6763 6718 6804 6829
spec 6677 6712 6678
subst 6716 6758 6718 6830 6831
subst 6716 6718 6537 6755 6832
* 6249 6380
* 4448 6371
= 6835 5185
= 6371 1
* 4448 5
* 3785 17
= 6839 1
+ 4112 148
+ 3150 146
= 6842 1
+ 5 148
+ 17 146
= 6845 25
refl 6844
law 6847
subst 6846 148 4279 5038 6848
+ 1 146
= 6842 6850
refl 6841
law 6852
subst 6851 4112 5 5098 6853
subst 6843 6844 6712 6849 6854
spec 5206 5 5207
subst 6840 6841 6712 6855 6856
= 6371 5653
refl 6380
law 6859
subst 6858 283 4448 4674 6860
subst 6837 6838 6712 6857 6861
refl 6834
law 6863
subst 6836 6380 6712 6862 6864
* 1 6371
= 6524 6866
refl 6518
law 6868
subst 6867 168 6249 6698 6869
subst 6526 6834 6713 6865 6870
subst 6526 6713 6537 6833 6871
subst 6526 6537 6528 6711 6872
subst 6526 6528 1205 6534 6873
subst 6525 6518 1205 6874 6869
* 1711 1
= 6876 6398
= 1 6521
= 6521 1
* 512 283
* 6880 1205
* 519 561
* 6882 1711
* 1 1711
= 6883 6884
* 519 1
= 6886 6455
spec 66 512 717
spec 6887 283 6888
refl 6881
law 6890
subst 6885 6880 1205 6889 6891
= 1 6883
* 6882 1
* 519 571
= 6894 6895
* 690 5
* 6897 1
* 690 59
= 6898 6899
all 6900
spec 86 512 717
spec 6901 283 6902
spec 6896 1205 6903
subst 6893 6881 6519 6904 6891
subst 6879 6881 6338 6892 6905
refl 6519
law 6907
subst 6878 6519 6338 6906 6908
refl 6339
law 6910
subst 6877 6338 6519 6909 6911
subst 6523 1205 6518 6875 6912
* 6371 1
* 1601 6914
* 6524 6886
= 6915 6916
* 3253 59
* 690 1
* 568 6919
= 6918 6920
all 6921
* 2365 59
* 753 70
= 6923 6924
all 6925
all 6926
spec 354 168 717
spec 6927 512 6928
spec 6922 6380 6929
spec 6917 6381 6930
subst 6517 6520 6339 6913 6931
refl 6402
law 6933
subst 6516 6402 6339 6932 6934
refl 6396
law 6936
subst 6515 6339 6402 6935 6937
subst 6401 6404 6387 6513 6938
+ 6393 1
= 6394 6940
refl 6392
law 6942
subst 6941 6337 6340 717 6943
subst 6395 6396 6387 6939 6944
+ 6373 1
* 1712 6946
+ 6393 6491
= 6947 6948
* 6361 8
+ 6362 6497
= 6950 6951
all 6952
spec 74 1206 717
spec 6953 6382 6954
spec 6949 1 6955
subst 6390 6392 6387 6945 6956
mp 6388 6389 6957
intro 6958
mp 6379 6384 6959
intro 6960
mp 6370 717 6961
intro 6962
gen 6963
mp 6343 6359 6964
intro 6965
dne 6966
mp 6336 717 6967
intro 6968
gen 6969
mp 6228 6327 6970
intro 6971
dne 6972
mp 6225 717 6973
intro 6974
gen 6975
mp 378 717 6976
intro 6977
dne 6978
intro 6979
intro 6980
intro 6981
intro 6982
gen 6983
gen 6984
gen 6985
gen 6986
mp 401 6215 6987
intro 6988
* 4274 69
= 6990 1
* 112 83
* 112 69
* 127 6993
= 6994 1
* 112 4609
* 146 148
= 1 6997
spec 6596 70 6597
refl 350
law 7000
subst 6998 350 6996 6999 7001
= 6994 4150
= 6993 1
* 17 148
= 1 7005
= 7005 1
= 7005 70
refl 4609
law 7009
subst 7008 70 5653 5777 7010
subst 7007 6158 6021 6179 7011
subst 7006 4609 6021 7012 7010
* 17 64
= 6566 1
* 1 69
= 6575 59
refl 7016
law 7018
subst 7017 69 4303 5926 7019
* 5653 5
spec 5769 5 5770
* 70 5
= 6587 5653
refl 7023
law 7025
subst 7024 70 5653 5777 7026
= 1 6587
spec 5752 5 5782
subst 7028 7023 7014 7029 7026
subst 7015 7023 7021 7027 7030
subst 7015 7021 7016 7022 7031
subst 7015 7016 6021 7020 7032
= 6993 238
refl 83
law 7035
subst 7034 59 64 5745 7036
subst 7004 7014 6021 7033 7037
subst 7004 6021 4609 7013 7038
refl 6992
law 7040
subst 7003 83 4609 7039 7041
subst 6995 6996 350 7002 7042
spec 5012 59 5015
subst 6991 6992 350 7043 7044
gen 7045
gen 7046
gen 7047
gen 7048
mp 355 6989 7049
intro 7050
spec 337 1 717
mp 229 7052 717
* 168 1
* 17 5650
s 7055
= 7054 7056
imp 7057 89
all 7058
imp 7059 89
s 59
* 6 7061
= 7062 341
spec 7058 7061 717
s 64
* 193 7065
* 1 1
* 1 7067
s 7068
= 7066 7069
subst 1894 5 193 717 1896
s 6
* 6 5
s 7073
* 7072 7074
= 7075 1
+ 7067 7068
+ 7067 7077
+ 7067 7078
+ 1 7079
+ 1 7080
+ 1 7081
+ 51 7082
+ 51 7083
* 193 193
* 193 7085
s 7086
* 6 6
* 6 7088
s 7089
= 1 7090
= 7090 1
+ 7083 51
+ 339 340
+ 339 7094
+ 339 7095
+ 5 7096
+ 5 7097
+ 5 7098
+ 51 7099
+ 7100 51
= 7101 1
+ 7082 51
+ 51 7103
+ 7099 51
+ 51 7105
= 7106 216
= 7105 1
+ 51 7081
+ 1 7109
spec 5141 7081 5143
+ 7081 51
+ 1 7112
+ 7098 51
+ 5 7114
= 7115 8
= 7114 1
+ 51 7080
+ 1 7118
spec 5141 7080 5143
+ 7080 51
+ 1 7121
+ 7097 51
+ 5 7123
= 7124 8
= 7123 1
+ 51 7079
+ 1 7127
spec 5141 7079 5143
+ 7079 51
+ 1 7130
+ 7096 51
+ 5 7132
= 7133 8
= 7132 1
+ 51 7078
+ 7067 7136
+ 339 216
+ 339 1
+ 51 7139
= 7138 7140
+ 5650 8
+ 5650 1
+ 5 7143
= 7142 7144
all 7145
spec 34 7067 717
spec 7146 51 7147
spec 7141 7078 7148
+ 7078 51
+ 7067 7150
+ 7095 51
+ 339 7152
= 7153 7139
= 7152 1
+ 51 7077
+ 7067 7156
spec 7141 7077 7148
+ 7077 51
+ 7067 7159
+ 7094 51
+ 339 7161
= 7162 7139
= 7161 1
+ 51 7068
+ 7067 7165
spec 7141 7068 7148
+ 7068 51
+ 7067 7168
+ 340 51
+ 339 7170
= 7171 7139
+ 340 1
+ 1 340
= 7173 7174
spec 15 7068 717
spec 7175 51 7176
refl 7169
law 7178
subst 7172 7168 7165 7177 7179
+ 7094 1
+ 339 7173
= 7181 7182
+ 5650 5
+ 7184 1
= 7185 7142
all 7186
spec 23 7067 717
spec 7187 7068 7188
spec 7183 51 7189
subst 7164 7169 7166 7180 7190
subst 7164 7166 7156 7167 7191
refl 7160
law 7193
subst 7163 7159 7156 7192 7194
+ 7095 1
+ 339 7181
= 7196 7197
spec 7187 7077 7188
spec 7198 51 7199
subst 7155 7160 7157 7195 7200
subst 7155 7157 7136 7158 7201
refl 7151
law 7203
subst 7154 7150 7136 7202 7204
+ 7096 1
+ 339 7196
= 7206 7207
spec 7187 7078 7188
spec 7208 51 7209
subst 7135 7151 7137 7205 7210
subst 7135 7137 7127 7149 7211
refl 7131
law 7213
subst 7134 7130 7127 7212 7214
+ 7097 1
+ 5 7206
= 7216 7217
spec 22 7079 3585
spec 7218 51 7219
subst 7126 7131 7128 7215 7220
subst 7126 7128 7118 7129 7221
refl 7122
law 7223
subst 7125 7121 7118 7222 7224
+ 7098 1
+ 5 7216
= 7226 7227
spec 22 7080 3585
spec 7228 51 7229
subst 7117 7122 7119 7225 7230
subst 7117 7119 7109 7120 7231
refl 7113
law 7233
subst 7116 7112 7109 7232 7234
+ 7099 1
+ 5 7226
= 7236 7237
spec 22 7081 3585
spec 7238 51 7239
subst 7108 7113 7110 7235 7240
subst 7108 7110 7083 7111 7241
refl 7104
law 7243
subst 7107 7103 7083 7242 7244
+ 7100 1
+ 51 7236
= 7246 7247
spec 5700 7082 5701
spec 7248 51 7249
subst 7102 7104 7084 7245 7250
s 7083
= 1 7101
+ 7083 0
s 7254
+ 7100 0
s 7256
= 7257 193
add0 7083
law 7259
refl 7255
law 7261
subst 7258 7254 7083 7260 7262
addS 7083 0
law 7264
subst 7102 7255 7252 7263 7265
refl 7093
law 7267
subst 7253 7093 7252 7266 7268
= 7090 193
= 7089 1
+ 1 7067
+ 1 7272
+ 51 7273
* 216 7274
+ 5 339
+ 5 7276
+ 51 7277
* 3804 7278
= 7279 1
+ 1 7078
+ 7274 7281
+ 5 7095
+ 7278 7283
= 7284 1
+ 7273 7281
+ 51 7286
+ 7277 7283
+ 51 7288
= 7289 216
= 7288 1
+ 7272 7281
+ 1 7292
+ 7276 7283
+ 5 7294
= 7295 8
= 7294 1
+ 7067 7281
+ 1 7298
+ 339 7283
+ 5 7300
= 7301 8
+ 339 8
+ 5 7139
= 7303 7304
spec 7146 1 7147
spec 7305 7078 7306
refl 7299
law 7308
subst 7302 7298 7080 7307 7309
+ 7276 1
= 7311 7304
spec 22 7067 3585
spec 7312 7281 7313
subst 7297 7299 7081 7310 7314
refl 7293
law 7316
subst 7296 7292 7081 7315 7317
+ 7277 1
+ 5 7311
= 7319 7320
spec 22 7272 3585
spec 7321 7281 7322
subst 7291 7293 7082 7318 7323
refl 7287
law 7325
subst 7290 7286 7082 7324 7326
+ 7278 1
+ 51 7319
= 7328 7329
spec 5700 7273 5701
spec 7330 7281 7331
subst 7285 7287 7083 7327 7332
* 51 7274
* 1 7274
+ 7334 7335
* 51 7278
* 5 7278
+ 7337 7338
= 7339 1
+ 7274 7335
+ 7278 7338
= 7342 7328
= 7338 1
* 1 7273
+ 52 7345
* 5 7277
+ 3636 7347
= 7348 1
+ 1 7345
+ 5 7347
= 7351 8
= 7347 1
* 1 7272
+ 7067 7354
* 5 7276
+ 339 7356
= 7357 7139
* 5 8
+ 339 59
= 7359 7360
spec 73 1 3690
spec 7361 7067 7362
refl 7355
law 7364
subst 7358 7354 7077 7363 7365
spec 7361 7272 7362
subst 7353 7355 7078 7366 7367
refl 7350
law 7369
subst 7352 7345 7078 7368 7370
+ 1 7347
= 7348 7372
refl 7346
law 7374
subst 7373 52 1 3698 7375
subst 7349 7350 7281 7371 7376
spec 3705 7273 3706
subst 7344 7346 7281 7377 7378
refl 7341
law 7380
subst 7343 7335 7281 7379 7381
+ 1 7338
= 7339 7383
= 7337 1
* 51 7273
+ 5825 7386
* 51 7277
+ 5825 7388
= 7389 1
+ 51 7386
+ 51 7388
= 7392 216
= 7388 1
* 51 7272
+ 55 7395
* 51 7276
+ 4112 7397
= 7398 1
+ 1 7395
+ 5 7397
= 7401 8
= 7397 1
* 51 7067
+ 55 7404
* 51 339
+ 4112 7406
= 7407 1
+ 1 7404
+ 5 7406
= 7410 8
spec 56 7067 717
refl 7409
law 7413
subst 7411 7404 7067 7412 7414
+ 1 7406
= 7407 7416
refl 7405
law 7418
subst 7417 55 1 4209 7419
subst 7408 7409 7272 7415 7420
spec 5109 1 5110
spec 5108 7067 7422
subst 7403 7405 7272 7421 7423
refl 7400
law 7425
subst 7402 7395 7272 7424 7426
+ 1 7397
= 7398 7428
refl 7396
law 7430
subst 7429 55 1 4209 7431
subst 7399 7400 7273 7427 7432
spec 5108 7272 7422
subst 7394 7396 7273 7433 7434
refl 7391
law 7436
subst 7393 7386 7273 7435 7437
+ 1 7388
= 7389 7439
refl 7387
law 7441
subst 7440 5825 51 5840 7442
subst 7390 7391 7274 7438 7443
spec 5847 7273 5848
subst 7385 7387 7274 7444 7445
refl 7336
law 7447
subst 7384 7334 7274 7446 7448
subst 7340 7341 7282 7382 7449
spec 3808 1 3809
spec 3807 7274 7451
subst 7280 7336 7282 7450 7452
subst 7280 7282 7083 7333 7453
* 216 7085
* 3804 7088
= 7456 3805
= 7088 1
* 216 216
* 3804 3804
= 7460 1
+ 216 7272
spec 5699 7272 6293
* 1 216
+ 5845 7464
* 51 3804
* 5 3804
+ 7466 7467
= 7468 1
+ 216 7464
+ 3804 7467
= 7471 5698
= 7467 1
+ 52 7067
+ 3636 339
+ 1 339
= 7475 7476
refl 7474
law 7478
subst 7477 52 1 3698 7479
spec 3705 1 3706
subst 7473 7474 7272 7480 7481
refl 7470
law 7483
subst 7472 7464 7272 7482 7484
+ 1 7467
= 7468 7486
= 7466 1
+ 5825 4112
= 7489 1
+ 51 55
+ 51 4112
= 7492 216
refl 7491
law 7494
subst 7493 55 1 4209 7495
+ 1 4112
= 7489 7497
refl 5846
law 7499
subst 7498 5825 51 5840 7500
subst 7490 7491 216 7496 7501
spec 5847 1 5848
subst 7488 5846 216 7502 7503
refl 7465
law 7505
subst 7487 5845 216 7504 7506
subst 7469 7470 7462 7485 7507
spec 3807 216 7451
subst 7461 7465 7462 7508 7509
subst 7461 7462 7274 7463 7510
* 216 193
* 3804 6
= 7513 3805
refl 7512
law 7515
subst 7514 193 216 6316 7516
* 1 6
= 7088 7518
refl 7085
law 7520
subst 7519 193 216 6316 7521
subst 7458 7512 7459 7517 7522
subst 7458 7459 7274 7511 7523
refl 7455
law 7525
subst 7457 7085 7274 7524 7526
* 1 7088
= 7089 7528
refl 7086
law 7530
subst 7529 193 216 6316 7531
subst 7271 7455 7275 7527 7532
subst 7271 7275 7083 7454 7533
refl 7087
law 7535
subst 7270 7086 7083 7534 7536
subst 7092 7252 7093 7269 7537
subst 7092 7093 7084 7251 7538
subst 7091 7087 7084 7539 7536
+ 51 216
+ 51 7272
* 7541 7542
+ 51 3804
+ 51 7276
* 7544 7545
= 7546 1
+ 1 7281
+ 51 7548
+ 7542 7549
+ 5 7283
+ 51 7551
+ 7545 7552
= 7553 1
+ 7272 7549
+ 51 7555
+ 7276 7552
+ 51 7557
= 7558 216
= 7557 1
+ 7067 7549
+ 1 7561
+ 339 7552
+ 5 7563
= 7564 8
= 7563 1
+ 7067 7548
+ 51 7567
+ 339 7551
+ 51 7569
= 7570 216
= 7569 1
spec 7305 7281 7306
subst 7572 7299 7081 7310 7573
refl 7568
law 7575
subst 7571 7567 7081 7574 7576
spec 7141 7548 7148
subst 7566 7568 7109 7577 7578
refl 7562
law 7580
subst 7565 7561 7109 7579 7581
spec 7312 7549 7313
subst 7560 7562 7110 7582 7583
subst 7560 7110 7083 7111 7584
refl 7556
law 7586
subst 7559 7555 7083 7585 7587
+ 7545 1
+ 51 7311
= 7589 7590
spec 5700 7272 5701
spec 7591 7549 7592
subst 7554 7556 7084 7588 7593
* 51 7542
* 216 7542
+ 7595 7596
* 51 7545
* 3804 7545
+ 7598 7599
= 7600 1
+ 7542 7596
+ 7545 7599
= 7603 7589
= 7599 1
+ 1 7077
+ 7542 7606
+ 5 7094
+ 7545 7608
= 7609 1
+ 7272 7606
+ 51 7611
+ 7276 7608
+ 51 7613
= 7614 216
= 7613 1
+ 7067 7606
+ 1 7617
+ 339 7608
+ 5 7619
= 7620 8
spec 7305 7077 7306
refl 7618
law 7623
subst 7621 7617 7281 7622 7624
spec 7312 7606 7313
subst 7616 7618 7548 7625 7626
refl 7612
law 7628
subst 7615 7611 7548 7627 7629
spec 7591 7606 7592
subst 7610 7612 7549 7630 7631
* 1 7542
+ 7595 7633
* 5 7545
+ 7598 7635
= 7636 1
+ 7542 7633
+ 7545 7635
= 7639 7589
= 7635 1
+ 52 7354
+ 3636 7356
= 7643 1
+ 1 7354
+ 5 7356
= 7646 8
refl 7645
law 7648
subst 7647 7354 7077 7363 7649
+ 1 7356
= 7643 7651
refl 7642
law 7653
subst 7652 52 1 3698 7654
subst 7644 7645 7606 7650 7655
spec 3705 7272 3706
subst 7641 7642 7606 7656 7657
refl 7638
law 7659
subst 7640 7633 7606 7658 7660
+ 1 7635
= 7636 7662
= 7598 1
+ 5825 7395
+ 5825 7397
= 7666 1
+ 51 7395
+ 51 7397
= 7669 216
refl 7668
law 7671
subst 7670 7395 7272 7424 7672
= 7666 7428
refl 7665
law 7675
subst 7674 5825 51 5840 7676
subst 7667 7668 7542 7673 7677
spec 5847 7272 5848
subst 7664 7665 7542 7678 7679
refl 7634
law 7681
subst 7663 7595 7542 7680 7682
subst 7637 7638 7607 7661 7683
spec 3807 7542 7451
subst 7605 7634 7607 7684 7685
subst 7605 7607 7549 7632 7686
refl 7602
law 7688
subst 7604 7596 7549 7687 7689
+ 1 7599
= 7600 7691
refl 7597
law 7693
subst 7692 7595 7542 7680 7694
subst 7601 7602 7550 7690 7695
* 7544 1
+ 55 3805
= 7697 7698
spec 3808 216 3809
spec 7699 7542 7700
subst 7547 7597 7550 7696 7701
subst 7547 7550 7084 7594 7702
* 193 1
s 7704
* 7541 7705
* 7544 7074
= 7707 7697
= 7074 1
+ 7272 51
+ 7276 51
= 7711 1
+ 51 7067
+ 1 7713
spec 5141 7067 5143
+ 7067 51
+ 1 7716
+ 339 51
+ 5 7718
= 7719 8
= 7139 7476
spec 15 7067 717
spec 7721 51 7722
refl 7717
law 7724
subst 7720 7716 7713 7723 7725
spec 7312 51 7313
subst 7712 7717 7714 7726 7727
subst 7712 7714 7542 7715 7728
s 7272
= 1 7711
+ 7272 0
s 7732
+ 7276 0
s 7734
= 7735 193
add0 7272
law 7737
refl 7733
law 7739
subst 7736 7732 7272 7738 7740
addS 7272 0
law 7742
subst 7712 7733 7730 7741 7743
refl 7710
law 7745
subst 7731 7710 7730 7744 7746
= 7074 193
= 7073 1
* 216 1
* 3804 5
= 7751 1
+ 55 7067
+ 4112 339
= 7754 7476
refl 7753
law 7756
subst 7755 55 1 4209 7757
spec 3807 1 7451
subst 7752 7753 7272 7758 7759
= 7073 64
refl 7704
law 7762
subst 7761 193 216 6316 7763
subst 7749 7750 7272 7760 7764
refl 7705
law 7766
subst 7748 7704 7272 7765 7767
subst 7709 7730 7710 7747 7768
subst 7709 7710 7542 7729 7769
refl 7706
law 7771
subst 7708 7705 7542 7770 7772
* 1 7074
= 7075 7774
s 193
= 7072 1
+ 216 51
+ 3804 51
= 7779 1
+ 51 6297
+ 51 6265
= 7782 216
refl 7781
law 7784
subst 7783 6297 216 6299 7785
spec 5699 51 6293
subst 7780 7781 7541 7786 7787
s 216
= 1 7779
+ 216 0
s 7791
+ 3804 0
s 7793
= 7794 193
add0 216
law 7796
refl 7792
law 7798
subst 7795 7791 216 7797 7799
addS 216 0
law 7801
subst 7780 7792 7789 7800 7802
refl 7778
law 7804
subst 7790 7778 7789 7803 7805
= 7072 193
refl 7776
law 7808
subst 7807 193 216 6316 7809
subst 7777 7789 7778 7806 7810
subst 7777 7778 7541 7788 7811
* 7776 7705
refl 7813
law 7814
subst 7775 7776 7541 7812 7815
subst 7076 7706 7543 7773 7816
subst 7076 7543 7084 7703 7817
subst 7076 7084 7087 7540 7818
subst 7070 193 5 7071 7819
mp 7063 7064 7820
intro 7821
mp 7060 717 7822
intro 7823
gen 7824
mp 196 7053 7825
intro 7826
dne 7827
intro 7828
gen 7829
mp 347 7051 7830
intro 7831
spec 198 1 717
= 0 1
imp 7834 89
imp 229 7835
spec 189 0 717
spec 7836 1 7837
mp 229 7838 717
subst 2373 1 0 717 2498
mp 7834 7839 7840
intro 7841
mp 192 7833 7842
intro 7843
gen 7844
mp 338 7832 7845
intro 7846
imp 316 89
all 7848
= 2158 17
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 616 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
* 193 5
spec 300 7860 717
spec 7859 17 7861
imp 624 89
all 7863
imp 7864 89
spec 7863 1 717
imp 2165 624
* 381 1
+ 7868 5
= 7869 512
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 979 7874
imp 7875 89
imp 7876 1408
all 7877
= 309 519
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 307 7883
imp 7884 89
= 519 318
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 307 7890
imp 7891 89
imp 7885 7892
all 7893
all 7894
spec 329 112 717
spec 7895 17 7896
spec 7878 5 7897
spec 7867 1 7898
mp 316 7899 717
mp 325 7866 7900
intro 7901
mp 7865 717 7902
intro 7903
gen 7904
mp 7849 7862 7905
intro 7906
dne 7907
gen 7908
gen 7909
gen 7910
mp 336 7847 7911
intro 7912
mp 315 717 2304
intro 7914
dne 7915
mp 307 717 7916
mp 313 717 717
intro 7918
intro 7919
mp 315 717 7920
intro 7921
dne 7922
spec 464 1 717
= 364 1
= 1 2317
subst 7926 309 127 717 2328
subst 7925 309 318 2329 7927
mp 319 7924 7928
intro 7929
mp 466 717 7930
intro 7931
gen 7932
mp 312 7923 7933
intro 7934
dne 7935
mp 322 7917 7936
intro 7937
intro 7938
gen 7939
gen 7940
gen 7941
gen 7942
mp 330 7913 7943
intro 7944
= 289 168
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 287 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 299 7955
all 7956
= 7 168
imp 7958 89
all 7959
imp 7960 89
+ 7054 5
= 7962 0
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
ind 299
+ 58 0
= 7974 0
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 220 7979
imp 7980 89
spec 7970 0 717
mp 220 717 6230
* 193 0
+ 7984 0
= 7985 0
spec 7976 0 717
* 6 0
+ 7988 0
= 7989 1
mul0 193
law 7991
add0 7984
law 7993
subst 7990 7984 0 7992 7994
mp 7986 7987 7995
intro 7996
mp 7978 7983 7997
intro 7998
mp 7981 7982 7999
intro 8000
mp 7972 7973 8001
+ 571 5
= 8003 283
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 5310 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
mp 293 717 717
intro 8014
intro 8015
mp 295 717 8016
intro 8017
dne 8018
+ 2369 5
= 8020 561
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 5405 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
= 6 283
imp 8031 89
s 168
+ 8033 1
= 8034 561
imp 8035 89
all 8036
imp 8037 89
+ 571 168
= 8039 283
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
spec 8028 6 717
imp 6264 89
s 283
+ 8049 1
= 8050 5
imp 8051 89
all 8052
imp 8053 89
imp 8048 8054
imp 1433 8055
spec 210 6 717
spec 8056 283 8057
mp 1376 8058 717
mp 8032 8059 717
mp 8038 717 8060
+ 288 6
= 8062 168
spec 8041 1 717
+ 568 168
= 8065 1
s 289
s 2351
= 8068 193
refl 8067
law 8070
subst 8069 289 17 717 8071
addS 288 5
law 8073
subst 8066 8067 168 8072 8074
mp 8063 8064 8075
intro 8076
mp 8043 8061 8077
intro 8078
mp 8046 8047 8079
intro 8080
mp 8030 717 8081
intro 8082
+ 571 0
= 8084 283
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 3139 8089
imp 8090 89
spec 8028 0 717
spec 220 112 717
mp 3139 717 8093
* 283 193
+ 8095 0
= 8096 168
spec 8086 193 717
+ 2804 0
= 8099 1
+ 288 283
= 2644 1
+ 64 1
+ 64 168
= 8103 8104
= 1 561
= 1 168
refl 6
law 8108
subst 8107 6 283 717 8109
refl 283
law 8111
subst 8106 283 6 8110 8112
+ 58 6
refl 8114
law 8115
subst 8105 6 283 8113 8116
subst 8102 8062 168 8075 8117
mulS 283 1
law 8119
add0 8095
law 8121
subst 8100 8095 8101 8120 8122
subst 8100 8101 168 8118 8123
mp 8097 8098 8124
intro 8125
mp 8088 8094 8126
intro 8127
mp 8091 8092 8128
intro 8129
mp 8030 717 8130
intro 8131
mp 8032 8083 8132
intro 8133
dne 8134
mp 8030 717 8135
intro 8136
gen 8137
mp 292 8019 8138
intro 8139
dne 8140
intro 8141
mp 295 717 2533
intro 8143
dne 8144
mp 287 8142 8145
mp 8013 717 8146
intro 8147
gen 8148
mp 298 717 8149
intro 8150
dne 8151
intro 8152
gen 8153
mp 7957 8002 8154
gen 8155
mp 301 7945 8156
intro 8157
= 8 283
imp 8159 89
all 8160
imp 8161 89
imp 8162 268
imp 229 8163
all 8164
imp 8165 272
imp 8166 89
imp 8167 89
imp 229 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 280 8173
all 8174
= 8 0
imp 8176 89
all 8177
imp 8178 89
imp 8179 268
imp 229 8180
all 8181
imp 8182 200
imp 8183 89
imp 8184 89
imp 229 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
ind 280
= 59 168
imp 8192 89
all 8193
imp 8194 89
imp 8179 8195
imp 229 8196
all 8197
imp 102 89
imp 8198 8199
imp 8200 89
imp 8201 89
imp 220 8202
imp 8203 89
spec 8188 193 717
= 216 0
imp 8206 89
all 8207
imp 8208 89
spec 181 0 717
imp 108 229
imp 225 8211
all 8212
spec 125 51 717
spec 8213 1 8214
spec 8212 0 8215
mp 229 8216 717
mp 8179 8217 717
mp 8209 8210 8218
intro 8219
dne 8220
intro 8221
intro 8222
gen 8223
mp 8198 717 8224
mp 102 8225 2140
intro 8226
mp 8201 7983 8227
intro 8228
mp 8204 8205 8229
intro 8230
mp 8190 8191 8231
= 8 561
imp 8233 89
all 8234
imp 8235 89
imp 8236 268
imp 229 8237
all 8238
imp 635 89
imp 8239 8240
imp 8241 89
imp 8242 89
imp 229 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
* 5 168
= 216 8249
imp 8250 89
all 8251
imp 8252 89
* 17 283
= 59 8254
imp 8255 89
all 8256
imp 8257 89
imp 8162 8258
imp 229 8259
all 8260
= 113 8249
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8261 8266
imp 8267 89
imp 8268 89
imp 8253 8269
imp 8270 89
spec 8246 7518 717
= 216 168
imp 8273 89
all 8274
imp 8275 89
spec 236 1 717
spec 235 6 8277
mp 229 8278 717
spec 220 5 717
mp 8276 8279 8280
mp 8253 717 8281
imp 8107 89
= 70 112
imp 8284 89
all 8285
imp 8286 89
= 70 148
imp 8288 89
all 8289
imp 8290 89
imp 8287 8291
spec 249 1 717
spec 248 5 8293
spec 8292 168 8294
imp 363 416
imp 229 8296
spec 8297 1 717
mp 229 8298 717
spec 251 17 5528
spec 209 168 2911
mp 8162 8301 717
mp 8283 8302 717
mp 287 8300 8303
mp 264 8299 8304
mp 268 8295 8305
mp 8258 717 8306
intro 8307
= 64 8249
spec 8256 5 717
= 5653 8254
subst 2373 1 168 717 2498
* 1 283
= 288 8313
spec 66 168 717
spec 8314 5 8315
subst 8311 168 1 8312 8316
mp 8309 8310 8317
intro 8318
mp 8258 717 8319
intro 8320
mp 8283 8308 8321
intro 8322
dne 8323
intro 8324
intro 8325
gen 8326
mp 8261 717 8327
= 8 8249
imp 8329 89
all 8330
imp 8331 89
spec 1126 1 1127
spec 3078 7518 8333
mp 121 8334 717
spec 259 1 717
spec 258 6 8336
mp 8276 8337 8280
mp 8332 8335 8338
mp 8265 8328 8339
intro 8340
mp 8268 8282 8341
intro 8342
mp 8271 8272 8343
intro 8344
intro 8345
mp 121 717 717
intro 8347
intro 8348
mp 273 717 8349
intro 8350
dne 8351
mp 121 8346 8352
intro 8353
mp 271 717 717
intro 8355
intro 8356
mp 273 717 8357
intro 8358
dne 8359
mp 271 8354 8360
intro 8361
mp 274 717 717
intro 8363
intro 8364
mp 276 717 8365
intro 8366
dne 8367
mp 274 8362 8368
intro 8369
mp 276 717 1333
intro 8371
dne 8372
mp 229 8370 8373
intro 8374
mp 277 8375 717
mp 8248 717 8376
intro 8377
gen 8378
mp 279 717 8379
intro 8380
dne 8381
intro 8382
gen 8383
mp 8175 8232 8384
gen 8385
mp 282 8158 8386
intro 8387
+ 3639 1
= 8389 69
imp 8390 89
all 8391
imp 8392 89
= 25 3639
imp 8394 89
all 8395
imp 8396 89
= 113 4493
imp 8398 89
all 8399
imp 8400 89
+ 4493 1
= 8402 5
imp 8403 89
all 8404
imp 8405 89
imp 8406 121
imp 8401 8407
spec 3079 3636 3080
spec 8408 59 8409
= 5 3636
spec 2918 3636 2919
= 1 3639
refl 3636
law 8414
subst 8413 3636 5 3662 8415
mp 8411 8412 8416
mp 8397 8410 8417
= 8402 148
imp 8419 89
all 8420
imp 8421 89
imp 229 8422
imp 5336 8423
= 147 4504
imp 8425 89
all 8426
imp 8427 89
imp 108 8428
imp 3131 8429
all 8430
= 807 112
imp 8432 89
all 8433
imp 8434 89
* 364 17
+ 8436 1
= 8437 148
imp 8438 89
all 8439
imp 8440 89
imp 108 8441
imp 8435 8442
all 8443
all 8444
spec 157 5 717
spec 8445 5 8446
spec 8431 51 8447
spec 8424 1 8448
mp 1368 8449 1370
mp 229 8450 717
mp 8393 8418 8451
intro 8452
gen 8453
gen 8454
mp 260 8388 8455
intro 8456
+ 6267 1
= 8458 6265
imp 8459 89
all 8460
imp 8461 89
= 4371 18
imp 8463 89
all 8464
imp 8465 89
imp 8466 3076
all 8467
spec 166 5 717
spec 8468 1 8469
spec 164 51 8470
= 169 6265
imp 8472 89
all 8473
imp 8474 89
= 8458 168
imp 8476 89
all 8477
imp 8478 89
+ 4656 1
= 8480 283
imp 8481 89
all 8482
imp 8483 89
= 8480 5
imp 8485 89
all 8486
imp 8487 89
imp 1433 8488
imp 8484 8489
+ 3817 1
= 8491 17
imp 8492 89
all 8493
imp 8494 89
= 8491 5
imp 8496 89
all 8497
imp 8498 89
imp 108 8499
imp 8495 8500
all 8501
spec 125 6265 717
spec 8502 6 8503
spec 8490 6297 8504
= 6265 6
imp 6269 8488
spec 110 6265 717
spec 8507 6 8508
subst 8107 6 3804 6286 8109
subst 6269 3804 6 8510 6266
mp 8506 8509 8511
mp 8479 8505 8512
= 7 6265
imp 8514 89
all 8515
imp 8516 89
= 665 168
imp 8518 89
all 8519
imp 8520 89
imp 186 1433
imp 8521 8522
spec 1446 193 1447
spec 8523 6297 8524
mp 173 8525 717
= 193 6297
imp 6296 186
spec 110 193 717
spec 8528 6297 8529
subst 6300 6297 216 6299 6314
subst 6296 216 6297 8531 6316
mp 8527 8530 8532
mp 8517 8526 8533
mp 8475 8513 8534
mp 8462 8471 8535
intro 8536
gen 8537
gen 8538
mp 253 8457 8539
intro 8540
= 4150 348
imp 8542 89
all 8543
imp 8544 89
* 112 64
= 8546 69
spec 8543 64 717
* 127 4303
= 8549 1
* 238 5
* 4504 17
= 8552 5653
refl 8551
law 8554
subst 8553 238 17 717 8555
= 1 8552
spec 5013 1 5014
spec 4539 5 8558
subst 8557 8551 8546 8559 8555
subst 8550 8551 69 8556 8560
mp 8547 8548 8561
intro 8562
mp 8545 717 8563
intro 8564
gen 8565
mp 241 717 8566
intro 8567
dne 8568
intro 8569
gen 8570
gen 8571
gen 8572
mp 250 8541 8573
intro 8574
+ 5825 1
= 8576 69
imp 8577 89
all 8578
imp 8579 89
= 216 5825
imp 8581 89
all 8582
imp 8583 89
= 8576 5
imp 8585 89
all 8586
imp 8587 89
imp 8588 229
imp 8584 8589
spec 8213 5825 8214
spec 8590 59 8591
= 51 5825
= 51 1
imp 8594 229
spec 110 51 717
spec 8595 5825 8596
= 1 5825
refl 5825
law 8599
subst 8598 5825 51 5840 8600
mp 8593 8597 8601
mp 8584 8592 8602
= 8576 148
imp 8604 89
all 8605
imp 8606 89
imp 229 8607
imp 493 8608
= 3151 4504
imp 8610 89
all 8611
imp 8612 89
imp 108 8613
imp 359 8614
all 8615
spec 3166 5 3167
spec 8616 51 8617
spec 8609 1 8618
mp 225 8619 717
mp 229 8620 717
mp 8580 8603 8621
intro 8622
intro 8623
gen 8624
gen 8625
mp 237 8575 8626
intro 8627
imp 97 220
spec 175 0 717
spec 8629 1 8630
mp 97 8631 5292
gen 8632
mp 221 8628 8633
intro 8634
spec 1446 1 1447
spec 5286 5 8636
spec 1863 1 1864
mp 108 8638 717
mp 187 8639 717
mp 186 8637 8640
mp 204 8641 717
mp 1424 1425 8642
intro 8643
dne 8644
intro 8645
intro 8646
gen 8647
gen 8648
mp 215 8635 8649
intro 8650
mp 192 7833 717
= 562 112
imp 8653 89
all 8654
imp 8655 89
spec 8654 1 717
+ 561 5
= 8658 1
= 1 133
refl 135
law 8661
subst 8660 135 17 717 8662
subst 3453 17 135 8663 3460
= 8658 128
+ 51 1133
+ 112 193
+ 127 6
= 1 8668
= 8668 1
+ 112 216
+ 127 3804
= 8672 1
+ 51 113
+ 51 914
= 8675 216
spec 4042 1 4043
refl 8674
law 8678
subst 8676 113 1133 8677 8679
+ 127 216
+ 51 128
= 8681 8682
spec 4054 51 4055
spec 8683 1 8684
subst 8673 8674 8666 8680 8685
= 8668 128
refl 8667
law 8688
subst 8687 193 216 6316 8689
subst 8670 8671 8666 8686 8690
subst 8669 8667 8666 8691 8689
+ 4448 1
+ 3785 5
= 8694 1
+ 3785 1
= 8696 8682
spec 5700 112 5701
spec 8697 1 8698
subst 8695 8674 8666 8680 8699
= 8658 13
refl 665
law 8702
subst 8701 283 4448 4674 8703
subst 8659 8693 8666 8700 8704
subst 8659 8666 8667 8692 8705
subst 8665 193 5 7071 8706
subst 8659 135 17 8664 8707
mp 5281 8657 8708
intro 8709
mp 8656 717 8710
intro 8711
gen 8712
mp 196 8652 8713
intro 8714
dne 8715
mp 5284 717 8716
intro 8717
= 112 1
= 112 113
= 1 4660
refl 6272
law 8722
subst 8721 6272 17 6688 8723
subst 8720 0 1 7840 8724
subst 8719 25 5 717 8725
mp 37 717 8726
intro 8727
dne 8728
mp 5284 717 8729
intro 8730
mp 192 8718 8731
intro 8732
dne 8733
mp 5284 717 8734
intro 8735
gen 8736
mp 107 717 8737
intro 8738
dne 8739
intro 8740
intro 8741
gen 8742
gen 8743
mp 211 8651 8744
intro 8745
imp 186 89
= 8 168
imp 8748 89
all 8749
imp 8750 89
imp 8747 8751
all 8752
imp 206 8753
all 8754
imp 97 89
imp 8756 8179
all 8757
ind 206
mp 97 717 5292
intro 8760
dne 8761
intro 8762
gen 8763
mp 8758 8759 8764
= 25 283
imp 8766 89
all 8767
imp 8768 89
spec 175 1 717
spec 174 17 8770
imp 8240 363
spec 8772 1 717
= 562 6
imp 8774 89
all 8775
imp 8776 89
imp 635 8777
spec 175 17 717
spec 8778 1 8779
mp 121 8780 717
subst 1443 193 5 7071 8781
mp 5284 717 8782
intro 8783
mp 272 8773 8784
mp 264 8771 8785
subst 8236 193 5 7071 8786
mp 8769 717 8787
intro 8788
gen 8789
mp 196 8652 8790
intro 8791
dne 8792
mp 8751 717 8793
intro 8794
spec 97 6 717
subst 8162 0 1 7840 8796
mp 8751 717 8797
intro 8798
mp 192 8795 8799
intro 8800
dne 8801
intro 8802
gen 8803
intro 8804
gen 8805
mp 8755 8765 8806
mp 207 8746 8807
intro 8808
= 193 0
imp 8810 89
= 6 193
imp 8812 89
all 8813
imp 8814 89
imp 8811 8815
imp 198 8816
all 8817
= 0 0
imp 8819 89
= 0 193
imp 8821 89
all 8822
imp 8823 89
imp 8820 8824
ind 198
refl 0
law 8827
mp 8819 717 8828
intro 8829
dne 8830
intro 8831
mp 8825 8826 8832
= 193 193
spec 8813 1 717
refl 193
law 8836
mp 8834 8835 8837
intro 8838
intro 8839
intro 8840
gen 8841
mp 8818 8833 8842
mp 199 8809 8843
intro 8844
mp 186 8637 717
spec 110 1 717
spec 109 5 8847
subst 1894 5 1 717 1896
mp 2373 8848 8849
mp 204 8846 8850
mp 1424 1425 8851
intro 8852
intro 8853
gen 8854
gen 8855
mp 190 8845 8856
intro 8857
nz 1
law 8859
+ 5 193
= 8861 6270
+ 1 6
= 8863 6302
= 6 0
imp 8864 8865
+ 1 168
= 8867 13
= 168 5
imp 8868 8869
all 8870
spec 46 193 717
spec 8871 0 8872
spec 8866 5 8873
+ 17 6
= 8875 1
= 1 6272
refl 6270
law 8878
subst 8877 6270 5 6276 8879
subst 6248 5 6270 8880 717
+ 17 3804
= 8882 1
+ 17 216
= 8884 6258
spec 3895 51 3896
spec 8885 1 8886
subst 8883 5140 6245 6256 8887
= 8875 25
refl 8861
law 8890
subst 8889 193 216 6316 8891
subst 8876 5139 6245 8888 8892
subst 8876 6245 7 6291 8893
subst 8876 7 6270 8881 8894
mp 8862 8874 8895
mp 8810 8860 8896
mp 89 717 8897
intro 8898
gen 8899
mp 179 717 8900
intro 8901
dne 8902
intro 8903
gen 8904
mp 182 8858 8905
intro 8906
spec 8519 1 717
+ 283 5
= 8909 193
= 1 135
refl 25
law 8912
subst 8911 25 5 717 8913
subst 1894 5 25 8914 1896
= 8909 1
+ 51 42
s 25
s 135
= 1 8919
= 8919 1
+ 42 51
+ 5 112
+ 8923 51
= 8924 1
+ 1 6249
spec 5141 17 5143
+ 1 6267
+ 5 4656
= 8929 8
refl 8928
law 8931
subst 8930 6267 6249 6683 8932
+ 8923 1
= 8934 3893
spec 22 17 3585
spec 8935 51 8936
subst 8925 8928 8926 8933 8937
subst 8925 8926 8917 8927 8938
s 42
= 1 8924
+ 42 0
s 8942
+ 8923 0
s 8944
= 8945 193
add0 42
law 8947
refl 8943
law 8949
subst 8946 8942 42 8948 8950
addS 42 0
law 8952
subst 8925 8943 8940 8951 8953
refl 8922
law 8955
subst 8941 8922 8940 8954 8956
= 8919 193
spec 1134 1 1135
refl 8918
law 8960
subst 8958 25 42 8959 8961
subst 8921 8940 8922 8957 8962
subst 8921 8922 8917 8939 8963
subst 8920 8918 8917 8964 8961
+ 4448 5
= 8966 1
+ 51 135
= 8968 216
refl 6258
law 8970
subst 8969 25 42 8959 8971
= 8693 8674
spec 5700 17 5701
spec 8973 1 8974
subst 8967 6258 8917 8972 8975
= 8909 13
refl 169
law 8978
subst 8977 168 6249 6698 8979
subst 8916 6257 8917 8976 8980
subst 8916 8917 8918 8965 8981
subst 8910 25 5 8915 8982
mp 170 8908 8983
intro 8984
mp 8521 717 8985
intro 8986
gen 8987
mp 107 717 8988
intro 8989
dne 8990
intro 8991
gen 8992
gen 8993
mp 176 8907 8994
intro 8995
spec 130 1 717
+ 113 5
= 8998 18
= 4371 113
= 914 112
imp 9000 9001
= 723 8
= 722 5
imp 9003 9004
all 9005
spec 40 113 717
spec 9006 17 9007
spec 9002 5 9008
+ 914 17
= 9010 1
+ 1 8923
+ 133 5
= 1 9013
= 9013 1
+ 17 127
+ 9016 5
= 9017 1
+ 5 1133
spec 32 112 3911
+ 17 914
= 9021 25
refl 3893
law 9023
subst 9022 113 1133 8677 9024
+ 9016 1
+ 17 128
= 9026 9027
spec 3542 112 3543
spec 9028 1 9029
subst 9018 3893 9019 9025 9030
subst 9018 9019 9012 9020 9031
= 9013 13
spec 4042 5 4043
refl 159
law 9035
subst 9033 135 8923 9034 9036
subst 9015 8934 9012 9032 9037
subst 9014 159 9012 9038 9036
+ 1133 5
+ 5 127
+ 9041 17
= 9042 1
+ 1 135
+ 5 133
= 9045 8
refl 9044
law 9047
subst 9046 135 8923 9034 9048
+ 9041 1
= 9050 4063
spec 22 112 3585
spec 9051 5 9052
subst 9043 9044 9012 9049 9053
= 9010 42
refl 8998
law 9056
subst 9055 113 1133 8677 9057
subst 9011 9040 9012 9054 9058
subst 9011 9012 159 9039 9059
subst 9011 159 18 717 9060
mp 8999 9009 9061
mp 114 8997 9062
intro 9063
mp 132 717 9064
intro 9065
gen 9066
mp 162 717 9067
intro 9068
dne 9069
intro 9070
gen 9071
gen 9072
gen 9073
mp 167 8996 9074
intro 9075
* 364 112
+ 9077 1
= 9078 146
imp 9079 89
all 9080
imp 9081 89
* 512 127
+ 9083 1
= 9084 9077
imp 9085 89
all 9086
imp 9087 89
+ 4279 4150
+ 9077 9089
= 9090 146
spec 9086 9089 717
+ 4304 64
+ 9083 9093
= 9094 4797
= 1 3422
refl 475
law 9097
subst 9096 475 127 717 9098
subst 2319 127 475 9099 2321
* 3422 5
+ 4304 9101
+ 9083 9102
* 3422 1
= 9103 9104
= 1 914
refl 113
law 9107
subst 9106 113 17 717 9108
subst 3453 17 113 9109 3460
= 9103 1
+ 4279 4419
+ 3466 9112
+ 64 9113
* 475 113
* 3422 914
= 1 9116
= 9116 1
+ 5 364
* 9119 1133
+ 17 512
* 9121 9041
= 9122 1
+ 64 4279
+ 3466 4419
+ 9124 9125
+ 4303 4304
* 127 512
+ 3485 9128
+ 9127 9129
= 9130 1
+ 4279 9125
+ 64 9132
+ 4304 9129
+ 4303 9134
= 9135 4322
+ 4304 3512
+ 3485 5685
= 9137 9138
spec 6742 3466 6743
spec 9139 4419 9140
refl 9133
law 9142
subst 9136 9132 9113 9141 9143
+ 9127 1
+ 4303 5685
= 9145 9146
spec 4439 4279 4440
spec 9147 9125 9148
subst 9131 9133 9114 9144 9149
* 5 1133
* 364 1133
+ 9151 9152
* 17 9041
* 512 9041
+ 9154 9155
= 9156 1
+ 9124 9152
+ 9127 9155
= 9159 9145
= 9155 1
+ 3801 9077
+ 4123 9083
= 9163 1
+ 3466 9077
+ 3485 9083
= 9166 3512
spec 4130 112 4131
refl 9165
law 9169
subst 9167 9077 4419 9168 9170
+ 1 9083
= 9163 9172
refl 9162
law 9174
subst 9173 3801 3466 4132 9175
subst 9164 9165 9125 9171 9176
* 512 8
+ 4123 4129
= 9178 9179
* 519 8
* 519 5
+ 9182 6886
= 9181 9183
all 9184
spec 74 364 717
spec 9185 1 9186
spec 9180 112 9187
subst 9161 9162 9125 9177 9188
refl 9158
law 9190
subst 9160 9152 9125 9189 9191
+ 1 9155
= 9156 9193
= 9154 1
+ 59 4279
+ 69 4304
= 9197 6562
refl 9196
law 9199
subst 9198 59 64 5745 9200
spec 3653 1 3654
spec 72 112 9202
subst 9195 9196 9124 9201 9203
refl 9153
law 9205
subst 9194 9151 9124 9204 9206
subst 9157 9158 9126 9192 9207
* 9121 1
+ 70 4129
= 9209 9210
* 135 1
+ 238 59
= 9212 9213
all 9214
spec 80 5 717
spec 9215 364 9216
spec 9211 1133 9217
subst 9123 9153 9126 9208 9218
subst 9123 9126 9114 9150 9219
* 9119 113
* 9121 914
= 9222 9209
refl 9221
law 9224
subst 9223 113 1133 8677 9225
* 1 914
= 9116 9227
spec 3747 5 3748
refl 9115
law 9230
subst 9228 475 9119 9229 9231
subst 9118 9221 9120 9226 9232
subst 9118 9120 9114 9220 9233
subst 9117 9115 9114 9234 9231
+ 3466 4279
+ 64 9236
+ 4419 9237
+ 3485 4304
+ 4303 9239
+ 9128 9240
= 9241 1
+ 4419 9236
+ 64 9243
+ 9128 9239
+ 4303 9245
= 9246 4322
= 9245 1
+ 4419 4279
+ 3466 9249
+ 9128 4304
+ 3485 9251
= 9252 3512
+ 9128 1
+ 1 9128
= 9254 9255
spec 15 4419 717
spec 9256 4279 9257
refl 9250
law 9259
subst 9253 9249 9112 9258 9260
+ 9128 3512
+ 3485 9254
= 9262 9263
* 364 519
+ 9265 8
+ 9265 1
+ 5 9267
= 9266 9268
all 9269
spec 34 4419 717
spec 9270 3466 9271
spec 9264 4279 9272
subst 9248 9250 9113 9261 9273
refl 9244
law 9275
subst 9247 9243 9113 9274 9276
+ 9128 4322
+ 4303 9254
= 9278 9279
spec 9270 64 9271
spec 9280 9236 9281
subst 9242 9244 9114 9277 9282
* 475 1
+ 4279 9284
+ 4419 9285
+ 9128 9102
= 9287 9254
= 9102 1
+ 64 3466
+ 4279 9290
+ 4303 3485
+ 4304 9292
= 9293 1
+ 4279 3466
+ 64 9295
+ 4304 3485
+ 4303 9297
= 9298 4322
spec 6563 3466 6564
refl 9296
law 9301
subst 9299 9295 9236 9300 9302
+ 4304 4322
= 9304 9146
spec 6742 64 6743
spec 9305 3466 9306
subst 9294 9296 9237 9303 9307
= 9102 5685
= 9101 1
* 9119 1
* 9121 5
= 9312 1
+ 59 3801
+ 69 4123
= 9315 1
+ 64 3801
+ 4303 4123
= 9318 4322
refl 9317
law 9320
subst 9319 3801 3466 4132 9321
= 9315 4136
refl 9314
law 9324
subst 9323 59 64 5745 9325
subst 9316 9317 9290 9322 9326
spec 9211 1 9217
subst 9313 9314 9290 9327 9328
= 9101 64
refl 9284
law 9331
subst 9330 475 9119 9229 9332
subst 9310 9311 9290 9329 9333
refl 9285
law 9335
subst 9309 9284 9290 9334 9336
subst 9289 9291 9237 9308 9337
refl 9286
law 9339
subst 9288 9285 9237 9338 9340
+ 1 9102
= 9103 9342
+ 9077 9285
refl 9344
law 9345
subst 9343 9077 4419 9168 9346
subst 9111 9286 9238 9341 9347
subst 9111 9238 9114 9283 9348
subst 9111 9114 9115 9235 9349
subst 9105 113 17 9110 9350
subst 9095 475 127 9100 9351
mp 9091 9092 9352
intro 9353
mp 9088 717 9354
intro 9355
gen 9356
mp 116 717 9357
intro 9358
dne 9359
mp 9082 717 9360
intro 9361
gen 9362
mp 131 717 9363
intro 9364
dne 9365
intro 9366
intro 9367
gen 9368
gen 9369
gen 9370
gen 9371
mp 158 9076 9372
intro 9373
+ 364 112
+ 9375 1
= 9376 133
imp 9377 89
all 9378
imp 9379 89
+ 512 127
+ 9381 1
= 9382 9375
imp 9383 89
all 9384
imp 9385 89
+ 9375 8
= 9387 133
spec 9384 8 717
+ 9381 18
= 9390 1133
+ 3422 1
= 9390 9392
= 9390 1
+ 112 364
+ 5 9395
+ 1 9396
+ 475 113
+ 3422 914
= 1 9399
= 9399 1
+ 9119 1133
+ 9121 9041
= 9403 1
+ 1 9395
+ 5 9405
spec 32 9395 3911
+ 364 1133
+ 5 9408
+ 512 9041
+ 17 9410
= 9411 25
= 9410 1
+ 1 9375
+ 5 9381
= 9415 8
spec 3747 112 3748
refl 9414
law 9418
subst 9416 9375 9395 9417 9419
+ 512 8
+ 5 819
= 9421 9422
+ 519 8
+ 5 834
= 9424 9425
all 9426
spec 34 364 717
spec 9427 1 9428
spec 9423 112 9429
subst 9413 9414 9405 9420 9430
refl 9409
law 9432
subst 9412 9408 9405 9431 9433
+ 9121 1
+ 17 819
= 9435 9436
spec 3542 364 3543
spec 9437 1133 9438
subst 9404 9409 9406 9434 9439
subst 9404 9406 9397 9407 9440
+ 9119 113
+ 9121 914
= 9443 9435
refl 9442
law 9445
subst 9444 113 1133 8677 9446
+ 1 914
= 9399 9448
refl 9398
law 9450
subst 9449 475 9119 9229 9451
subst 9401 9442 9402 9447 9452
subst 9401 9402 9397 9441 9453
subst 9400 9398 9397 9454 9451
+ 9395 13
+ 127 512
+ 9457 3594
= 9458 1
+ 1 9119
+ 112 9460
+ 5 9121
+ 127 9462
= 9463 1
+ 112 9119
+ 1 9465
+ 127 9121
+ 5 9467
= 9468 8
+ 127 25
= 9470 9027
spec 4054 5 4055
spec 9471 364 9472
refl 9466
law 9474
subst 9469 9465 9396 9473 9475
spec 4064 9119 4065
subst 9464 9466 9397 9476 9477
+ 364 13
+ 112 9479
+ 512 3594
+ 127 9481
= 9482 128
= 9481 1
+ 1 475
+ 5 3422
= 9486 8
refl 9485
law 9488
subst 9487 475 9119 9229 9489
spec 9423 5 9429
subst 9484 9485 9460 9490 9491
refl 9480
law 9493
subst 9483 9479 9460 9492 9494
+ 9457 1
+ 127 819
= 9496 9497
+ 475 1
= 9499 4051
all 9500
spec 23 112 717
spec 9501 364 9502
spec 9498 13 9503
subst 9459 9480 9461 9495 9504
subst 9459 9461 9397 9478 9505
+ 9395 8
+ 9457 18
= 9508 9496
refl 9507
law 9510
subst 9509 8 13 3853 9511
+ 1 18
= 9390 9513
refl 9387
law 9515
subst 9514 9375 9395 9417 9516
subst 9394 9507 9456 9512 9517
subst 9394 9456 9397 9506 9518
subst 9394 9397 9398 9455 9519
subst 9393 113 17 9110 9520
subst 9391 475 127 9100 9521
mp 9388 9389 9522
intro 9523
mp 9386 717 9524
intro 9525
gen 9526
mp 116 717 9527
intro 9528
dne 9529
mp 9380 717 9530
intro 9531
gen 9532
mp 131 717 9533
intro 9534
dne 9535
intro 9536
intro 9537
gen 9538
gen 9539
gen 9540
gen 9541
mp 145 9374 9542
intro 9543
= 4062 17
spec 8433 8 717
+ 364 18
= 9547 1
= 9547 13
= 1 722
subst 9550 914 112 717 921
refl 112
law 9552
subst 5483 112 914 9551 9553
+ 1 9041
+ 722 5
= 1 9556
= 9556 1
+ 1130 5
= 9559 1
+ 5 2353
spec 32 127 3911
+ 17 475
= 9563 25
spec 3818 1 3819
refl 4063
law 9566
subst 9564 128 2353 9565 9567
+ 1130 1
+ 17 807
= 9569 9570
spec 3542 127 3543
spec 9571 1 9572
subst 9560 4063 9561 9568 9573
subst 9560 9561 9555 9562 9574
= 9556 13
spec 3818 5 3819
refl 4371
law 9578
subst 9576 914 9041 9577 9579
subst 9558 9050 9555 9575 9580
subst 9557 4371 9555 9581 9579
+ 127 13
+ 364 3594
= 9584 1
+ 5 722
= 9586 8
refl 9448
law 9588
subst 9587 914 9041 9577 9589
all 9423
spec 34 127 717
spec 9591 1 9592
spec 4053 5 9593
subst 9585 9448 9555 9590 9594
= 9547 807
refl 4062
law 9597
subst 9596 8 13 3853 9598
subst 9548 9583 9555 9595 9599
subst 9548 9555 4371 9582 9600
subst 9549 914 112 9554 9601
subst 9548 113 17 9110 9602
mp 9545 9546 9603
intro 9604
mp 8435 717 9605
intro 9606
gen 9607
mp 116 717 9608
intro 9609
dne 9610
mp 3076 717 9611
intro 9612
gen 9613
mp 116 717 9614
intro 9615
dne 9616
intro 9617
intro 9618
gen 9619
gen 9620
gen 9621
mp 126 9544 9622
intro 9623
= 6270 1
spec 106 0 717
= 6272 1
subst 9627 5 1 717 6276
mp 9625 9626 9628
intro 9629
intro 9630
gen 9631
gen 9632
mp 111 9624 9633
intro 9634
= 6297 193
spec 100 51 717
= 1 6
subst 9638 193 216 6316 8837
subst 6301 216 193 9639 6299
mp 9636 9637 9640
intro 9641
gen 9642
mp 103 9635 9643
intro 9644
spec 95 1 717
spec 3 1 717
mp 3 9646 9647
intro 9648
gen 9649
mp 98 9645 9650
intro 9651
= 6302 1
spec 90 0 717
mp 9653 9654 6306
intro 9655
gen 9656
mp 93 9652 9657
intro 9658
* 69 193
* 5 193
* 17 9661
= 9660 9662
imp 84 9663
all 9664
* 59 0
* 1 0
* 5 9667
= 9666 9668
ind 84
* 69 0
= 9671 1
* 5 0
* 17 0
= 9674 70
= 1 9673
mul0 1
law 9677
refl 9667
law 9679
subst 9676 9667 0 9678 9680
refl 9673
law 9682
subst 9675 0 9667 9681 9683
= 1 9674
mul0 5
law 9686
subst 9685 9673 0 9687 9683
subst 7834 9673 9668 9684 9688
mul0 59
law 9690
subst 9672 0 9668 9689 9691
mp 9669 9670 9692
* 348 6
= 9694 1
+ 82 69
* 348 5
+ 9697 348
= 9698 1
+ 83 69
+ 6993 348
= 9701 1
+ 59 5
* 17 9703
+ 69 17
* 112 9705
= 9706 238
* 17 6
= 1 9708
mulS 5 1
law 9710
refl 9661
law 9712
subst 9709 9661 9703 9711 9713
refl 9704
law 9715
subst 9707 9703 9661 9714 9716
= 1 9706
+ 69 1
* 112 9719
+ 6993 238
= 9720 9721
spec 4507 59 4508
spec 9722 5 9723
subst 9718 9704 9700 9724 9716
subst 9702 9704 9662 9717 9725
= 9698 6050
refl 9696
law 9728
subst 9727 82 83 717 9729
subst 9699 9700 9662 9726 9730
mulS 69 1
law 9732
subst 9695 9696 9662 9731 9733
intro 9734
gen 9735
mp 9665 9693 9736
gen 9737
gen 9738
mp 87 9659 9739
intro 9740
+ 112 17
* 9742 5
= 9743 1
* 1 18
* 5 9742
= 9746 1
+ 5653 64
+ 4279 4303
= 9749 1
+ 70 64
+ 148 4303
+ 148 1
= 9752 9753
spec 66 1 717
spec 65 5 9755
refl 9751
law 9757
subst 9754 64 59 9756 9758
+ 1 4303
= 9749 9760
spec 65 17 9755
refl 9748
law 9763
subst 9761 5653 70 9762 9764
subst 9750 9751 77 9759 9765
* 5 113
+ 4279 59
= 9767 9768
spec 73 17 3690
spec 9769 5 9770
subst 9747 9748 77 9766 9771
* 9742 1
* 1 9742
= 9773 9774
spec 66 18 717
spec 9775 1 9776
subst 9744 9745 77 9772 9777
gen 9778
gen 9779
gen 9780
mp 81 9741 9781
intro 9782
* 17 8861
* 17 193
+ 69 9785
= 9784 9786
imp 72 9787
all 9788
* 5 6302
+ 59 9673
= 9790 9791
ind 72
* 17 6270
= 9794 1
= 69 1
+ 59 0
+ 69 0
= 9798 9719
refl 9797
law 9800
subst 9799 0 9673 9688 9801
= 1 9798
add0 59
law 9804
subst 9803 9797 59 9805 9801
subst 9796 9797 9791 9802 9806
= 9794 70
refl 9790
law 9809
subst 9808 6302 1 6306 9810
subst 9795 59 9791 9807 9811
mp 9792 9793 9812
* 112 8875
= 9814 1
* 17 9
s 18
* 112 9817
= 9818 1
+ 68 17
* 112 18
+ 9821 112
= 9822 1
+ 71 17
+ 348 148
+ 9825 112
= 9826 1
+ 70 17
+ 69 9828
+ 148 112
+ 348 9830
+ 348 1
= 9831 9832
* 112 6
= 1 9834
mulS 17 1
law 9836
refl 9785
law 9838
subst 9835 9785 9828 9837 9839
refl 9829
law 9841
subst 9833 9828 9785 9840 9842
+ 9825 1
+ 348 9753
= 9844 9845
+ 4274 5
+ 9847 1
+ 4274 8
= 9848 9849
all 9850
spec 23 69 717
spec 9851 70 9852
spec 9846 17 9853
subst 9827 9829 9786 9843 9854
= 9822 1133
refl 9820
law 9857
subst 9856 68 71 717 9858
subst 9823 9824 9786 9855 9859
mulS 17 8
law 9861
subst 9819 9820 9786 9860 9862
= 9814 238
addS 5 1
law 9865
refl 9784
law 9867
subst 9864 8861 9 9866 9868
subst 9815 9816 9786 9863 9869
intro 9870
gen 9871
mp 9789 9813 9872
gen 9873
gen 9874
mp 75 9783 9875
intro 9876
= 9661 7860
imp 65 9878
all 9879
= 9667 48
ind 65
= 9673 1
* 0 5
= 1 9884
spec 49 1 717
refl 48
law 9887
subst 9885 48 0 9886 9888
subst 9883 0 48 9889 9678
mp 9881 9882 9890
= 9708 1
= 9705 1
+ 64 5
* 6 17
= 1 9895
spec 62 1 717
spec 61 5 9897
refl 7860
law 9899
subst 9896 7860 9894 9898 9900
= 9705 42
refl 9703
law 9903
subst 9902 59 64 717 9904
subst 9893 9894 7860 9901 9905
subst 9892 9703 7860 9906 9711
intro 9907
gen 9908
mp 9880 9891 9909
gen 9910
mp 67 9877 9911
intro 9912
* 6 193
+ 9661 193
= 9914 9915
imp 61 9916
all 9917
+ 9667 0
= 7984 9919
ind 61
= 7988 1
+ 9673 0
= 1 9923
add0 9667
law 9925
refl 9919
law 9927
subst 9924 9919 9667 9926 9928
subst 7834 9667 9919 9929 9681
subst 9922 0 9919 9930 7992
mp 9920 9921 9931
* 168 6
= 9933 1
+ 6527 168
= 9935 1
+ 60 6
+ 69 5
+ 9938 168
= 9939 1
+ 60 5
s 9941
+ 9938 17
s 9943
= 9944 1
+ 9703 1
s 9946
+ 9705 5
s 9948
= 9949 1
+ 9703 193
+ 9705 6
= 9952 8863
refl 9951
law 9954
subst 9953 9703 9661 9714 9955
= 1 9952
addS 9703 1
law 9958
subst 9957 9951 9947 9959 9955
subst 9950 9951 9915 9956 9960
= 9944 193
+ 9938 1
+ 9719 5
= 9963 9964
+ 445 1
+ 9832 5
= 9966 9967
all 9968
spec 29 59 717
spec 9969 1 9970
spec 9965 5 9971
refl 9942
law 9973
subst 9962 9941 9946 9972 9974
subst 9945 9947 9915 9961 9975
addS 60 5
law 9977
subst 9940 9942 9915 9976 9978
= 9935 8867
subst 9980 58 60 717 8116
subst 9936 9937 9915 9979 9981
mulS 6 1
law 9983
subst 9934 8114 9915 9982 9984
intro 9985
gen 9986
mp 9918 9932 9987
gen 9988
mp 63 9913 9989
intro 9990
* 51 193
= 9992 193
imp 56 9993
all 9994
* 51 0
= 9996 0
ind 56
mul0 51
law 9999
mp 9997 9998 10000
* 51 6
= 10002 1
+ 55 51
+ 4112 51
= 10005 1
+ 55 0
s 10007
+ 4112 0
s 10009
= 10010 1
s 55
s 4112
= 10013 193
refl 10012
law 10015
subst 10014 55 1 717 10016
= 10010 193
add0 55
law 10019
refl 10008
law 10021
subst 10018 10007 55 10020 10022
subst 10011 10012 193 10017 10023
addS 55 0
law 10025
subst 10006 10008 193 10024 10026
mulS 51 1
law 10028
subst 10003 10004 193 10027 10029
intro 10030
gen 10031
mp 9995 10001 10032
mp 57 9991 10033
intro 10034
= 3636 1
+ 9667 1
+ 9673 5
= 10038 1
= 10038 13
refl 10037
law 10041
subst 10040 9667 0 9678 10042
subst 10039 2 1 9647 10043
mulS 1 0
law 10045
subst 10036 10037 1 10044 10046
gen 10047
mp 54 10035 10048
intro 10049
* 0 193
= 10051 0
imp 49 10052
all 10053
* 0 0
= 10055 0
ind 49
mul0 0
law 10058
mp 10056 10057 10059
* 0 6
= 10061 1
+ 48 0
+ 9884 0
= 10064 1
add0 48
law 10066
subst 10065 48 0 717 10067
mulS 0 1
law 10069
subst 10062 10063 0 10068 10070
intro 10071
gen 10072
mp 10054 10060 10073
mp 50 10050 10074
intro 10075
= 113 25
imp 10077 2350
= 128 8
= 127 5
imp 10079 10080
all 10081
spec 40 17 717
spec 10082 5 10083
spec 10078 1 10084
= 135 1
= 8923 1
spec 14 5 6298
subst 10087 13 8 10088 717
subst 10086 42 8 10089 8959
mp 36 10085 10090
intro 10091
gen 10092
gen 10093
gen 10094
mp 47 10076 10095
intro 10096
+ 17 193
= 10098 8861
imp 10099 37
imp 38 10100
all 10101
= 6270 6302
imp 10103 104
ind 38
subst 9627 6302 1 6306 717
subst 1860 6270 1 10106 8880
intro 10107
mp 10104 10105 10108
= 8918 9
inj 25 8
law 10111
+ 112 6
= 10113 1
subst 10114 8861 9 9866 717
= 1 10113
addS 17 1
law 10117
refl 10098
law 10119
subst 10116 10098 8918 10118 10120
subst 8921 10098 9 10115 10121
mp 10110 10112 10122
mp 36 717 10123
intro 10124
intro 10125
gen 10126
mp 10102 10109 10127
gen 10128
gen 10129
mp 41 10097 10130
intro 10131
+ 112 18
= 10133 1
+ 9742 5
= 10135 1
+ 3594 1
+ 17 112
+ 10138 1
= 10139 4349
spec 3542 17 3543
spec 10140 1 10141
= 10135 13
spec 1134 5 1135
refl 19
law 10145
subst 10143 18 3594 10144 10146
subst 10136 10137 31 10142 10147
= 1 10135
+ 9742 1
= 10150 4348
spec 4373 5 4374
spec 10151 1 10152
subst 10149 19 20 10153 10146
subst 10134 19 31 10148 10154
gen 10155
gen 10156
gen 10157
mp 35 10132 10158
intro 10159
+ 17 13
+ 135 17
= 1 10162
spec 4373 1 4374
spec 3541 5 10164
refl 26
law 10166
subst 10163 26 10161 10165 10167
= 10133 113
refl 20
law 10170
subst 10169 8 13 3853 10171
subst 10134 10161 26 10168 10172
subst 10136 20 26 10173 10153
gen 10174
gen 10175
gen 10176
mp 30 10160 10177
intro 10178
+ 18 193
+ 17 8861
= 10180 10181
imp 21 10182
all 10183
+ 8 0
+ 5 6302
= 10185 10186
ind 21
+ 18 0
= 10189 1
= 18 25
= 1 6270
refl 6302
law 10193
subst 10192 6302 1 6306 10194
refl 8
law 10196
subst 10191 1 6302 10195 10197
add0 8
law 10199
subst 10190 8 10186 10198 10200
mp 10187 10188 10201
+ 9742 6
= 10203 1
s 19
s 10135
= 10206 1
s 20
s 10133
= 10209 1
+ 17 9
+ 112 9817
= 10212 113
= 1 8875
subst 10214 8861 9 9866 8891
refl 10211
law 10216
subst 10213 9 8861 10215 10217
= 1 10212
addS 17 8
law 10220
subst 10219 10211 10208 10221 10217
subst 10210 10211 10181 10218 10222
= 10206 193
refl 10205
law 10225
subst 10224 19 20 717 10226
subst 10207 10208 10181 10223 10227
addS 18 1
law 10229
subst 10204 10205 10181 10228 10230
intro 10231
gen 10232
mp 10184 10202 10233
gen 10234
gen 10235
mp 24 10179 10236
intro 10237
= 8861 6240
imp 14 10239
all 10240
= 6302 2
ind 14
+ 0 5
= 1 10244
refl 2
law 10246
subst 10245 2 1 9647 10247
subst 9625 1 2 10248 6306
mp 10242 10243 10249
= 9817 1
s 13
= 1 6243
spec 11 1 717
spec 10 5 10254
subst 10253 6240 10252 10255 6318
= 9817 193
refl 9
law 10258
subst 10257 8 13 717 10259
subst 10251 10252 6240 10256 10260
subst 8876 9 6240 10261 9866
intro 10262
gen 10263
mp 10241 10250 10264
gen 10265
mp 16 10238 10266
intro 10267
+ 6 193
s 8861
= 10269 10270
imp 10 10271
all 10272
+ 193 0
= 10274 6303
ind 10
+ 6 0
= 10277 1
subst 8812 1 6302 10195 8837
add0 193
law 10280
subst 10278 193 6303 10279 10281
mp 10275 10276 10282
+ 168 6
= 10284 1
s 7
s 6246
= 10287 1
s 9
s 9817
= 10290 193
refl 10289
law 10292
subst 10291 9 8861 10215 10293
= 10287 193
refl 10286
law 10296
subst 10295 7 9 717 10297
subst 10288 10289 10270 10294 10298
addS 6 1
law 10300
subst 10285 10286 10270 10299 10301
intro 10302
gen 10303
mp 10273 10283 10304
gen 10305
mp 12 10268 10306
intro 10307
+ 0 193
= 10309 193
imp 3 10310
all 10311
+ 0 0
= 10313 0
ind 3
add0 0
law 10316
mp 10314 10315 10317
+ 0 6
= 10319 1
s 2
s 10244
= 10322 193
refl 10321
law 10324
subst 10323 2 1 717 10325
addS 0 1
law 10327
subst 10320 10321 193 10326 10328
intro 10329
gen 10330
mp 10312 10318 10331
mp 4 10308 10332"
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
