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
v n10
= 84 85
imp 86 10
all 87
imp 88 10
v n5
+ 33 90
= 91 26
s 83
+ 93 2
* 83 6
s 95
= 94 96
imp 97 10
all 98
imp 99 10
* 2 96
+ 101 83
= 14 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
v n12
= 25 110
imp 111 10
all 112
imp 113 10
v n14
* 6 115
s 116
+ 117 2
s 24
* 119 0
s 120
= 118 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 116
= 4 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
imp 64 134
imp 114 135
all 136
all 137
s 33
+ 139 2
s 85
* 141 6
s 142
= 140 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 33
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
imp 156 10
imp 138 157
imp 158 10
imp 159 10
imp 109 160
imp 161 10
imp 162 10
all 163
imp 164 10
imp 165 10
all 166
imp 167 10
v n13
s 169
* 6 170
s 171
+ 172 2
= 173 121
imp 174 10
all 175
imp 176 10
+ 126 171
= 4 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 177 183
imp 184 10
imp 64 185
imp 114 186
all 187
all 188
s 26
+ 190 2
= 191 143
imp 192 10
all 193
imp 194 10
+ 148 26
= 14 196
imp 197 10
all 198
imp 199 10
imp 200 10
imp 195 201
imp 202 10
imp 203 10
imp 189 204
imp 205 10
imp 206 10
imp 109 207
imp 208 10
imp 209 10
all 210
imp 211 10
imp 212 10
all 213
imp 214 10
= 25 85
imp 216 10
all 217
imp 218 10
imp 219 186
all 220
all 221
s 90
+ 223 2
s 40
* 225 6
s 226
= 224 227
imp 228 10
all 229
imp 230 10
* 2 227
+ 232 90
= 14 233
imp 234 10
all 235
imp 236 10
imp 237 10
imp 231 238
imp 239 10
imp 240 10
imp 222 241
imp 242 10
imp 243 10
imp 109 244
imp 245 10
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
* 115 169
s 253
* 6 254
s 255
+ 256 2
= 257 121
imp 258 10
all 259
imp 260 10
+ 126 255
= 4 262
imp 263 10
all 264
imp 265 10
imp 266 10
imp 261 267
imp 268 10
imp 64 269
imp 114 270
all 271
all 272
+ 5 2
= 274 143
imp 275 10
all 276
imp 277 10
+ 148 4
= 14 279
imp 280 10
all 281
imp 282 10
imp 283 10
imp 278 284
imp 285 10
imp 286 10
imp 273 287
imp 288 10
imp 289 10
imp 109 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
v n11
= 25 299
imp 300 10
all 301
imp 302 10
imp 303 186
all 304
all 305
v n9
s 307
* 308 6
s 309
= 3 310
imp 311 10
all 312
imp 313 10
* 2 310
+ 315 0
= 14 316
imp 317 10
all 318
imp 319 10
imp 320 10
imp 314 321
imp 322 10
imp 323 10
imp 306 324
imp 325 10
imp 326 10
imp 109 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 332 10
all 333
imp 334 10
= 224 0
imp 336 10
all 337
imp 338 10
= 25 6
imp 340 10
all 341
imp 342 10
imp 339 343
imp 335 344
imp 298 345
imp 252 346
imp 215 347
imp 168 348
imp 92 349
imp 89 350
all 351
all 352
all 353
all 354
all 355
all 356
all 357
all 358
all 359
all 360
imp 81 361"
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
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 108 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 104 89
= 169 5
imp 201 89
all 202
imp 203 89
imp 200 204
imp 108 205
all 206
all 207
imp 196 104
imp 108 209
all 210
all 211
= 7 17
imp 213 89
all 214
imp 215 89
imp 192 216
all 217
all 218
s 127
+ 220 1
v n5
s 222
= 221 223
imp 224 89
all 225
imp 226 89
* 220 5
+ 228 112
= 229 222
* 220 1
+ 231 17
= 232 222
imp 233 196
imp 230 234
imp 227 235
all 236
all 237
all 238
all 239
all 240
all 241
s 112
= 169 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 17
= 249 127
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
= 7 243
imp 257 89
all 258
imp 259 89
+ 248 5
= 261 127
imp 262 89
all 263
imp 264 89
imp 265 89
imp 260 266
imp 267 89
imp 268 104
imp 256 269
all 270
all 271
all 272
all 273
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
* 276 1
+ 290 5
= 291 127
imp 292 89
all 293
imp 294 89
imp 295 89
imp 280 296
imp 297 89
imp 289 298
all 299
all 300
all 301
all 302
* 243 127
s 304
= 169 305
imp 306 89
all 307
imp 308 89
* 1 305
+ 310 17
= 222 311
imp 312 89
all 313
imp 314 89
imp 315 89
imp 309 316
imp 317 89
= 7 305
imp 319 89
all 320
imp 321 89
+ 310 5
= 222 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 322 328
imp 329 89
imp 330 104
imp 318 331
all 332
all 333
all 334
all 335
all 336
s 51
+ 338 1
* 51 5
s 340
= 339 341
imp 342 89
all 343
imp 344 89
* 1 341
+ 346 51
= 17 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
= 169 0
imp 355 89
all 356
imp 357 89
v n6
* 5 359
s 360
+ 361 1
s 168
* 363 112
s 364
= 362 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 360
= 127 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
imp 289 378
imp 358 379
all 380
all 381
+ 243 1
= 383 341
imp 384 89
all 385
imp 386 89
+ 346 112
= 17 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 387 393
imp 394 89
imp 395 89
imp 382 396
imp 397 89
imp 398 89
imp 354 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 404 89
all 405
imp 406 89
= 1 51
imp 407 408
all 409
all 410
+ 51 1
= 412 6
imp 413 89
all 414
imp 415 89
all 416
= 261 17
imp 418 89
all 419
imp 420 89
imp 421 89
imp 260 422
imp 423 89
imp 424 89
all 425
imp 426 89
all 427
all 428
imp 298 289
all 430
all 431
all 432
all 433
imp 289 89
all 435
imp 436 89
all 437
all 438
all 439
s 359
= 169 441
imp 442 89
all 443
imp 444 89
v n7
* 5 446
s 447
+ 448 1
= 449 365
imp 450 89
all 451
imp 452 89
+ 370 447
= 127 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
imp 289 461
imp 445 462
all 463
all 464
s 220
* 466 5
s 467
= 383 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 354 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
= 169 446
imp 494 89
all 495
imp 496 89
v n8
* 5 498
s 499
+ 500 1
= 501 365
imp 502 89
all 503
imp 504 89
+ 370 499
= 127 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 505 511
imp 512 89
imp 289 513
imp 497 514
all 515
all 516
* 223 5
s 518
= 383 519
imp 520 89
all 521
imp 522 89
* 1 519
+ 524 112
= 17 525
imp 526 89
all 527
imp 528 89
imp 529 89
imp 523 530
imp 531 89
imp 532 89
imp 517 533
imp 534 89
imp 535 89
imp 354 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
* 1 112
= 5 545
imp 546 89
imp 544 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 493 552
all 553
all 554
all 555
v n9
* 5 557
s 558
+ 559 1
= 560 365
imp 561 89
all 562
imp 563 89
+ 370 558
= 127 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 564 570
imp 571 89
imp 289 572
imp 497 573
all 574
all 575
= 221 519
imp 577 89
all 578
imp 579 89
+ 524 127
= 17 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 580 586
imp 587 89
imp 588 89
imp 576 589
imp 590 89
imp 591 89
imp 354 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 544 108
imp 600 601
all 602
all 603
all 604
imp 108 605
all 606
all 607
* 5 222
s 609
+ 610 1
= 611 365
imp 612 89
all 613
imp 614 89
+ 370 609
= 127 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 615 621
imp 622 89
imp 289 623
imp 358 624
all 625
all 626
imp 354 89
imp 627 628
imp 629 89
imp 630 89
imp 354 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
all 639
s 228
= 383 641
imp 642 89
all 643
imp 644 89
* 1 641
+ 646 112
= 17 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 645 652
imp 653 89
= 169 359
imp 655 89
all 656
imp 657 89
* 168 446
s 659
= 7 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 5
= 498 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
imp 673 289
imp 658 674
all 675
all 676
imp 677 89
imp 654 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
all 686
all 687
all 688
all 689
imp 690 686
all 691
all 692
all 693
all 694
imp 173 108
all 696
all 697
= 169 222
imp 699 89
all 700
imp 701 89
* 168 498
s 703
= 7 704
imp 705 89
all 706
imp 707 89
* 1 704
+ 709 5
= 557 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 708 715
imp 716 89
* 168 359
s 718
= 7 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 5
= 446 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
imp 717 732
imp 702 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
* 168 127
s 741
= 7 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 5
= 222 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 755 732
imp 740 756
imp 736 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
imp 658 462
all 766
all 767
imp 654 89
imp 768 769
imp 770 89
imp 771 89
imp 354 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
* 112 222
s 781
+ 782 1
= 783 468
imp 784 89
all 785
imp 786 89
+ 473 781
= 17 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 787 793
imp 794 89
imp 795 89
imp 465 796
imp 797 89
imp 798 89
imp 354 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 780 807
imp 690 808
all 809
all 810
all 811
* 557 498
* 5 813
s 814
+ 815 1
= 816 365
imp 817 89
all 818
imp 819 89
+ 370 814
= 127 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 820 826
imp 827 89
imp 289 828
imp 497 829
all 830
all 831
* 127 112
s 833
+ 834 1
= 835 519
imp 836 89
all 837
imp 838 89
+ 524 833
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 839 845
imp 846 89
imp 847 89
imp 832 848
imp 849 89
imp 850 89
imp 354 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 544 859
imp 600 860
all 861
all 862
all 863
imp 690 864
all 865
all 866
imp 517 589
imp 868 89
imp 869 89
imp 354 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 544 104
imp 878 879
all 880
all 881
all 882
all 883
imp 658 573
all 885
all 886
imp 887 769
imp 888 89
imp 889 89
imp 354 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
+ 498 359
= 169 899
imp 900 89
all 901
imp 902 89
imp 903 573
all 904
all 905
* 222 112
s 907
+ 908 1
+ 359 127
s 910
* 911 5
s 912
= 909 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 907
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 906 927
imp 928 89
imp 929 89
imp 354 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 898 938
all 939
all 940
imp 780 941
imp 690 942
all 943
all 944
all 945
= 221 112
imp 947 89
all 948
imp 949 89
= 412 17
imp 951 89
all 952
imp 953 89
s 146
+ 955 1
= 956 148
imp 957 89
all 958
imp 959 89
imp 108 960
imp 954 961
imp 950 962
all 963
all 964
all 965
all 966
= 412 5
imp 968 89
all 969
imp 970 89
= 412 69
imp 972 89
all 973
imp 974 89
imp 971 975
imp 954 976
all 977
all 978
imp 780 971
all 980
all 981
imp 971 982
all 983
v n10
= 412 985
imp 986 89
all 987
imp 988 89
+ 446 222
= 990 359
v n12
= 169 992
imp 993 89
all 994
imp 995 89
v n14
* 5 997
s 998
+ 999 1
= 1000 365
imp 1001 89
all 1002
imp 1003 89
+ 370 998
= 127 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
imp 289 1012
imp 996 1013
all 1014
all 1015
s 446
+ 1017 1
s 985
* 1019 5
s 1020
= 1018 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 446
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 89
imp 1016 1035
imp 1036 89
imp 1037 89
imp 354 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
v n13
s 1047
* 5 1048
s 1049
+ 1050 1
= 1051 365
imp 1052 89
all 1053
imp 1054 89
+ 370 1049
= 127 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 289 1063
imp 996 1064
all 1065
all 1066
+ 441 1
= 1068 1021
imp 1069 89
all 1070
imp 1071 89
+ 1026 359
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 1067 1081
imp 1082 89
imp 1083 89
imp 354 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 169 985
imp 1093 89
all 1094
imp 1095 89
imp 1096 1064
all 1097
all 1098
+ 223 1
s 498
* 1101 5
s 1102
= 1100 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 222
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
imp 1116 89
imp 1099 1117
imp 1118 89
imp 1119 89
imp 354 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
* 997 1047
s 1129
* 5 1130
s 1131
+ 1132 1
= 1133 365
imp 1134 89
all 1135
imp 1136 89
+ 370 1131
= 127 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1137 1143
imp 1144 89
imp 289 1145
imp 996 1146
all 1147
all 1148
= 221 1021
imp 1150 89
all 1151
imp 1152 89
+ 1026 127
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1153 1159
imp 1160 89
imp 1161 89
imp 1149 1162
imp 1163 89
imp 1164 89
imp 354 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
v n11
= 169 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 1064
all 1179
all 1180
s 557
* 1182 5
s 1183
= 383 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 112
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 89
imp 1181 1198
imp 1199 89
imp 1200 89
imp 354 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 1100 112
imp 1210 89
all 1211
imp 1212 89
imp 1213 204
imp 1209 1214
imp 1173 1215
imp 1128 1216
imp 1092 1217
imp 1046 1218
imp 991 1219
imp 989 1220
imp 690 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 412 1174
imp 1233 89
all 1234
imp 1235 89
= 899 446
= 169 1047
imp 1238 89
all 1239
imp 1240 89
v n15
* 5 1242
s 1243
+ 1244 1
= 1245 365
imp 1246 89
all 1247
imp 1248 89
+ 370 1243
= 127 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 289 1257
imp 1241 1258
all 1259
all 1260
+ 1101 1
s 1174
* 1263 5
s 1264
= 1262 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 498
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1261 1279
imp 1280 89
imp 1281 89
imp 354 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
s 997
* 5 1291
s 1292
+ 1293 1
= 1294 365
imp 1295 89
all 1296
imp 1297 89
+ 370 1292
= 127 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 289 1306
imp 1241 1307
all 1308
all 1309
= 1018 1265
imp 1311 89
all 1312
imp 1313 89
+ 1270 446
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1314 1320
imp 1321 89
imp 1322 89
imp 1310 1323
imp 1324 89
imp 1325 89
imp 354 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1178 1307
all 1335
all 1336
= 1068 1184
imp 1338 89
all 1339
imp 1340 89
+ 1189 359
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1337 1350
imp 1351 89
imp 1352 89
imp 354 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
* 1242 997
s 1362
* 5 1363
s 1364
+ 1365 1
= 1366 365
imp 1367 89
all 1368
imp 1369 89
+ 370 1364
= 127 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 289 1378
imp 1241 1379
all 1380
all 1381
= 1100 1265
imp 1383 89
all 1384
imp 1385 89
+ 1270 222
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1386 1392
imp 1393 89
imp 1394 89
imp 1382 1395
imp 1396 89
imp 1397 89
imp 354 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 996 1307
all 1407
all 1408
= 383 1021
imp 1410 89
all 1411
imp 1412 89
+ 1026 112
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 1421 89
imp 1409 1422
imp 1423 89
imp 1424 89
imp 354 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
= 1068 127
imp 1434 89
all 1435
imp 1436 89
= 383 5
imp 1438 89
all 1439
imp 1440 89
imp 1437 1441
imp 1433 1442
imp 1406 1443
imp 1361 1444
imp 1334 1445
imp 1290 1446
imp 1237 1447
imp 1236 1448
imp 690 1449
= 412 992
imp 1451 89
all 1452
imp 1453 89
+ 557 446
= 1455 498
= 169 997
imp 1457 89
all 1458
imp 1459 89
v n16
* 5 1461
s 1462
+ 1463 1
= 1464 365
imp 1465 89
all 1466
imp 1467 89
+ 370 1462
= 127 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 289 1476
imp 1460 1477
all 1478
all 1479
+ 1182 1
s 992
* 1482 5
s 1483
= 1481 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 557
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1480 1498
imp 1499 89
imp 1500 89
imp 354 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
s 1242
* 5 1510
s 1511
+ 1512 1
= 1513 365
imp 1514 89
all 1515
imp 1516 89
+ 370 1511
= 127 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 289 1525
imp 1460 1526
all 1527
all 1528
= 1262 1484
imp 1530 89
all 1531
imp 1532 89
+ 1489 498
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1529 1542
imp 1543 89
imp 1544 89
imp 354 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 996 1526
all 1554
all 1555
imp 1556 1035
imp 1557 89
imp 1558 89
imp 354 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
* 1461 1242
s 1568
* 5 1569
s 1570
+ 1571 1
= 1572 365
imp 1573 89
all 1574
imp 1575 89
+ 370 1570
= 127 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 289 1584
imp 1460 1585
all 1586
all 1587
= 221 1484
imp 1589 89
all 1590
imp 1591 89
+ 1489 127
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 1600 89
imp 1588 1601
imp 1602 89
imp 1603 89
imp 354 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1241 1526
all 1613
all 1614
= 383 1265
imp 1616 89
all 1617
imp 1618 89
+ 1270 112
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 1627 89
imp 1615 1628
imp 1629 89
imp 1630 89
imp 354 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
= 1018 222
imp 1640 89
all 1641
imp 1642 89
imp 1643 204
imp 1639 1644
imp 1612 1645
imp 1567 1646
imp 1553 1647
imp 1509 1648
imp 1456 1649
imp 1454 1650
imp 690 1651
all 1652
= 412 1047
imp 1654 89
all 1655
imp 1656 89
+ 985 498
= 1658 557
= 169 1242
imp 1660 89
all 1661
imp 1662 89
v n17
* 5 1664
s 1665
+ 1666 1
= 1667 365
imp 1668 89
all 1669
imp 1670 89
+ 370 1665
= 127 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 289 1679
imp 1663 1680
all 1681
all 1682
+ 1019 1
* 1048 5
s 1685
= 1684 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 985
= 17 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
imp 1699 89
imp 1683 1700
imp 1701 89
imp 1702 89
imp 354 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
s 1461
* 5 1712
s 1713
+ 1714 1
= 1715 365
imp 1716 89
all 1717
imp 1718 89
+ 370 1713
= 127 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 289 1727
imp 1663 1728
all 1729
all 1730
= 1481 1686
imp 1732 89
all 1733
imp 1734 89
+ 1691 557
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1731 1744
imp 1745 89
imp 1746 89
imp 354 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1241 1728
all 1756
all 1757
imp 1758 1395
imp 1759 89
imp 1760 89
imp 354 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 1664 1461
s 1770
* 5 1771
s 1772
+ 1773 1
= 1774 365
imp 1775 89
all 1776
imp 1777 89
+ 370 1772
= 127 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1778 1784
imp 1785 89
imp 289 1786
imp 1663 1787
all 1788
all 1789
= 221 1686
imp 1791 89
all 1792
imp 1793 89
+ 1691 127
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 354 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1460 1728
all 1815
all 1816
= 383 1484
imp 1818 89
all 1819
imp 1820 89
+ 1489 112
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 1829 89
imp 1817 1830
imp 1831 89
imp 1832 89
imp 354 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
= 1262 112
imp 1842 89
all 1843
imp 1844 89
imp 1845 204
imp 1841 1846
imp 1814 1847
imp 1769 1848
imp 1755 1849
imp 1711 1850
imp 1659 1851
imp 1657 1852
imp 690 1853
all 1854
all 1855
= 412 997
imp 1857 89
all 1858
imp 1859 89
+ 1174 557
= 1861 985
= 169 1461
imp 1863 89
all 1864
imp 1865 89
v n18
* 5 1867
s 1868
+ 1869 1
= 1870 365
imp 1871 89
all 1872
imp 1873 89
+ 370 1868
= 127 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 289 1882
imp 1866 1883
all 1884
all 1885
+ 1263 1
* 1291 5
s 1888
= 1887 1889
imp 1890 89
all 1891
imp 1892 89
* 1 1889
+ 1894 1174
= 17 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
imp 1902 89
imp 1886 1903
imp 1904 89
imp 1905 89
imp 354 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
s 1664
* 5 1915
s 1916
+ 1917 1
= 1918 365
imp 1919 89
all 1920
imp 1921 89
+ 370 1916
= 127 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 289 1930
imp 1866 1931
all 1932
all 1933
= 1068 1889
imp 1935 89
all 1936
imp 1937 89
+ 1894 359
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 354 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1460 1931
all 1959
all 1960
= 1100 1484
imp 1962 89
all 1963
imp 1964 89
+ 1489 222
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1961 1974
imp 1975 89
imp 1976 89
imp 354 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
* 1867 1664
s 1986
* 5 1987
s 1988
+ 1989 1
= 1990 365
imp 1991 89
all 1992
imp 1993 89
+ 370 1988
= 127 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 289 2002
imp 1866 2003
all 2004
all 2005
= 221 1889
imp 2007 89
all 2008
imp 2009 89
+ 1894 127
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 2006 2019
imp 2020 89
imp 2021 89
imp 354 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1663 1931
all 2031
all 2032
= 383 1686
imp 2034 89
all 2035
imp 2036 89
+ 1691 112
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 2033 2046
imp 2047 89
imp 2048 89
imp 354 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
= 1481 112
imp 2058 89
all 2059
imp 2060 89
imp 2061 204
imp 2057 2062
imp 2030 2063
imp 1985 2064
imp 1958 2065
imp 1914 2066
imp 1862 2067
imp 1860 2068
imp 690 2069
all 2070
all 2071
all 2072
= 412 1242
imp 2074 89
all 2075
imp 2076 89
+ 992 985
= 2078 1174
= 169 1664
imp 2080 89
all 2081
imp 2082 89
v n19
* 5 2084
s 2085
+ 2086 1
= 2087 365
imp 2088 89
all 2089
imp 2090 89
+ 370 2085
= 127 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 289 2099
imp 2083 2100
all 2101
all 2102
* 1510 5
s 2104
= 1018 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 446
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
imp 2118 89
imp 2103 2119
imp 2120 89
imp 2121 89
imp 354 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
s 1867
* 5 2131
s 2132
+ 2133 1
= 2134 365
imp 2135 89
all 2136
imp 2137 89
+ 370 2132
= 127 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 289 2146
imp 2083 2147
all 2148
all 2149
= 1068 2105
imp 2151 89
all 2152
imp 2153 89
+ 2110 359
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 354 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 1663 2147
all 2175
all 2176
= 1100 1686
imp 2178 89
all 2179
imp 2180 89
+ 1691 222
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 2177 2190
imp 2191 89
imp 2192 89
imp 354 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
* 2084 1867
s 2202
* 5 2203
s 2204
+ 2205 1
= 2206 365
imp 2207 89
all 2208
imp 2209 89
+ 370 2204
= 127 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 289 2218
imp 2083 2219
all 2220
all 2221
= 221 2105
imp 2223 89
all 2224
imp 2225 89
+ 2110 127
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
imp 2234 89
imp 2222 2235
imp 2236 89
imp 2237 89
imp 354 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 1866 2147
all 2247
all 2248
= 383 1889
imp 2250 89
all 2251
imp 2252 89
+ 1894 112
= 17 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 89
imp 2249 2262
imp 2263 89
imp 2264 89
imp 354 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 1214
imp 2246 2274
imp 2201 2275
imp 2174 2276
imp 2130 2277
imp 2079 2278
imp 2077 2279
imp 690 2280
all 2281
all 2282
all 2283
all 2284
= 412 1461
imp 2286 89
all 2287
imp 2288 89
+ 1047 222
= 2290 992
= 169 1867
imp 2292 89
all 2293
imp 2294 89
v n20
* 5 2296
s 2297
+ 2298 1
= 2299 365
imp 2300 89
all 2301
imp 2302 89
+ 370 2297
= 127 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2303 2309
imp 2310 89
imp 289 2311
imp 2295 2312
all 2313
all 2314
* 1712 5
s 2316
= 1018 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 446
= 17 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
imp 2330 89
imp 2315 2331
imp 2332 89
imp 2333 89
imp 354 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
s 2084
* 5 2343
s 2344
+ 2345 1
= 2346 365
imp 2347 89
all 2348
imp 2349 89
+ 370 2344
= 127 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 289 2358
imp 2295 2359
all 2360
all 2361
= 1068 2317
imp 2363 89
all 2364
imp 2365 89
+ 2322 359
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 2362 2375
imp 2376 89
imp 2377 89
imp 354 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 1096 2359
all 2387
all 2388
imp 2389 1117
imp 2390 89
imp 2391 89
imp 354 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 2296 2084
s 2401
* 5 2402
s 2403
+ 2404 1
= 2405 365
imp 2406 89
all 2407
imp 2408 89
+ 370 2403
= 127 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 289 2417
imp 2295 2418
all 2419
all 2420
= 221 2317
imp 2422 89
all 2423
imp 2424 89
+ 2322 127
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
imp 2433 89
imp 2421 2434
imp 2435 89
imp 2436 89
imp 354 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2083 2359
all 2446
all 2447
= 383 2105
imp 2449 89
all 2450
imp 2451 89
+ 2110 112
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2448 2461
imp 2462 89
imp 2463 89
imp 354 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 1214
imp 2445 2473
imp 2400 2474
imp 2386 2475
imp 2342 2476
imp 2291 2477
imp 2289 2478
imp 690 2479
all 2480
all 2481
all 2482
all 2483
all 2484
= 412 1664
imp 2486 89
all 2487
imp 2488 89
+ 997 222
= 2490 359
= 169 2084
imp 2492 89
all 2493
imp 2494 89
v n21
* 5 2496
s 2497
+ 2498 1
= 2499 365
imp 2500 89
all 2501
imp 2502 89
+ 370 2497
= 127 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 289 2511
imp 2495 2512
all 2513
all 2514
* 1915 5
s 2516
= 1018 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 446
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2515 2531
imp 2532 89
imp 2533 89
imp 354 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
s 2296
* 5 2543
s 2544
+ 2545 1
= 2546 365
imp 2547 89
all 2548
imp 2549 89
+ 370 2544
= 127 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 289 2558
imp 2495 2559
all 2560
all 2561
= 1068 2517
imp 2563 89
all 2564
imp 2565 89
+ 2522 359
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
imp 2562 2575
imp 2576 89
imp 2577 89
imp 354 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 1096 2559
all 2587
all 2588
imp 2589 1117
imp 2590 89
imp 2591 89
imp 354 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 2496 2296
s 2601
* 5 2602
s 2603
+ 2604 1
= 2605 365
imp 2606 89
all 2607
imp 2608 89
+ 370 2603
= 127 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 289 2617
imp 2495 2618
all 2619
all 2620
= 221 2517
imp 2622 89
all 2623
imp 2624 89
+ 2522 127
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 2621 2634
imp 2635 89
imp 2636 89
imp 354 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 1178 2559
all 2646
all 2647
imp 2648 1198
imp 2649 89
imp 2650 89
imp 354 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 1214
imp 2645 2660
imp 2600 2661
imp 2586 2662
imp 2542 2663
imp 2491 2664
imp 2489 2665
imp 690 2666
all 2667
all 2668
all 2669
all 2670
all 2671
all 2672
= 412 1867
imp 2674 89
all 2675
imp 2676 89
v n22
* 5 2678
s 2679
+ 2680 1
= 2681 365
imp 2682 89
all 2683
imp 2684 89
+ 370 2679
= 127 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 289 2693
imp 996 2694
all 2695
all 2696
imp 2697 1035
imp 2698 89
imp 2699 89
imp 354 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
s 2496
* 5 2709
s 2710
+ 2711 1
= 2712 365
imp 2713 89
all 2714
imp 2715 89
+ 370 2710
= 127 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 289 2724
imp 996 2725
all 2726
all 2727
imp 2728 1081
imp 2729 89
imp 2730 89
imp 354 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 1096 2725
all 2740
all 2741
imp 2742 1117
imp 2743 89
imp 2744 89
imp 354 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
* 2678 2496
s 2754
* 5 2755
s 2756
+ 2757 1
= 2758 365
imp 2759 89
all 2760
imp 2761 89
+ 370 2756
= 127 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 289 2770
imp 996 2771
all 2772
all 2773
imp 2774 1162
imp 2775 89
imp 2776 89
imp 354 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1178 2725
all 2786
all 2787
imp 2788 1198
imp 2789 89
imp 2790 89
imp 354 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 1214
imp 2785 2800
imp 2753 2801
imp 2739 2802
imp 2708 2803
imp 991 2804
imp 2677 2805
imp 690 2806
all 2807
all 2808
all 2809
all 2810
all 2811
all 2812
all 2813
= 412 2084
imp 2815 89
all 2816
imp 2817 89
v n23
* 5 2819
s 2820
+ 2821 1
= 2822 365
imp 2823 89
all 2824
imp 2825 89
+ 370 2820
= 127 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 289 2834
imp 996 2835
all 2836
all 2837
imp 2838 1035
imp 2839 89
imp 2840 89
imp 354 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
* 2819 1047
s 2850
* 5 2851
s 2852
+ 2853 1
= 2854 365
imp 2855 89
all 2856
imp 2857 89
+ 370 2852
= 127 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 289 2866
imp 996 2867
all 2868
all 2869
imp 2870 1162
imp 2871 89
imp 2872 89
imp 354 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 1215
imp 1128 2882
imp 1092 2883
imp 2849 2884
imp 991 2885
imp 2818 2886
imp 690 2887
all 2888
all 2889
all 2890
all 2891
all 2892
all 2893
all 2894
all 2895
hyp
spec 1231 557 2897
spec 2896 498 2898
spec 2814 446 2899
spec 2673 359 2900
spec 2485 222 2901
spec 2285 127 2902
spec 2073 112 2903
spec 1856 17 2904
spec 1653 5 2905
spec 1450 1 2906
mp 690 2907 2897
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
gen 2913
gen 2914
gen 2915
gen 2916
gen 2917
intro 2918
intro 2919
* 222 127
s 2921
+ 2922 1
= 2923 5
imp 2924 89
all 2925
imp 2926 89
= 169 2922
imp 2928 89
all 2929
imp 2930 89
* 359 222
s 2932
= 383 2933
imp 2934 89
all 2935
imp 2936 89
+ 2933 1
= 2938 5
imp 2939 89
all 2940
imp 2941 89
imp 2942 1441
imp 2937 2943
= 221 17
imp 2945 89
all 2946
imp 2947 89
= 221 5
imp 2949 89
all 2950
imp 2951 89
imp 108 2952
imp 2948 2953
all 2954
spec 125 6 2897
spec 2955 834 2956
spec 2944 1 2957
= 25 2921
imp 2959 89
all 2960
imp 2961 89
= 383 6
imp 2963 89
all 2964
imp 2965 89
imp 121 2966
spec 175 5 2897
spec 2967 833 2968
* 997 1048
* 5 2970
s 2971
+ 2972 1
= 2973 365
imp 2974 89
all 2975
imp 2976 89
+ 370 2971
= 127 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 289 2985
imp 996 2986
all 2987
all 2988
* 446 359
s 2990
+ 2991 1
= 2992 1021
imp 2993 89
all 2994
imp 2995 89
+ 1026 2990
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
imp 3004 89
imp 2989 3005
imp 3006 89
imp 3007 89
imp 354 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
* 1242 1291
* 5 3017
s 3018
+ 3019 1
= 3020 365
imp 3021 89
all 3022
imp 3023 89
+ 370 3018
= 127 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 289 3032
imp 1241 3033
all 3034
all 3035
imp 3036 1628
imp 3037 89
imp 3038 89
imp 354 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 121
imp 1406 3048
* 1461 1510
* 5 3050
s 3051
+ 3052 1
= 3053 365
imp 3054 89
all 3055
imp 3056 89
+ 370 3051
= 127 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 289 3065
imp 1460 3066
all 3067
all 3068
imp 3069 1830
imp 3070 89
imp 3071 89
imp 354 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 108
imp 1612 3081
all 3082
imp 497 1787
all 3084
all 3085
imp 3086 589
imp 3087 89
imp 3088 89
imp 354 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
* 1664 1712
* 5 3098
s 3099
+ 3100 1
= 3101 365
imp 3102 89
all 3103
imp 3104 89
+ 370 3099
= 127 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 289 3113
imp 497 3114
all 3115
all 3116
imp 3117 533
imp 3118 89
imp 3119 89
imp 354 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 108
imp 3097 3129
all 3130
all 3131
* 985 557
s 3133
+ 3134 1
* 985 1182
= 3135 3136
imp 3137 89
all 3138
imp 3139 89
* 1174 985
s 3141
+ 3142 1
= 3143 5
imp 3144 89
all 3145
imp 3146 89
imp 497 2003
all 3148
all 3149
imp 3150 589
imp 3151 89
imp 3152 89
imp 354 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 601
all 3162
all 3163
all 3164
imp 3147 3165
* 557 1101
s 813
spec 607 3168 2897
spec 3166 3167 3169
+ 3133 51
+ 3171 1
= 3172 3136
imp 3173 89
all 3174
imp 3175 89
= 3135 3171
imp 3177 89
all 3178
imp 3179 89
+ 3141 51
= 3143 3181
imp 3182 89
all 3183
imp 3184 89
+ 3181 1
= 3186 5
imp 3187 89
all 3188
imp 3189 89
imp 3190 3147
imp 3185 3191
* 992 1174
s 3193
+ 3194 1
= 3195 17
imp 3196 89
all 3197
imp 3198 89
= 3195 5
imp 3200 89
all 3201
imp 3202 89
imp 108 3203
imp 3199 3204
all 3205
+ 813 51
spec 125 3168 2897
spec 3206 3207 3208
spec 3192 3167 3209
= 3168 3207
= 3134 1
imp 3212 3147
spec 110 3168 2897
spec 3213 3207 3214
* 498 557
+ 51 3216
= 1 3171
= 3171 1
+ 3216 51
* 557 985
+ 3221 1
+ 1 3221
= 3222 3223
spec 15 3216 2897
spec 3224 51 3225
+ 1 51
= 3171 3227
* 985 1
* 1 985
= 3229 3230
spec 66 557 2897
spec 3231 498 3232
refl 3207
law 3234
subst 3228 813 3216 3233 3235
subst 3219 3220 3217 3226 3236
subst 3218 3207 3217 3237 3235
s 3216
+ 3221 51
= 1 3240
= 3240 1
+ 3216 0
s 3243
+ 3221 0
s 3245
= 3246 185
add0 3216
law 3248
refl 3244
law 3250
subst 3247 3243 3216 3249 3251
addS 3216 0
law 3253
subst 3242 3244 3239 3252 3254
refl 3220
law 3256
subst 3241 3220 3239 3255 3257
= 3134 185
refl 3168
law 3260
subst 3259 813 3216 3233 3261
subst 3212 3239 3220 3258 3262
subst 3212 3220 3217 3226 3263
subst 3212 3217 3207 3238 3264
mp 3211 3215 3265
mp 3180 3210 3266
+ 3133 985
+ 3268 1
= 3269 3136
imp 3270 89
all 3271
imp 3272 89
= 3172 3268
imp 3274 89
all 3275
imp 3276 89
+ 3141 1174
= 3186 3278
imp 3279 89
all 3280
imp 3281 89
+ 3278 1
= 3283 5
imp 3284 89
all 3285
imp 3286 89
imp 3287 3190
imp 3282 3288
+ 3193 51
+ 3290 1
= 3291 17
imp 3292 89
all 3293
imp 3294 89
= 3291 5
imp 3296 89
all 3297
imp 3298 89
imp 108 3299
imp 3295 3300
all 3301
+ 813 557
spec 125 3207 2897
spec 3302 3303 3304
spec 3289 3167 3305
+ 3133 1
= 3307 3133
imp 3308 89
all 3309
imp 3310 89
+ 3141 1
= 3312 3141
imp 3313 89
all 3314
imp 3315 89
+ 3141 5
= 3186 3317
imp 3318 89
all 3319
imp 3320 89
imp 971 3321
imp 3316 3322
+ 3193 1
= 3324 3193
imp 3325 89
all 3326
imp 3327 89
+ 3193 17
+ 3329 1
+ 3193 5
= 3330 3331
imp 3332 89
all 3333
imp 3334 89
imp 108 3335
imp 3328 3336
all 3337
* 1047 992
+ 3339 1
= 3340 112
imp 3341 89
all 3342
imp 3343 89
+ 3339 17
+ 3345 1
= 3346 135
imp 3347 89
all 3348
imp 3349 89
imp 108 3350
imp 3344 3351
all 3352
all 3353
spec 144 813 2897
spec 3354 813 3355
spec 3338 51 3356
spec 3323 557 3357
spec 92 813 2897
mp 3311 3358 3359
mp 989 3360 2897
mp 3277 3306 3361
= 3303 3167
= 3268 1
imp 3364 3287
spec 110 3303 2897
spec 3365 3167 3366
+ 3216 557
= 1 3136
= 3136 1
+ 51 498
* 557 3371
+ 51 557
* 985 3373
= 3374 1
+ 557 3216
+ 985 1
+ 1 985
= 3377 3378
spec 15 557 2897
spec 3379 3216 3380
* 557 51
+ 3382 813
* 985 51
+ 3384 3133
= 3385 1
+ 557 813
+ 985 3133
= 3388 3377
refl 3387
law 3390
subst 3389 813 3216 3233 3391
+ 1 3133
= 3385 3393
spec 53 557 2897
refl 3383
law 3396
subst 3394 3382 557 3395 3397
subst 3386 3387 3376 3392 3398
* 985 412
+ 3384 3229
= 3400 3401
* 1174 8
* 1174 5
* 1174 1
+ 3404 3405
= 3403 3406
all 3407
spec 74 557 2897
spec 3408 51 3409
spec 3402 498 3410
subst 3375 3383 3376 3399 3411
subst 3375 3376 3368 3381 3412
= 3136 3229
= 1182 1
+ 498 51
+ 557 1
+ 1 557
= 3417 3418
spec 15 498 2897
spec 3419 51 3420
+ 557 51
= 1 3422
= 3422 1
+ 498 0
s 3425
+ 557 0
s 3427
= 3428 185
add0 498
law 3430
refl 3426
law 3432
subst 3429 3425 498 3431 3433
addS 498 0
law 3435
subst 3424 3426 1101 3434 3436
refl 3416
law 3438
subst 3423 3416 1101 3437 3439
subst 3415 3416 3371 3421 3440
refl 3167
law 3442
subst 3414 1101 3371 3441 3443
subst 3370 3372 3368 3413 3444
subst 3369 3167 3368 3445 3443
= 3268 3378
refl 3303
law 3448
subst 3447 813 3216 3233 3449
subst 3364 3368 3167 3446 3450
mp 3363 3367 3451
mp 3273 3362 3452
mp 3176 3267 3453
mp 3140 3170 3454
spec 3132 446 3455
spec 3083 5 3456
spec 3049 833 3457
mp 1173 3458 2897
imp 1310 1628
imp 3460 89
imp 3461 89
imp 354 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
* 498 112
s 3471
+ 3472 1
= 3473 1265
imp 3474 89
all 3475
imp 3476 89
+ 1270 3471
= 17 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
imp 3485 89
imp 3036 3486
imp 3487 89
imp 3488 89
imp 354 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3470 3497
imp 1290 3498
imp 1480 1601
imp 3500 89
imp 3501 89
imp 354 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 1529 1830
imp 3511 89
imp 3512 89
imp 354 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 835 1484
imp 3522 89
all 3523
imp 3524 89
+ 1489 833
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 89
imp 3069 3534
imp 3535 89
imp 3536 89
imp 354 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3521 3545
imp 3510 3546
all 3547
imp 497 1680
all 3549
all 3550
imp 3551 589
imp 3552 89
imp 3553 89
imp 354 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 497 1728
all 3563
all 3564
imp 3565 533
imp 3566 89
imp 3567 89
imp 354 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3117 848
imp 3577 89
imp 3578 89
imp 354 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3576 3587
imp 3562 3588
all 3589
all 3590
imp 497 1883
all 3592
all 3593
imp 3594 589
imp 3595 89
imp 3596 89
imp 354 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
* 1867 498
* 5 3606
s 3607
+ 3608 1
= 3609 365
imp 3610 89
all 3611
imp 3612 89
+ 370 3607
= 127 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 289 3621
imp 497 3622
all 3623
all 3624
imp 3625 848
imp 3626 89
imp 3627 89
imp 354 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 544 3636
imp 3605 3637
all 3638
all 3639
all 3640
imp 690 3641
spec 866 557 2897
spec 3642 1101 3643
mp 690 3644 2897
spec 3591 446 3645
spec 3548 127 3646
spec 3499 112 3647
mp 1046 3648 2897
mp 1092 3649 2897
mp 3016 3459 3650
mp 2962 2969 3651
mp 2931 2958 3652
* 112 17
= 2938 1184
imp 3655 89
all 3656
imp 3657 89
+ 1189 2932
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 3666 89
imp 1181 3667
imp 3668 89
imp 3669 89
imp 354 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 1409 3005
imp 3679 89
imp 3680 89
imp 354 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
= 833 1
imp 1433 3690
imp 3689 3691
= 221 1265
imp 3693 89
all 3694
imp 3695 89
+ 1270 127
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 89
imp 1615 3705
imp 3706 89
imp 3707 89
imp 354 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 1639 104
imp 3716 3717
all 3718
imp 3565 589
imp 3720 89
imp 3721 89
imp 354 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3576 104
imp 3730 3731
all 3732
all 3733
spec 883 1101 2897
spec 3734 359 3735
spec 3719 3654 3736
spec 3692 1 3737
imp 702 1307
all 3739
all 3740
* 243 5
s 3742
= 2992 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 2990
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3756 89
imp 3741 3757
imp 3758 89
imp 3759 89
imp 354 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 1337 1198
imp 3769 89
imp 3770 89
imp 354 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
+ 1047 1174
= 169 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 1307
all 3785
all 3786
* 446 112
s 3788
+ 3789 1
s 1861
* 3791 5
s 3792
= 3790 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 3788
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3787 3807
imp 3808 89
imp 3809 89
imp 354 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3779 3818
imp 658 1526
all 3820
all 3821
imp 3822 769
imp 3823 89
imp 3824 89
imp 354 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
+ 997 359
= 169 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 1526
all 3839
all 3840
+ 992 127
s 3842
* 3843 5
s 3844
= 3473 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 3471
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
imp 3858 89
imp 3841 3859
imp 3860 89
imp 3861 89
imp 354 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3833 3870
all 3871
imp 658 1728
all 3873
all 3874
imp 3875 769
imp 3876 89
imp 3877 89
imp 354 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
+ 1242 359
= 169 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 1728
all 3892
all 3893
+ 1047 127
s 3895
* 3896 5
s 3897
= 909 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 907
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 89
imp 3894 3912
imp 3913 89
imp 3914 89
imp 354 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3886 3923
all 3924
all 3925
imp 3470 3926
imp 690 3927
imp 658 1931
all 3929
all 3930
imp 3931 769
imp 3932 89
imp 3933 89
imp 354 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 903 1931
all 3943
all 3944
imp 3945 927
imp 3946 89
imp 3947 89
imp 354 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3942 3956
all 3957
all 3958
imp 3833 3959
imp 690 3960
all 3961
spec 945 1101 2897
spec 3962 446 3963
spec 3928 112 3964
mp 690 3965 2897
mp 1092 3966 2897
spec 3872 222 3967
spec 3819 17 3968
mp 1128 3969 2897
subst 3768 990 359 2897 3970
mp 3678 3738 3971
mp 1209 3972 2897
= 2923 833
imp 3974 89
all 3975
imp 3976 89
= 2923 2922
imp 3978 89
all 3979
imp 3980 89
= 2938 2933
imp 3982 89
all 3983
imp 3984 89
imp 2942 2942
imp 3985 3986
= 2992 17
imp 3988 89
all 3989
imp 3990 89
= 2992 5
imp 3992 89
all 3993
imp 3994 89
imp 108 3995
imp 3991 3996
all 3997
spec 125 834 2897
spec 3998 834 3999
spec 3987 3654 4000
= 834 834
= 2922 1
imp 4003 2942
spec 110 834 2897
spec 4004 834 4005
refl 834
law 4007
mp 4002 4006 4008
mp 3981 4001 4009
* 112 127
+ 4011 1
= 4012 833
imp 4013 89
all 4014
imp 4015 89
= 2923 4011
imp 4017 89
all 4018
imp 4019 89
* 127 222
= 2938 4021
imp 4022 89
all 4023
imp 4024 89
+ 4021 1
= 4026 5
imp 4027 89
all 4028
imp 4029 89
imp 4030 2942
imp 4025 4031
* 17 112
spec 3998 4033 3999
spec 4032 3654 4034
= 128 127
imp 4036 89
all 4037
imp 4038 89
= 412 127
imp 4040 89
all 4041
imp 4042 89
= 412 222
imp 4044 89
all 4045
imp 4046 89
+ 222 1
= 4048 5
imp 4049 89
all 4050
imp 4051 89
* 127 5
= 2938 4053
imp 4054 89
all 4055
imp 4056 89
imp 4052 4057
imp 4047 4058
imp 1437 4059
* 446 17
s 4061
+ 4062 1
* 222 5
= 4063 4064
imp 4065 89
all 4066
imp 4067 89
imp 108 4068
imp 954 4069
imp 1643 4070
all 4071
* 498 17
s 4073
+ 4074 1
= 4075 148
imp 4076 89
all 4077
imp 4078 89
imp 108 4079
imp 954 4080
imp 1845 4081
all 4082
all 4083
spec 966 127 2897
spec 4084 17 4085
spec 4072 112 4086
spec 4060 112 4087
mp 1213 4088 2897
imp 3470 971
imp 3833 971
all 4091
= 412 1182
imp 4093 89
all 4094
imp 4095 89
spec 983 1101 2897
spec 416 498 2897
mp 4096 4097 4098
spec 4092 446 4099
spec 4090 112 4100
mp 1092 4101 2897
mp 4043 4089 4102
spec 92 112 2897
mp 4039 4103 4104
mp 4020 4035 4105
= 4033 3654
= 4011 1
imp 4108 4030
spec 110 4033 2897
spec 4109 3654 4110
= 1 833
* 127 1
* 1 127
= 4113 4114
spec 66 112 2897
spec 4115 17 4116
refl 3654
law 4118
subst 4112 3654 4033 4117 4119
mp 4107 4111 4120
mp 4016 4106 4121
mp 3977 4010 4122
subst 2942 3654 1 3973 4123
mp 2927 3653 4124
intro 4125
intro 4126
intro 4127
intro 4128
intro 4129
intro 4130
intro 4131
intro 4132
intro 4133
gen 4134
gen 4135
gen 4136
gen 4137
gen 4138
gen 4139
gen 4140
gen 4141
gen 4142
gen 4143
mp 1232 2920 4144
intro 4145
imp 493 971
all 4147
imp 981 4148
all 4149
imp 407 971
all 4151
ind 981
= 1 5
imp 358 462
all 4155
all 4156
imp 4157 396
imp 4158 89
imp 4159 89
imp 354 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 408
spec 410 5 2897
spec 4169 1 4170
mp 407 4171 2897
refl 1
law 4173
subst 4154 1 51 4172 4174
spec 92 51 2897
subst 971 51 1 4175 4176
intro 4177
gen 4178
mp 4152 4153 4179
= 169 1017
imp 4181 89
all 4182
imp 4183 89
imp 4184 514
all 4185
all 4186
s 223
* 4188 5
s 4189
= 383 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 112
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4187 4204
imp 4205 89
imp 4206 89
imp 354 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 169 498
imp 4216 89
all 4217
imp 4218 89
imp 4219 573
all 4220
all 4221
* 441 5
s 4223
= 383 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 112
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
imp 4237 89
imp 4222 4238
imp 4239 89
imp 4240 89
imp 354 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
= 5 4114
imp 4250 89
imp 4249 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4215 4256
imp 445 573
all 4258
all 4259
imp 4260 482
imp 4261 89
imp 4262 89
imp 354 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
* 5 985
s 4272
+ 4273 1
= 4274 365
imp 4275 89
all 4276
imp 4277 89
+ 370 4272
= 127 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 289 4286
imp 497 4287
all 4288
all 4289
imp 4290 533
imp 4291 89
imp 4292 89
imp 354 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 1 222
= 5 4302
imp 4303 89
imp 4301 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4271 4309
all 4310
spec 555 17 2897
spec 4311 5 4312
spec 4257 1 4313
mp 493 4314 2897
= 1 17
mp 546 2897 2897
intro 4317
intro 4318
mp 548 2897 4319
intro 4320
dne 4321
refl 5
law 4323
subst 4316 5 545 4322 4324
spec 978 1 2897
spec 977 112 4326
imp 4249 971
spec 4328 1 2897
mp 544 2897 2897
intro 4330
intro 4331
mp 548 2897 4332
intro 4333
dne 4334
mp 544 4329 4335
mp 971 4327 4336
mp 4043 4337 2897
subst 971 545 5 4325 4338
mp 954 2897 4339
intro 4340
gen 4341
mp 551 4315 4342
intro 4343
dne 4344
intro 4345
gen 4346
intro 4347
gen 4348
mp 4150 4180 4349
intro 4350
gen 4351
mp 984 4146 4352
intro 4353
* 51 51
+ 4355 1
= 4356 69
imp 4357 89
all 4358
imp 4359 89
= 412 4355
imp 4361 89
all 4362
imp 4363 89
= 4356 5
imp 4365 89
all 4366
imp 4367 89
imp 4368 971
imp 4364 4369
imp 108 971
imp 954 4371
all 4372
spec 125 51 2897
spec 4373 4355 4374
spec 4370 59 4375
= 51 4355
= 51 1
imp 4378 971
spec 110 51 2897
spec 4379 4355 4380
= 1 4355
spec 56 51 2897
refl 4355
law 4384
subst 4382 4355 51 4383 4385
mp 4377 4381 4386
mp 4364 4376 4387
= 412 112
imp 4389 89
all 4390
imp 4391 89
= 4356 148
imp 4393 89
all 4394
imp 4395 89
imp 971 4396
imp 4392 4397
* 51 17
+ 4399 1
= 4400 4053
imp 4401 89
all 4402
imp 4403 89
imp 108 4404
imp 4043 4405
all 4406
= 4400 148
imp 4408 89
all 4409
imp 4410 89
imp 108 4411
imp 4392 4412
all 4413
all 4414
spec 157 51 2897
spec 4415 5 4416
spec 4407 51 4417
spec 4398 1 4418
mp 954 4419 2897
mp 971 4420 2897
mp 4360 4388 4421
intro 4422
intro 4423
gen 4424
gen 4425
mp 979 4354 4426
intro 4427
* 220 17
+ 4429 1
= 4430 148
imp 4431 89
all 4432
imp 4433 89
= 956 4429
imp 4435 89
all 4436
imp 4437 89
* 223 112
= 909 4439
imp 4440 89
all 4441
imp 4442 89
+ 4439 1
= 4444 5
imp 4445 89
all 4446
imp 4447 89
= 909 5
imp 4449 89
all 4450
imp 4451 89
imp 4448 4452
imp 4443 4453
* 359 127
s 4455
+ 4456 1
= 4457 17
imp 4458 89
all 4459
imp 4460 89
= 4457 5
imp 4462 89
all 4463
imp 4464 89
imp 108 4465
imp 4461 4466
all 4467
s 148
spec 125 4469 2897
spec 4468 3742 4470
spec 4454 70 4471
+ 146 51
+ 4473 1
= 4474 4429
imp 4475 89
all 4476
imp 4477 89
= 956 4473
imp 4479 89
all 4480
imp 4481 89
+ 907 51
= 909 4483
imp 4484 89
all 4485
imp 4486 89
+ 4483 1
= 4488 5
imp 4489 89
all 4490
imp 4491 89
imp 4492 4452
imp 4487 4493
+ 148 51
spec 4468 4495 4470
spec 4494 3742 4496
= 4469 4495
= 955 1
imp 4499 4452
spec 110 4469 2897
spec 4500 4495 4501
* 5 112
+ 51 4503
= 1 4473
= 4473 1
+ 4503 51
* 17 127
+ 4508 1
+ 1 4508
= 4509 4510
spec 15 4503 2897
spec 4511 51 4512
= 4473 3227
spec 4115 5 4116
refl 4495
law 4516
subst 4514 148 4503 4515 4517
subst 4506 4507 4504 4513 4518
subst 4505 4495 4504 4519 4517
s 4503
+ 4508 51
= 1 4522
= 4522 1
+ 4503 0
s 4525
+ 4508 0
s 4527
= 4528 185
add0 4503
law 4530
refl 4526
law 4532
subst 4529 4525 4503 4531 4533
addS 4503 0
law 4535
subst 4524 4526 4521 4534 4536
refl 4507
law 4538
subst 4523 4507 4521 4537 4539
= 955 185
refl 4469
law 4542
subst 4541 148 4503 4515 4543
subst 4499 4521 4507 4540 4544
subst 4499 4507 4504 4513 4545
subst 4499 4504 4495 4520 4546
mp 4498 4502 4547
mp 4482 4497 4548
+ 146 17
+ 4550 1
= 4551 4429
imp 4552 89
all 4553
imp 4554 89
= 4474 4550
imp 4556 89
all 4557
imp 4558 89
+ 907 112
= 4488 4560
imp 4561 89
all 4562
imp 4563 89
+ 4560 1
= 4565 5
imp 4566 89
all 4567
imp 4568 89
imp 4569 4492
imp 4564 4570
+ 4455 51
+ 4572 1
= 4573 17
imp 4574 89
all 4575
imp 4576 89
= 4573 5
imp 4578 89
all 4579
imp 4580 89
imp 108 4581
imp 4577 4582
all 4583
+ 148 5
spec 125 4495 2897
spec 4584 4585 4586
spec 4571 3742 4587
= 147 146
imp 4589 89
all 4590
imp 4591 89
+ 907 1
= 4593 907
imp 4594 89
all 4595
imp 4596 89
+ 907 5
= 4488 4598
imp 4599 89
all 4600
imp 4601 89
imp 971 4602
imp 4597 4603
+ 4455 1
= 4605 4455
imp 4606 89
all 4607
imp 4608 89
+ 4455 17
+ 4610 1
+ 4455 5
= 4611 4612
imp 4613 89
all 4614
imp 4615 89
imp 108 4616
imp 4609 4617
all 4618
* 446 222
+ 4620 1
= 4621 112
imp 4622 89
all 4623
imp 4624 89
+ 4620 17
+ 4626 1
= 4627 135
imp 4628 89
all 4629
imp 4630 89
imp 108 4631
imp 4625 4632
all 4633
all 4634
spec 144 148 2897
spec 4635 148 4636
spec 4619 51 4637
spec 4604 5 4638
spec 92 148 2897
mp 4592 4639 4640
mp 954 4641 2897
mp 4559 4588 4642
= 4585 3742
= 4550 1
imp 4645 4569
spec 110 4585 2897
spec 4646 3742 4647
+ 5 4503
= 1 4429
= 4429 1
+ 51 112
* 4652 5
+ 51 127
* 4654 17
= 4655 1
+ 340 148
+ 4399 146
= 4658 1
+ 5 148
+ 17 146
= 4661 25
refl 4660
law 4663
subst 4662 148 4503 4515 4664
+ 1 146
= 4658 4666
spec 56 5 2897
refl 4657
law 4669
subst 4667 340 5 4668 4670
subst 4659 4660 4649 4665 4671
* 4654 1
+ 55 4113
= 4673 4674
+ 51 5
* 4676 1
+ 55 59
= 4677 4678
all 4679
spec 80 51 2897
spec 4680 112 4681
spec 4675 5 4682
subst 4656 4657 4649 4672 4683
* 1 17
= 4429 4685
= 220 1
+ 112 51
+ 1 127
= 128 4689
spec 15 112 2897
spec 4690 51 4691
+ 127 51
= 1 4693
= 4693 1
+ 112 0
s 4696
+ 127 0
s 4698
= 4699 185
add0 112
law 4701
refl 4697
law 4703
subst 4700 4696 112 4702 4704
addS 112 0
law 4706
subst 4695 4697 243 4705 4707
refl 4688
law 4709
subst 4694 4688 243 4708 4710
subst 4687 4688 4652 4692 4711
refl 3742
law 4713
subst 4686 243 4652 4712 4714
subst 4651 4653 4649 4684 4715
subst 4650 3742 4649 4716 4714
+ 4503 5
spec 4511 5 4512
= 4550 42
refl 4585
law 4721
subst 4720 148 4503 4515 4722
subst 4645 4718 4649 4719 4723
subst 4645 4649 3742 4717 4724
mp 4644 4648 4725
mp 4555 4643 4726
mp 4478 4549 4727
mp 4438 4472 4728
= 1100 127
imp 4730 89
all 4731
imp 4732 89
= 4444 4053
imp 4734 89
all 4735
imp 4736 89
imp 121 4737
imp 4733 4738
= 1068 222
imp 4740 89
all 4741
imp 4742 89
* 441 17
+ 4744 1
= 4745 4064
imp 4746 89
all 4747
imp 4748 89
imp 108 4749
imp 4743 4750
all 4751
= 1018 112
imp 4753 89
all 4754
imp 4755 89
* 1017 17
+ 4757 1
= 4758 148
imp 4759 89
all 4760
imp 4761 89
imp 108 4762
imp 4756 4763
all 4764
all 4765
spec 157 243 2897
spec 4766 17 4767
spec 4752 5 4768
spec 4739 1 4769
mp 950 4770 2897
mp 108 4771 2897
mp 4434 4729 4772
intro 4773
intro 4774
intro 4775
gen 4776
gen 4777
gen 4778
gen 4779
mp 967 4428 4780
intro 4781
+ 498 441
= 169 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 573
all 4788
all 4789
+ 359 220
s 4791
* 4792 5
s 4793
= 909 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 907
= 17 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
imp 4807 89
imp 4790 4808
imp 4809 89
imp 4810 89
imp 354 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4271 4819
all 4820
imp 940 4821
all 4822
imp 358 514
all 4824
all 4825
imp 4826 396
imp 4827 89
imp 4828 89
imp 354 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
+ 446 0
= 169 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 514
all 4843
all 4844
+ 222 0
s 4846
* 4847 5
s 4848
= 835 4849
imp 4850 89
all 4851
imp 4852 89
* 1 4849
+ 4854 833
= 17 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4853 4860
imp 4861 89
imp 4862 89
imp 4845 4863
imp 4864 89
imp 4865 89
imp 354 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4837 4874
all 4875
ind 940
= 169 3425
imp 4878 89
all 4879
imp 4880 89
imp 4881 573
all 4882
all 4883
+ 359 0
s 4885
* 4886 5
s 4887
= 383 4888
imp 4889 89
all 4890
imp 4891 89
* 1 4888
+ 4893 112
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4892 4899
imp 4900 89
imp 4901 89
imp 4884 4902
imp 4903 89
imp 4904 89
imp 354 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
= 1 69
= 70 17
imp 358 573
all 4916
all 4917
imp 4918 396
imp 4919 89
imp 4920 89
imp 354 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 408
spec 410 112 2897
spec 4930 1 4931
mp 4837 4932 2897
subst 4154 1 51 4933 4174
spec 53 5 2897
subst 4915 51 1 4934 4935
refl 59
law 4937
subst 4914 59 5 4936 4938
imp 702 573
all 4940
all 4941
= 1100 3743
imp 4943 89
all 4944
imp 4945 89
+ 3748 222
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
imp 4954 89
imp 4942 4955
imp 4956 89
imp 4957 89
imp 354 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
+ 17 0
= 1 4696
add0 17
law 4969
refl 4967
law 4971
subst 4968 4967 17 4970 4972
subst 4966 17 4967 4973 2897
subst 4913 5 59 4939 4974
intro 4975
gen 4976
mp 4876 4877 4977
imp 4184 4287
all 4979
all 4980
imp 4981 4204
imp 4982 89
imp 4983 89
imp 354 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
* 5 1174
s 4993
+ 4994 1
= 4995 365
imp 4996 89
all 4997
imp 4998 89
+ 370 4993
= 127 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 289 5007
imp 4219 5008
all 5009
all 5010
imp 5011 4238
imp 5012 89
imp 5013 89
imp 354 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
* 1 359
= 5 5023
imp 5024 89
imp 5022 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 4992 5030
imp 445 5008
all 5032
all 5033
imp 5034 482
imp 5035 89
imp 5036 89
imp 354 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
* 5 992
s 5046
+ 5047 1
= 5048 365
imp 5049 89
all 5050
imp 5051 89
+ 370 5046
= 127 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 289 5060
imp 497 5061
all 5062
all 5063
imp 5064 533
imp 5065 89
imp 5066 89
imp 354 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
* 1 446
= 5 5076
imp 5077 89
imp 5075 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5045 5083
all 5084
spec 555 127 2897
spec 5085 5 5086
spec 5031 1 5087
mp 4271 5088 2897
+ 557 1017
= 169 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 4287
all 5095
all 5096
+ 446 223
s 5098
* 5099 5
s 5100
= 4457 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 4455
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 89
imp 5097 5115
imp 5116 89
imp 5117 89
imp 354 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
+ 985 1101
= 169 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 5008
all 5132
all 5133
s 4783
* 5135 5
s 5136
= 383 5137
imp 5138 89
all 5139
imp 5140 89
* 1 5137
+ 5142 112
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
imp 5150 89
imp 5134 5151
imp 5152 89
imp 5153 89
imp 354 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
* 112 1
* 5163 222
* 4053 359
= 5165 1
* 112 4302
* 127 360
= 5168 4113
subst 4316 5 4302 2897 4324
refl 5167
law 5171
subst 5169 4302 5 5170 5172
* 1 781
= 1 5168
= 5168 1
* 545 222
* 5 127
* 5178 1
* 5 4113
= 5179 5180
spec 86 1 2897
spec 85 112 5182
spec 5181 222 5183
= 5165 5023
spec 4115 1 4116
refl 5164
law 5187
subst 5185 5163 545 5186 5188
= 1 5165
* 4053 1
* 127 59
= 5191 5192
* 4064 1
* 222 59
= 5194 5195
all 5196
spec 86 112 2897
spec 5197 1 5198
spec 5193 222 5199
subst 5190 5164 5167 5200 5188
subst 5176 5164 5177 5189 5201
subst 5176 5177 5174 5184 5202
subst 5175 5167 5174 5203 5172
subst 5166 5177 5174 5184 5189
subst 5166 5174 5167 5204 5205
subst 5166 5167 148 5173 5206
imp 702 5008
all 5208
all 5209
* 446 127
* 5211 557
s 5212
+ 5213 1
= 5214 3743
imp 5215 89
all 5216
imp 5217 89
+ 3748 5212
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 5210 5227
imp 5228 89
imp 5229 89
imp 354 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
s 133
+ 127 168
+ 222 112
s 5241
= 5242 1
+ 17 127
+ 51 5244
+ 222 243
= 1 5246
= 5246 1
+ 51 17
+ 127 5249
+ 222 4652
= 5251 1
+ 51 133
+ 51 5241
= 5254 412
+ 1 222
= 4048 5256
spec 15 127 2897
spec 5257 17 5258
refl 5253
law 5260
subst 5255 133 5244 5259 5261
+ 222 412
+ 51 4048
= 5263 5264
+ 359 8
+ 359 1
+ 5 5267
= 5266 5268
all 5269
spec 34 127 2897
spec 5270 51 5271
spec 5265 17 5272
subst 5252 5253 5245 5262 5273
= 5246 4048
= 243 1
+ 17 51
+ 1 112
= 113 5278
spec 15 17 2897
spec 5279 51 5280
= 1 4688
= 4688 1
s 4967
= 4697 185
refl 5284
law 5286
subst 5285 4967 17 4970 5287
addS 17 0
law 5289
subst 5283 5284 168 5288 5290
refl 5277
law 5292
subst 5282 5277 168 5291 5293
subst 5276 5277 5249 5281 5294
refl 5240
law 5296
subst 5275 168 5249 5295 5297
subst 5248 5250 5245 5274 5298
subst 5247 5240 5245 5299 5297
+ 5244 51
+ 112 222
+ 5302 51
= 5303 1
+ 17 4654
+ 112 412
+ 51 113
= 5306 5307
+ 127 8
+ 5 128
= 5309 5310
all 5311
spec 34 17 2897
spec 5312 51 5313
spec 5308 127 5314
+ 17 4693
+ 222 51
+ 112 5317
= 5318 113
spec 5257 51 5258
refl 5316
law 5321
subst 5319 4693 4654 5320 5322
+ 5302 1
+ 112 4048
= 5324 5325
+ 127 5
+ 5327 1
= 5328 5309
all 5329
spec 23 17 2897
spec 5330 127 5331
spec 5326 51 5332
subst 5304 5316 5305 5323 5333
subst 5304 5305 5245 5315 5334
s 5244
= 1 5303
+ 5244 0
s 5338
+ 5302 0
s 5340
= 5341 185
add0 5244
law 5343
refl 5339
law 5345
subst 5342 5338 5244 5344 5346
addS 5244 0
law 5348
subst 5304 5339 5336 5347 5349
refl 5301
law 5351
subst 5337 5301 5336 5350 5352
= 5242 185
refl 5239
law 5355
subst 5354 133 5244 5259 5356
subst 5243 5336 5301 5353 5357
subst 5243 5301 5245 5335 5358
subst 5243 5245 5240 5300 5359
= 169 1455
imp 5361 89
all 5362
imp 5363 89
imp 5364 4287
all 5365
all 5366
* 359 112
s 5368
+ 5369 1
s 990
* 5371 5
s 5372
= 5370 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 5368
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 89
imp 5367 5387
imp 5388 89
imp 5389 89
imp 354 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
= 169 1658
imp 5399 89
all 5400
imp 5401 89
imp 5402 5008
all 5403
all 5404
s 899
* 5406 5
s 5407
= 383 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 112
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 5405 5422
imp 5423 89
imp 5424 89
imp 354 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
s 1658
= 169 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 5008
all 5439
all 5440
* 112 557
s 5442
+ 5443 1
s 5406
* 5445 5
s 5446
= 5444 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 5442
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5441 5461
imp 5462 89
imp 5463 89
imp 354 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5433 5472
imp 690 5473
imp 658 5061
all 5475
all 5476
imp 5477 769
imp 5478 89
imp 5479 89
imp 354 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 445 5061
all 5489
all 5490
* 112 985
s 5492
+ 5493 1
= 5494 468
imp 5495 89
all 5496
imp 5497 89
+ 473 5492
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 5491 5507
imp 5508 89
imp 5509 89
imp 354 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5488 5518
imp 690 5519
all 5520
spec 811 222 2897
spec 5521 133 5522
spec 5474 5163 5523
mp 690 5524 2897
= 3790 5408
imp 5526 89
all 5527
imp 5528 89
+ 5413 3788
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 5405 5538
imp 5539 89
imp 5540 89
imp 354 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5022 5549
spec 5550 1 2897
mp 4301 5551 2897
mp 5398 5525 5552
subst 5238 5239 5240 5360 5553
subst 5162 5164 148 5207 5554
intro 5555
mp 4303 2897 2897
intro 5557
intro 5558
mp 4305 2897 5559
intro 5560
dne 5561
mp 4303 5556 5562
intro 5563
mp 4301 2897 2897
intro 5565
intro 5566
mp 4305 2897 5567
intro 5568
dne 5569
mp 4301 5564 5570
intro 5571
mp 4306 5572 2897
mp 5126 2897 5573
intro 5574
gen 5575
mp 4308 5089 5576
intro 5577
dne 5578
intro 5579
gen 5580
intro 5581
gen 5582
mp 4823 4978 5583
intro 5584
intro 5585
gen 5586
gen 5587
gen 5588
mp 946 4782 5589
intro 5590
= 221 4190
imp 5592 89
all 5593
imp 5594 89
+ 4195 127
= 17 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 89
imp 4187 5604
imp 5605 89
imp 5606 89
imp 354 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 4215 104
imp 5615 5616
all 5617
all 5618
imp 882 5619
all 5620
= 221 341
imp 5622 89
all 5623
imp 5624 89
+ 346 127
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 4157 5634
imp 5635 89
imp 5636 89
imp 354 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 4168 104
imp 5645 5646
all 5647
all 5648
ind 882
= 17 1
imp 4837 408
spec 410 17 2897
spec 5652 1 5653
mp 4168 5654 2897
subst 4154 1 51 5655 4174
spec 5652 5 5653
mp 5645 5657 2897
subst 5651 51 1 5656 5658
intro 5659
intro 5660
gen 5661
gen 5662
mp 5649 5650 5663
= 17 4114
imp 5665 89
imp 4249 5666
imp 5667 89
imp 5668 89
all 5669
= 169 1101
imp 5671 89
all 5672
imp 5673 89
imp 5674 573
all 5675
all 5676
s 441
* 5678 5
s 5679
= 383 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 112
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
imp 5693 89
imp 5677 5694
imp 5695 89
imp 5696 89
imp 354 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
= 169 557
imp 5706 89
all 5707
imp 5708 89
imp 5709 4287
all 5710
all 5711
* 1017 5
s 5713
= 383 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 112
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
imp 5712 5728
imp 5729 89
imp 5730 89
imp 354 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 4304
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5705 5744
imp 445 4287
all 5746
all 5747
imp 5748 482
imp 5749 89
imp 5750 89
imp 354 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 497 5008
all 5760
all 5761
imp 5762 533
imp 5763 89
imp 5764 89
imp 354 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 5025
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5759 5778
all 5779
spec 555 112 2897
spec 5780 17 5781
spec 5745 5 5782
mp 5615 5783 2897
= 17 4302
imp 5785 89
imp 5739 5786
imp 5787 89
imp 5788 89
all 5789
= 221 5680
imp 5791 89
all 5792
imp 5793 89
+ 5685 127
= 17 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 89
imp 5677 5803
imp 5804 89
imp 5805 89
imp 354 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
= 169 1182
imp 5815 89
all 5816
imp 5817 89
imp 5818 4287
all 5819
all 5820
s 1017
* 5822 5
s 5823
= 383 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 112
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 354 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 1096 5008
all 5850
all 5851
= 383 1103
imp 5853 89
all 5854
imp 5855 89
+ 1108 112
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5856 5862
imp 5863 89
imp 5864 89
imp 5852 5865
imp 5866 89
imp 5867 89
imp 354 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 5025
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5849 5881
spec 5085 112 5086
spec 5882 5 5883
mp 5814 5884 2897
= 112 17
= 127 1
* 17 359
= 5888 1
= 1 112
mp 5785 2897 2897
intro 5891
intro 5892
mp 5787 2897 5893
intro 5894
dne 5895
refl 17
law 5897
subst 5890 17 4302 5896 5898
= 5888 5023
= 221 5714
imp 5901 89
all 5902
imp 5903 89
+ 5719 127
= 17 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
imp 5912 89
imp 5712 5913
imp 5914 89
imp 5915 89
imp 354 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5852 1117
imp 5925 89
imp 5926 89
imp 354 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5876 5651
imp 5935 5936
imp 1178 5061
all 5938
all 5939
= 221 1184
imp 5941 89
all 5942
imp 5943 89
+ 1189 127
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 5952 89
imp 5940 5953
imp 5954 89
imp 5955 89
imp 354 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5940 1198
imp 5965 89
imp 5966 89
imp 354 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 104
imp 5964 5976
all 5977
spec 5978 5 2897
spec 5937 1 5979
= 112 609
imp 5981 89
imp 5924 5982
mp 5924 2897 2897
intro 5984
intro 5985
mp 5983 2897 5986
intro 5987
dne 5988
mp 5924 5980 5989
mp 5739 2897 2897
intro 5991
intro 5992
mp 5787 2897 5993
intro 5994
dne 5995
mp 5739 5990 5996
refl 609
law 5998
subst 5900 5 1 5997 5999
subst 5889 4302 17 5899 6000
mp 5981 2897 2897
intro 6002
intro 6003
mp 5983 2897 6004
intro 6005
dne 6006
subst 5887 609 17 6001 6007
mp 5886 2897 6008
intro 6009
gen 6010
mp 5790 5885 6011
intro 6012
dne 6013
mp 37 2897 6014
intro 6015
gen 6016
mp 5670 5784 6017
intro 6018
dne 6019
intro 6020
intro 6021
gen 6022
gen 6023
intro 6024
gen 6025
mp 5621 5664 6026
gen 6027
mp 884 5591 6028
intro 6029
imp 4184 573
all 6031
all 6032
imp 6033 5604
imp 6034 89
imp 6035 89
imp 354 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 4184 829
all 6045
all 6046
= 835 4190
imp 6048 89
all 6049
imp 6050 89
+ 4195 833
= 17 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6051 6057
imp 6058 89
imp 6059 89
imp 6047 6060
imp 6061 89
imp 6062 89
imp 354 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 4215 6071
imp 6044 6072
all 6073
all 6074
imp 863 6075
all 6076
imp 4826 5634
imp 6078 89
imp 6079 89
imp 354 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
* 498 446
* 5 6089
s 6090
+ 6091 1
= 6092 365
imp 6093 89
all 6094
imp 6095 89
+ 370 6090
= 127 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 289 6104
imp 358 6105
all 6106
all 6107
= 835 341
imp 6109 89
all 6110
imp 6111 89
+ 346 833
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 6108 6121
imp 6122 89
imp 6123 89
imp 354 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 4168 6132
imp 6088 6133
all 6134
all 6135
ind 863
imp 358 829
all 6138
all 6139
imp 6140 396
imp 6141 89
imp 6142 89
imp 354 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
= 64 51
spec 4930 5 4931
mp 6088 6153 2897
subst 4316 5 51 6154 4324
= 55 51
subst 6156 51 1 5656 4383
subst 6152 51 5 6155 6157
subst 4914 59 51 6158 4938
spec 639 3654 2897
subst 6151 51 59 6159 6160
intro 6161
intro 6162
gen 6163
gen 6164
mp 6136 6137 6165
imp 4219 4287
all 6167
all 6168
imp 6169 4238
imp 6170 89
imp 6171 89
imp 354 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 5786
imp 6181 89
imp 6182 89
all 6183
imp 5674 4287
all 6185
all 6186
imp 6187 5694
imp 6188 89
imp 6189 89
imp 354 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 5709 5008
all 6199
all 6200
imp 6201 5728
imp 6202 89
imp 6203 89
imp 354 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 5025
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6198 6217
spec 5085 17 5086
spec 6218 5 6219
mp 6044 6220 2897
* 5 3133
s 6222
+ 6223 1
= 6224 365
imp 6225 89
all 6226
imp 6227 89
+ 370 6222
= 127 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6228 6234
imp 6235 89
imp 289 6236
imp 5674 6237
all 6238
all 6239
= 2923 5680
imp 6241 89
all 6242
imp 6243 89
+ 5685 2921
= 17 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
imp 6252 89
imp 6240 6253
imp 6254 89
imp 6255 89
imp 354 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
* 5 3141
s 6265
+ 6266 1
= 6267 365
imp 6268 89
all 6269
imp 6270 89
+ 370 6265
= 127 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 289 6279
imp 5818 6280
all 6281
all 6282
= 2938 5824
imp 6284 89
all 6285
imp 6286 89
+ 5829 2932
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 89
imp 6283 6296
imp 6297 89
imp 6298 89
imp 354 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
= 169 1019
imp 6308 89
all 6309
imp 6310 89
* 5 3193
s 6312
+ 6313 1
= 6314 365
imp 6315 89
all 6316
imp 6317 89
+ 370 6312
= 127 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 289 6326
imp 6311 6327
all 6328
all 6329
s 1101
* 6331 5
s 6332
= 383 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 112
= 17 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
imp 6346 89
imp 6330 6347
imp 6348 89
imp 6349 89
imp 354 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
* 59 2932
* 69 2990
= 545 6360
= 1 127
refl 112
law 6363
subst 6362 112 360 2897 6364
* 17 446
* 6366 1
= 6367 6360
subst 5890 17 4302 2897 5898
* 6366 360
= 6370 1
* 222 359
* 5 6372
* 1 6373
= 1 6360
= 6360 1
* 64 6372
* 5 17
* 6378 1
* 5 70
= 6379 6380
spec 85 5 5182
spec 6381 6372 6382
* 64 2932
* 6378 2990
= 6385 6379
* 446 1
= 6387 5076
spec 66 359 2897
spec 6388 222 6389
refl 6384
law 6391
subst 6386 2932 6372 6390 6392
* 1 2990
= 6360 6394
= 70 4685
spec 66 5 2897
spec 6396 1 6397
refl 6359
law 6399
subst 6395 59 64 6398 6400
subst 6376 6384 6377 6393 6401
subst 6376 6377 6374 6383 6402
subst 6375 6359 6374 6403 6400
* 1 6372
* 5 6405
* 359 446
* 5 6407
* 17 6408
= 6409 1
* 59 6372
* 69 6407
* 1 6407
= 6412 6413
refl 6411
law 6415
subst 6414 59 64 6398 6416
= 1 6412
* 148 1
* 112 59
= 6419 6420
all 6421
spec 86 5 2897
spec 6422 1 6423
spec 84 6372 6424
subst 6418 6411 6406 6425 6416
subst 6410 6411 6377 6417 6426
subst 6410 6377 6374 6383 6427
* 359 4302
* 5 6429
* 446 360
* 17 6431
= 6432 70
= 6431 1
* 1 2932
* 5 2990
= 6436 59
refl 6435
law 6438
subst 6437 2932 6372 6390 6439
* 5023 222
* 447 1
* 5 6387
= 6442 6443
spec 85 359 5182
spec 6444 222 6445
* 359 1
* 6447 222
* 446 5
* 6449 359
= 6450 5023
spec 6388 1 6389
refl 6448
law 6453
subst 6451 6447 5023 6452 6454
= 1 6450
* 6449 1
* 446 59
= 6457 6458
* 498 5
* 6460 1
* 498 59
= 6461 6462
all 6463
spec 86 359 2897
spec 6464 1 6465
spec 6459 222 6466
subst 6456 6448 6429 6467 6454
subst 6434 6448 6441 6455 6468
subst 6434 6441 6435 6446 6469
subst 6434 6435 6405 6440 6470
refl 6430
law 6472
subst 6433 6429 6405 6471 6473
* 17 6387
= 6367 6475
spec 6422 359 6423
spec 6476 4302 6477
subst 6371 6430 6406 6474 6478
subst 6371 6406 6374 6428 6479
subst 6371 6374 6359 6404 6480
subst 6368 4302 17 6369 6481
subst 6361 360 112 6365 6482
subst 4112 3654 6359 6483 4119
imp 5709 6280
all 6485
all 6486
= 835 5714
imp 6488 89
all 6489
imp 6490 89
+ 5719 833
= 17 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
imp 6487 6500
imp 6501 89
imp 6502 89
imp 354 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 1096 6327
all 6512
all 6513
imp 6514 5865
imp 6515 89
imp 6516 89
imp 354 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
* 112 3133
s 6526
+ 6527 1
= 6528 6333
imp 6529 89
all 6530
imp 6531 89
+ 6338 6526
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 6330 6541
imp 6542 89
imp 6543 89
imp 354 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6525 6552
imp 690 6553
* 5 3339
s 6555
+ 6556 1
= 6557 365
imp 6558 89
all 6559
imp 6560 89
+ 370 6555
= 127 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 289 6569
imp 658 6570
all 6571
all 6572
imp 6573 769
imp 6574 89
imp 6575 89
imp 354 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 445 6570
all 6585
all 6586
* 112 3141
s 6588
+ 6589 1
= 6590 468
imp 6591 89
all 6592
imp 6593 89
+ 473 6588
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 6602 89
imp 6587 6603
imp 6604 89
imp 6605 89
imp 354 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6584 6614
imp 690 6615
all 6616
spec 811 2932 2897
spec 6617 127 6618
spec 6554 59 6619
mp 690 6620 2897
imp 6201 5913
imp 6622 89
imp 6623 89
imp 354 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 1096 5061
all 6633
all 6634
imp 6635 1117
imp 6636 89
imp 6637 89
imp 354 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
= 909 1103
imp 6647 89
all 6648
imp 6649 89
+ 1108 907
= 17 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 6658 89
imp 6514 6659
imp 6660 89
imp 6661 89
imp 354 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 5876 6670
imp 6646 6671
* 5 1047
s 6673
+ 6674 1
= 6675 365
imp 6676 89
all 6677
imp 6678 89
+ 370 6673
= 127 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
imp 289 6687
imp 1178 6688
all 6689
all 6690
imp 6691 5953
imp 6692 89
imp 6693 89
imp 354 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 1178 6570
all 6703
all 6704
= 835 1184
imp 6706 89
all 6707
imp 6708 89
+ 1189 833
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 6717 89
imp 6705 6718
imp 6719 89
imp 6720 89
imp 354 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 5975 6729
imp 6702 6730
all 6731
spec 6732 5 2897
spec 6672 1 6733
mp 6632 6734 2897
mp 5739 6735 2897
mp 6511 6621 6736
subst 6358 6359 3654 6484 6737
intro 6738
mp 5785 6739 5896
intro 6740
mp 5739 6741 5996
intro 6742
mp 5788 6743 2897
mp 6307 2897 6744
intro 6745
gen 6746
mp 5790 5885 6747
intro 6748
dne 6749
intro 6750
mp 6181 2897 5893
intro 6752
dne 6753
mp 5785 6751 6754
intro 6755
mp 6180 2897 2897
intro 6757
intro 6758
mp 6181 2897 6759
intro 6760
dne 6761
mp 6180 6756 6762
intro 6763
mp 6182 6764 2897
mp 6264 2897 6765
intro 6766
gen 6767
mp 6184 6221 6768
intro 6769
dne 6770
intro 6771
intro 6772
gen 6773
gen 6774
intro 6775
gen 6776
mp 6077 6166 6777
intro 6778
gen 6779
gen 6780
mp 867 6030 6781
intro 6782
* 127 359
s 6784
+ 6785 1
= 6786 4190
imp 6787 89
all 6788
imp 6789 89
+ 4195 6784
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
imp 6798 89
imp 4187 6799
imp 6800 89
imp 6801 89
imp 354 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
* 222 446
s 6811
+ 6812 1
= 6813 5680
imp 6814 89
all 6815
imp 6816 89
+ 5685 6811
= 17 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6817 6823
imp 6824 89
imp 6825 89
imp 5677 6826
imp 6827 89
imp 6828 89
imp 354 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
* 168 222
s 6838
= 7 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 5
= 359 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 289
imp 5674 6853
all 6854
all 6855
imp 6856 89
imp 6825 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 732 289
imp 5818 6865
all 6866
all 6867
imp 6868 89
imp 5837 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 690 6877
= 557 666
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 664 6883
imp 6884 89
imp 6885 289
imp 658 6886
all 6887
all 6888
imp 6889 89
imp 654 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 690 6898
all 6899
all 6900
spec 694 5 2897
spec 6901 1 6902
spec 692 243 6903
spec 6878 4508 6904
mp 690 6905 2897
* 359 498
s 6907
+ 6908 1
= 6909 5824
imp 6910 89
all 6911
imp 6912 89
+ 5829 6907
= 17 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6913 6919
imp 6920 89
imp 6921 89
imp 5821 6922
imp 6923 89
imp 6924 89
imp 354 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6311 5008
all 6934
all 6935
* 446 557
s 6937
+ 6938 1
= 6939 6333
imp 6940 89
all 6941
imp 6942 89
+ 6338 6937
= 17 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 6936 6952
imp 6953 89
imp 6954 89
imp 354 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
= 112 347
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 345 6968
imp 6969 89
= 222 282
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 280 6975
imp 6976 89
= 222 4279
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 4278 6982
imp 6983 89
imp 6977 6984
imp 5818 6985
all 6986
all 6987
= 112 6914
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6913 6993
imp 6994 89
imp 6995 89
imp 6988 6996
imp 6997 89
imp 6998 89
imp 6970 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
spec 6961 5 2897
spec 7002 1 2897
* 51 112
s 7007
= 339 7008
imp 7009 89
all 7010
imp 7011 89
* 1 7008
+ 7013 51
= 127 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7012 7019
imp 7020 89
= 412 441
imp 7022 89
all 7023
imp 7024 89
= 412 1017
imp 7026 89
all 7027
imp 7028 89
* 51 127
s 7030
= 7 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 5
= 222 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
s 4399
= 7 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 5
= 112 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7044 7058
imp 7029 7059
spec 6855 0 2897
spec 7060 51 7061
spec 416 222 2897
mp 7025 7062 7063
mp 7021 7064 2897
mp 354 2897 7065
= 5 446
imp 7067 89
* 363 222
s 7069
= 560 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 558
= 359 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
+ 363 1
= 7084 1101
imp 7085 89
all 7086
imp 7087 89
s 243
+ 7089 1
= 7090 1182
imp 7091 89
all 7092
imp 7093 89
* 7089 359
s 7095
= 7 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 5
= 446 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
* 7089 127
s 7110
= 7 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 5
= 222 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
imp 7109 7124
imp 7094 7125
* 1 498
imp 673 6852
imp 6311 7128
all 7129
spec 7130 6 2897
spec 7126 7127 7131
= 7090 6
imp 7133 89
all 7134
imp 7135 89
imp 1441 7136
spec 175 6 2897
spec 7137 446 7138
mp 4219 7139 2897
mp 7088 7132 7140
= 383 557
imp 7142 89
all 7143
imp 7144 89
* 243 359
s 7146
= 7 7147
imp 7148 89
all 7149
imp 7150 89
* 1 7147
+ 7152 5
= 446 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
= 4274 7096
imp 7161 89
all 7162
imp 7163 89
+ 7101 4272
= 446 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7160 7172
imp 7145 7173
* 363 446
s 7175
= 4995 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 4993
= 498 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 673 7189
imp 1096 7190
all 7191
spec 7192 5 2897
spec 7174 1 7193
mp 4219 7194 2897
all 7130
= 169 1263
imp 7197 89
all 7198
imp 7199 89
imp 7200 733
all 7201
all 7202
= 383 1182
imp 7204 89
all 7205
imp 7206 89
imp 330 7160
imp 7207 7208
imp 7203 7209
= 169 1482
imp 7211 89
all 7212
imp 7213 89
* 168 557
s 7215
= 7 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 5
= 985 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
imp 7229 673
imp 7214 7230
all 7231
all 7232
imp 6852 673
imp 6311 7234
imp 7233 7235
all 7236
* 168 985
s 7238
= 7 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 5
= 1174 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
imp 7252 717
imp 702 7253
all 7254
all 7255
imp 732 717
imp 740 7257
imp 7256 7258
all 7259
all 7260
* 168 1174
s 7262
= 7 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 5
= 992 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
= 985 725
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 723 7281
imp 7282 89
imp 7276 7283
imp 702 7284
all 7285
all 7286
= 498 748
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 746 7292
imp 7293 89
imp 7294 7229
imp 740 7295
imp 7287 7296
all 7297
all 7298
all 7299
* 168 992
s 7301
= 7 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 5
= 1047 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
imp 7315 732
imp 702 7316
all 7317
all 7318
imp 755 7252
imp 740 7320
imp 7319 7321
all 7322
all 7323
all 7324
all 7325
= 997 710
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 708 7331
imp 7332 89
imp 7333 732
imp 702 7334
all 7335
all 7336
= 992 725
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 723 7342
imp 7343 89
imp 755 7344
imp 740 7345
imp 7337 7346
all 7347
all 7348
all 7349
all 7350
all 7351
spec 764 222 2897
spec 7352 127 7353
spec 7326 112 7354
spec 7300 17 7355
spec 7261 1017 7356
spec 7237 5 7357
spec 7210 1 7358
mp 7196 7359 2897
mp 5674 7360 2897
mp 289 7361 2897
mp 6852 7195 7362
mp 7083 7141 7363
intro 7364
= 25 498
imp 7366 89
all 7367
imp 7368 89
imp 5651 89
imp 7370 1441
imp 121 7371
spec 207 5 2897
spec 7372 446 7373
imp 2966 121
spec 697 5 2897
spec 7375 446 7376
mp 5674 7377 2897
mp 7369 7374 7378
mp 7068 7379 2897
mp 4219 7365 7380
mp 572 2897 7381
intro 7382
* 17 985
s 7384
+ 7385 1
s 6
* 7387 127
s 7388
= 7386 7389
imp 7390 89
all 7391
imp 7392 89
* 1 7389
+ 7394 7384
= 222 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 7393 7400
imp 7401 89
subst 4316 5 446 2897 4324
s 1182
* 7404 127
s 7405
= 4274 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 4272
= 222 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
* 1101 112
s 7420
= 7 7421
imp 7422 89
all 7423
imp 7424 89
* 1 7421
+ 7426 5
= 127 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7425 7432
imp 7433 89
= 1018 7421
imp 7435 89
all 7436
imp 7437 89
+ 7426 446
= 127 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7438 7444
imp 7445 89
* 1182 127
s 7447
= 1262 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 498
= 222 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
= 7 7448
imp 7462 89
all 7463
imp 7464 89
+ 7453 5
= 222 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
= 446 1
imp 7473 7474
imp 7461 7475
* 1019 222
s 7477
= 169 7478
imp 7479 89
all 7480
imp 7481 89
* 1 7478
+ 7483 17
= 359 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7482 7489
imp 7490 89
= 7 7478
imp 7492 89
all 7493
imp 7494 89
+ 7483 5
= 359 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7495 7501
imp 7502 89
imp 7503 104
imp 7491 7504
all 7505
= 169 7147
imp 7507 89
all 7508
imp 7509 89
+ 7152 17
= 446 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7510 7516
imp 7517 89
imp 7160 104
imp 7518 7519
all 7520
all 7521
= 498 311
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 309 7527
imp 7528 89
= 498 323
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 322 7534
imp 7535 89
imp 7536 104
imp 7529 7537
all 7538
all 7539
all 7540
spec 336 112 2897
spec 7541 17 7542
spec 7522 446 7543
spec 7506 359 7544
spec 7476 1 7545
* 1101 222
s 7547
= 1018 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 446
= 359 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
= 1262 1101
imp 7562 89
all 7563
imp 7564 89
= 1481 1182
imp 7566 89
all 7567
imp 7568 89
* 1182 359
s 7570
= 7 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 5
= 446 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 7584 7473
imp 7569 7585
spec 7130 446 2897
spec 7586 359 7587
spec 92 1017 2897
mp 7565 7588 7589
mp 7561 7590 2897
mp 7446 7546 7591
* 6 127
s 7593
= 169 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 17
= 222 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
subst 7607 5 446 2897 2897
mp 7434 7592 7608
subst 7419 359 1 7609 2897
subst 7402 446 5 7403 7610
mp 572 2897 7611
intro 7612
mp 7068 7383 7613
intro 7614
dne 7615
intro 7616
intro 7617
gen 7618
gen 7619
mp 5677 2897 7620
mp 6825 7621 2897
intro 7622
mp 6828 7066 7623
intro 7624
mp 6831 7006 7625
intro 7626
mp 7004 7005 7627
intro 7628
intro 7629
mp 6856 2897 2897
intro 7631
intro 7632
mp 6858 2897 7633
intro 7634
dne 7635
mp 6856 7630 7636
intro 7637
mp 6825 2897 2897
intro 7639
intro 7640
mp 6858 2897 7641
intro 7642
dne 7643
mp 6825 7638 7644
intro 7645
mp 6859 7646 2897
mp 6963 2897 7647
intro 7648
gen 7649
mp 6861 2897 7650
intro 7651
dne 7652
mp 6933 2897 7653
intro 7654
gen 7655
mp 6864 6906 7656
intro 7657
dne 7658
intro 7659
mp 654 2897 2897
intro 7661
intro 7662
mp 770 2897 7663
intro 7664
dne 7665
mp 654 7660 7666
intro 7667
mp 768 2897 2897
intro 7669
intro 7670
mp 770 2897 7671
intro 7672
dne 7673
mp 768 7668 7674
intro 7675
mp 771 2897 2897
intro 7677
intro 7678
mp 773 2897 7679
intro 7680
dne 7681
mp 771 7676 7682
intro 7683
mp 354 2897 2897
intro 7685
intro 7686
mp 773 2897 7687
intro 7688
dne 7689
mp 354 7684 7690
intro 7691
mp 774 7692 2897
mp 6837 2897 7693
intro 7694
gen 7695
mp 776 2897 7696
intro 7697
dne 7698
mp 6810 2897 7699
intro 7700
gen 7701
mp 779 2897 7702
intro 7703
dne 7704
intro 7705
intro 7706
gen 7707
gen 7708
gen 7709
mp 812 6783 7710
intro 7711
* 243 446
s 7713
= 7 7714
imp 7715 89
all 7716
imp 7717 89
* 1 7714
+ 7719 5
= 498 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
imp 7727 89
all 7728
imp 717 89
all 7730
imp 7731 89
= 985 282
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 280 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
all 7742
spec 439 359 2897
spec 7743 222 7744
spec 7732 5 7745
= 169 7714
imp 7747 89
all 7748
imp 7749 89
+ 7719 17
= 498 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
* 220 498
s 7759
= 7 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 5
= 557 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
* 243 222
s 7774
= 169 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 17
= 359 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
= 7 7775
imp 7789 89
all 7790
imp 7791 89
+ 7780 5
= 359 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
* 220 359
s 7801
= 169 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 17
= 446 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
= 7 7802
imp 7816 89
all 7817
imp 7818 89
+ 7807 5
= 446 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 104
imp 7815 7828
* 223 446
s 7830
= 169 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 17
= 498 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
= 7 7831
imp 7845 89
all 7846
imp 7847 89
+ 7836 5
= 498 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7848 7854
imp 7855 89
imp 7856 104
imp 7844 7857
all 7858
* 243 498
s 7860
= 169 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 17
= 557 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
= 7 7861
imp 7875 89
all 7876
imp 7877 89
+ 7866 5
= 557 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 7886 104
imp 7874 7887
all 7888
all 7889
= 985 311
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 309 7895
imp 7896 89
= 985 323
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 322 7902
imp 7903 89
imp 7904 104
imp 7897 7905
all 7906
all 7907
all 7908
spec 336 222 2897
spec 7909 127 7910
spec 7890 17 7911
spec 7859 1 7912
spec 7829 5 7913
= 383 127
imp 7915 89
all 7916
imp 7917 89
= 221 222
imp 7919 89
all 7920
imp 7921 89
imp 7773 7827
imp 7922 7923
imp 658 7230
all 7925
spec 7926 17 2897
spec 7924 1 7927
mp 7918 7928 2897
mp 7727 7929 2897
mp 7800 7914 7930
mp 7788 7931 2897
subst 7773 1 5 7932 2897
mp 7758 2897 7933
intro 7934
gen 7935
mp 7729 7746 7936
intro 7937
dne 7938
intro 7939
intro 7940
intro 7941
gen 7942
gen 7943
gen 7944
gen 7945
gen 7946
gen 7947
gen 7948
mp 765 7712 7949
intro 7950
+ 5277 1
+ 5 51
= 7952 7953
imp 7954 89
all 7955
imp 7956 89
= 5328 18
imp 7958 89
all 7959
imp 7960 89
= 128 17
imp 7962 89
all 7963
imp 7964 89
imp 7961 7965
all 7966
spec 166 5 2897
spec 7967 1 7968
spec 164 51 7969
= 169 7953
imp 7971 89
all 7972
imp 7973 89
= 7952 168
imp 7975 89
all 7976
imp 7977 89
+ 4688 1
= 7979 243
imp 7980 89
all 7981
imp 7982 89
= 7979 5
imp 7984 89
all 7985
imp 7986 89
imp 1441 7987
imp 7983 7988
+ 4693 1
= 7990 17
imp 7991 89
all 7992
imp 7993 89
= 7990 5
imp 7995 89
all 7996
imp 7997 89
imp 108 7998
imp 7994 7999
all 8000
spec 125 7953 2897
spec 8001 6 8002
spec 7989 3227 8003
= 7953 6
= 5277 1
imp 8006 7987
spec 110 7953 2897
spec 8007 6 8008
= 1 168
= 168 1
= 25 42
spec 15 5 2897
spec 8012 51 8013
= 1 5277
+ 5 0
s 8016
= 5284 185
add0 5
law 8019
refl 8017
law 8021
subst 8018 8016 5 8020 8022
addS 5 0
law 8024
subst 8006 8017 6 8023 8025
refl 7953
law 8027
subst 8015 7953 6 8026 8028
subst 8011 7953 4676 8014 8029
refl 6
law 8031
subst 8010 6 4676 8030 8032
subst 8006 4676 6 8033 8014
mp 8005 8009 8034
mp 7978 8004 8035
= 7 7953
imp 8037 89
all 8038
imp 8039 89
= 383 168
imp 8041 89
all 8042
imp 8043 89
imp 204 1441
imp 8044 8045
spec 2955 185 2956
spec 8046 3227 8047
mp 173 8048 2897
= 185 3227
= 6 1
imp 8051 204
spec 110 185 2897
spec 8052 3227 8053
= 1 7953
spec 15 1 2897
spec 14 51 8056
refl 3227
law 8058
subst 8055 3227 412 8057 8059
= 7953 1
+ 1 0
s 8062
= 8017 185
add0 1
law 8065
refl 8063
law 8067
subst 8064 8062 1 8066 8068
addS 1 0
law 8070
subst 8061 8063 185 8069 8071
subst 8055 3227 185 8072 8059
subst 8051 3227 412 8057 8073
subst 8051 412 3227 8060 8074
mp 8050 8054 8075
mp 8040 8049 8076
mp 7974 8036 8077
mp 7957 7970 8078
intro 8079
gen 8080
gen 8081
mp 698 7951 8082
intro 8083
imp 717 289
imp 497 8085
all 8086
all 8087
imp 8088 89
imp 532 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 7229 289
imp 658 8098
all 8099
all 8100
imp 8101 89
imp 654 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
all 8110
= 1174 666
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 664 8116
imp 8117 89
imp 8118 289
imp 658 8119
all 8120
all 8121
imp 8122 89
imp 654 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
all 8131
all 8132
spec 689 112 2897
spec 8133 17 8134
spec 8111 5 8135
spec 8097 1 8136
intro 8137
gen 8138
gen 8139
gen 8140
gen 8141
mp 695 8084 8142
intro 8143
= 51 347
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 345 8149
imp 8150 89
= 51 282
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 280 8156
imp 8157 89
s 5178
+ 8159 1
= 8160 365
imp 8161 89
all 8162
imp 8163 89
+ 370 5178
= 51 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8158 8172
imp 358 8173
all 8174
all 8175
imp 8151 89
imp 8176 8177
imp 8178 89
imp 8179 89
imp 8151 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
spec 637 51 2897
s 4355
= 339 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 51
= 51 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
* 168 51
s 8201
= 7 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 5
= 51 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
+ 4521 1
* 363 51
s 8217
= 8216 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 4503
= 51 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
imp 8215 8231
imp 358 8232
all 8233
all 8234
imp 8200 89
imp 8235 8236
imp 8237 89
imp 8238 89
imp 8200 8239
imp 8240 89
spec 8183 51 2897
+ 338 0
= 8243 8187
spec 8189 0 2897
= 8243 1
+ 51 51
= 1 8187
= 8187 1
= 1 8247
= 8247 1
+ 51 0
s 8252
= 8253 185
add0 51
law 8255
refl 8253
law 8257
subst 8254 8252 51 8256 8258
addS 51 0
law 8260
subst 8251 8253 338 8259 8261
refl 8247
law 8263
subst 8250 8247 338 8262 8264
= 8187 185
refl 8187
law 8267
subst 8266 4355 51 4383 8268
subst 8249 338 8247 8265 8269
subst 8248 8187 8247 8270 8268
+ 8247 0
add0 8247
law 8273
= 8243 8062
refl 8243
law 8276
subst 8275 338 8247 8265 8277
subst 8246 8272 8247 8274 8278
subst 8246 8247 8187 8271 8279
mp 8244 8245 8280
intro 8281
mp 8191 2897 8282
* 0 8187
+ 8284 51
= 51 8285
spec 8195 0 2897
= 1 8285
= 8285 1
+ 0 51
spec 3 51 2897
= 8285 3227
= 8284 1
* 0 8247
spec 49 8247 2897
= 8284 48
refl 8284
law 8297
subst 8296 8187 8247 8270 8298
subst 8293 8294 0 8295 8299
refl 8285
law 8301
subst 8292 8284 0 8300 8302
subst 8289 8290 51 8291 8303
subst 8288 8285 51 8304 8302
mp 8286 8287 8305
intro 8306
mp 8197 8283 8307
intro 8308
mp 8200 2897 8309
= 169 17
imp 8311 89
all 8312
imp 8313 89
spec 181 5 2897
= 2 17
imp 8316 89
all 8317
imp 8318 89
= 383 0
imp 8320 89
all 8321
imp 8322 89
imp 97 1441
imp 8323 8324
spec 2955 0 2956
spec 8325 5 8326
mp 358 8327 2897
spec 97 5 2897
mp 8319 8328 8329
mp 8314 8315 8330
intro 8331
dne 8332
intro 8333
intro 8334
gen 8335
gen 8336
mp 8235 2897 8337
mp 8200 8338 8309
intro 8339
mp 8238 8310 8340
intro 8341
mp 8241 8242 8342
intro 8343
mp 8185 8186 8344
intro 8345
gen 8346
mp 640 8144 8347
intro 8348
imp 4215 108
imp 6044 8350
all 8351
all 8352
imp 604 8353
all 8354
imp 4168 108
imp 6088 8356
all 8357
all 8358
ind 604
imp 5651 121
spec 110 5 2897
spec 8361 1 8362
refl 51
law 8364
subst 4378 51 1 5656 8365
subst 4154 51 5 6155 8366
mp 104 8363 8367
intro 8368
intro 8369
gen 8370
gen 8371
mp 8359 8360 8372
+ 6366 1
= 8374 112
imp 8375 89
all 8376
imp 8377 89
= 128 6366
imp 8379 89
all 8380
imp 8381 89
* 112 498
= 4048 8383
imp 8384 89
all 8385
imp 8386 89
+ 8383 1
= 8388 5
imp 8389 89
all 8390
imp 8391 89
imp 8392 4052
imp 8387 8393
= 5267 17
imp 8395 89
all 8396
imp 8397 89
= 5267 5
imp 8399 89
all 8400
imp 8401 89
imp 108 8402
imp 8398 8403
all 8404
spec 125 112 2897
spec 8405 360 8406
spec 8394 17 8407
= 112 360
imp 5887 4052
spec 110 112 2897
spec 8410 360 8411
mp 8409 8412 2897
mp 8382 8408 8413
+ 360 1
= 8415 112
imp 8416 89
all 8417
imp 8418 89
= 8374 360
imp 8420 89
all 8421
imp 8422 89
= 8388 6366
imp 8424 89
all 8425
imp 8426 89
= 8374 5
imp 8428 89
all 8429
imp 8430 89
imp 8431 8392
imp 8427 8432
* 127 557
+ 8434 1
= 8435 17
imp 8436 89
all 8437
imp 8438 89
= 8435 5
imp 8440 89
all 8441
imp 8442 89
imp 108 8443
imp 8439 8444
all 8445
spec 125 360 2897
spec 8446 4302 8447
spec 8433 17 8448
+ 446 1
= 8450 359
imp 8451 89
all 8452
imp 8453 89
+ 498 1
= 8455 5
imp 8456 89
all 8457
imp 8458 89
= 8388 69
imp 8460 89
all 8461
imp 8462 89
imp 8459 8463
imp 117 8464
= 4048 112
imp 8466 89
all 8467
imp 8468 89
* 222 17
+ 8470 1
= 8471 148
imp 8472 89
all 8473
imp 8474 89
imp 108 8475
imp 8469 8476
all 8477
all 8478
spec 157 5 2897
spec 8479 1 8480
spec 155 359 8481
spec 8465 222 8482
imp 5876 121
imp 6646 8484
imp 5975 108
imp 6702 8486
all 8487
spec 8488 5 2897
spec 8485 1 8489
mp 6632 8490 2897
mp 5739 8491 2897
mp 108 8483 8492
mp 8454 8493 2897
mp 8423 8449 8494
= 4302 17
= 360 1
imp 8497 8431
spec 110 4302 2897
spec 8498 17 8499
mp 8496 8500 6369
mp 8419 8495 8501
mp 8378 8414 8502
intro 8503
mp 5785 8504 5896
intro 8505
mp 5739 8506 5996
intro 8507
mp 5788 8508 2897
mp 132 2897 8509
intro 8510
gen 8511
mp 5790 5885 8512
intro 8513
dne 8514
intro 8515
mp 5785 8516 6754
intro 8517
mp 6180 8518 6762
intro 8519
mp 6182 8520 2897
mp 117 2897 8521
intro 8522
gen 8523
mp 6184 6221 8524
intro 8525
dne 8526
intro 8527
intro 8528
gen 8529
gen 8530
intro 8531
gen 8532
mp 8355 8373 8533
intro 8534
gen 8535
gen 8536
mp 608 8349 8537
intro 8538
imp 5670 89
= 112 4302
imp 8541 89
imp 5739 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
* 223 17
s 8548
= 7 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 5
= 112 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
imp 8562 89
all 8563
imp 6977 89
all 8565
imp 8566 89
all 8567
spec 439 5 2897
spec 8568 1 8569
spec 437 112 8570
= 127 5023
imp 8572 89
imp 5876 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
spec 8576 1 2897
= 127 347
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 345 8584
imp 8585 89
= 359 282
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 280 8591
imp 8592 89
= 359 565
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 564 8598
imp 8599 89
imp 8593 8600
imp 4219 8601
all 8602
all 8603
= 169 4224
imp 8605 89
all 8606
imp 8607 89
+ 4229 17
= 127 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
imp 8616 89
imp 8604 8617
imp 8618 89
imp 8619 89
imp 8586 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
spec 5737 17 2897
= 339 7045
imp 8627 89
all 8628
imp 8629 89
+ 7050 51
= 112 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
* 363 127
s 8639
= 501 8640
imp 8641 89
all 8642
imp 8643 89
* 1 8640
+ 8645 499
= 222 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8644 8651
imp 8652 89
imp 755 8653
imp 497 8654
all 8655
all 8656
imp 8657 8563
imp 8658 89
imp 8659 89
imp 8638 8660
imp 8661 89
spec 8623 5 2897
mp 8638 2897 2897
= 383 1101
imp 8665 89
all 8666
imp 8667 89
* 7089 222
s 8669
= 560 8670
imp 8671 89
all 8672
imp 8673 89
* 1 8670
+ 8675 558
= 359 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8674 8681
imp 8682 89
imp 7800 8683
imp 8668 8684
* 363 359
s 8686
= 4274 8687
imp 8688 89
all 8689
imp 8690 89
* 1 8687
+ 8692 4272
= 446 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8691 8698
imp 8699 89
imp 732 8700
imp 5818 8701
all 8702
spec 8703 5 2897
spec 8685 1 8704
= 8450 1017
imp 8706 89
all 8707
imp 8708 89
= 383 498
imp 8710 89
all 8711
imp 8712 89
imp 8459 1441
imp 8713 8714
spec 2955 359 2956
spec 8715 441 8716
mp 497 8717 2897
spec 102 359 2897
mp 8709 8718 8719
mp 4184 8705 8720
mp 755 8721 2897
intro 8722
intro 8723
gen 8724
gen 8725
mp 8657 2897 8726
mp 8562 8727 2897
intro 8728
mp 8659 8664 8729
intro 8730
mp 8662 8663 8731
intro 8732
mp 8625 8626 8733
intro 8734
mp 5739 2897 8735
* 4188 17
s 8737
= 362 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 360
= 112 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
= 221 8738
imp 8752 89
all 8753
imp 8754 89
+ 8743 127
= 112 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
* 5678 112
s 8764
= 1100 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 222
= 127 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 7 8765
imp 8779 89
all 8780
imp 8781 89
+ 8770 5
= 127 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 5887
imp 8778 8791
* 5822 127
s 8793
= 169 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 17
= 222 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
= 7 8794
imp 8808 89
all 8809
imp 8810 89
+ 8799 5
= 222 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8811 8817
imp 8818 89
imp 8819 104
imp 8807 8820
all 8821
imp 7800 104
imp 7788 8823
all 8824
all 8825
= 446 311
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 309 8831
imp 8832 89
= 446 323
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 322 8838
imp 8839 89
imp 8840 104
imp 8833 8841
all 8842
all 8843
all 8844
spec 336 17 2897
spec 8845 5 8846
spec 8826 220 8847
spec 8822 112 8848
spec 8792 4302 8849
mp 8763 8850 2897
= 1100 223
imp 8852 89
all 8853
imp 8854 89
= 1068 441
imp 8856 89
all 8857
imp 8858 89
* 441 112
s 8860
= 7 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 5
= 127 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
= 449 8765
imp 8875 89
all 8876
imp 8877 89
+ 8770 447
= 127 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
imp 8874 8886
imp 8859 8887
imp 4184 8654
all 8889
spec 8890 127 2897
spec 8888 1 8891
spec 92 220 2897
mp 8855 8892 8893
mp 8562 8894 2897
mp 8751 8851 8895
mp 8541 8736 8896
intro 8897
mp 8544 8579 8898
intro 8899
mp 8578 2897 8900
intro 8901
gen 8902
mp 8564 8571 8903
intro 8904
dne 8905
intro 8906
mp 481 2897 2897
intro 8908
intro 8909
mp 483 2897 8910
intro 8911
dne 8912
mp 481 8907 8913
intro 8914
mp 465 2897 2897
intro 8916
intro 8917
mp 483 2897 8918
intro 8919
dne 8920
mp 465 8915 8921
intro 8922
mp 484 2897 2897
intro 8924
intro 8925
mp 486 2897 8926
intro 8927
dne 8928
mp 484 8923 8929
intro 8930
mp 486 2897 7687
intro 8932
dne 8933
mp 354 8931 8934
intro 8935
mp 487 8936 2897
mp 8547 2897 8937
intro 8938
gen 8939
mp 489 2897 8940
intro 8941
dne 8942
mp 8540 2897 8943
intro 8944
gen 8945
mp 492 2897 8946
intro 8947
dne 8948
intro 8949
gen 8950
gen 8951
gen 8952
mp 556 8539 8953
intro 8954
imp 298 89
all 8956
* 305 1
+ 8958 5
= 8959 17
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 322 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
* 185 5
spec 428 8970 2897
spec 8969 17 8971
imp 330 89
all 8973
imp 8974 89
spec 8973 1 2897
= 8959 222
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 322 8981
imp 8982 89
imp 8983 330
* 6839 1
+ 8985 5
= 8986 359
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 6843 8991
imp 8992 89
imp 8993 6852
all 8994
= 291 446
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 280 9000
imp 9001 89
= 446 282
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 280 9007
imp 9008 89
imp 9002 9009
all 9010
all 9011
spec 433 112 2897
spec 9012 17 9013
spec 8995 5 9014
spec 8984 1 9015
mp 298 9016 2897
mp 289 8976 9017
intro 9018
mp 8975 2897 9019
intro 9020
gen 9021
mp 8957 8972 9022
intro 9023
dne 9024
gen 9025
gen 9026
gen 9027
mp 440 8955 9028
intro 9029
mp 280 2897 2897
intro 9031
intro 9032
mp 297 2897 9033
intro 9034
dne 9035
mp 280 2897 9036
mp 295 2897 2897
intro 9038
intro 9039
mp 297 2897 9040
intro 9041
dne 9042
spec 313 1 2897
= 222 1
* 305 5
+ 9046 17
= 9047 42
= 8958 310
spec 66 276 2897
spec 9049 1 9050
refl 291
law 9052
subst 9048 290 281 9051 9053
= 1 9047
subst 9055 291 127 2897 9053
subst 9045 291 282 9054 9056
mp 283 9044 9057
intro 9058
mp 315 2897 9059
intro 9060
gen 9061
mp 294 9043 9062
intro 9063
dne 9064
mp 286 9037 9065
intro 9066
intro 9067
gen 9068
gen 9069
gen 9070
gen 9071
mp 434 9030 9072
intro 9073
= 261 168
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 260 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 427 9084
all 9085
= 7 168
imp 9087 89
all 9088
imp 9089 89
* 168 1
+ 9091 5
= 9092 0
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9090 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
ind 427
+ 58 0
= 9104 0
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 416 9109
imp 9110 89
spec 9100 0 2897
spec 416 1 2897
mp 416 2897 9113
* 185 0
+ 9115 0
= 9116 0
spec 9106 0 2897
* 6 0
+ 9119 0
= 9120 1
mul0 185
law 9122
add0 9115
law 9124
subst 9121 9115 0 9123 9125
mp 9117 9118 9126
intro 9127
mp 9108 9114 9128
intro 9129
mp 9111 9112 9130
intro 9131
mp 9102 9103 9132
= 7 220
imp 9134 89
all 9135
imp 9136 89
+ 231 5
= 9138 243
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9137 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
mp 421 2897 2897
intro 9149
intro 9150
mp 423 2897 9151
intro 9152
dne 9153
= 7 223
imp 9155 89
all 9156
imp 9157 89
* 223 1
+ 9159 5
= 9160 220
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
= 6 243
imp 9171 89
= 7084 220
imp 9173 89
all 9174
imp 9175 89
+ 231 168
= 9177 243
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9176 9182
imp 9183 89
spec 9168 6 2897
= 169 220
imp 9186 89
all 9187
imp 9188 89
imp 8011 89
= 7090 5
imp 9191 89
all 9192
imp 9193 89
imp 9190 9194
imp 1441 9195
spec 207 6 2897
spec 9196 243 9197
mp 9189 9198 2897
mp 9172 9199 2897
mp 9176 2897 9200
+ 248 6
= 9202 168
spec 9179 1 2897
+ 228 168
= 9205 1
s 261
+ 228 17
s 9208
= 9209 185
refl 9207
law 9211
subst 9210 261 17 2897 9212
addS 248 5
law 9214
subst 9206 9207 168 9213 9215
mp 9203 9204 9216
intro 9217
mp 9181 9201 9218
intro 9219
mp 9184 9185 9220
intro 9221
mp 9170 2897 9222
intro 9223
= 412 220
imp 9225 89
all 9226
imp 9227 89
+ 231 0
= 9229 243
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9228 9234
imp 9235 89
spec 9168 0 2897
spec 416 112 2897
mp 9228 2897 9238
* 243 185
+ 9240 0
= 9241 168
spec 9231 185 2897
* 220 6
+ 9244 0
= 9245 1
+ 248 243
+ 228 220
= 9248 1
+ 64 1
+ 64 168
= 9250 9251
= 1 220
subst 8010 6 243 2897 8032
refl 243
law 9255
subst 9253 243 6 9254 9256
+ 58 6
refl 9258
law 9259
subst 9252 6 243 9257 9260
subst 9249 9202 168 9216 9261
mulS 243 1
law 9263
add0 9240
law 9265
subst 9246 9240 9247 9264 9266
subst 9246 9247 168 9262 9267
mp 9242 9243 9268
intro 9269
mp 9233 9239 9270
intro 9271
mp 9236 9237 9272
intro 9273
mp 9170 2897 9274
intro 9275
mp 9172 9224 9276
intro 9277
dne 9278
mp 9170 2897 9279
intro 9280
gen 9281
mp 420 9154 9282
intro 9283
dne 9284
intro 9285
mp 260 2897 2897
intro 9287
intro 9288
mp 423 2897 9289
intro 9290
dne 9291
mp 260 9286 9292
mp 9148 2897 9293
intro 9294
gen 9295
mp 426 2897 9296
intro 9297
dne 9298
intro 9299
gen 9300
mp 9086 9133 9301
gen 9302
mp 429 9074 9303
intro 9304
imp 97 416
spec 175 0 2897
spec 9306 1 9307
spec 97 1 2897
mp 97 9308 9309
gen 9310
mp 417 9305 9311
intro 9312
= 5 51
= 17 51
= 221 7045
imp 9316 89
all 9317
imp 9318 89
+ 7050 127
= 112 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9319 9325
imp 9326 89
= 112 1
imp 7058 9328
imp 9327 9329
= 169 7008
imp 9331 89
all 9332
imp 9333 89
+ 7013 17
= 127 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9334 9340
imp 9341 89
= 7 7008
imp 9343 89
all 9344
imp 9345 89
+ 7013 5
= 127 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
imp 9354 104
imp 9342 9355
all 9356
= 359 311
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 309 9362
imp 9363 89
= 359 323
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 322 9369
imp 9370 89
imp 9371 104
imp 9364 9372
all 9373
all 9374
all 9375
spec 336 5 2897
spec 9376 1 9377
spec 334 0 9378
spec 9357 17 9379
spec 9330 51 9380
mp 395 9381 2897
mp 354 9382 2897
intro 9383
mp 395 2897 2897
intro 9385
intro 9386
mp 397 2897 9387
intro 9388
dne 9389
mp 395 9384 9390
intro 9391
mp 382 2897 2897
intro 9393
intro 9394
mp 397 2897 9395
intro 9396
dne 9397
mp 382 9392 9398
intro 9399
mp 398 2897 2897
intro 9401
intro 9402
mp 400 2897 9403
intro 9404
dne 9405
mp 398 9400 9406
intro 9407
mp 400 2897 7687
intro 9409
dne 9410
mp 354 9408 9411
intro 9412
mp 401 9413 2897
mp 9315 2897 9414
intro 9415
gen 9416
mp 403 2897 9417
intro 9418
dne 9419
mp 9314 2897 9420
intro 9421
gen 9422
mp 406 2897 9423
intro 9424
dne 9425
intro 9426
gen 9427
gen 9428
mp 411 9313 9429
intro 9430
+ 8958 17
= 9432 222
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 309 9437
imp 9438 89
* 220 222
s 9440
= 383 9441
imp 9442 89
all 9443
imp 9444 89
* 9441 1
+ 9446 112
= 9447 359
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
= 7 9441
imp 9455 89
all 9456
imp 9457 89
+ 9446 5
= 9459 359
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9458 9464
imp 9465 89
imp 9466 5651
imp 9454 9467
* 223 359
s 9469
= 169 9470
imp 9471 89
all 9472
imp 9473 89
* 9470 1
+ 9475 17
= 9476 446
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9474 9481
imp 9482 89
= 7 9470
imp 9484 89
all 9485
imp 9486 89
+ 9475 5
= 9488 446
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9487 9493
imp 9494 89
imp 9495 104
imp 9483 9496
all 9497
= 249 498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 247 9503
imp 9504 89
= 261 498
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 260 9510
imp 9511 89
imp 9512 104
imp 9505 9513
all 9514
all 9515
spec 273 127 2897
spec 9516 275 9517
spec 9498 5 9518
spec 9468 1 9519
* 1 9441
+ 9521 5
= 359 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9458 9527
imp 9528 89
imp 9529 9466
* 719 1
+ 9531 5
= 9532 446
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 723 9537
imp 9538 89
imp 732 9539
all 9540
= 498 282
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 280 9546
imp 9547 89
= 291 498
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 280 9553
imp 9554 89
imp 9548 9555
all 9556
all 9557
spec 302 127 2897
spec 9558 112 9559
spec 9541 17 9560
spec 9530 5 9561
mp 318 9562 2897
mp 9439 9520 9563
spec 9530 1 9561
mp 330 9565 2897
mp 8983 9564 9566
intro 9567
intro 9568
gen 9569
gen 9570
gen 9571
gen 9572
gen 9573
mp 337 9431 9574
intro 9575
mp 288 2897 9033
intro 9577
dne 9578
mp 280 2897 9579
mp 286 2897 2897
intro 9581
intro 9582
mp 288 2897 9583
intro 9584
dne 9585
spec 9434 1 2897
= 9047 1
= 1 222
refl 127
law 9590
subst 9589 127 282 2897 9591
subst 9588 282 127 9592 9054
mp 292 9587 9593
intro 9594
mp 9436 2897 9595
intro 9596
gen 9597
mp 285 9586 9598
intro 9599
dne 9600
mp 295 9580 9601
intro 9602
intro 9603
gen 9604
gen 9605
gen 9606
gen 9607
mp 303 9576 9608
intro 9609
imp 233 89
all 9611
= 229 9208
= 4689 5278
= 127 112
imp 9614 9615
= 5256 13
= 222 5
imp 9617 9618
all 9619
spec 46 112 2897
spec 9620 17 9621
spec 9616 228 9622
+ 8548 127
= 9624 1
= 359 1
+ 9159 112
+ 8548 112
= 9627 9628
= 8 112
imp 9630 89
all 9631
imp 9632 89
imp 9633 5651
imp 121 9634
spec 211 5 2897
spec 9635 1 9636
= 383 223
imp 9638 89
all 9639
imp 9640 89
= 221 441
imp 9642 89
all 9643
imp 9644 89
+ 518 112
= 9646 359
+ 9159 127
= 9648 359
imp 9649 196
imp 9647 9650
imp 9645 9651
= 1100 1017
imp 9653 89
all 9654
imp 9655 89
+ 4223 127
= 9657 446
* 441 1
+ 9659 222
= 9660 446
imp 9661 196
imp 9658 9662
imp 9656 9663
all 9664
= 1068 1101
imp 9666 89
all 9667
imp 9668 89
+ 5713 222
= 9670 498
* 1017 1
+ 9672 17
= 9673 498
imp 9674 196
imp 9671 9675
imp 9669 9676
all 9677
all 9678
= 221 1182
imp 9680 89
all 9681
imp 9682 89
+ 1102 112
= 9684 557
* 1101 1
+ 9686 17
= 9687 557
imp 9688 196
imp 9685 9689
imp 9683 9690
all 9691
all 9692
all 9693
= 229 985
= 232 985
imp 9696 196
imp 9695 9697
imp 227 9698
all 9699
all 9700
all 9701
all 9702
spec 241 222 2897
spec 9703 127 9704
spec 9694 17 9705
spec 9679 112 9706
spec 9665 1 9707
spec 9652 5 9708
mp 9641 9709 2897
mp 233 9710 2897
mp 230 9711 2897
mp 108 9637 9712
= 1100 441
imp 9714 89
all 9715
imp 9716 89
= 9624 359
= 9627 359
imp 9719 9633
imp 9718 9720
imp 9717 9721
= 1068 1017
imp 9723 89
all 9724
imp 9725 89
+ 4223 222
= 9727 446
+ 9659 127
= 9729 446
imp 9730 196
imp 9728 9731
imp 9726 9732
all 9733
= 1018 1101
imp 9735 89
all 9736
imp 9737 89
+ 5713 359
= 9739 498
imp 9740 9675
imp 9738 9741
all 9742
all 9743
spec 9694 112 9705
spec 9744 17 9745
spec 9734 5 9746
spec 9722 1 9747
mp 227 9748 2897
mp 230 9749 2897
mp 233 9750 2897
mp 196 9713 9751
subst 4316 5 1 9752 4324
subst 4154 1 5 9753 4174
refl 9208
law 9755
subst 9629 5 1 9754 9756
= 1 9646
refl 232
law 9759
subst 9758 232 222 2897 9760
subst 9626 232 9208 9757 9761
subst 9625 222 9208 9762 2897
mp 9613 9623 9763
mp 5886 2897 9764
intro 9765
gen 9766
mp 9612 2897 9767
intro 9768
dne 9769
mp 37 2897 9770
intro 9771
gen 9772
mp 252 2897 9773
intro 9774
dne 9775
intro 9776
mp 265 2897 2897
intro 9778
intro 9779
mp 267 2897 9780
intro 9781
dne 9782
mp 265 9777 9783
intro 9784
mp 267 2897 9289
intro 9786
dne 9787
mp 260 9785 9788
intro 9789
mp 268 9790 2897
intro 9791
mp 253 2897 2897
intro 9793
intro 9794
mp 255 2897 9795
intro 9796
dne 9797
mp 253 9792 9798
intro 9799
mp 247 2897 2897
intro 9801
intro 9802
mp 255 2897 9803
intro 9804
dne 9805
mp 247 9800 9806
intro 9807
mp 256 9808 2897
intro 9809
intro 9810
gen 9811
gen 9812
gen 9813
gen 9814
mp 274 9610 9815
intro 9816
s 9624
+ 9818 1
= 9819 9624
imp 9820 89
all 9821
imp 9822 89
spec 181 229 2897
+ 9646 1
= 9825 9624
imp 9826 89
all 9827
imp 9828 89
= 9819 9646
imp 9830 89
all 9831
imp 9832 89
+ 8860 222
s 9834
+ 9835 1
+ 4744 127
= 9836 9837
imp 9838 89
all 9839
imp 9840 89
+ 9837 1
= 9842 5
imp 9843 89
all 9844
imp 9845 89
= 9836 5
imp 9847 89
all 9848
imp 9849 89
imp 9846 9850
imp 9841 9851
* 1017 127
+ 9853 359
s 9854
+ 9855 1
= 9856 17
imp 9857 89
all 9858
imp 9859 89
= 9856 5
imp 9861 89
all 9862
imp 9863 89
imp 108 9864
imp 9860 9865
all 9866
s 229
spec 125 9868 2897
spec 9867 232 9869
spec 9852 229 9870
+ 8548 223
+ 9872 1
= 9873 9646
imp 9874 89
all 9875
imp 9876 89
= 9819 9872
imp 9878 89
all 9879
imp 9880 89
+ 8860 441
= 9836 9882
imp 9883 89
all 9884
imp 9885 89
+ 9882 1
= 9887 5
imp 9888 89
all 9889
imp 9890 89
imp 9891 9850
imp 9886 9892
spec 9867 9248 9869
spec 9893 232 9894
+ 8548 220
+ 9896 1
= 9897 9872
imp 9898 89
all 9899
imp 9900 89
= 9819 9896
imp 9902 89
all 9903
imp 9904 89
+ 8860 223
= 9836 9906
imp 9907 89
all 9908
imp 9909 89
+ 9906 1
= 9911 5
imp 9912 89
all 9913
imp 9914 89
imp 9915 9850
imp 9910 9916
+ 228 243
spec 9867 9918 9869
spec 9917 9248 9919
= 9868 9918
= 9818 1
imp 9922 9850
spec 110 9868 2897
spec 9923 9918 9924
= 1 9896
addS 228 112
law 9927
refl 9918
law 9929
subst 9926 9918 9868 9928 9930
mp 9921 9925 9931
mp 9905 9920 9932
+ 8548 1
= 9934 8548
imp 9935 89
all 9936
imp 9937 89
+ 8860 1
= 9939 8860
imp 9940 89
all 9941
imp 9942 89
= 1100 5
imp 9944 89
all 9945
imp 9946 89
+ 8860 5
= 9911 9948
imp 9949 89
all 9950
imp 9951 89
imp 9947 9952
imp 9943 9953
+ 9853 1
= 9955 9853
imp 9956 89
all 9957
imp 9958 89
+ 9853 17
+ 9960 1
+ 9853 5
= 9961 9962
imp 9963 89
all 9964
imp 9965 89
imp 108 9966
imp 9959 9967
all 9968
+ 7547 1
= 9970 112
imp 9971 89
all 9972
imp 9973 89
+ 7547 17
+ 9975 1
= 9976 135
imp 9977 89
all 9978
imp 9979 89
imp 108 9980
imp 9974 9981
all 9982
all 9983
spec 144 228 2897
spec 9984 228 9985
spec 9969 243 9986
spec 9954 220 9987
spec 92 228 2897
mp 9938 9988 9989
mp 227 9990 2897
mp 9901 9933 9991
mp 9881 9895 9992
+ 518 1
= 9994 9646
imp 9995 89
all 9996
imp 9997 89
= 9873 518
imp 9999 89
all 10000
imp 10001 89
= 9887 4744
imp 10003 89
all 10004
imp 10005 89
= 4745 5
imp 10007 89
all 10008
imp 10009 89
imp 10010 9891
imp 10006 10011
+ 9853 1017
+ 10013 1
= 10014 17
imp 10015 89
all 10016
imp 10017 89
= 10014 5
imp 10019 89
all 10020
imp 10021 89
imp 108 10022
imp 10018 10023
all 10024
spec 125 9248 2897
spec 10025 231 10026
spec 10012 232 10027
* 223 168
+ 10029 1
= 10030 518
imp 10031 89
all 10032
imp 10033 89
= 9873 10029
imp 10035 89
all 10036
imp 10037 89
* 441 243
= 9887 10039
imp 10040 89
all 10041
imp 10042 89
+ 10039 1
= 10044 5
imp 10045 89
all 10046
imp 10047 89
imp 10048 9891
imp 10043 10049
spec 10025 9244 10026
spec 10050 231 10051
= 9248 9244
= 9872 1
imp 10054 9891
spec 110 9248 2897
spec 10055 9244 10056
= 1 10029
mulS 220 5
law 10059
refl 9244
law 10061
subst 10058 9244 9248 10060 10062
mp 10053 10057 10063
mp 10038 10052 10064
= 10044 4223
imp 10066 89
all 10067
imp 10068 89
imp 1441 10069
imp 8859 10070
= 1018 1017
imp 10072 89
all 10073
imp 10074 89
= 4758 5713
imp 10076 89
all 10077
imp 10078 89
imp 108 10079
imp 10075 10080
all 10081
* 1101 17
+ 10083 1
= 10084 148
imp 10085 89
all 10086
imp 10087 89
imp 108 10088
imp 1845 10089
all 10090
all 10091
spec 157 220 2897
spec 10092 220 10093
spec 10082 6 10094
spec 10071 1 10095
mp 8855 10096 8893
mp 204 10097 2897
mp 10034 10065 10098
mp 10002 10028 10099
= 232 232
spec 9996 17 2897
mp 10101 10102 9760
intro 10103
mp 9998 10100 10104
mp 9877 9993 10105
mp 9833 9871 10106
= 232 229
= 9646 1
imp 10109 9846
spec 110 232 2897
spec 10110 229 10111
= 1 9624
refl 229
law 10114
subst 10113 229 222 2897 10115
subst 10109 222 229 10116 2897
mp 10108 10112 10117
mp 9829 10107 10118
mp 9823 9824 10119
intro 10120
imp 196 89
spec 218 1 2897
spec 217 5 10123
mp 10122 10124 2897
mp 204 10121 10125
intro 10126
dne 10127
intro 10128
intro 10129
intro 10130
gen 10131
gen 10132
gen 10133
gen 10134
gen 10135
gen 10136
mp 242 9817 10137
intro 10138
imp 4154 89
spec 207 1 2897
spec 206 5 10141
imp 121 89
imp 10143 9633
spec 198 5 2897
spec 10144 1 10145
mp 192 10146 2897
mp 196 10142 10147
subst 4154 1 5 2897 4174
mp 104 8363 10149
mp 108 2897 10150
intro 10151
mp 10140 10148 10152
intro 10153
gen 10154
gen 10155
mp 219 10139 10156
intro 10157
= 383 17
imp 10159 89
all 10160
imp 10161 89
imp 108 1441
imp 10162 10163
spec 2955 1 2956
spec 10164 5 10165
spec 7372 1 7373
mp 108 10167 2897
mp 200 10168 2897
mp 204 10166 10169
mp 196 10170 2897
mp 8314 8315 10171
intro 10172
dne 10173
intro 10174
intro 10175
gen 10176
gen 10177
mp 212 10158 10178
intro 10179
spec 190 1 2897
mp 184 10181 2897
spec 948 1 2897
+ 220 5
= 10184 1
= 1 133
refl 135
law 10187
subst 10186 135 17 2897 10188
subst 5890 17 135 10189 5898
= 10184 128
subst 4316 5 185 2897 4324
+ 51 5278
+ 112 185
+ 127 6
= 1 10195
= 10195 1
+ 127 4676
= 10198 1
+ 51 5327
= 10200 412
spec 4690 1 4691
refl 5307
law 10203
subst 10201 113 5278 10202 10204
+ 127 412
+ 51 128
= 10206 10207
+ 222 8
+ 5 4048
= 10209 10210
all 10211
spec 34 112 2897
spec 10212 51 10213
spec 10208 1 10214
subst 10199 5307 10193 10205 10215
= 10195 128
refl 10194
law 10218
subst 10217 185 412 8074 10219
subst 10197 5306 10193 10216 10220
subst 10196 10194 10193 10221 10219
+ 4652 1
+ 4654 5
= 10224 1
+ 4654 1
= 10226 10207
+ 4676 1
+ 51 8
= 10228 10229
all 10230
spec 23 51 2897
spec 10231 112 10232
spec 10227 1 10233
subst 10225 5307 10193 10205 10234
= 10184 13
refl 383
law 10237
subst 10236 243 4652 4712 10238
subst 10185 10223 10193 10235 10239
subst 10185 10193 10194 10222 10240
subst 10191 185 5 10192 10241
subst 10185 135 17 10190 10242
mp 10159 10183 10243
intro 10244
mp 950 2897 10245
intro 10246
gen 10247
mp 188 10182 10248
intro 10249
dne 10250
mp 10162 2897 10251
intro 10252
= 112 113
subst 4154 1 0 2897 4174
subst 10254 0 1 10255 4973
subst 9328 25 5 2897 10256
mp 37 2897 10257
intro 10258
dne 10259
mp 10162 2897 10260
intro 10261
mp 184 10253 10262
intro 10263
dne 10264
mp 10162 2897 10265
intro 10266
gen 10267
mp 107 2897 10268
intro 10269
dne 10270
intro 10271
intro 10272
gen 10273
gen 10274
mp 208 10180 10275
intro 10276
imp 204 89
= 8 168
imp 10279 89
all 10280
imp 10281 89
imp 10278 10282
all 10283
imp 198 10284
all 10285
imp 97 89
= 8 0
imp 10288 89
all 10289
imp 10290 89
imp 10287 10291
all 10292
ind 198
mp 97 2897 9309
intro 10295
dne 10296
intro 10297
gen 10298
mp 10293 10294 10299
= 25 243
imp 10301 89
all 10302
imp 10303 89
= 8 220
imp 10305 89
all 10306
imp 10307 89
spec 175 1 2897
spec 174 17 10309
= 128 5
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
= 8 127
imp 10316 89
all 10317
imp 10318 89
imp 10315 10319
spec 10320 1 2897
= 221 6
imp 10322 89
all 10323
imp 10324 89
imp 10314 10325
spec 175 17 2897
spec 10326 1 10327
mp 121 10328 2897
subst 2952 185 5 10192 10329
mp 10162 2897 10330
intro 10331
mp 10143 10321 10332
mp 9633 10310 10333
subst 10308 185 5 10192 10334
mp 10304 2897 10335
intro 10336
gen 10337
mp 188 10182 10338
intro 10339
dne 10340
mp 10282 2897 10341
intro 10342
= 8 243
imp 10344 89
all 10345
imp 10346 89
spec 97 6 2897
subst 10347 0 1 10255 10348
mp 10282 2897 10349
intro 10350
mp 184 10343 10351
intro 10352
dne 10353
intro 10354
gen 10355
intro 10356
gen 10357
mp 10286 10300 10358
mp 199 10277 10359
intro 10360
= 185 0
imp 10362 89
= 6 185
imp 10364 89
all 10365
imp 10366 89
imp 10363 10367
imp 190 10368
all 10369
= 0 0
imp 10371 89
= 0 185
imp 10373 89
all 10374
imp 10375 89
imp 10372 10376
ind 190
refl 0
law 10379
mp 10371 2897 10380
intro 10381
dne 10382
intro 10383
mp 10377 10378 10384
= 185 185
spec 10365 1 2897
refl 185
law 10388
mp 10386 10387 10389
intro 10390
intro 10391
intro 10392
gen 10393
mp 10370 10385 10394
mp 191 10361 10395
intro 10396
nz 1
law 10398
+ 5 185
= 10400 8016
+ 1 6
= 10402 8062
= 6 0
imp 10403 10404
+ 1 168
= 10406 13
= 168 5
imp 10407 10408
all 10409
spec 46 185 2897
spec 10410 0 10411
spec 10405 5 10412
+ 17 6
= 10414 1
+ 168 5
= 10416 1
= 1 4967
refl 8016
law 10419
subst 10418 8016 5 8020 10420
subst 10417 5 8016 10421 2897
+ 51 13
= 1 10416
+ 5249 5
= 10425 1
+ 51 18
= 10427 412
spec 8012 1 8013
refl 10229
law 10430
subst 10428 8 13 10429 10431
+ 5249 1
+ 51 25
= 10433 10434
spec 10231 5 10232
spec 10435 1 10436
subst 10426 10229 10423 10432 10437
= 10416 13
refl 7
law 10440
subst 10439 6 4676 8030 10441
subst 10417 10228 10423 10438 10442
subst 10424 7 10423 10443 10441
+ 5 412
+ 17 4676
= 10446 1
+ 17 412
= 10448 10434
+ 112 8
+ 5 113
= 10450 10451
all 10452
spec 34 5 2897
spec 10453 51 10454
spec 10449 1 10455
subst 10447 10229 10423 10432 10456
= 10414 25
refl 10400
law 10459
subst 10458 185 412 8074 10460
subst 10415 10445 10423 10457 10461
subst 10415 10423 7 10444 10462
subst 10415 7 8016 10422 10463
mp 10401 10413 10464
mp 10362 10399 10465
mp 89 2897 10466
intro 10467
gen 10468
mp 179 2897 10469
intro 10470
dne 10471
intro 10472
gen 10473
mp 182 10397 10474
intro 10475
spec 8042 1 2897
+ 243 5
= 10478 185
= 1 135
refl 25
law 10481
subst 10480 25 5 2897 10482
subst 4316 5 25 10483 4324
= 10478 1
+ 51 42
s 25
s 135
= 1 10488
= 10488 1
+ 42 51
+ 5 112
+ 10492 51
= 10493 1
+ 1 5249
= 10445 10229
spec 34 1 2897
spec 33 51 10497
spec 10496 17 10498
+ 1 5277
+ 5 4688
= 10501 8
refl 10500
law 10503
subst 10502 5277 5249 5281 10504
+ 10492 1
= 10506 10451
spec 23 1 2897
spec 22 17 10508
spec 10507 51 10509
subst 10494 10500 10495 10505 10510
subst 10494 10495 10486 10499 10511
s 42
= 1 10493
+ 42 0
s 10515
+ 10492 0
s 10517
= 10518 185
add0 42
law 10520
refl 10516
law 10522
subst 10519 10515 42 10521 10523
addS 42 0
law 10525
subst 10494 10516 10513 10524 10526
refl 10491
law 10528
subst 10514 10491 10513 10527 10529
= 10488 185
spec 5279 1 5280
refl 10487
law 10533
subst 10531 25 42 10532 10534
subst 10490 10513 10491 10530 10535
subst 10490 10491 10486 10512 10536
subst 10489 10487 10486 10537 10534
+ 4652 5
= 10539 1
+ 51 135
= 10541 412
refl 10434
law 10543
subst 10542 25 42 10532 10544
= 10223 5307
spec 10231 17 10232
spec 10546 1 10547
subst 10540 10434 10486 10545 10548
= 10478 13
refl 169
law 10551
subst 10550 168 5249 5295 10552
subst 10485 10433 10486 10549 10553
subst 10485 10486 10487 10538 10554
subst 10479 25 5 10484 10555
mp 170 10477 10556
intro 10557
mp 8044 2897 10558
intro 10559
gen 10560
mp 107 2897 10561
intro 10562
dne 10563
intro 10564
gen 10565
gen 10566
mp 176 10476 10567
intro 10568
spec 130 1 2897
+ 113 5
= 10571 18
= 5328 113
= 5327 112
imp 10573 10574
+ 222 17
+ 10576 1
= 10577 8
= 10576 5
imp 10578 10579
all 10580
spec 40 113 2897
spec 10581 17 10582
spec 10575 5 10583
+ 5327 17
= 10585 1
+ 1 10492
+ 133 5
= 1 10588
= 10588 1
+ 5244 5
= 10591 1
+ 5 5278
spec 10453 1 10454
spec 32 112 10594
+ 17 5327
= 10596 25
refl 10451
law 10598
subst 10597 113 5278 10202 10599
+ 5244 1
+ 17 128
= 10601 10602
= 159 10450
all 10604
spec 23 5 2897
spec 10605 112 10606
spec 10603 1 10607
subst 10592 10451 10593 10600 10608
subst 10592 10593 10587 10595 10609
= 10588 13
spec 4690 5 4691
refl 159
law 10613
subst 10611 135 10492 10612 10614
subst 10590 10506 10587 10610 10615
subst 10589 159 10587 10616 10614
+ 5278 5
+ 5 127
+ 10619 17
= 10620 1
+ 1 135
+ 5 133
= 10623 8
refl 10622
law 10625
subst 10624 135 10492 10612 10626
+ 10619 1
= 10628 5310
spec 22 112 10508
spec 10629 5 10630
subst 10621 10622 10587 10627 10631
= 10585 42
refl 10571
law 10634
subst 10633 113 5278 10202 10635
subst 10586 10618 10587 10632 10636
subst 10586 10587 159 10617 10637
subst 10586 159 18 2897 10638
mp 10572 10584 10639
mp 114 10570 10640
intro 10641
mp 132 2897 10642
intro 10643
gen 10644
mp 162 2897 10645
intro 10646
dne 10647
intro 10648
gen 10649
gen 10650
gen 10651
mp 167 10569 10652
intro 10653
= 4593 146
imp 10655 89
all 10656
imp 10657 89
= 4605 907
imp 10659 89
all 10660
imp 10661 89
+ 4503 4113
+ 907 10663
= 10664 146
spec 10660 10663 2897
+ 4508 64
+ 4455 10667
= 10668 545
+ 222 5
+ 359 17
= 1 10671
refl 10670
law 10673
subst 10672 10670 127 2897 10674
subst 9589 127 10670 10675 9591
* 10671 5
+ 4508 10677
+ 4455 10678
* 10671 1
= 10679 10680
= 1 5327
refl 113
law 10683
subst 10682 113 17 2897 10684
subst 5890 17 113 10685 5898
= 10679 1
+ 4503 781
+ 4302 10688
+ 64 10689
* 10670 113
* 10671 5327
= 1 10692
= 10692 1
+ 5 222
* 10695 5278
+ 17 359
* 10697 10619
= 10698 1
+ 64 4503
+ 4302 781
+ 10700 10701
+ 6378 4508
+ 360 6784
+ 10703 10704
= 10705 1
+ 4503 10701
+ 64 10707
+ 4508 10704
+ 6378 10709
+ 6378 1
= 10710 10711
+ 4508 8415
+ 360 4509
= 10713 10714
+ 781 8
+ 781 1
+ 5 10717
= 10716 10718
all 10719
spec 34 4503 2897
spec 10720 4302 10721
spec 10715 781 10722
refl 10708
law 10724
subst 10712 10707 10689 10723 10725
+ 10703 1
+ 6378 4509
= 10727 10728
+ 4033 5
+ 10730 1
+ 4033 8
= 10731 10732
all 10733
spec 23 64 2897
spec 10734 4503 10735
spec 10729 10701 10736
subst 10706 10708 10690 10726 10737
* 5 5278
* 222 5278
+ 10739 10740
* 17 10619
* 359 10619
+ 10742 10743
= 10744 1
+ 10700 10740
+ 10703 10743
= 10747 10727
= 10743 1
* 222 1
+ 10750 907
* 359 5
+ 10752 4455
= 10753 1
+ 4302 907
+ 360 4455
= 10756 8415
= 6447 5023
spec 66 222 2897
spec 10758 112 10759
refl 10755
law 10761
subst 10757 907 781 10760 10762
+ 1 4455
= 10753 10764
spec 10758 1 10759
refl 10751
law 10767
subst 10765 10750 4302 10766 10768
subst 10754 10755 10701 10763 10769
* 359 8
+ 10752 6447
= 10771 10772
* 446 8
+ 6449 6387
= 10774 10775
all 10776
spec 74 222 2897
spec 10777 1 10778
spec 10773 112 10779
subst 10749 10751 10701 10770 10780
refl 10746
law 10782
subst 10748 10740 10701 10781 10783
+ 1 10743
= 10744 10785
= 10742 1
+ 59 4503
+ 69 4508
= 10789 4510
refl 10788
law 10791
subst 10790 59 64 6398 10792
* 112 8
+ 148 5163
= 10794 10795
all 10796
spec 74 5 2897
spec 10797 1 10798
spec 72 112 10799
subst 10787 10788 10700 10793 10800
refl 10741
law 10802
subst 10786 10739 10700 10801 10803
subst 10745 10746 10702 10784 10804
* 10697 1
+ 70 6447
= 10806 10807
* 135 1
+ 5163 59
= 10809 10810
all 10811
spec 80 5 2897
spec 10812 222 10813
spec 10808 5278 10814
subst 10699 10741 10702 10805 10815
subst 10699 10702 10690 10738 10816
* 10695 113
* 10697 5327
= 10819 10806
refl 10818
law 10821
subst 10820 113 5278 10202 10822
* 1 5327
= 10692 10824
+ 1 359
= 5267 10826
spec 15 222 2897
spec 10827 5 10828
refl 10691
law 10830
subst 10825 10670 10695 10829 10831
subst 10694 10818 10696 10823 10832
subst 10694 10696 10690 10817 10833
subst 10693 10691 10690 10834 10831
+ 4302 4503
+ 64 10836
+ 781 10837
+ 360 4508
+ 6378 10839
+ 6784 10840
= 10841 1
+ 781 10836
+ 64 10843
+ 6784 10839
+ 6378 10845
= 10846 10711
= 10845 1
+ 781 4503
+ 4302 10849
+ 6784 4508
+ 360 10851
= 10852 8415
+ 6784 1
+ 1 6784
= 10854 10855
spec 15 781 2897
spec 10856 4503 10857
refl 10850
law 10859
subst 10853 10849 10688 10858 10860
+ 6784 8415
+ 360 10854
= 10862 10863
+ 6811 8
+ 6811 1
+ 5 10866
= 10865 10867
all 10868
spec 34 781 2897
spec 10869 4302 10870
spec 10864 4503 10871
subst 10848 10850 10689 10861 10872
refl 10844
law 10874
subst 10847 10843 10689 10873 10875
+ 6784 10711
+ 6378 10854
= 10877 10878
spec 10869 64 10870
spec 10879 10836 10880
subst 10842 10844 10690 10876 10881
* 10670 1
+ 4503 10883
+ 781 10884
+ 6784 10678
= 10886 10854
= 10678 1
+ 64 4302
+ 4503 10889
+ 6378 360
+ 4508 10891
= 10892 1
+ 4503 4302
+ 64 10894
+ 4508 360
+ 6378 10896
= 10897 10711
spec 4511 4302 4512
refl 10895
law 10900
subst 10898 10894 10836 10899 10901
+ 4508 10711
= 10903 10728
spec 10720 64 10721
spec 10904 4302 10905
subst 10893 10895 10837 10902 10906
= 10678 4509
= 10677 1
* 10695 1
* 10697 5
= 10911 1
+ 59 10750
+ 69 10752
= 10914 1
+ 64 10750
+ 6378 10752
= 10917 10711
refl 10916
law 10919
subst 10918 10750 4302 10766 10920
+ 1 10752
= 10914 10922
refl 10913
law 10924
subst 10923 59 64 6398 10925
subst 10915 10916 10889 10921 10926
spec 10808 1 10814
subst 10912 10913 10889 10927 10928
= 10677 64
refl 10883
law 10931
subst 10930 10670 10695 10829 10932
subst 10909 10910 10889 10929 10933
refl 10884
law 10935
subst 10908 10883 10889 10934 10936
subst 10888 10890 10837 10907 10937
refl 10885
law 10939
subst 10887 10884 10837 10938 10940
+ 1 10678
= 10679 10942
+ 907 10884
refl 10944
law 10945
subst 10943 907 781 10760 10946
subst 10687 10885 10838 10941 10947
subst 10687 10838 10690 10882 10948
subst 10687 10690 10691 10835 10949
subst 10681 113 17 10686 10950
subst 10669 10670 127 10676 10951
mp 10665 10666 10952
intro 10953
mp 10662 2897 10954
intro 10955
gen 10956
mp 116 2897 10957
intro 10958
dne 10959
mp 10658 2897 10960
intro 10961
gen 10962
mp 131 2897 10963
intro 10964
dne 10965
intro 10966
intro 10967
gen 10968
gen 10969
gen 10970
gen 10971
mp 158 10654 10972
intro 10973
+ 5241 1
= 10975 133
imp 10976 89
all 10977
imp 10978 89
+ 910 1
= 10980 5241
imp 10981 89
all 10982
imp 10983 89
+ 5241 8
= 10985 133
spec 10982 8 2897
+ 910 18
= 10988 5278
+ 10671 1
= 10988 10990
= 10988 1
+ 5 5302
+ 1 10993
+ 10670 113
+ 10671 5327
= 1 10996
= 10996 1
+ 10695 5278
+ 10697 10619
= 11000 1
+ 1 5302
+ 5 11002
spec 32 5302 10594
+ 222 5278
+ 5 11005
+ 359 10619
+ 17 11007
= 11008 25
= 11007 1
+ 1 5241
+ 5 910
= 11012 8
spec 10827 112 10828
refl 11011
law 11015
subst 11013 5241 5302 11014 11016
+ 446 8
+ 5 8450
= 11018 11019
all 11020
spec 34 222 2897
spec 11021 1 11022
spec 5269 112 11023
subst 11010 11011 11002 11017 11024
refl 11006
law 11026
subst 11009 11005 11002 11025 11027
+ 10697 1
+ 17 5267
= 11029 11030
spec 10605 222 10606
spec 11031 5278 11032
subst 11001 11006 11003 11028 11033
subst 11001 11003 10994 11004 11034
+ 10695 113
+ 10697 5327
= 11037 11029
refl 11036
law 11039
subst 11038 113 5278 10202 11040
+ 1 5327
= 10996 11042
refl 10995
law 11044
subst 11043 10670 10695 10829 11045
subst 10998 11036 10999 11041 11046
subst 10998 10999 10994 11035 11047
subst 10997 10995 10994 11048 11045
+ 5302 13
+ 127 359
+ 5 17
+ 11051 11052
= 11053 1
+ 1 10695
+ 112 11055
+ 5 10697
+ 127 11057
= 11058 1
+ 112 10695
+ 1 11060
+ 127 10697
+ 5 11062
= 11063 8
+ 127 25
= 11065 10602
spec 10212 5 10213
spec 11066 222 11067
refl 11061
law 11069
subst 11064 11060 10993 11068 11070
spec 10212 1 10213
spec 5311 10695 11072
subst 11059 11061 10994 11071 11073
+ 222 13
+ 112 11075
+ 359 11052
+ 127 11077
= 11078 128
= 11077 1
+ 1 10670
+ 5 10671
= 11082 8
refl 11081
law 11084
subst 11083 10670 10695 10829 11085
spec 5269 5 11023
subst 11080 11081 11055 11086 11087
refl 11076
law 11089
subst 11079 11075 11055 11088 11090
+ 11051 1
+ 127 5267
= 11092 11093
+ 10670 1
= 11095 10209
all 11096
spec 23 112 2897
spec 11097 222 11098
spec 11094 13 11099
subst 11054 11076 11056 11091 11100
subst 11054 11056 10994 11074 11101
+ 5302 8
+ 11051 18
= 11104 11092
refl 11103
law 11106
subst 11105 8 13 10429 11107
+ 1 18
= 10988 11109
refl 10985
law 11111
subst 11110 5241 5302 11014 11112
subst 10992 11103 11050 11108 11113
subst 10992 11050 10994 11102 11114
subst 10992 10994 10995 11049 11115
subst 10991 113 17 10686 11116
subst 10989 10670 127 10676 11117
mp 10986 10987 11118
intro 11119
mp 10984 2897 11120
intro 11121
gen 11122
mp 116 2897 11123
intro 11124
dne 11125
mp 10979 2897 11126
intro 11127
gen 11128
mp 131 2897 11129
intro 11130
dne 11131
intro 11132
intro 11133
gen 11134
gen 11135
gen 11136
gen 11137
mp 145 10974 11138
intro 11139
= 5309 17
spec 8467 8 2897
+ 222 18
= 11143 1
= 11143 13
= 1 10576
refl 5327
law 11147
subst 11146 5327 112 2897 11148
subst 6362 112 5327 11149 6364
+ 1 10619
+ 10576 5
= 1 11152
= 11152 1
+ 17 222
+ 11155 5
= 11156 1
+ 5 4689
spec 32 127 10594
+ 17 10670
= 11160 25
spec 5257 1 5258
refl 5310
law 11163
subst 11161 128 4689 11162 11164
+ 11155 1
+ 17 4048
= 11166 11167
spec 10605 127 10606
spec 11168 1 11169
subst 11157 5310 11158 11165 11170
subst 11157 11158 11151 11159 11171
= 11152 13
spec 5257 5 5258
refl 5328
law 11175
subst 11173 5327 10619 11174 11176
subst 11154 10628 11151 11172 11177
subst 11153 5328 11151 11178 11176
+ 127 13
+ 222 11052
= 11181 1
+ 5 10576
= 11183 8
refl 11042
law 11185
subst 11184 5327 10619 11174 11186
spec 5270 1 5271
spec 10211 5 11188
subst 11182 11042 11151 11187 11189
= 11143 4048
refl 5309
law 11192
subst 11191 8 13 10429 11193
subst 11144 11180 11151 11190 11194
subst 11144 11151 5328 11179 11195
subst 11145 5327 112 11150 11196
subst 11144 113 17 10686 11197
mp 11141 11142 11198
intro 11199
mp 8469 2897 11200
intro 11201
gen 11202
mp 116 2897 11203
intro 11204
dne 11205
mp 7965 2897 11206
intro 11207
gen 11208
mp 116 2897 11209
intro 11210
dne 11211
intro 11212
intro 11213
gen 11214
gen 11215
gen 11216
mp 126 11140 11217
intro 11218
= 8016 1
spec 106 0 2897
= 4967 1
subst 11222 5 1 2897 8020
mp 11220 11221 11223
intro 11224
intro 11225
gen 11226
gen 11227
mp 111 11219 11228
intro 11229
= 3227 185
spec 100 51 2897
= 1 6
subst 11233 185 412 8074 10389
subst 8061 412 185 11234 8057
mp 11231 11232 11235
intro 11236
gen 11237
mp 103 11230 11238
intro 11239
spec 95 1 2897
spec 3 1 2897
mp 3 11241 11242
intro 11243
gen 11244
mp 98 11240 11245
intro 11246
= 8062 1
spec 90 0 2897
mp 11248 11249 8066
intro 11250
gen 11251
mp 93 11247 11252
intro 11253
* 69 185
* 5 185
* 17 11256
= 11255 11257
imp 84 11258
all 11259
* 59 0
* 1 0
* 5 11262
= 11261 11263
ind 84
* 69 0
= 11266 1
= 0 1
* 5 0
* 17 0
= 11270 70
= 1 11269
mul0 1
law 11273
refl 11262
law 11275
subst 11272 11262 0 11274 11276
refl 11269
law 11278
subst 11271 0 11262 11277 11279
= 1 11270
mul0 5
law 11282
subst 11281 11269 0 11283 11279
subst 11268 11269 11263 11280 11284
mul0 59
law 11286
subst 11267 0 11263 11285 11287
mp 11264 11265 11288
* 3654 6
= 11290 1
+ 82 69
* 3654 5
+ 11293 3654
= 11294 1
+ 83 69
* 112 69
+ 11297 3654
= 11298 1
+ 59 5
* 17 11300
+ 69 17
* 112 11302
= 11303 5163
* 17 6
= 1 11305
mulS 5 1
law 11307
refl 11256
law 11309
subst 11306 11256 11300 11308 11310
refl 11301
law 11312
subst 11304 11300 11256 11311 11313
= 1 11303
+ 69 1
* 112 11316
+ 11297 5163
= 11317 11318
* 127 8
+ 4053 4113
= 11320 11321
all 11322
spec 74 17 2897
spec 11323 59 11324
spec 11319 5 11325
subst 11315 11301 11296 11326 11313
subst 11299 11301 11257 11314 11327
+ 1 3654
= 11294 11329
refl 11292
law 11331
subst 11330 82 83 2897 11332
subst 11295 11296 11257 11328 11333
mulS 69 1
law 11335
subst 11291 11292 11257 11334 11336
intro 11337
gen 11338
mp 11260 11289 11339
gen 11340
gen 11341
mp 87 11254 11342
intro 11343
+ 112 17
* 11345 5
= 11346 1
* 1 18
* 5 11345
= 11349 1
+ 4685 64
+ 4503 6378
= 11352 1
+ 70 64
+ 148 6378
+ 148 1
= 11355 11356
spec 66 1 2897
spec 65 5 11358
refl 11354
law 11360
subst 11357 64 59 11359 11361
+ 1 6378
= 11352 11363
spec 65 17 11358
refl 11351
law 11366
subst 11364 4685 70 11365 11367
subst 11353 11354 77 11362 11368
* 5 113
+ 4503 59
= 11370 11371
spec 74 1 2897
spec 73 17 11373
spec 11372 5 11374
subst 11350 11351 77 11369 11375
* 11345 1
* 1 11345
= 11377 11378
spec 66 18 2897
spec 11379 1 11380
subst 11347 11348 77 11376 11381
gen 11382
gen 11383
gen 11384
mp 81 11344 11385
intro 11386
* 17 10400
* 17 185
+ 69 11389
= 11388 11390
imp 72 11391
all 11392
* 5 8062
+ 59 11269
= 11394 11395
ind 72
* 17 8016
= 11398 1
= 69 1
+ 59 0
+ 69 0
= 11402 11316
refl 11401
law 11404
subst 11403 0 11269 11284 11405
= 1 11402
add0 59
law 11408
subst 11407 11401 59 11409 11405
subst 11400 11401 11395 11406 11410
= 11398 70
refl 11394
law 11413
subst 11412 8062 1 8066 11414
subst 11399 59 11395 11411 11415
mp 11396 11397 11416
* 112 10414
= 11418 1
* 17 9
s 18
* 112 11421
= 11422 1
+ 68 17
* 112 18
+ 11425 112
= 11426 1
+ 71 17
+ 3654 148
+ 11429 112
= 11430 1
+ 70 17
+ 69 11432
+ 148 112
+ 3654 11434
+ 3654 1
= 11435 11436
* 112 6
= 1 11438
mulS 17 1
law 11440
refl 11389
law 11442
subst 11439 11389 11432 11441 11443
refl 11433
law 11445
subst 11437 11432 11389 11444 11446
+ 11429 1
+ 3654 11356
= 11448 11449
+ 833 5
+ 11451 1
+ 833 8
= 11452 11453
all 11454
spec 23 69 2897
spec 11455 70 11456
spec 11450 17 11457
subst 11431 11433 11390 11447 11458
= 11426 5278
refl 11424
law 11461
subst 11460 68 71 2897 11462
subst 11427 11428 11390 11459 11463
mulS 17 8
law 11465
subst 11423 11424 11390 11464 11466
= 11418 5163
addS 5 1
law 11469
refl 11388
law 11471
subst 11468 10400 9 11470 11472
subst 11419 11420 11390 11467 11473
intro 11474
gen 11475
mp 11393 11417 11476
gen 11477
gen 11478
mp 75 11387 11479
intro 11480
= 11256 8970
imp 65 11482
all 11483
= 11262 48
ind 65
= 11269 1
* 0 5
= 1 11488
spec 49 1 2897
refl 48
law 11491
subst 11489 48 0 11490 11492
subst 11487 0 48 11493 11274
mp 11485 11486 11494
= 11305 1
= 11302 1
+ 64 5
* 6 17
= 1 11499
spec 62 1 2897
spec 61 5 11501
refl 8970
law 11503
subst 11500 8970 11498 11502 11504
= 11302 42
refl 11300
law 11507
subst 11506 59 64 2897 11508
subst 11497 11498 8970 11505 11509
subst 11496 11300 8970 11510 11308
intro 11511
gen 11512
mp 11484 11495 11513
gen 11514
mp 67 11481 11515
intro 11516
* 6 185
+ 11256 185
= 11518 11519
imp 61 11520
all 11521
+ 11262 0
= 9115 11523
ind 61
= 9119 1
+ 11269 0
= 1 11527
add0 11262
law 11529
refl 11523
law 11531
subst 11528 11523 11262 11530 11532
subst 11268 11262 11523 11533 11277
subst 11526 0 11523 11534 9123
mp 11524 11525 11535
* 168 6
= 11537 1
* 168 5
+ 11539 168
= 11540 1
+ 60 6
+ 69 5
+ 11543 168
= 11544 1
+ 60 5
s 11546
+ 11543 17
s 11548
= 11549 1
+ 11300 1
s 11551
+ 11302 5
s 11553
= 11554 1
+ 11300 185
+ 11302 6
= 11557 10402
refl 11556
law 11559
subst 11558 11300 11256 11311 11560
= 1 11557
addS 11300 1
law 11563
subst 11562 11556 11552 11564 11560
subst 11555 11556 11519 11561 11565
= 11549 185
+ 11543 1
+ 11316 5
= 11568 11569
+ 3654 5
+ 11571 1
+ 11436 5
= 11572 11573
all 11574
spec 29 59 2897
spec 11575 1 11576
spec 11570 5 11577
refl 11547
law 11579
subst 11567 11546 11551 11578 11580
subst 11550 11552 11519 11566 11581
addS 60 5
law 11583
subst 11545 11547 11519 11582 11584
= 11540 10406
subst 11586 58 60 2897 9260
subst 11541 11542 11519 11585 11587
mulS 6 1
law 11589
subst 11538 9258 11519 11588 11590
intro 11591
gen 11592
mp 11522 11536 11593
gen 11594
mp 63 11517 11595
intro 11596
* 51 185
= 11598 185
imp 56 11599
all 11600
* 51 0
= 11602 0
ind 56
mul0 51
law 11605
mp 11603 11604 11606
* 51 6
= 11608 1
+ 55 51
+ 340 51
= 11611 1
+ 55 0
s 11613
+ 340 0
s 11615
= 11616 1
s 55
= 341 185
refl 11618
law 11620
subst 11619 55 1 2897 11621
= 11616 185
add0 55
law 11624
refl 11614
law 11626
subst 11623 11613 55 11625 11627
subst 11617 11618 185 11622 11628
addS 55 0
law 11630
subst 11612 11614 185 11629 11631
mulS 51 1
law 11633
subst 11609 11610 185 11632 11634
intro 11635
gen 11636
mp 11601 11607 11637
mp 57 11597 11638
intro 11639
* 5 51
= 11641 1
+ 11262 1
+ 11269 5
= 11644 1
= 11644 13
refl 11643
law 11647
subst 11646 11262 0 11274 11648
subst 11645 2 1 11242 11649
mulS 1 0
law 11651
subst 11642 11643 1 11650 11652
gen 11653
mp 54 11640 11654
intro 11655
* 0 185
= 11657 0
imp 49 11658
all 11659
* 0 0
= 11661 0
ind 49
mul0 0
law 11664
mp 11662 11663 11665
* 0 6
= 11667 1
+ 48 0
+ 11488 0
= 11670 1
add0 48
law 11672
subst 11671 48 0 2897 11673
mulS 0 1
law 11675
subst 11668 11669 0 11674 11676
intro 11677
gen 11678
mp 11660 11666 11679
mp 50 11656 11680
intro 11681
= 113 25
imp 11683 5886
= 128 8
= 127 5
imp 11685 11686
all 11687
spec 40 17 2897
spec 11688 5 11689
spec 11684 1 11690
= 135 1
= 10492 1
spec 14 5 8056
subst 11693 13 8 11694 2897
subst 11692 42 8 11695 10532
mp 36 11691 11696
intro 11697
gen 11698
gen 11699
gen 11700
mp 47 11682 11701
intro 11702
+ 17 185
= 11704 10400
imp 11705 37
imp 38 11706
all 11707
= 8016 8062
imp 11709 104
ind 38
subst 11222 8062 1 8066 2897
subst 5651 8016 1 11712 10421
intro 11713
mp 11710 11711 11714
= 10487 9
inj 25 8
law 11717
+ 112 6
= 11719 1
subst 11720 10400 9 11470 2897
= 1 11719
addS 17 1
law 11723
refl 11704
law 11725
subst 11722 11704 10487 11724 11726
subst 10490 11704 9 11721 11727
mp 11716 11718 11728
mp 36 2897 11729
intro 11730
intro 11731
gen 11732
mp 11708 11715 11733
gen 11734
gen 11735
mp 41 11703 11736
intro 11737
+ 112 18
= 11739 1
+ 11345 5
= 11741 1
+ 11052 1
+ 17 112
+ 11744 1
+ 17 113
= 11745 11746
spec 10605 17 10606
spec 11747 1 11748
= 11741 13
spec 5279 5 5280
refl 19
law 11752
subst 11750 18 11052 11751 11753
subst 11742 11743 31 11749 11754
= 1 11741
+ 11345 1
+ 112 25
= 11757 11758
spec 5330 5 5331
spec 11759 1 11760
subst 11756 19 20 11761 11753
subst 11740 19 31 11755 11762
gen 11763
gen 11764
gen 11765
mp 35 11738 11766
intro 11767
+ 17 13
+ 135 17
= 1 11770
spec 5330 1 5331
spec 10604 5 11772
refl 26
law 11774
subst 11771 26 11769 11773 11775
= 11739 113
refl 20
law 11778
subst 11777 8 13 10429 11779
subst 11740 11769 26 11776 11780
subst 11742 20 26 11781 11761
gen 11782
gen 11783
gen 11784
mp 30 11768 11785
intro 11786
+ 18 185
+ 17 10400
= 11788 11789
imp 21 11790
all 11791
+ 8 0
+ 5 8062
= 11793 11794
ind 21
+ 18 0
= 11797 1
= 18 25
= 1 8016
refl 8062
law 11801
subst 11800 8062 1 8066 11802
refl 8
law 11804
subst 11799 1 8062 11803 11805
add0 8
law 11807
subst 11798 8 11794 11806 11808
mp 11795 11796 11809
+ 11345 6
= 11811 1
s 19
s 11741
= 11814 1
s 20
s 11739
= 11817 1
+ 17 9
+ 112 11421
= 11820 113
= 1 10414
subst 11822 10400 9 11470 10460
refl 11819
law 11824
subst 11821 9 10400 11823 11825
= 1 11820
addS 17 8
law 11828
subst 11827 11819 11816 11829 11825
subst 11818 11819 11789 11826 11830
= 11814 185
refl 11813
law 11833
subst 11832 19 20 2897 11834
subst 11815 11816 11789 11831 11835
addS 18 1
law 11837
subst 11812 11813 11789 11836 11838
intro 11839
gen 11840
mp 11792 11810 11841
gen 11842
gen 11843
mp 24 11787 11844
intro 11845
+ 185 5
= 10400 11847
imp 14 11848
all 11849
= 8062 2
ind 14
+ 0 5
= 1 11853
refl 2
law 11855
subst 11854 2 1 11242 11856
subst 11220 1 2 11857 8066
mp 11851 11852 11858
= 11421 1
s 13
+ 6 17
= 1 11862
spec 11 1 2897
spec 10 5 11864
refl 11847
law 11866
subst 11863 11847 11861 11865 11867
= 11421 185
refl 9
law 11870
subst 11869 8 13 2897 11871
subst 11860 11861 11847 11868 11872
subst 10415 9 11847 11873 11470
intro 11874
gen 11875
mp 11850 11859 11876
gen 11877
mp 16 11846 11878
intro 11879
+ 6 185
s 10400
= 11881 11882
imp 10 11883
all 11884
+ 185 0
= 11886 8063
ind 10
+ 6 0
= 11889 1
subst 10364 1 8062 11803 10389
add0 185
law 11892
subst 11890 185 8063 11891 11893
mp 11887 11888 11894
+ 168 6
= 11896 1
s 7
s 10416
= 11899 1
s 9
s 11421
= 11902 185
refl 11901
law 11904
subst 11903 9 10400 11823 11905
= 11899 185
refl 11898
law 11908
subst 11907 7 9 2897 11909
subst 11900 11901 11882 11906 11910
addS 6 1
law 11912
subst 11897 11898 11882 11911 11913
intro 11914
gen 11915
mp 11885 11895 11916
gen 11917
mp 12 11880 11918
intro 11919
+ 0 185
= 11921 185
imp 3 11922
all 11923
+ 0 0
= 11925 0
ind 3
add0 0
law 11928
mp 11926 11927 11929
+ 0 6
= 11931 1
s 2
s 11853
= 11934 185
refl 11933
law 11936
subst 11935 2 1 2897 11937
addS 0 1
law 11939
subst 11932 11933 185 11938 11940
intro 11941
gen 11942
mp 11924 11930 11943
mp 4 11920 11944"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → (((n2 + n4) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (n0 * n1)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (n0 * n1))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n9) → False)) → False)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → (((n2 + n4) = n3) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (n0 * n1)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (n0 * n1))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n7)) → (∃ n10 : Nat, (((Nat.succ n8) + n10) = n9))))))))))))))))))))) :=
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
