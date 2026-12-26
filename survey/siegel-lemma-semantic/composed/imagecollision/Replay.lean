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
v n2
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n3
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n1
s 22
+ 23 2
v n6
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
v n4
s 42
+ 43 2
v n10
= 44 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n8
* 43 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n9
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
* 43 25
s 71
= 70 72
imp 73 8
all 74
imp 75 8
v n7
* 2 72
+ 78 4
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 76 84
imp 85 8
s 43
* 87 25
s 88
= 24 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 22
= 77 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
v n11
= 51 103
imp 104 8
all 105
imp 106 8
* 45 22
+ 108 4
= 2 109
imp 110 8
imp 107 111
imp 112 8
imp 102 113
imp 86 114
imp 68 115
imp 49 116
all 117
all 118
all 119
all 120
imp 121 8
imp 41 122
imp 123 8
imp 124 8
imp 21 125
imp 126 8
= 70 52
imp 128 8
all 129
imp 130 8
* 69 25
s 132
= 24 133
imp 134 8
all 135
imp 136 8
* 2 133
+ 138 22
= 77 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 137 144
imp 145 8
= 24 59
imp 147 8
all 148
imp 149 8
imp 146 150
imp 131 151
all 152
all 153
imp 127 154
all 155
all 156
all 157
all 158
all 159
all 160
all 161
v n5
* 1 163
s 164
= 3 165
imp 166 8
all 167
imp 168 8
* 2 165
+ 170 0
= 25 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 169 176
imp 177 8
s 103
* 179 163
s 180
= 70 181
imp 182 8
all 183
imp 184 8
* 2 181
+ 186 4
= 25 187
imp 188 8
all 189
imp 190 8
imp 191 8
imp 185 192
imp 193 8
v n15
= 44 195
imp 196 8
all 197
imp 198 8
v n13
* 43 200
s 201
= 51 202
imp 203 8
all 204
imp 205 8
v n14
* 2 202
+ 208 12
= 207 209
imp 210 8
all 211
imp 212 8
imp 213 8
imp 206 214
imp 215 8
* 43 59
s 217
= 70 218
imp 219 8
all 220
imp 221 8
* 2 218
+ 223 4
= 45 224
imp 225 8
all 226
imp 227 8
imp 228 8
imp 222 229
imp 230 8
* 87 59
s 232
= 24 233
imp 234 8
all 235
imp 236 8
* 2 233
+ 238 22
= 45 239
imp 240 8
all 241
imp 242 8
imp 243 8
imp 237 244
imp 245 8
v n16
= 51 247
imp 248 8
all 249
imp 250 8
* 195 22
+ 252 4
= 2 253
imp 254 8
imp 251 255
imp 256 8
imp 246 257
imp 231 258
imp 216 259
imp 199 260
all 261
all 262
all 263
all 264
imp 265 8
imp 194 266
imp 267 8
imp 268 8
imp 178 269
imp 270 8
* 1 12
s 272
= 3 273
imp 274 8
all 275
imp 276 8
* 2 273
+ 278 0
= 42 279
imp 280 8
all 281
imp 282 8
imp 283 8
imp 277 284
imp 285 8
* 179 12
s 287
= 24 288
imp 289 8
all 290
imp 291 8
* 2 288
+ 293 22
= 42 294
imp 295 8
all 296
imp 297 8
imp 298 8
imp 292 299
imp 300 8
* 43 103
s 302
= 51 303
imp 304 8
all 305
imp 306 8
v n12
* 2 303
+ 309 12
= 308 310
imp 311 8
all 312
imp 313 8
imp 314 8
imp 307 315
imp 316 8
* 43 77
s 318
= 70 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 4
= 52 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
* 87 77
s 333
= 24 334
imp 335 8
all 336
imp 337 8
* 2 334
+ 339 22
= 52 340
imp 341 8
all 342
imp 343 8
imp 344 8
imp 338 345
imp 346 8
imp 347 257
imp 332 348
imp 317 349
imp 199 350
all 351
all 352
all 353
all 354
imp 355 8
imp 301 356
imp 357 8
imp 358 8
imp 286 359
imp 360 8
= 51 207
imp 362 8
all 363
imp 364 8
* 50 308
s 366
= 70 367
imp 368 8
all 369
imp 370 8
* 2 367
+ 372 4
= 200 373
imp 374 8
all 375
imp 376 8
imp 377 8
imp 371 378
imp 379 8
* 50 45
s 381
= 24 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 22
= 103 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
= 22 2
imp 395 396
imp 380 397
imp 365 398
all 399
all 400
all 401
imp 402 396
imp 361 403
imp 271 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
imp 396 402
imp 361 418
imp 271 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
+ 179 2
s 207
* 434 163
s 435
= 433 436
imp 437 8
all 438
imp 439 8
* 2 436
+ 441 103
= 25 442
imp 443 8
all 444
imp 445 8
imp 446 8
imp 440 447
imp 448 8
v n18
= 44 450
imp 451 8
all 452
imp 453 8
s 247
= 51 455
imp 456 8
all 457
imp 458 8
s 195
* 460 22
+ 461 4
= 2 462
imp 463 8
imp 459 464
imp 465 8
imp 246 466
imp 231 467
imp 317 468
imp 454 469
all 470
all 471
all 472
all 473
imp 474 8
imp 449 475
imp 476 8
imp 477 8
imp 178 478
imp 479 8
v n17
= 70 481
imp 482 8
all 483
imp 484 8
* 69 163
s 486
= 24 487
imp 488 8
all 489
imp 490 8
* 2 487
+ 492 22
= 25 493
imp 494 8
all 495
imp 496 8
imp 497 8
imp 491 498
imp 499 8
* 1 22
s 501
= 3 502
imp 503 8
all 504
imp 505 8
* 2 502
+ 507 0
= 4 508
imp 509 8
all 510
imp 511 8
imp 512 8
imp 506 513
imp 514 8
s 450
* 516 22
s 517
= 51 518
imp 519 8
all 520
imp 521 8
* 2 518
+ 523 12
= 4 524
imp 525 8
all 526
imp 527 8
imp 528 8
imp 522 529
imp 530 8
v n19
= 24 532
imp 533 8
all 534
imp 535 8
* 50 42
s 537
= 70 538
imp 539 8
all 540
imp 541 8
* 2 538
+ 543 4
= 163 544
imp 545 8
all 546
imp 547 8
imp 548 8
imp 542 549
imp 550 8
v n25
* 103 552
+ 553 77
s 554
v n29
* 555 556
s 557
= 44 558
imp 559 8
all 560
imp 561 8
v n30
* 2 558
+ 564 42
= 563 565
imp 566 8
all 567
imp 568 8
imp 569 8
imp 562 570
imp 571 8
v n27
* 555 573
s 574
= 51 575
imp 576 8
all 577
imp 578 8
v n28
* 2 575
+ 581 12
= 580 582
imp 583 8
all 584
imp 585 8
imp 586 8
imp 579 587
imp 588 8
s 77
* 590 450
s 591
= 70 592
imp 593 8
all 594
imp 595 8
* 2 592
+ 597 4
= 532 598
imp 599 8
all 600
imp 601 8
imp 602 8
imp 596 603
imp 604 8
+ 4 2
v n23
= 606 607
imp 608 8
all 609
imp 610 8
+ 22 2
v n22
= 612 613
imp 611 614
+ 607 2
= 616 4
imp 617 8
all 618
imp 619 8
= 2 0
imp 620 621
imp 622 8
imp 615 623
imp 624 8
* 12 22
* 4 2
+ 626 627
= 42 628
imp 629 8
imp 625 630
imp 631 8
imp 632 8
imp 605 633
imp 634 8
imp 635 8
imp 589 636
imp 637 8
imp 638 8
imp 572 639
imp 640 8
imp 641 8
all 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
imp 650 8
all 651
imp 652 8
+ 4 22
s 654
+ 655 2
s 50
* 657 42
s 658
= 656 659
imp 660 8
all 661
imp 662 8
* 2 659
+ 664 654
= 163 665
imp 666 8
all 667
imp 668 8
imp 669 8
imp 663 670
imp 671 8
imp 672 8
imp 653 673
imp 674 8
imp 675 8
imp 551 676
imp 677 8
imp 678 8
all 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 536 684
all 685
imp 686 8
imp 531 687
imp 688 8
imp 689 8
imp 515 690
imp 691 8
imp 692 8
all 693
imp 694 8
imp 695 8
all 696
imp 697 8
imp 500 698
imp 485 699
all 700
all 701
s 59
+ 703 2
s 461
= 704 705
imp 706 8
all 707
imp 708 8
* 2 705
+ 710 59
= 4 711
imp 712 8
all 713
imp 714 8
imp 715 8
imp 709 716
imp 717 8
= 44 532
imp 719 8
all 720
imp 721 8
= 51 319
imp 723 8
all 724
imp 725 8
+ 324 12
= 52 727
imp 728 8
all 729
imp 730 8
imp 731 8
imp 726 732
imp 733 8
* 43 163
s 735
= 70 736
imp 737 8
all 738
imp 739 8
* 2 736
+ 741 4
= 25 742
imp 743 8
all 744
imp 745 8
imp 746 8
imp 740 747
imp 748 8
* 87 163
s 750
= 24 751
imp 752 8
all 753
imp 754 8
* 2 751
+ 756 22
= 25 757
imp 758 8
all 759
imp 760 8
imp 761 8
imp 755 762
imp 763 8
* 450 481
* 765 247
s 766
= 51 767
imp 768 8
all 769
imp 770 8
* 481 247
* 772 195
s 773
* 774 22
+ 775 4
= 2 776
imp 777 8
imp 771 778
imp 779 8
imp 764 780
imp 749 781
imp 734 782
imp 722 783
all 784
all 785
all 786
all 787
imp 788 8
imp 718 789
imp 790 8
imp 791 8
imp 515 792
imp 793 8
imp 794 8
imp 702 795
imp 796 8
imp 797 8
imp 480 798
imp 799 8
imp 800 8
all 801
imp 802 8
imp 803 8
all 804
imp 805 8
imp 806 8
all 807
imp 808 8
imp 809 8
all 810
imp 811 8
imp 812 8
all 813
imp 814 8
imp 815 8
all 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
s 45
+ 825 2
= 826 436
imp 827 8
all 828
imp 829 8
+ 441 45
= 25 831
imp 832 8
all 833
imp 834 8
imp 835 8
imp 830 836
imp 837 8
imp 838 475
imp 839 8
imp 840 8
imp 178 841
imp 842 8
imp 843 798
imp 844 8
imp 845 8
all 846
imp 847 8
imp 848 8
all 849
imp 850 8
imp 851 8
all 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 8
all 867
imp 868 8
= 4 22
imp 870 8
= 70 308
imp 872 8
all 873
imp 874 8
= 24 825
imp 876 8
all 877
imp 878 8
imp 500 879
imp 875 880
all 881
all 882
* 69 12
s 884
= 24 885
imp 886 8
all 887
imp 888 8
* 2 885
+ 890 22
= 42 891
imp 892 8
all 893
imp 894 8
imp 895 8
imp 889 896
imp 897 8
imp 898 879
imp 875 899
all 900
all 901
= 51 200
imp 903 8
all 904
imp 905 8
* 50 25
s 907
= 70 908
imp 909 8
all 910
imp 911 8
* 2 908
+ 913 4
= 77 914
imp 915 8
all 916
imp 917 8
imp 918 8
imp 912 919
imp 920 8
= 24 538
imp 922 8
all 923
imp 924 8
+ 543 22
= 163 926
imp 927 8
all 928
imp 929 8
imp 930 8
imp 925 931
imp 932 8
imp 396 8
imp 934 8
imp 933 935
imp 936 8
imp 937 8
imp 921 938
imp 939 8
imp 940 8
imp 906 941
imp 942 8
imp 943 8
all 944
imp 945 8
imp 946 8
all 947
imp 948 8
imp 949 8
all 950
imp 951 8
= 24 308
imp 953 8
all 954
imp 955 8
* 434 22
s 957
= 51 958
imp 959 8
all 960
imp 961 8
* 2 958
+ 963 12
= 4 964
imp 965 8
all 966
imp 967 8
imp 968 8
imp 962 969
imp 970 8
= 24 195
imp 972 8
all 973
imp 974 8
v n21
* 103 976
+ 977 77
s 978
* 979 552
s 980
= 44 981
imp 982 8
all 983
imp 984 8
v n26
* 2 981
+ 987 42
= 986 988
imp 989 8
all 990
imp 991 8
imp 992 8
imp 985 993
imp 994 8
* 979 607
s 996
= 51 997
imp 998 8
all 999
imp 1000 8
v n24
* 2 997
+ 1003 12
= 1002 1004
imp 1005 8
all 1006
imp 1007 8
imp 1008 8
imp 1001 1009
imp 1010 8
* 590 207
s 1012
= 70 1013
imp 1014 8
all 1015
imp 1016 8
* 2 1013
+ 1018 4
= 195 1019
imp 1020 8
all 1021
imp 1022 8
imp 1023 8
imp 1017 1024
imp 1025 8
= 606 532
imp 1027 8
all 1028
imp 1029 8
= 612 450
imp 1030 1031
+ 532 2
= 1033 4
imp 1034 8
all 1035
imp 1036 8
imp 1037 621
imp 1038 8
imp 1032 1039
imp 1040 8
imp 1041 630
imp 1042 8
imp 1043 8
imp 1026 1044
imp 1045 8
imp 1046 8
imp 1011 1047
imp 1048 8
imp 1049 8
imp 995 1050
imp 1051 8
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
all 1056
imp 1057 8
imp 1058 8
all 1059
imp 1060 8
imp 1061 8
all 1062
imp 1063 8
imp 1064 673
imp 1065 8
imp 1066 8
imp 551 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 1072 8
all 1073
imp 1074 8
imp 975 1075
all 1076
imp 1077 8
imp 971 1078
imp 1079 8
imp 1080 8
imp 515 1081
imp 1082 8
imp 1083 8
all 1084
imp 1085 8
imp 1086 8
all 1087
imp 1088 8
* 590 308
s 1090
= 70 1091
imp 1092 8
all 1093
imp 1094 8
* 2 1091
+ 1096 4
= 200 1097
imp 1098 8
all 1099
imp 1100 8
imp 1101 8
imp 1095 1102
imp 1103 8
imp 1104 1044
imp 1105 8
imp 1106 8
imp 1011 1107
imp 1108 8
imp 1109 8
imp 995 1110
imp 1111 8
imp 1112 8
all 1113
imp 1114 8
imp 1115 8
all 1116
imp 1117 8
imp 1118 8
all 1119
imp 1120 8
imp 1121 8
all 1122
imp 1123 8
imp 1124 673
imp 1125 8
imp 1126 8
imp 551 1127
imp 1128 8
imp 1129 8
all 1130
imp 1131 8
imp 1132 8
all 1133
imp 1134 8
imp 975 1135
all 1136
imp 1137 8
imp 971 1138
imp 1139 8
imp 1140 8
imp 515 1141
imp 1142 8
imp 1143 8
all 1144
imp 1145 8
imp 1146 8
all 1147
imp 1148 8
imp 1149 8
imp 1089 1150
imp 1151 8
imp 1152 8
all 1153
imp 1154 8
imp 956 1155
all 1156
imp 1157 8
imp 952 1158
imp 1159 8
imp 1160 8
imp 902 1161
imp 1162 8
imp 1163 8
imp 883 1164
imp 1165 8
imp 1166 8
all 1167
imp 1168 8
imp 1169 8
all 1170
imp 1171 8
imp 1172 8
all 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 871 1178
imp 869 1179
imp 824 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
imp 432 1192
imp 417 1193
imp 162 1194"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
= 2 5
bot
imp 49 50
all 51
imp 52 50
all 53
= 25 5
imp 55 50
all 56
imp 57 50
s 17
+ 59 1
= 60 6
imp 61 50
all 62
imp 63 50
imp 58 64
all 65
all 66
= 1 0
imp 68 50
s 1
= 5 70
imp 71 50
all 72
imp 73 50
imp 69 74
all 75
= 5 1
imp 77 50
= 60 5
imp 79 50
all 80
imp 81 50
imp 78 82
imp 58 83
all 84
all 85
s 0
+ 87 1
* 87 17
s 89
= 88 90
imp 91 50
all 92
imp 93 50
v n3
* 1 90
+ 96 0
= 95 97
imp 98 50
all 99
imp 100 50
imp 101 50
imp 94 102
imp 103 50
v n6
s 105
* 106 17
s 107
= 7 108
imp 109 50
all 110
imp 111 50
* 1 108
+ 113 5
= 95 114
imp 115 50
all 116
imp 117 50
imp 118 50
imp 112 119
imp 120 50
v n4
s 122
+ 123 1
v n10
= 124 125
imp 126 50
all 127
imp 128 50
s 95
+ 130 1
v n8
* 123 132
s 133
= 131 134
imp 135 50
all 136
imp 137 50
v n9
* 1 134
+ 140 95
= 139 141
imp 142 50
all 143
imp 144 50
imp 145 50
imp 138 146
imp 147 50
* 123 105
s 149
= 60 150
imp 151 50
all 152
imp 153 50
v n7
* 1 150
+ 156 17
= 155 157
imp 158 50
all 159
imp 160 50
imp 161 50
imp 154 162
imp 163 50
s 123
* 165 105
s 166
= 7 167
imp 168 50
all 169
imp 170 50
* 1 167
+ 172 5
= 155 173
imp 174 50
all 175
imp 176 50
imp 177 50
imp 171 178
imp 179 50
v n11
= 131 181
imp 182 50
all 183
imp 184 50
* 125 5
+ 186 17
= 1 187
imp 188 50
imp 185 189
imp 190 50
imp 180 191
imp 164 192
imp 148 193
imp 129 194
all 195
all 196
all 197
all 198
imp 199 50
imp 121 200
imp 201 50
imp 202 50
imp 104 203
imp 204 50
= 60 132
imp 206 50
all 207
imp 208 50
* 59 105
s 210
= 7 211
imp 212 50
all 213
imp 214 50
* 1 211
+ 216 5
= 155 217
imp 218 50
all 219
imp 220 50
imp 221 50
imp 215 222
imp 223 50
= 7 139
imp 225 50
all 226
imp 227 50
imp 224 228
imp 209 229
all 230
all 231
imp 205 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
imp 240 233
all 241
all 242
all 243
all 244
all 245
all 246
all 247
v n5
* 87 249
s 250
= 88 251
imp 252 50
all 253
imp 254 50
* 1 251
+ 256 0
= 105 257
imp 258 50
all 259
imp 260 50
imp 261 50
imp 255 262
imp 263 50
s 181
* 265 249
s 266
= 60 267
imp 268 50
all 269
imp 270 50
* 1 267
+ 272 17
= 105 273
imp 274 50
all 275
imp 276 50
imp 277 50
imp 271 278
imp 279 50
v n15
= 124 281
imp 282 50
all 283
imp 284 50
v n13
* 123 286
s 287
= 131 288
imp 289 50
all 290
imp 291 50
v n14
* 1 288
+ 294 95
= 293 295
imp 296 50
all 297
imp 298 50
imp 299 50
imp 292 300
imp 301 50
* 123 139
s 303
= 60 304
imp 305 50
all 306
imp 307 50
* 1 304
+ 309 17
= 125 310
imp 311 50
all 312
imp 313 50
imp 314 50
imp 308 315
imp 316 50
* 165 139
s 318
= 7 319
imp 320 50
all 321
imp 322 50
* 1 319
+ 324 5
= 125 325
imp 326 50
all 327
imp 328 50
imp 329 50
imp 323 330
imp 331 50
v n16
= 131 333
imp 334 50
all 335
imp 336 50
* 281 5
+ 338 17
= 1 339
imp 340 50
imp 337 341
imp 342 50
imp 332 343
imp 317 344
imp 302 345
imp 285 346
all 347
all 348
all 349
all 350
imp 351 50
imp 280 352
imp 353 50
imp 354 50
imp 264 355
imp 356 50
* 87 95
s 358
= 88 359
imp 360 50
all 361
imp 362 50
* 1 359
+ 364 0
= 122 365
imp 366 50
all 367
imp 368 50
imp 369 50
imp 363 370
imp 371 50
* 265 95
s 373
= 7 374
imp 375 50
all 376
imp 377 50
* 1 374
+ 379 5
= 122 380
imp 381 50
all 382
imp 383 50
imp 384 50
imp 378 385
imp 386 50
* 123 181
s 388
= 131 389
imp 390 50
all 391
imp 392 50
v n12
* 1 389
+ 395 95
= 394 396
imp 397 50
all 398
imp 399 50
imp 400 50
imp 393 401
imp 402 50
* 123 155
s 404
= 60 405
imp 406 50
all 407
imp 408 50
* 1 405
+ 410 17
= 132 411
imp 412 50
all 413
imp 414 50
imp 415 50
imp 409 416
imp 417 50
* 165 155
s 419
= 7 420
imp 421 50
all 422
imp 423 50
* 1 420
+ 425 5
= 132 426
imp 427 50
all 428
imp 429 50
imp 430 50
imp 424 431
imp 432 50
imp 433 343
imp 418 434
imp 403 435
imp 285 436
all 437
all 438
all 439
all 440
imp 441 50
imp 387 442
imp 443 50
imp 444 50
imp 372 445
imp 446 50
= 131 293
imp 448 50
all 449
imp 450 50
* 130 394
s 452
= 60 453
imp 454 50
all 455
imp 456 50
* 1 453
+ 458 17
= 286 459
imp 460 50
all 461
imp 462 50
imp 463 50
imp 457 464
imp 465 50
* 130 125
s 467
= 7 468
imp 469 50
all 470
imp 471 50
* 1 468
+ 473 5
= 181 474
imp 475 50
all 476
imp 477 50
imp 478 50
imp 472 479
imp 480 50
imp 481 77
imp 466 482
imp 451 483
all 484
all 485
all 486
imp 487 77
imp 447 488
imp 357 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
imp 502 501
all 503
= 88 6
imp 505 50
all 506
imp 507 50
all 508
= 7 130
imp 510 50
all 511
imp 512 50
* 130 1
+ 514 5
= 515 17
imp 516 50
all 517
imp 518 50
imp 519 50
imp 513 520
imp 521 50
imp 522 50
all 523
imp 524 50
all 525
all 526
* 59 95
s 528
= 7 529
imp 530 50
all 531
imp 532 50
* 529 1
+ 534 5
= 535 122
imp 536 50
all 537
imp 538 50
imp 539 50
imp 533 540
imp 541 50
* 1 529
+ 543 5
= 122 544
imp 545 50
all 546
imp 547 50
imp 548 50
imp 533 549
imp 550 50
imp 542 551
all 552
all 553
all 554
all 555
imp 551 50
all 557
imp 558 50
all 559
all 560
all 561
imp 77 487
imp 447 563
imp 357 564
all 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
imp 577 576
all 578
+ 265 1
s 293
* 581 249
s 582
= 580 583
imp 584 50
all 585
imp 586 50
* 1 583
+ 588 181
= 105 589
imp 590 50
all 591
imp 592 50
imp 593 50
imp 587 594
imp 595 50
v n18
= 124 597
imp 598 50
all 599
imp 600 50
s 333
= 131 602
imp 603 50
all 604
imp 605 50
s 281
* 607 5
+ 608 17
= 1 609
imp 610 50
imp 606 611
imp 612 50
imp 332 613
imp 317 614
imp 403 615
imp 601 616
all 617
all 618
all 619
all 620
imp 621 50
imp 596 622
imp 623 50
imp 624 50
imp 264 625
imp 626 50
v n17
= 60 628
imp 629 50
all 630
imp 631 50
* 59 249
s 633
= 7 634
imp 635 50
all 636
imp 637 50
* 1 634
+ 639 5
= 105 640
imp 641 50
all 642
imp 643 50
imp 644 50
imp 638 645
imp 646 50
* 87 5
s 648
= 88 649
imp 650 50
all 651
imp 652 50
* 1 649
+ 654 0
= 17 655
imp 656 50
all 657
imp 658 50
imp 659 50
imp 653 660
imp 661 50
s 597
* 663 5
s 664
= 131 665
imp 666 50
all 667
imp 668 50
* 1 665
+ 670 95
= 17 671
imp 672 50
all 673
imp 674 50
imp 675 50
imp 669 676
imp 677 50
v n19
= 7 679
imp 680 50
all 681
imp 682 50
* 130 122
s 684
= 60 685
imp 686 50
all 687
imp 688 50
* 1 685
+ 690 17
= 249 691
imp 692 50
all 693
imp 694 50
imp 695 50
imp 689 696
imp 697 50
v n25
* 181 699
+ 700 155
s 701
v n29
* 702 703
s 704
= 124 705
imp 706 50
all 707
imp 708 50
v n30
* 1 705
+ 711 122
= 710 712
imp 713 50
all 714
imp 715 50
imp 716 50
imp 709 717
imp 718 50
v n27
* 702 720
s 721
= 131 722
imp 723 50
all 724
imp 725 50
v n28
* 1 722
+ 728 95
= 727 729
imp 730 50
all 731
imp 732 50
imp 733 50
imp 726 734
imp 735 50
s 155
* 737 597
s 738
= 60 739
imp 740 50
all 741
imp 742 50
* 1 739
+ 744 17
= 679 745
imp 746 50
all 747
imp 748 50
imp 749 50
imp 743 750
imp 751 50
v n23
= 25 753
imp 754 50
all 755
imp 756 50
v n22
= 8 758
imp 757 759
+ 753 1
= 761 17
imp 762 50
all 763
imp 764 50
imp 765 68
imp 766 50
imp 760 767
imp 768 50
* 95 5
* 17 1
+ 770 771
= 122 772
imp 773 50
imp 769 774
imp 775 50
imp 776 50
imp 752 777
imp 778 50
imp 779 50
imp 736 780
imp 781 50
imp 782 50
imp 719 783
imp 784 50
imp 785 50
all 786
imp 787 50
imp 788 50
all 789
imp 790 50
imp 791 50
all 792
imp 793 50
imp 794 50
all 795
imp 796 50
s 18
+ 798 1
s 130
* 800 122
s 801
= 799 802
imp 803 50
all 804
imp 805 50
* 1 802
+ 807 18
= 249 808
imp 809 50
all 810
imp 811 50
imp 812 50
imp 806 813
imp 814 50
imp 815 50
imp 797 816
imp 817 50
imp 818 50
imp 698 819
imp 820 50
imp 821 50
all 822
imp 823 50
imp 824 50
all 825
imp 826 50
imp 683 827
all 828
imp 829 50
imp 678 830
imp 831 50
imp 832 50
imp 662 833
imp 834 50
imp 835 50
all 836
imp 837 50
imp 838 50
all 839
imp 840 50
imp 647 841
imp 632 842
all 843
all 844
s 139
+ 846 1
s 608
= 847 848
imp 849 50
all 850
imp 851 50
* 1 848
+ 853 139
= 17 854
imp 855 50
all 856
imp 857 50
imp 858 50
imp 852 859
imp 860 50
= 124 679
imp 862 50
all 863
imp 864 50
= 131 405
imp 866 50
all 867
imp 868 50
+ 410 95
= 132 870
imp 871 50
all 872
imp 873 50
imp 874 50
imp 869 875
imp 876 50
* 123 249
s 878
= 60 879
imp 880 50
all 881
imp 882 50
* 1 879
+ 884 17
= 105 885
imp 886 50
all 887
imp 888 50
imp 889 50
imp 883 890
imp 891 50
* 165 249
s 893
= 7 894
imp 895 50
all 896
imp 897 50
* 1 894
+ 899 5
= 105 900
imp 901 50
all 902
imp 903 50
imp 904 50
imp 898 905
imp 906 50
* 597 628
* 908 333
s 909
= 131 910
imp 911 50
all 912
imp 913 50
* 628 333
* 915 281
s 916
* 917 5
+ 918 17
= 1 919
imp 920 50
imp 914 921
imp 922 50
imp 907 923
imp 892 924
imp 877 925
imp 865 926
all 927
all 928
all 929
all 930
imp 931 50
imp 861 932
imp 933 50
imp 934 50
imp 662 935
imp 936 50
imp 937 50
imp 845 938
imp 939 50
imp 940 50
imp 627 941
imp 942 50
imp 943 50
all 944
imp 945 50
imp 946 50
all 947
imp 948 50
imp 949 50
all 950
imp 951 50
imp 952 50
all 953
imp 954 50
imp 955 50
all 956
imp 957 50
imp 958 50
all 959
imp 960 50
imp 961 50
all 962
imp 963 50
imp 964 50
all 965
imp 966 50
s 125
+ 968 1
= 969 583
imp 970 50
all 971
imp 972 50
+ 588 125
= 105 974
imp 975 50
all 976
imp 977 50
imp 978 50
imp 973 979
imp 980 50
imp 981 622
imp 982 50
imp 983 50
imp 264 984
imp 985 50
imp 986 941
imp 987 50
imp 988 50
all 989
imp 990 50
imp 991 50
all 992
imp 993 50
imp 994 50
all 995
imp 996 50
imp 997 50
all 998
imp 999 50
imp 1000 50
all 1001
imp 1002 50
imp 1003 50
all 1004
imp 1005 50
imp 1006 50
all 1007
imp 1008 50
imp 1009 50
all 1010
imp 1011 50
= 17 5
imp 1013 50
= 60 394
imp 1015 50
all 1016
imp 1017 50
= 7 968
imp 1019 50
all 1020
imp 1021 50
imp 647 1022
imp 1018 1023
all 1024
all 1025
imp 551 1022
imp 1018 1027
all 1028
all 1029
= 131 286
imp 1031 50
all 1032
imp 1033 50
* 130 105
s 1035
= 60 1036
imp 1037 50
all 1038
imp 1039 50
* 1 1036
+ 1041 17
= 155 1042
imp 1043 50
all 1044
imp 1045 50
imp 1046 50
imp 1040 1047
imp 1048 50
= 7 685
imp 1050 50
all 1051
imp 1052 50
+ 690 5
= 249 1054
imp 1055 50
all 1056
imp 1057 50
imp 1058 50
imp 1053 1059
imp 1060 50
imp 78 50
imp 1061 1062
imp 1063 50
imp 1064 50
imp 1049 1065
imp 1066 50
imp 1067 50
imp 1034 1068
imp 1069 50
imp 1070 50
all 1071
imp 1072 50
imp 1073 50
all 1074
imp 1075 50
imp 1076 50
all 1077
imp 1078 50
= 7 394
imp 1080 50
all 1081
imp 1082 50
* 581 5
s 1084
= 131 1085
imp 1086 50
all 1087
imp 1088 50
* 1 1085
+ 1090 95
= 17 1091
imp 1092 50
all 1093
imp 1094 50
imp 1095 50
imp 1089 1096
imp 1097 50
= 7 281
imp 1099 50
all 1100
imp 1101 50
v n21
* 181 1103
+ 1104 155
s 1105
* 1106 699
s 1107
= 124 1108
imp 1109 50
all 1110
imp 1111 50
v n26
* 1 1108
+ 1114 122
= 1113 1115
imp 1116 50
all 1117
imp 1118 50
imp 1119 50
imp 1112 1120
imp 1121 50
* 1106 753
s 1123
= 131 1124
imp 1125 50
all 1126
imp 1127 50
v n24
* 1 1124
+ 1130 95
= 1129 1131
imp 1132 50
all 1133
imp 1134 50
imp 1135 50
imp 1128 1136
imp 1137 50
* 737 293
s 1139
= 60 1140
imp 1141 50
all 1142
imp 1143 50
* 1 1140
+ 1145 17
= 281 1146
imp 1147 50
all 1148
imp 1149 50
imp 1150 50
imp 1144 1151
imp 1152 50
= 25 679
imp 1154 50
all 1155
imp 1156 50
= 8 597
imp 1157 1158
+ 679 1
= 1160 17
imp 1161 50
all 1162
imp 1163 50
imp 1164 68
imp 1165 50
imp 1159 1166
imp 1167 50
imp 1168 774
imp 1169 50
imp 1170 50
imp 1153 1171
imp 1172 50
imp 1173 50
imp 1138 1174
imp 1175 50
imp 1176 50
imp 1122 1177
imp 1178 50
imp 1179 50
all 1180
imp 1181 50
imp 1182 50
all 1183
imp 1184 50
imp 1185 50
all 1186
imp 1187 50
imp 1188 50
all 1189
imp 1190 50
imp 1191 816
imp 1192 50
imp 1193 50
imp 698 1194
imp 1195 50
imp 1196 50
all 1197
imp 1198 50
imp 1199 50
all 1200
imp 1201 50
imp 1102 1202
all 1203
imp 1204 50
imp 1098 1205
imp 1206 50
imp 1207 50
imp 662 1208
imp 1209 50
imp 1210 50
all 1211
imp 1212 50
imp 1213 50
all 1214
imp 1215 50
* 737 394
s 1217
= 60 1218
imp 1219 50
all 1220
imp 1221 50
* 1 1218
+ 1223 17
= 286 1224
imp 1225 50
all 1226
imp 1227 50
imp 1228 50
imp 1222 1229
imp 1230 50
imp 1231 1171
imp 1232 50
imp 1233 50
imp 1138 1234
imp 1235 50
imp 1236 50
imp 1122 1237
imp 1238 50
imp 1239 50
all 1240
imp 1241 50
imp 1242 50
all 1243
imp 1244 50
imp 1245 50
all 1246
imp 1247 50
imp 1248 50
all 1249
imp 1250 50
imp 1251 816
imp 1252 50
imp 1253 50
imp 698 1254
imp 1255 50
imp 1256 50
all 1257
imp 1258 50
imp 1259 50
all 1260
imp 1261 50
imp 1102 1262
all 1263
imp 1264 50
imp 1098 1265
imp 1266 50
imp 1267 50
imp 662 1268
imp 1269 50
imp 1270 50
all 1271
imp 1272 50
imp 1273 50
all 1274
imp 1275 50
imp 1276 50
imp 1216 1277
imp 1278 50
imp 1279 50
all 1280
imp 1281 50
imp 1083 1282
all 1283
imp 1284 50
imp 1079 1285
imp 1286 50
imp 1287 50
imp 1030 1288
imp 1289 50
imp 1290 50
imp 1026 1291
imp 1292 50
imp 1293 50
all 1294
imp 1295 50
imp 1296 50
all 1297
imp 1298 50
imp 1299 50
all 1300
imp 1301 50
imp 1302 50
all 1303
imp 1304 50
imp 1014 1305
imp 1012 1306
imp 967 1307
imp 577 1308
imp 502 1309
imp 240 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
all 1321
s 394
+ 1323 1
* 607 249
s 1325
= 1324 1326
imp 1327 50
all 1328
imp 1329 50
* 1 1326
+ 1331 394
= 105 1332
imp 1333 50
all 1334
imp 1335 50
imp 1336 50
imp 1330 1337
imp 1338 50
s 628
= 131 1340
imp 1341 50
all 1342
imp 1343 50
* 602 5
+ 1345 17
= 1 1346
imp 1347 50
imp 1344 1348
imp 1349 50
imp 332 1350
imp 317 1351
imp 403 1352
imp 865 1353
all 1354
all 1355
all 1356
all 1357
imp 1358 50
imp 1339 1359
imp 1360 50
imp 1361 50
imp 264 1362
imp 1363 50
= 60 597
imp 1365 50
all 1366
imp 1367 50
s 679
* 1369 5
s 1370
= 131 1371
imp 1372 50
all 1373
imp 1374 50
* 1 1371
+ 1376 95
= 17 1377
imp 1378 50
all 1379
imp 1380 50
imp 1381 50
imp 1375 1382
imp 1383 50
v n20
= 7 1385
imp 1386 50
all 1387
imp 1388 50
* 181 1113
+ 1390 155
s 1391
* 1392 710
s 1393
= 124 1394
imp 1395 50
all 1396
imp 1397 50
v n31
* 1 1394
+ 1400 122
= 1399 1401
imp 1402 50
all 1403
imp 1404 50
imp 1405 50
imp 1398 1406
imp 1407 50
* 1392 727
s 1409
= 131 1410
imp 1411 50
all 1412
imp 1413 50
* 1 1410
+ 1415 95
= 703 1416
imp 1417 50
all 1418
imp 1419 50
imp 1420 50
imp 1414 1421
imp 1422 50
= 25 1129
imp 1424 50
all 1425
imp 1426 50
= 8 753
imp 1427 1428
+ 1129 1
= 1430 17
imp 1431 50
all 1432
imp 1433 50
imp 1434 68
imp 1435 50
imp 1429 1436
imp 1437 50
imp 1438 774
imp 1439 50
imp 1440 50
imp 752 1441
imp 1442 50
imp 1443 50
imp 1423 1444
imp 1445 50
imp 1446 50
imp 1408 1447
imp 1448 50
imp 1449 50
all 1450
imp 1451 50
imp 1452 50
all 1453
imp 1454 50
imp 1455 50
all 1456
imp 1457 50
imp 1458 50
all 1459
imp 1460 50
imp 1461 816
imp 1462 50
imp 1463 50
imp 698 1464
imp 1465 50
imp 1466 50
all 1467
imp 1468 50
imp 1469 50
all 1470
imp 1471 50
imp 1389 1472
all 1473
imp 1474 50
imp 1384 1475
imp 1476 50
imp 1477 50
imp 662 1478
imp 1479 50
imp 1480 50
all 1481
imp 1482 50
imp 1483 50
all 1484
imp 1485 50
imp 647 1486
imp 1368 1487
all 1488
all 1489
s 1345
= 847 1491
imp 1492 50
all 1493
imp 1494 50
* 1 1491
+ 1496 139
= 17 1497
imp 1498 50
all 1499
imp 1500 50
imp 1501 50
imp 1495 1502
imp 1503 50
= 124 1385
imp 1505 50
all 1506
imp 1507 50
* 679 597
* 1509 628
s 1510
= 131 1511
imp 1512 50
all 1513
imp 1514 50
* 910 5
+ 1516 17
= 1 1517
imp 1518 50
imp 1515 1519
imp 1520 50
imp 907 1521
imp 892 1522
imp 877 1523
imp 1508 1524
all 1525
all 1526
all 1527
all 1528
imp 1529 50
imp 1504 1530
imp 1531 50
imp 1532 50
imp 662 1533
imp 1534 50
imp 1535 50
imp 1490 1536
imp 1537 50
imp 1538 50
imp 1364 1539
imp 1540 50
imp 1541 50
all 1542
imp 1543 50
imp 1544 50
all 1545
imp 1546 50
imp 1547 50
all 1548
imp 1549 50
imp 1550 50
all 1551
imp 1552 50
imp 1553 50
all 1554
imp 1555 50
imp 1556 50
all 1557
imp 1558 50
imp 1559 50
all 1560
imp 1561 50
imp 1562 50
all 1563
imp 1564 50
= 580 1326
imp 1566 50
all 1567
imp 1568 50
+ 1331 181
= 105 1570
imp 1571 50
all 1572
imp 1573 50
imp 1574 50
imp 1569 1575
imp 1576 50
imp 1577 1359
imp 1578 50
imp 1579 50
imp 264 1580
imp 1581 50
imp 1582 1539
imp 1583 50
imp 1584 50
all 1585
imp 1586 50
imp 1587 50
all 1588
imp 1589 50
imp 1590 50
all 1591
imp 1592 50
imp 1593 50
all 1594
imp 1595 50
imp 1596 50
all 1597
imp 1598 50
imp 1599 50
all 1600
imp 1601 50
imp 1602 50
all 1603
imp 1604 50
imp 1605 50
all 1606
imp 1607 50
= 95 17
imp 1609 50
= 60 286
imp 1611 50
all 1612
imp 1613 50
= 7 265
imp 1615 50
all 1616
imp 1617 50
imp 647 1618
imp 1614 1619
all 1620
all 1621
imp 551 1618
imp 1614 1623
all 1624
all 1625
imp 451 1068
imp 1627 50
imp 1628 50
all 1629
imp 1630 50
imp 1631 50
all 1632
imp 1633 50
imp 1634 50
all 1635
imp 1636 50
= 7 286
imp 1638 50
all 1639
imp 1640 50
= 131 848
imp 1642 50
all 1643
imp 1644 50
+ 853 95
= 17 1646
imp 1647 50
all 1648
imp 1649 50
imp 1650 50
imp 1645 1651
imp 1652 50
= 7 333
imp 1654 50
all 1655
imp 1656 50
* 181 758
+ 1658 155
s 1659
* 1660 1113
s 1661
= 124 1662
imp 1663 50
all 1664
imp 1665 50
* 1 1662
+ 1667 122
= 720 1668
imp 1669 50
all 1670
imp 1671 50
imp 1672 50
imp 1666 1673
imp 1674 50
* 1660 1129
s 1676
= 131 1677
imp 1678 50
all 1679
imp 1680 50
* 1 1677
+ 1682 95
= 699 1683
imp 1684 50
all 1685
imp 1686 50
imp 1687 50
imp 1681 1688
imp 1689 50
= 25 1385
imp 1691 50
all 1692
imp 1693 50
= 8 679
imp 1694 1695
+ 1385 1
= 1697 17
imp 1698 50
all 1699
imp 1700 50
imp 1701 68
imp 1702 50
imp 1696 1703
imp 1704 50
imp 1705 774
imp 1706 50
imp 1707 50
imp 1153 1708
imp 1709 50
imp 1710 50
imp 1690 1711
imp 1712 50
imp 1713 50
imp 1675 1714
imp 1715 50
imp 1716 50
all 1717
imp 1718 50
imp 1719 50
all 1720
imp 1721 50
imp 1722 50
all 1723
imp 1724 50
imp 1725 50
all 1726
imp 1727 50
imp 1728 816
imp 1729 50
imp 1730 50
imp 698 1731
imp 1732 50
imp 1733 50
all 1734
imp 1735 50
imp 1736 50
all 1737
imp 1738 50
imp 1657 1739
all 1740
imp 1741 50
imp 1653 1742
imp 1743 50
imp 1744 50
imp 662 1745
imp 1746 50
imp 1747 50
all 1748
imp 1749 50
imp 1750 50
all 1751
imp 1752 50
imp 1231 1708
imp 1754 50
imp 1755 50
imp 1690 1756
imp 1757 50
imp 1758 50
imp 1675 1759
imp 1760 50
imp 1761 50
all 1762
imp 1763 50
imp 1764 50
all 1765
imp 1766 50
imp 1767 50
all 1768
imp 1769 50
imp 1770 50
all 1771
imp 1772 50
imp 1773 816
imp 1774 50
imp 1775 50
imp 698 1776
imp 1777 50
imp 1778 50
all 1779
imp 1780 50
imp 1781 50
all 1782
imp 1783 50
imp 1657 1784
all 1785
imp 1786 50
imp 1653 1787
imp 1788 50
imp 1789 50
imp 662 1790
imp 1791 50
imp 1792 50
all 1793
imp 1794 50
imp 1795 50
all 1796
imp 1797 50
imp 1798 50
imp 1753 1799
imp 1800 50
imp 1801 50
all 1802
imp 1803 50
imp 1641 1804
all 1805
imp 1806 50
imp 1637 1807
imp 1808 50
imp 1809 50
imp 1626 1810
imp 1811 50
imp 1812 50
imp 1622 1813
imp 1814 50
imp 1815 50
all 1816
imp 1817 50
imp 1818 50
all 1819
imp 1820 50
imp 1821 50
all 1822
imp 1823 50
imp 1824 50
all 1825
imp 1826 50
imp 1610 1827
imp 1608 1828
imp 1565 1829
imp 577 1830
imp 502 1831
imp 240 1832
s 286
+ 1834 1
* 602 249
s 1836
= 1835 1837
imp 1838 50
all 1839
imp 1840 50
* 1 1837
+ 1842 286
= 105 1843
imp 1844 50
all 1845
imp 1846 50
imp 1847 50
imp 1841 1848
imp 1849 50
= 131 663
imp 1851 50
all 1852
imp 1853 50
* 1340 5
+ 1855 17
= 1 1856
imp 1857 50
imp 1854 1858
imp 1859 50
imp 332 1860
imp 317 1861
imp 403 1862
imp 1508 1863
all 1864
all 1865
all 1866
all 1867
imp 1868 50
imp 1850 1869
imp 1870 50
imp 1871 50
imp 264 1872
imp 1873 50
= 60 679
imp 1875 50
all 1876
imp 1877 50
s 1385
* 1879 5
s 1880
= 131 1881
imp 1882 50
all 1883
imp 1884 50
* 1 1881
+ 1886 95
= 17 1887
imp 1888 50
all 1889
imp 1890 50
imp 1891 50
imp 1885 1892
imp 1893 50
= 7 1103
imp 1895 50
all 1896
imp 1897 50
* 181 720
+ 1899 155
s 1900
* 1901 1399
s 1902
= 124 1903
imp 1904 50
all 1905
imp 1906 50
v n32
* 1 1903
+ 1909 122
= 1908 1910
imp 1911 50
all 1912
imp 1913 50
imp 1914 50
imp 1907 1915
imp 1916 50
* 1901 703
s 1918
= 131 1919
imp 1920 50
all 1921
imp 1922 50
* 1 1919
+ 1924 95
= 710 1925
imp 1926 50
all 1927
imp 1928 50
imp 1929 50
imp 1923 1930
imp 1931 50
= 25 699
imp 1933 50
all 1934
imp 1935 50
= 8 1129
imp 1936 1937
+ 699 1
= 1939 17
imp 1940 50
all 1941
imp 1942 50
imp 1943 68
imp 1944 50
imp 1938 1945
imp 1946 50
imp 1947 774
imp 1948 50
imp 1949 50
imp 752 1950
imp 1951 50
imp 1952 50
imp 1932 1953
imp 1954 50
imp 1955 50
imp 1917 1956
imp 1957 50
imp 1958 50
all 1959
imp 1960 50
imp 1961 50
all 1962
imp 1963 50
imp 1964 50
all 1965
imp 1966 50
imp 1967 50
all 1968
imp 1969 50
imp 1970 816
imp 1971 50
imp 1972 50
imp 698 1973
imp 1974 50
imp 1975 50
all 1976
imp 1977 50
imp 1978 50
all 1979
imp 1980 50
imp 1898 1981
all 1982
imp 1983 50
imp 1894 1984
imp 1985 50
imp 1986 50
imp 662 1987
imp 1988 50
imp 1989 50
all 1990
imp 1991 50
imp 1992 50
all 1993
imp 1994 50
imp 647 1995
imp 1878 1996
all 1997
all 1998
s 1855
= 847 2000
imp 2001 50
all 2002
imp 2003 50
* 1 2000
+ 2005 139
= 17 2006
imp 2007 50
all 2008
imp 2009 50
imp 2010 50
imp 2004 2011
imp 2012 50
= 124 1103
imp 2014 50
all 2015
imp 2016 50
* 1385 679
* 2018 597
s 2019
= 131 2020
imp 2021 50
all 2022
imp 2023 50
* 1511 5
+ 2025 17
= 1 2026
imp 2027 50
imp 2024 2028
imp 2029 50
imp 907 2030
imp 892 2031
imp 877 2032
imp 2017 2033
all 2034
all 2035
all 2036
all 2037
imp 2038 50
imp 2013 2039
imp 2040 50
imp 2041 50
imp 662 2042
imp 2043 50
imp 2044 50
imp 1999 2045
imp 2046 50
imp 2047 50
imp 1874 2048
imp 2049 50
imp 2050 50
all 2051
imp 2052 50
imp 2053 50
all 2054
imp 2055 50
imp 2056 50
all 2057
imp 2058 50
imp 2059 50
all 2060
imp 2061 50
imp 2062 50
all 2063
imp 2064 50
imp 2065 50
all 2066
imp 2067 50
imp 2068 50
all 2069
imp 2070 50
imp 2071 50
all 2072
imp 2073 50
= 969 1837
imp 2075 50
all 2076
imp 2077 50
+ 1842 125
= 105 2079
imp 2080 50
all 2081
imp 2082 50
imp 2083 50
imp 2078 2084
imp 2085 50
imp 2086 1869
imp 2087 50
imp 2088 50
imp 264 2089
imp 2090 50
imp 2091 2048
imp 2092 50
imp 2093 50
all 2094
imp 2095 50
imp 2096 50
all 2097
imp 2098 50
imp 2099 50
all 2100
imp 2101 50
imp 2102 50
all 2103
imp 2104 50
imp 2105 50
all 2106
imp 2107 50
imp 2108 50
all 2109
imp 2110 50
imp 2111 50
all 2112
imp 2113 50
imp 2114 50
all 2115
imp 2116 50
= 122 5
imp 2118 50
= 60 293
imp 2120 50
all 2121
imp 2122 50
= 7 1323
imp 2124 50
all 2125
imp 2126 50
imp 647 2127
imp 2123 2128
all 2129
all 2130
imp 551 2127
imp 2123 2132
all 2133
all 2134
= 131 281
imp 2136 50
all 2137
imp 2138 50
imp 2139 1068
imp 2140 50
imp 2141 50
all 2142
imp 2143 50
imp 2144 50
all 2145
imp 2146 50
imp 2147 50
all 2148
imp 2149 50
= 7 293
imp 2151 50
all 2152
imp 2153 50
= 131 1491
imp 2155 50
all 2156
imp 2157 50
+ 1496 95
= 17 2159
imp 2160 50
all 2161
imp 2162 50
imp 2163 50
imp 2158 2164
imp 2165 50
= 7 628
imp 2167 50
all 2168
imp 2169 50
* 181 753
+ 2171 155
s 2172
* 2173 720
s 2174
= 124 2175
imp 2176 50
all 2177
imp 2178 50
* 1 2175
+ 2180 122
= 727 2181
imp 2182 50
all 2183
imp 2184 50
imp 2185 50
imp 2179 2186
imp 2187 50
* 2173 699
s 2189
= 131 2190
imp 2191 50
all 2192
imp 2193 50
* 1 2190
+ 2195 95
= 1113 2196
imp 2197 50
all 2198
imp 2199 50
imp 2200 50
imp 2194 2201
imp 2202 50
= 25 1103
imp 2204 50
all 2205
imp 2206 50
= 8 1385
imp 2207 2208
+ 1103 1
= 2210 17
imp 2211 50
all 2212
imp 2213 50
imp 2214 68
imp 2215 50
imp 2209 2216
imp 2217 50
imp 2218 774
imp 2219 50
imp 2220 50
imp 1153 2221
imp 2222 50
imp 2223 50
imp 2203 2224
imp 2225 50
imp 2226 50
imp 2188 2227
imp 2228 50
imp 2229 50
all 2230
imp 2231 50
imp 2232 50
all 2233
imp 2234 50
imp 2235 50
all 2236
imp 2237 50
imp 2238 50
all 2239
imp 2240 50
imp 2241 816
imp 2242 50
imp 2243 50
imp 698 2244
imp 2245 50
imp 2246 50
all 2247
imp 2248 50
imp 2249 50
all 2250
imp 2251 50
imp 2170 2252
all 2253
imp 2254 50
imp 2166 2255
imp 2256 50
imp 2257 50
imp 662 2258
imp 2259 50
imp 2260 50
all 2261
imp 2262 50
imp 2263 50
all 2264
imp 2265 50
imp 1231 2221
imp 2267 50
imp 2268 50
imp 2203 2269
imp 2270 50
imp 2271 50
imp 2188 2272
imp 2273 50
imp 2274 50
all 2275
imp 2276 50
imp 2277 50
all 2278
imp 2279 50
imp 2280 50
all 2281
imp 2282 50
imp 2283 50
all 2284
imp 2285 50
imp 2286 816
imp 2287 50
imp 2288 50
imp 698 2289
imp 2290 50
imp 2291 50
all 2292
imp 2293 50
imp 2294 50
all 2295
imp 2296 50
imp 2170 2297
all 2298
imp 2299 50
imp 2166 2300
imp 2301 50
imp 2302 50
imp 662 2303
imp 2304 50
imp 2305 50
all 2306
imp 2307 50
imp 2308 50
all 2309
imp 2310 50
imp 2311 50
imp 2266 2312
imp 2313 50
imp 2314 50
all 2315
imp 2316 50
imp 2154 2317
all 2318
imp 2319 50
imp 2150 2320
imp 2321 50
imp 2322 50
imp 2135 2323
imp 2324 50
imp 2325 50
imp 2131 2326
imp 2327 50
imp 2328 50
all 2329
imp 2330 50
imp 2331 50
all 2332
imp 2333 50
imp 2334 50
all 2335
imp 2336 50
imp 2337 50
all 2338
imp 2339 50
imp 2119 2340
imp 2117 2341
imp 2074 2342
imp 577 2343
imp 502 2344
imp 240 2345
all 2346
* 1340 249
s 2348
= 580 2349
imp 2350 50
all 2351
imp 2352 50
* 1 2349
+ 2354 181
= 105 2355
imp 2356 50
all 2357
imp 2358 50
imp 2359 50
imp 2353 2360
imp 2361 50
= 131 1369
imp 2363 50
all 2364
imp 2365 50
+ 664 17
= 1 2367
imp 2368 50
imp 2366 2369
imp 2370 50
imp 332 2371
imp 317 2372
imp 403 2373
imp 2017 2374
all 2375
all 2376
all 2377
all 2378
imp 2379 50
imp 2362 2380
imp 2381 50
imp 2382 50
imp 264 2383
imp 2384 50
= 60 1385
imp 2386 50
all 2387
imp 2388 50
s 1103
* 2390 5
s 2391
= 131 2392
imp 2393 50
all 2394
imp 2395 50
* 1 2392
+ 2397 95
= 17 2398
imp 2399 50
all 2400
imp 2401 50
imp 2402 50
imp 2396 2403
imp 2404 50
= 7 758
imp 2406 50
all 2407
imp 2408 50
* 181 727
+ 2410 155
s 2411
* 2412 1908
s 2413
= 124 2414
imp 2415 50
all 2416
imp 2417 50
v n33
* 1 2414
+ 2420 122
= 2419 2421
imp 2422 50
all 2423
imp 2424 50
imp 2425 50
imp 2418 2426
imp 2427 50
* 2412 710
s 2429
= 131 2430
imp 2431 50
all 2432
imp 2433 50
* 1 2430
+ 2435 95
= 1399 2436
imp 2437 50
all 2438
imp 2439 50
imp 2440 50
imp 2434 2441
imp 2442 50
= 25 1113
imp 2444 50
all 2445
imp 2446 50
= 8 699
imp 2447 2448
+ 1113 1
= 2450 17
imp 2451 50
all 2452
imp 2453 50
imp 2454 68
imp 2455 50
imp 2449 2456
imp 2457 50
imp 2458 774
imp 2459 50
imp 2460 50
imp 752 2461
imp 2462 50
imp 2463 50
imp 2443 2464
imp 2465 50
imp 2466 50
imp 2428 2467
imp 2468 50
imp 2469 50
all 2470
imp 2471 50
imp 2472 50
all 2473
imp 2474 50
imp 2475 50
all 2476
imp 2477 50
imp 2478 50
all 2479
imp 2480 50
imp 2481 816
imp 2482 50
imp 2483 50
imp 698 2484
imp 2485 50
imp 2486 50
all 2487
imp 2488 50
imp 2489 50
all 2490
imp 2491 50
imp 2409 2492
all 2493
imp 2494 50
imp 2405 2495
imp 2496 50
imp 2497 50
imp 662 2498
imp 2499 50
imp 2500 50
all 2501
imp 2502 50
imp 2503 50
all 2504
imp 2505 50
imp 647 2506
imp 2389 2507
all 2508
all 2509
= 847 665
imp 2511 50
all 2512
imp 2513 50
+ 670 139
= 17 2515
imp 2516 50
all 2517
imp 2518 50
imp 2519 50
imp 2514 2520
imp 2521 50
= 124 758
imp 2523 50
all 2524
imp 2525 50
* 1103 1385
* 2527 679
s 2528
= 131 2529
imp 2530 50
all 2531
imp 2532 50
* 2020 5
+ 2534 17
= 1 2535
imp 2536 50
imp 2533 2537
imp 2538 50
imp 907 2539
imp 892 2540
imp 877 2541
imp 2526 2542
all 2543
all 2544
all 2545
all 2546
imp 2547 50
imp 2522 2548
imp 2549 50
imp 2550 50
imp 662 2551
imp 2552 50
imp 2553 50
imp 2510 2554
imp 2555 50
imp 2556 50
imp 2385 2557
imp 2558 50
imp 2559 50
all 2560
imp 2561 50
imp 2562 50
all 2563
imp 2564 50
imp 2565 50
all 2566
imp 2567 50
imp 2568 50
all 2569
imp 2570 50
imp 2571 50
all 2572
imp 2573 50
imp 2574 50
all 2575
imp 2576 50
imp 2577 50
all 2578
imp 2579 50
imp 2580 50
all 2581
imp 2582 50
= 969 2349
imp 2584 50
all 2585
imp 2586 50
+ 2354 125
= 105 2588
imp 2589 50
all 2590
imp 2591 50
imp 2592 50
imp 2587 2593
imp 2594 50
imp 2595 2380
imp 2596 50
imp 2597 50
imp 264 2598
imp 2599 50
imp 2600 2557
imp 2601 50
imp 2602 50
all 2603
imp 2604 50
imp 2605 50
all 2606
imp 2607 50
imp 2608 50
all 2609
imp 2610 50
imp 2611 50
all 2612
imp 2613 50
imp 2614 50
all 2615
imp 2616 50
imp 2617 50
all 2618
imp 2619 50
imp 2620 50
all 2621
imp 2622 50
imp 2623 50
all 2624
imp 2625 50
= 60 281
imp 2627 50
all 2628
imp 2629 50
= 7 1834
imp 2631 50
all 2632
imp 2633 50
imp 647 2634
imp 2630 2635
all 2636
all 2637
imp 551 2634
imp 2630 2639
all 2640
all 2641
imp 337 1068
imp 2643 50
imp 2644 50
all 2645
imp 2646 50
imp 2647 50
all 2648
imp 2649 50
imp 2650 50
all 2651
imp 2652 50
= 131 2000
imp 2654 50
all 2655
imp 2656 50
+ 2005 95
= 17 2658
imp 2659 50
all 2660
imp 2661 50
imp 2662 50
imp 2657 2663
imp 2664 50
= 7 597
imp 2666 50
all 2667
imp 2668 50
* 181 1129
+ 2670 155
s 2671
* 2672 727
s 2673
= 124 2674
imp 2675 50
all 2676
imp 2677 50
* 1 2674
+ 2679 122
= 703 2680
imp 2681 50
all 2682
imp 2683 50
imp 2684 50
imp 2678 2685
imp 2686 50
* 2672 1113
s 2688
= 131 2689
imp 2690 50
all 2691
imp 2692 50
* 1 2689
+ 2694 95
= 720 2695
imp 2696 50
all 2697
imp 2698 50
imp 2699 50
imp 2693 2700
imp 2701 50
= 25 758
imp 2703 50
all 2704
imp 2705 50
= 8 1103
imp 2706 2707
+ 758 1
= 2709 17
imp 2710 50
all 2711
imp 2712 50
imp 2713 68
imp 2714 50
imp 2708 2715
imp 2716 50
imp 2717 774
imp 2718 50
imp 2719 50
imp 1153 2720
imp 2721 50
imp 2722 50
imp 2702 2723
imp 2724 50
imp 2725 50
imp 2687 2726
imp 2727 50
imp 2728 50
all 2729
imp 2730 50
imp 2731 50
all 2732
imp 2733 50
imp 2734 50
all 2735
imp 2736 50
imp 2737 50
all 2738
imp 2739 50
imp 2740 816
imp 2741 50
imp 2742 50
imp 698 2743
imp 2744 50
imp 2745 50
all 2746
imp 2747 50
imp 2748 50
all 2749
imp 2750 50
imp 2669 2751
all 2752
imp 2753 50
imp 2665 2754
imp 2755 50
imp 2756 50
imp 662 2757
imp 2758 50
imp 2759 50
all 2760
imp 2761 50
imp 2762 50
all 2763
imp 2764 50
imp 1231 2720
imp 2766 50
imp 2767 50
imp 2702 2768
imp 2769 50
imp 2770 50
imp 2687 2771
imp 2772 50
imp 2773 50
all 2774
imp 2775 50
imp 2776 50
all 2777
imp 2778 50
imp 2779 50
all 2780
imp 2781 50
imp 2782 50
all 2783
imp 2784 50
imp 2785 816
imp 2786 50
imp 2787 50
imp 698 2788
imp 2789 50
imp 2790 50
all 2791
imp 2792 50
imp 2793 50
all 2794
imp 2795 50
imp 2669 2796
all 2797
imp 2798 50
imp 2665 2799
imp 2800 50
imp 2801 50
imp 662 2802
imp 2803 50
imp 2804 50
all 2805
imp 2806 50
imp 2807 50
all 2808
imp 2809 50
imp 2810 50
imp 2765 2811
imp 2812 50
imp 2813 50
all 2814
imp 2815 50
imp 1102 2816
all 2817
imp 2818 50
imp 2653 2819
imp 2820 50
imp 2821 50
imp 2642 2822
imp 2823 50
imp 2824 50
imp 2638 2825
imp 2826 50
imp 2827 50
all 2828
imp 2829 50
imp 2830 50
all 2831
imp 2832 50
imp 2833 50
all 2834
imp 2835 50
imp 2836 50
all 2837
imp 2838 50
imp 1014 2839
imp 2626 2840
imp 2583 2841
imp 577 2842
imp 502 2843
imp 240 2844
all 2845
all 2846
* 663 249
s 2848
= 580 2849
imp 2850 50
all 2851
imp 2852 50
* 1 2849
+ 2854 181
= 105 2855
imp 2856 50
all 2857
imp 2858 50
imp 2859 50
imp 2853 2860
imp 2861 50
imp 2526 616
all 2863
all 2864
all 2865
all 2866
imp 2867 50
imp 2862 2868
imp 2869 50
imp 2870 50
imp 264 2871
imp 2872 50
= 60 1103
imp 2874 50
all 2875
imp 2876 50
s 758
* 2878 5
s 2879
= 131 2880
imp 2881 50
all 2882
imp 2883 50
* 1 2880
+ 2885 95
= 17 2886
imp 2887 50
all 2888
imp 2889 50
imp 2890 50
imp 2884 2891
imp 2892 50
= 7 753
imp 2894 50
all 2895
imp 2896 50
* 181 703
+ 2898 155
s 2899
* 2900 2419
s 2901
= 124 2902
imp 2903 50
all 2904
imp 2905 50
v n34
* 1 2902
+ 2908 122
= 2907 2909
imp 2910 50
all 2911
imp 2912 50
imp 2913 50
imp 2906 2914
imp 2915 50
* 2900 1399
s 2917
= 131 2918
imp 2919 50
all 2920
imp 2921 50
* 1 2918
+ 2923 95
= 1908 2924
imp 2925 50
all 2926
imp 2927 50
imp 2928 50
imp 2922 2929
imp 2930 50
imp 2931 780
imp 2932 50
imp 2933 50
imp 2916 2934
imp 2935 50
imp 2936 50
all 2937
imp 2938 50
imp 2939 50
all 2940
imp 2941 50
imp 2942 50
all 2943
imp 2944 50
imp 2945 50
all 2946
imp 2947 50
imp 2948 816
imp 2949 50
imp 2950 50
imp 698 2951
imp 2952 50
imp 2953 50
all 2954
imp 2955 50
imp 2956 50
all 2957
imp 2958 50
imp 2897 2959
all 2960
imp 2961 50
imp 2893 2962
imp 2963 50
imp 2964 50
imp 662 2965
imp 2966 50
imp 2967 50
all 2968
imp 2969 50
imp 2970 50
all 2971
imp 2972 50
imp 647 2973
imp 2877 2974
all 2975
all 2976
= 847 1371
imp 2978 50
all 2979
imp 2980 50
+ 1376 139
= 17 2982
imp 2983 50
all 2984
imp 2985 50
imp 2986 50
imp 2981 2987
imp 2988 50
= 124 753
imp 2990 50
all 2991
imp 2992 50
* 758 1103
* 2994 333
s 2995
= 131 2996
imp 2997 50
all 2998
imp 2999 50
* 2527 281
s 3001
* 3002 5
+ 3003 17
= 1 3004
imp 3005 50
imp 3000 3006
imp 3007 50
imp 907 3008
imp 892 3009
imp 877 3010
imp 2993 3011
all 3012
all 3013
all 3014
all 3015
imp 3016 50
imp 2989 3017
imp 3018 50
imp 3019 50
imp 662 3020
imp 3021 50
imp 3022 50
imp 2977 3023
imp 3024 50
imp 3025 50
imp 2873 3026
imp 3027 50
imp 3028 50
all 3029
imp 3030 50
imp 3031 50
all 3032
imp 3033 50
imp 3034 50
all 3035
imp 3036 50
imp 3037 50
all 3038
imp 3039 50
imp 3040 50
all 3041
imp 3042 50
imp 3043 50
all 3044
imp 3045 50
imp 3046 50
all 3047
imp 3048 50
imp 3049 50
all 3050
imp 3051 50
= 969 2849
imp 3053 50
all 3054
imp 3055 50
+ 2854 125
= 105 3057
imp 3058 50
all 3059
imp 3060 50
imp 3061 50
imp 3056 3062
imp 3063 50
imp 3064 2868
imp 3065 50
imp 3066 50
imp 264 3067
imp 3068 50
imp 3069 3026
imp 3070 50
imp 3071 50
all 3072
imp 3073 50
imp 3074 50
all 3075
imp 3076 50
imp 3077 50
all 3078
imp 3079 50
imp 3080 50
all 3081
imp 3082 50
imp 3083 50
all 3084
imp 3085 50
imp 3086 50
all 3087
imp 3088 50
imp 3089 50
all 3090
imp 3091 50
imp 3092 50
all 3093
imp 3094 50
= 60 333
imp 3096 50
all 3097
imp 3098 50
imp 3099 1023
all 3100
all 3101
imp 3099 1027
all 3103
all 3104
= 131 628
imp 3106 50
all 3107
imp 3108 50
imp 3109 1068
imp 3110 50
imp 3111 50
all 3112
imp 3113 50
imp 3114 50
all 3115
imp 3116 50
imp 3117 50
all 3118
imp 3119 50
imp 736 1174
imp 3121 50
imp 3122 50
imp 719 3123
imp 3124 50
imp 3125 50
all 3126
imp 3127 50
imp 3128 50
all 3129
imp 3130 50
imp 3131 50
all 3132
imp 3133 50
imp 3134 50
all 3135
imp 3136 50
imp 3137 816
imp 3138 50
imp 3139 50
imp 698 3140
imp 3141 50
imp 3142 50
all 3143
imp 3144 50
imp 3145 50
all 3146
imp 3147 50
imp 683 3148
all 3149
imp 3150 50
imp 678 3151
imp 3152 50
imp 3153 50
imp 662 3154
imp 3155 50
imp 3156 50
all 3157
imp 3158 50
imp 3159 50
all 3160
imp 3161 50
imp 736 1234
imp 3163 50
imp 3164 50
imp 719 3165
imp 3166 50
imp 3167 50
all 3168
imp 3169 50
imp 3170 50
all 3171
imp 3172 50
imp 3173 50
all 3174
imp 3175 50
imp 3176 50
all 3177
imp 3178 50
imp 3179 816
imp 3180 50
imp 3181 50
imp 698 3182
imp 3183 50
imp 3184 50
all 3185
imp 3186 50
imp 3187 50
all 3188
imp 3189 50
imp 683 3190
all 3191
imp 3192 50
imp 678 3193
imp 3194 50
imp 3195 50
imp 662 3196
imp 3197 50
imp 3198 50
all 3199
imp 3200 50
imp 3201 50
all 3202
imp 3203 50
imp 3204 50
imp 3162 3205
imp 3206 50
imp 3207 50
all 3208
imp 3209 50
imp 1657 3210
all 3211
imp 3212 50
imp 3120 3213
imp 3214 50
imp 3215 50
imp 3105 3216
imp 3217 50
imp 3218 50
imp 3102 3219
imp 3220 50
imp 3221 50
all 3222
imp 3223 50
imp 3224 50
all 3225
imp 3226 50
imp 3227 50
all 3228
imp 3229 50
imp 3230 50
all 3231
imp 3232 50
imp 1014 3233
imp 3095 3234
imp 3052 3235
imp 577 3236
imp 502 3237
imp 240 3238
all 3239
all 3240
all 3241
* 1369 249
s 3243
= 580 3244
imp 3245 50
all 3246
imp 3247 50
* 1 3244
+ 3249 181
= 105 3250
imp 3251 50
all 3252
imp 3253 50
imp 3254 50
imp 3248 3255
imp 3256 50
imp 2993 616
all 3258
all 3259
all 3260
all 3261
imp 3262 50
imp 3257 3263
imp 3264 50
imp 3265 50
imp 264 3266
imp 3267 50
= 60 758
imp 3269 50
all 3270
imp 3271 50
s 753
* 3273 5
s 3274
= 131 3275
imp 3276 50
all 3277
imp 3278 50
* 1 3275
+ 3280 95
= 17 3281
imp 3282 50
all 3283
imp 3284 50
imp 3285 50
imp 3279 3286
imp 3287 50
= 7 1129
imp 3289 50
all 3290
imp 3291 50
* 181 710
+ 3293 155
s 3294
* 3295 2907
s 3296
= 124 3297
imp 3298 50
all 3299
imp 3300 50
v n35
* 1 3297
+ 3303 122
= 3302 3304
imp 3305 50
all 3306
imp 3307 50
imp 3308 50
imp 3301 3309
imp 3310 50
* 3295 1908
s 3312
= 131 3313
imp 3314 50
all 3315
imp 3316 50
* 1 3313
+ 3318 95
= 2419 3319
imp 3320 50
all 3321
imp 3322 50
imp 3323 50
imp 3317 3324
imp 3325 50
imp 3326 780
imp 3327 50
imp 3328 50
imp 3311 3329
imp 3330 50
imp 3331 50
all 3332
imp 3333 50
imp 3334 50
all 3335
imp 3336 50
imp 3337 50
all 3338
imp 3339 50
imp 3340 50
all 3341
imp 3342 50
imp 3343 816
imp 3344 50
imp 3345 50
imp 698 3346
imp 3347 50
imp 3348 50
all 3349
imp 3350 50
imp 3351 50
all 3352
imp 3353 50
imp 3292 3354
all 3355
imp 3356 50
imp 3288 3357
imp 3358 50
imp 3359 50
imp 662 3360
imp 3361 50
imp 3362 50
all 3363
imp 3364 50
imp 3365 50
all 3366
imp 3367 50
imp 647 3368
imp 3272 3369
all 3370
all 3371
= 847 1881
imp 3373 50
all 3374
imp 3375 50
+ 1886 139
= 17 3377
imp 3378 50
all 3379
imp 3380 50
imp 3381 50
imp 3376 3382
imp 3383 50
= 124 1129
imp 3385 50
all 3386
imp 3387 50
* 753 628
* 3389 333
s 3390
= 131 3391
imp 3392 50
all 3393
imp 3394 50
* 758 333
* 3396 281
s 3397
* 3398 5
+ 3399 17
= 1 3400
imp 3401 50
imp 3395 3402
imp 3403 50
imp 907 3404
imp 892 3405
imp 877 3406
imp 3388 3407
all 3408
all 3409
all 3410
all 3411
imp 3412 50
imp 3384 3413
imp 3414 50
imp 3415 50
imp 662 3416
imp 3417 50
imp 3418 50
imp 3372 3419
imp 3420 50
imp 3421 50
imp 3268 3422
imp 3423 50
imp 3424 50
all 3425
imp 3426 50
imp 3427 50
all 3428
imp 3429 50
imp 3430 50
all 3431
imp 3432 50
imp 3433 50
all 3434
imp 3435 50
imp 3436 50
all 3437
imp 3438 50
imp 3439 50
all 3440
imp 3441 50
imp 3442 50
all 3443
imp 3444 50
imp 3445 50
all 3446
imp 3447 50
= 969 3244
imp 3449 50
all 3450
imp 3451 50
+ 3249 125
= 105 3453
imp 3454 50
all 3455
imp 3456 50
imp 3457 50
imp 3452 3458
imp 3459 50
imp 3460 3263
imp 3461 50
imp 3462 50
imp 264 3463
imp 3464 50
imp 3465 3422
imp 3466 50
imp 3467 50
all 3468
imp 3469 50
imp 3470 50
all 3471
imp 3472 50
imp 3473 50
all 3474
imp 3475 50
imp 3476 50
all 3477
imp 3478 50
imp 3479 50
all 3480
imp 3481 50
imp 3482 50
all 3483
imp 3484 50
imp 3485 50
all 3486
imp 3487 50
imp 3488 50
all 3489
imp 3490 50
imp 632 1023
all 3492
all 3493
imp 632 1027
all 3495
all 3496
= 131 597
imp 3498 50
all 3499
imp 3500 50
imp 3501 1068
imp 3502 50
imp 3503 50
all 3504
imp 3505 50
imp 3506 50
all 3507
imp 3508 50
imp 3509 50
all 3510
imp 3511 50
imp 1423 1174
imp 3513 50
imp 3514 50
imp 1408 3515
imp 3516 50
imp 3517 50
all 3518
imp 3519 50
imp 3520 50
all 3521
imp 3522 50
imp 3523 50
all 3524
imp 3525 50
imp 3526 50
all 3527
imp 3528 50
imp 3529 816
imp 3530 50
imp 3531 50
imp 698 3532
imp 3533 50
imp 3534 50
all 3535
imp 3536 50
imp 3537 50
all 3538
imp 3539 50
imp 1389 3540
all 3541
imp 3542 50
imp 1384 3543
imp 3544 50
imp 3545 50
imp 662 3546
imp 3547 50
imp 3548 50
all 3549
imp 3550 50
imp 3551 50
all 3552
imp 3553 50
imp 1423 1234
imp 3555 50
imp 3556 50
imp 1408 3557
imp 3558 50
imp 3559 50
all 3560
imp 3561 50
imp 3562 50
all 3563
imp 3564 50
imp 3565 50
all 3566
imp 3567 50
imp 3568 50
all 3569
imp 3570 50
imp 3571 816
imp 3572 50
imp 3573 50
imp 698 3574
imp 3575 50
imp 3576 50
all 3577
imp 3578 50
imp 3579 50
all 3580
imp 3581 50
imp 1389 3582
all 3583
imp 3584 50
imp 1384 3585
imp 3586 50
imp 3587 50
imp 662 3588
imp 3589 50
imp 3590 50
all 3591
imp 3592 50
imp 3593 50
all 3594
imp 3595 50
imp 3596 50
imp 3554 3597
imp 3598 50
imp 3599 50
all 3600
imp 3601 50
imp 2170 3602
all 3603
imp 3604 50
imp 3512 3605
imp 3606 50
imp 3607 50
imp 3497 3608
imp 3609 50
imp 3610 50
imp 3494 3611
imp 3612 50
imp 3613 50
all 3614
imp 3615 50
imp 3616 50
all 3617
imp 3618 50
imp 3619 50
all 3620
imp 3621 50
imp 3622 50
all 3623
imp 3624 50
imp 1014 3625
imp 3491 3626
imp 3448 3627
imp 577 3628
imp 502 3629
imp 240 3630
all 3631
all 3632
all 3633
all 3634
= 60 753
imp 3636 50
all 3637
imp 3638 50
* 702 3302
s 3640
= 124 3641
imp 3642 50
all 3643
imp 3644 50
v n36
* 1 3641
+ 3647 122
= 3646 3648
imp 3649 50
all 3650
imp 3651 50
imp 3652 50
imp 3645 3653
imp 3654 50
* 702 2419
s 3656
= 131 3657
imp 3658 50
all 3659
imp 3660 50
* 1 3657
+ 3662 95
= 2907 3663
imp 3664 50
all 3665
imp 3666 50
imp 3667 50
imp 3661 3668
imp 3669 50
imp 3670 780
imp 3671 50
imp 3672 50
imp 3655 3673
imp 3674 50
imp 3675 50
all 3676
imp 3677 50
imp 3678 50
all 3679
imp 3680 50
imp 3681 50
all 3682
imp 3683 50
imp 3684 50
all 3685
imp 3686 50
imp 3687 816
imp 3688 50
imp 3689 50
imp 698 3690
imp 3691 50
imp 3692 50
all 3693
imp 3694 50
imp 3695 50
all 3696
imp 3697 50
imp 683 3698
all 3699
imp 3700 50
imp 678 3701
imp 3702 50
imp 3703 50
imp 662 3704
imp 3705 50
imp 3706 50
all 3707
imp 3708 50
imp 3709 50
all 3710
imp 3711 50
imp 647 3712
imp 3639 3713
all 3714
all 3715
= 847 2392
imp 3717 50
all 3718
imp 3719 50
+ 2397 139
= 17 3721
imp 3722 50
all 3723
imp 3724 50
imp 3725 50
imp 3720 3726
imp 3727 50
= 124 699
imp 3729 50
all 3730
imp 3731 50
imp 3732 926
all 3733
all 3734
all 3735
all 3736
imp 3737 50
imp 3728 3738
imp 3739 50
imp 3740 50
imp 662 3741
imp 3742 50
imp 3743 50
imp 3716 3744
imp 3745 50
imp 3746 50
imp 627 3747
imp 3748 50
imp 3749 50
all 3750
imp 3751 50
imp 3752 50
all 3753
imp 3754 50
imp 3755 50
all 3756
imp 3757 50
imp 3758 50
all 3759
imp 3760 50
imp 3761 50
all 3762
imp 3763 50
imp 3764 50
all 3765
imp 3766 50
imp 3767 50
all 3768
imp 3769 50
imp 3770 50
all 3771
imp 3772 50
imp 986 3747
imp 3774 50
imp 3775 50
all 3776
imp 3777 50
imp 3778 50
all 3779
imp 3780 50
imp 3781 50
all 3782
imp 3783 50
imp 3784 50
all 3785
imp 3786 50
imp 3787 50
all 3788
imp 3789 50
imp 3790 50
all 3791
imp 3792 50
imp 3793 50
all 3794
imp 3795 50
imp 3796 50
all 3797
imp 3798 50
* 1106 1399
s 3800
= 124 3801
imp 3802 50
all 3803
imp 3804 50
* 1 3801
+ 3806 122
= 1908 3807
imp 3808 50
all 3809
imp 3810 50
imp 3811 50
imp 3805 3812
imp 3813 50
* 1106 703
s 3815
= 131 3816
imp 3817 50
all 3818
imp 3819 50
* 1 3816
+ 3821 95
= 710 3822
imp 3823 50
all 3824
imp 3825 50
imp 3826 50
imp 3820 3827
imp 3828 50
imp 3829 1174
imp 3830 50
imp 3831 50
imp 3814 3832
imp 3833 50
imp 3834 50
all 3835
imp 3836 50
imp 3837 50
all 3838
imp 3839 50
imp 3840 50
all 3841
imp 3842 50
imp 3843 50
all 3844
imp 3845 50
imp 3846 816
imp 3847 50
imp 3848 50
imp 698 3849
imp 3850 50
imp 3851 50
all 3852
imp 3853 50
imp 3854 50
all 3855
imp 3856 50
imp 1102 3857
all 3858
imp 3859 50
imp 1098 3860
imp 3861 50
imp 3862 50
imp 662 3863
imp 3864 50
imp 3865 50
all 3866
imp 3867 50
imp 3868 50
all 3869
imp 3870 50
imp 3829 1234
imp 3872 50
imp 3873 50
imp 3814 3874
imp 3875 50
imp 3876 50
all 3877
imp 3878 50
imp 3879 50
all 3880
imp 3881 50
imp 3882 50
all 3883
imp 3884 50
imp 3885 50
all 3886
imp 3887 50
imp 3888 816
imp 3889 50
imp 3890 50
imp 698 3891
imp 3892 50
imp 3893 50
all 3894
imp 3895 50
imp 3896 50
all 3897
imp 3898 50
imp 1102 3899
all 3900
imp 3901 50
imp 1098 3902
imp 3903 50
imp 3904 50
imp 662 3905
imp 3906 50
imp 3907 50
all 3908
imp 3909 50
imp 3910 50
all 3911
imp 3912 50
imp 3913 50
imp 3871 3914
imp 3915 50
imp 3916 50
all 3917
imp 3918 50
imp 2669 3919
all 3920
imp 3921 50
imp 1079 3922
imp 3923 50
imp 3924 50
imp 1030 3925
imp 3926 50
imp 3927 50
imp 1026 3928
imp 3929 50
imp 3930 50
all 3931
imp 3932 50
imp 3933 50
all 3934
imp 3935 50
imp 3936 50
all 3937
imp 3938 50
imp 3939 50
all 3940
imp 3941 50
imp 1014 3942
imp 3799 3943
imp 3773 3944
imp 577 3945
imp 502 3946
imp 240 3947
all 3948
all 3949
all 3950
all 3951
all 3952
* 702 3646
s 3954
= 124 3955
imp 3956 50
all 3957
imp 3958 50
v n37
* 1 3955
+ 3961 122
= 3960 3962
imp 3963 50
all 3964
imp 3965 50
imp 3966 50
imp 3959 3967
imp 3968 50
* 702 2907
s 3970
= 131 3971
imp 3972 50
all 3973
imp 3974 50
* 1 3971
+ 3976 95
= 3302 3977
imp 3978 50
all 3979
imp 3980 50
imp 3981 50
imp 3975 3982
imp 3983 50
imp 3984 780
imp 3985 50
imp 3986 50
imp 3969 3987
imp 3988 50
imp 3989 50
all 3990
imp 3991 50
imp 3992 50
all 3993
imp 3994 50
imp 3995 50
all 3996
imp 3997 50
imp 3998 50
all 3999
imp 4000 50
imp 4001 816
imp 4002 50
imp 4003 50
imp 698 4004
imp 4005 50
imp 4006 50
all 4007
imp 4008 50
imp 4009 50
all 4010
imp 4011 50
imp 683 4012
all 4013
imp 4014 50
imp 678 4015
imp 4016 50
imp 4017 50
imp 662 4018
imp 4019 50
imp 4020 50
all 4021
imp 4022 50
imp 4023 50
all 4024
imp 4025 50
imp 647 4026
imp 632 4027
all 4028
all 4029
imp 4030 938
imp 4031 50
imp 4032 50
imp 627 4033
imp 4034 50
imp 4035 50
all 4036
imp 4037 50
imp 4038 50
all 4039
imp 4040 50
imp 4041 50
all 4042
imp 4043 50
imp 4044 50
all 4045
imp 4046 50
imp 4047 50
all 4048
imp 4049 50
imp 4050 50
all 4051
imp 4052 50
imp 4053 50
all 4054
imp 4055 50
imp 4056 50
all 4057
imp 4058 50
imp 986 4033
imp 4060 50
imp 4061 50
all 4062
imp 4063 50
imp 4064 50
all 4065
imp 4066 50
imp 4067 50
all 4068
imp 4069 50
imp 4070 50
all 4071
imp 4072 50
imp 4073 50
all 4074
imp 4075 50
imp 4076 50
all 4077
imp 4078 50
imp 4079 50
all 4080
imp 4081 50
imp 4082 50
all 4083
imp 4084 50
* 1106 1908
s 4086
= 124 4087
imp 4088 50
all 4089
imp 4090 50
* 1 4087
+ 4092 122
= 2419 4093
imp 4094 50
all 4095
imp 4096 50
imp 4097 50
imp 4091 4098
imp 4099 50
* 1106 710
s 4101
= 131 4102
imp 4103 50
all 4104
imp 4105 50
* 1 4102
+ 4107 95
= 1399 4108
imp 4109 50
all 4110
imp 4111 50
imp 4112 50
imp 4106 4113
imp 4114 50
imp 4115 1174
imp 4116 50
imp 4117 50
imp 4100 4118
imp 4119 50
imp 4120 50
all 4121
imp 4122 50
imp 4123 50
all 4124
imp 4125 50
imp 4126 50
all 4127
imp 4128 50
imp 4129 50
all 4130
imp 4131 50
imp 4132 816
imp 4133 50
imp 4134 50
imp 698 4135
imp 4136 50
imp 4137 50
all 4138
imp 4139 50
imp 4140 50
all 4141
imp 4142 50
imp 1102 4143
all 4144
imp 4145 50
imp 1098 4146
imp 4147 50
imp 4148 50
imp 662 4149
imp 4150 50
imp 4151 50
all 4152
imp 4153 50
imp 4154 50
all 4155
imp 4156 50
imp 4115 1234
imp 4158 50
imp 4159 50
imp 4100 4160
imp 4161 50
imp 4162 50
all 4163
imp 4164 50
imp 4165 50
all 4166
imp 4167 50
imp 4168 50
all 4169
imp 4170 50
imp 4171 50
all 4172
imp 4173 50
imp 4174 816
imp 4175 50
imp 4176 50
imp 698 4177
imp 4178 50
imp 4179 50
all 4180
imp 4181 50
imp 4182 50
all 4183
imp 4184 50
imp 1102 4185
all 4186
imp 4187 50
imp 1098 4188
imp 4189 50
imp 4190 50
imp 662 4191
imp 4192 50
imp 4193 50
all 4194
imp 4195 50
imp 4196 50
all 4197
imp 4198 50
imp 4199 50
imp 4157 4200
imp 4201 50
imp 4202 50
all 4203
imp 4204 50
imp 1083 4205
all 4206
imp 4207 50
imp 1079 4208
imp 4209 50
imp 4210 50
imp 1030 4211
imp 4212 50
imp 4213 50
imp 1026 4214
imp 4215 50
imp 4216 50
all 4217
imp 4218 50
imp 4219 50
all 4220
imp 4221 50
imp 4222 50
all 4223
imp 4224 50
imp 4225 50
all 4226
imp 4227 50
imp 1014 4228
imp 4085 4229
imp 4059 4230
imp 577 4231
imp 502 4232
imp 240 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
* 702 3960
s 4241
= 124 4242
imp 4243 50
all 4244
imp 4245 50
v n38
* 1 4242
+ 4248 122
= 4247 4249
imp 4250 50
all 4251
imp 4252 50
imp 4253 50
imp 4246 4254
imp 4255 50
= 3646 729
imp 4257 50
all 4258
imp 4259 50
imp 4260 50
imp 726 4261
imp 4262 50
imp 4263 780
imp 4264 50
imp 4265 50
imp 4256 4266
imp 4267 50
imp 4268 50
all 4269
imp 4270 50
imp 4271 50
all 4272
imp 4273 50
imp 4274 50
all 4275
imp 4276 50
imp 4277 50
all 4278
imp 4279 50
imp 4280 816
imp 4281 50
imp 4282 50
imp 698 4283
imp 4284 50
imp 4285 50
all 4286
imp 4287 50
imp 4288 50
all 4289
imp 4290 50
imp 683 4291
all 4292
imp 4293 50
imp 678 4294
imp 4295 50
imp 4296 50
imp 662 4297
imp 4298 50
imp 4299 50
all 4300
imp 4301 50
imp 4302 50
all 4303
imp 4304 50
imp 647 4305
imp 632 4306
all 4307
all 4308
imp 4309 938
imp 4310 50
imp 4311 50
imp 627 4312
imp 4313 50
imp 4314 50
all 4315
imp 4316 50
imp 4317 50
all 4318
imp 4319 50
imp 4320 50
all 4321
imp 4322 50
imp 4323 50
all 4324
imp 4325 50
imp 4326 50
all 4327
imp 4328 50
imp 4329 50
all 4330
imp 4331 50
imp 4332 50
all 4333
imp 4334 50
imp 4335 50
all 4336
imp 4337 50
imp 986 4312
imp 4339 50
imp 4340 50
all 4341
imp 4342 50
imp 4343 50
all 4344
imp 4345 50
imp 4346 50
all 4347
imp 4348 50
imp 4349 50
all 4350
imp 4351 50
imp 4352 50
all 4353
imp 4354 50
imp 4355 50
all 4356
imp 4357 50
imp 4358 50
all 4359
imp 4360 50
imp 4361 50
all 4362
imp 4363 50
* 1106 2419
s 4365
= 124 4366
imp 4367 50
all 4368
imp 4369 50
* 1 4366
+ 4371 122
= 2907 4372
imp 4373 50
all 4374
imp 4375 50
imp 4376 50
imp 4370 4377
imp 4378 50
= 1908 1131
imp 4380 50
all 4381
imp 4382 50
imp 4383 50
imp 1128 4384
imp 4385 50
imp 4386 1174
imp 4387 50
imp 4388 50
imp 4379 4389
imp 4390 50
imp 4391 50
all 4392
imp 4393 50
imp 4394 50
all 4395
imp 4396 50
imp 4397 50
all 4398
imp 4399 50
imp 4400 50
all 4401
imp 4402 50
imp 4403 816
imp 4404 50
imp 4405 50
imp 698 4406
imp 4407 50
imp 4408 50
all 4409
imp 4410 50
imp 4411 50
all 4412
imp 4413 50
imp 1102 4414
all 4415
imp 4416 50
imp 1098 4417
imp 4418 50
imp 4419 50
imp 662 4420
imp 4421 50
imp 4422 50
all 4423
imp 4424 50
imp 4425 50
all 4426
imp 4427 50
imp 4386 1234
imp 4429 50
imp 4430 50
imp 4379 4431
imp 4432 50
imp 4433 50
all 4434
imp 4435 50
imp 4436 50
all 4437
imp 4438 50
imp 4439 50
all 4440
imp 4441 50
imp 4442 50
all 4443
imp 4444 50
imp 4445 816
imp 4446 50
imp 4447 50
imp 698 4448
imp 4449 50
imp 4450 50
all 4451
imp 4452 50
imp 4453 50
all 4454
imp 4455 50
imp 1102 4456
all 4457
imp 4458 50
imp 1098 4459
imp 4460 50
imp 4461 50
imp 662 4462
imp 4463 50
imp 4464 50
all 4465
imp 4466 50
imp 4467 50
all 4468
imp 4469 50
imp 4470 50
imp 4428 4471
imp 4472 50
imp 4473 50
all 4474
imp 4475 50
imp 1083 4476
all 4477
imp 4478 50
imp 1079 4479
imp 4480 50
imp 4481 50
imp 1030 4482
imp 4483 50
imp 4484 50
imp 1026 4485
imp 4486 50
imp 4487 50
all 4488
imp 4489 50
imp 4490 50
all 4491
imp 4492 50
imp 4493 50
all 4494
imp 4495 50
imp 4496 50
all 4497
imp 4498 50
imp 1014 4499
imp 4364 4500
imp 4338 4501
imp 577 4502
imp 502 4503
imp 240 4504
all 4505
all 4506
all 4507
all 4508
all 4509
all 4510
all 4511
* 702 4247
s 4513
= 124 4514
imp 4515 50
all 4516
imp 4517 50
v n39
* 1 4514
+ 4520 122
= 4519 4521
imp 4522 50
all 4523
imp 4524 50
imp 4525 50
imp 4518 4526
imp 4527 50
imp 4528 783
imp 4529 50
imp 4530 50
all 4531
imp 4532 50
imp 4533 50
all 4534
imp 4535 50
imp 4536 50
all 4537
imp 4538 50
imp 4539 50
all 4540
imp 4541 50
imp 4542 816
imp 4543 50
imp 4544 50
imp 698 4545
imp 4546 50
imp 4547 50
all 4548
imp 4549 50
imp 4550 50
all 4551
imp 4552 50
imp 683 4553
all 4554
imp 4555 50
imp 678 4556
imp 4557 50
imp 4558 50
imp 662 4559
imp 4560 50
imp 4561 50
all 4562
imp 4563 50
imp 4564 50
all 4565
imp 4566 50
imp 647 4567
imp 632 4568
all 4569
all 4570
imp 4571 938
imp 4572 50
imp 4573 50
imp 627 4574
imp 4575 50
imp 4576 50
all 4577
imp 4578 50
imp 4579 50
all 4580
imp 4581 50
imp 4582 50
all 4583
imp 4584 50
imp 4585 50
all 4586
imp 4587 50
imp 4588 50
all 4589
imp 4590 50
imp 4591 50
all 4592
imp 4593 50
imp 4594 50
all 4595
imp 4596 50
imp 4597 50
all 4598
imp 4599 50
imp 986 4574
imp 4601 50
imp 4602 50
all 4603
imp 4604 50
imp 4605 50
all 4606
imp 4607 50
imp 4608 50
all 4609
imp 4610 50
imp 4611 50
all 4612
imp 4613 50
imp 4614 50
all 4615
imp 4616 50
imp 4617 50
all 4618
imp 4619 50
imp 4620 50
all 4621
imp 4622 50
imp 4623 50
all 4624
imp 4625 50
* 1106 2907
s 4627
= 124 4628
imp 4629 50
all 4630
imp 4631 50
* 1 4628
+ 4633 122
= 3302 4634
imp 4635 50
all 4636
imp 4637 50
imp 4638 50
imp 4632 4639
imp 4640 50
imp 4641 1177
imp 4642 50
imp 4643 50
all 4644
imp 4645 50
imp 4646 50
all 4647
imp 4648 50
imp 4649 50
all 4650
imp 4651 50
imp 4652 50
all 4653
imp 4654 50
imp 4655 816
imp 4656 50
imp 4657 50
imp 698 4658
imp 4659 50
imp 4660 50
all 4661
imp 4662 50
imp 4663 50
all 4664
imp 4665 50
imp 1102 4666
all 4667
imp 4668 50
imp 1098 4669
imp 4670 50
imp 4671 50
imp 662 4672
imp 4673 50
imp 4674 50
all 4675
imp 4676 50
imp 4677 50
all 4678
imp 4679 50
imp 4641 1237
imp 4681 50
imp 4682 50
all 4683
imp 4684 50
imp 4685 50
all 4686
imp 4687 50
imp 4688 50
all 4689
imp 4690 50
imp 4691 50
all 4692
imp 4693 50
imp 4694 816
imp 4695 50
imp 4696 50
imp 698 4697
imp 4698 50
imp 4699 50
all 4700
imp 4701 50
imp 4702 50
all 4703
imp 4704 50
imp 1102 4705
all 4706
imp 4707 50
imp 1098 4708
imp 4709 50
imp 4710 50
imp 662 4711
imp 4712 50
imp 4713 50
all 4714
imp 4715 50
imp 4716 50
all 4717
imp 4718 50
imp 4719 50
imp 4680 4720
imp 4721 50
imp 4722 50
all 4723
imp 4724 50
imp 1083 4725
all 4726
imp 4727 50
imp 1079 4728
imp 4729 50
imp 4730 50
imp 1030 4731
imp 4732 50
imp 4733 50
imp 1026 4734
imp 4735 50
imp 4736 50
all 4737
imp 4738 50
imp 4739 50
all 4740
imp 4741 50
imp 4742 50
all 4743
imp 4744 50
imp 4745 50
all 4746
imp 4747 50
imp 1014 4748
imp 4626 4749
imp 4600 4750
imp 577 4751
imp 502 4752
imp 240 4753
all 4754
all 4755
all 4756
all 4757
all 4758
all 4759
all 4760
all 4761
v n40
= 4763 712
imp 4764 50
all 4765
imp 4766 50
imp 4767 50
imp 709 4768
imp 4769 50
imp 4770 783
imp 4771 50
imp 4772 50
all 4773
imp 4774 50
imp 4775 50
all 4776
imp 4777 50
imp 4778 50
all 4779
imp 4780 50
imp 4781 50
all 4782
imp 4783 50
imp 4784 816
imp 4785 50
imp 4786 50
imp 698 4787
imp 4788 50
imp 4789 50
all 4790
imp 4791 50
imp 4792 50
all 4793
imp 4794 50
imp 683 4795
all 4796
imp 4797 50
imp 678 4798
imp 4799 50
imp 4800 50
imp 662 4801
imp 4802 50
imp 4803 50
all 4804
imp 4805 50
imp 4806 50
all 4807
imp 4808 50
imp 647 4809
imp 632 4810
all 4811
all 4812
imp 4813 938
imp 4814 50
imp 4815 50
imp 627 4816
imp 4817 50
imp 4818 50
all 4819
imp 4820 50
imp 4821 50
all 4822
imp 4823 50
imp 4824 50
all 4825
imp 4826 50
imp 4827 50
all 4828
imp 4829 50
imp 4830 50
all 4831
imp 4832 50
imp 4833 50
all 4834
imp 4835 50
imp 4836 50
all 4837
imp 4838 50
imp 4839 50
all 4840
imp 4841 50
imp 986 4816
imp 4843 50
imp 4844 50
all 4845
imp 4846 50
imp 4847 50
all 4848
imp 4849 50
imp 4850 50
all 4851
imp 4852 50
imp 4853 50
all 4854
imp 4855 50
imp 4856 50
all 4857
imp 4858 50
imp 4859 50
all 4860
imp 4861 50
imp 4862 50
all 4863
imp 4864 50
imp 4865 50
all 4866
imp 4867 50
= 3646 1115
imp 4869 50
all 4870
imp 4871 50
imp 4872 50
imp 1112 4873
imp 4874 50
imp 4875 1177
imp 4876 50
imp 4877 50
all 4878
imp 4879 50
imp 4880 50
all 4881
imp 4882 50
imp 4883 50
all 4884
imp 4885 50
imp 4886 50
all 4887
imp 4888 50
imp 4889 816
imp 4890 50
imp 4891 50
imp 698 4892
imp 4893 50
imp 4894 50
all 4895
imp 4896 50
imp 4897 50
all 4898
imp 4899 50
imp 1102 4900
all 4901
imp 4902 50
imp 1098 4903
imp 4904 50
imp 4905 50
imp 662 4906
imp 4907 50
imp 4908 50
all 4909
imp 4910 50
imp 4911 50
all 4912
imp 4913 50
imp 4875 1237
imp 4915 50
imp 4916 50
all 4917
imp 4918 50
imp 4919 50
all 4920
imp 4921 50
imp 4922 50
all 4923
imp 4924 50
imp 4925 50
all 4926
imp 4927 50
imp 4928 816
imp 4929 50
imp 4930 50
imp 698 4931
imp 4932 50
imp 4933 50
all 4934
imp 4935 50
imp 4936 50
all 4937
imp 4938 50
imp 1102 4939
all 4940
imp 4941 50
imp 1098 4942
imp 4943 50
imp 4944 50
imp 662 4945
imp 4946 50
imp 4947 50
all 4948
imp 4949 50
imp 4950 50
all 4951
imp 4952 50
imp 4953 50
imp 4914 4954
imp 4955 50
imp 4956 50
all 4957
imp 4958 50
imp 1083 4959
all 4960
imp 4961 50
imp 1079 4962
imp 4963 50
imp 4964 50
imp 1030 4965
imp 4966 50
imp 4967 50
imp 1026 4968
imp 4969 50
imp 4970 50
all 4971
imp 4972 50
imp 4973 50
all 4974
imp 4975 50
imp 4976 50
all 4977
imp 4978 50
imp 4979 50
all 4980
imp 4981 50
imp 1014 4982
imp 4868 4983
imp 4842 4984
imp 577 4985
imp 502 4986
imp 240 4987
all 4988
all 4989
all 4990
all 4991
all 4992
all 4993
all 4994
all 4995
all 4996
hyp
spec 1321 125 4998
spec 4997 139 4999
spec 4762 132 5000
spec 4512 155 5001
spec 4240 105 5002
spec 3953 249 5003
spec 3635 122 5004
spec 3242 95 5005
spec 2847 17 5006
spec 2347 5 5007
spec 1833 1 5008
mp 240 5009 4998
mp 502 5010 4998
mp 577 5011 4998
gen 5012
gen 5013
gen 5014
gen 5015
gen 5016
gen 5017
gen 5018
gen 5019
gen 5020
gen 5021
gen 5022
intro 5023
intro 5024
intro 5025
intro 5026
= 7 581
imp 5028 50
all 5029
imp 5030 50
imp 647 5031
imp 3099 5032
all 5033
all 5034
imp 551 5031
imp 3099 5036
all 5037
all 5038
imp 1153 777
imp 5040 50
imp 5041 50
imp 736 5042
imp 5043 50
imp 5044 50
imp 719 5045
imp 5046 50
imp 5047 50
all 5048
imp 5049 50
imp 5050 50
all 5051
imp 5052 50
imp 5053 50
all 5054
imp 5055 50
imp 5056 50
all 5057
imp 5058 50
imp 5059 816
imp 5060 50
imp 5061 50
imp 698 5062
imp 5063 50
imp 5064 50
all 5065
imp 5066 50
imp 5067 50
all 5068
imp 5069 50
imp 683 5070
all 5071
imp 5072 50
imp 678 5073
imp 5074 50
imp 5075 50
imp 662 5076
imp 5077 50
imp 5078 50
all 5079
imp 5080 50
imp 5081 50
all 5082
imp 5083 50
imp 1231 777
imp 5085 50
imp 5086 50
imp 736 5087
imp 5088 50
imp 5089 50
imp 719 5090
imp 5091 50
imp 5092 50
all 5093
imp 5094 50
imp 5095 50
all 5096
imp 5097 50
imp 5098 50
all 5099
imp 5100 50
imp 5101 50
all 5102
imp 5103 50
imp 5104 816
imp 5105 50
imp 5106 50
imp 698 5107
imp 5108 50
imp 5109 50
all 5110
imp 5111 50
imp 5112 50
all 5113
imp 5114 50
imp 683 5115
all 5116
imp 5117 50
imp 678 5118
imp 5119 50
imp 5120 50
imp 662 5121
imp 5122 50
imp 5123 50
all 5124
imp 5125 50
imp 5126 50
all 5127
imp 5128 50
imp 5129 50
imp 5084 5130
imp 5131 50
imp 5132 50
all 5133
imp 5134 50
imp 1657 5135
all 5136
imp 5137 50
imp 3120 5138
imp 5139 50
imp 5140 50
imp 5039 5141
imp 5142 50
imp 5143 50
imp 5035 5144
imp 5145 50
imp 5146 50
all 5147
imp 5148 50
imp 5149 50
all 5150
imp 5151 50
imp 5152 50
all 5153
imp 5154 50
imp 5155 50
all 5156
imp 5157 50
= 7 607
imp 5159 50
all 5160
imp 5161 50
imp 647 5162
imp 632 5163
all 5164
all 5165
imp 551 5162
imp 632 5167
all 5168
all 5169
imp 1153 1441
imp 5171 50
imp 5172 50
imp 1423 5173
imp 5174 50
imp 5175 50
imp 1408 5176
imp 5177 50
imp 5178 50
all 5179
imp 5180 50
imp 5181 50
all 5182
imp 5183 50
imp 5184 50
all 5185
imp 5186 50
imp 5187 50
all 5188
imp 5189 50
imp 5190 816
imp 5191 50
imp 5192 50
imp 698 5193
imp 5194 50
imp 5195 50
all 5196
imp 5197 50
imp 5198 50
all 5199
imp 5200 50
imp 1389 5201
all 5202
imp 5203 50
imp 1384 5204
imp 5205 50
imp 5206 50
imp 662 5207
imp 5208 50
imp 5209 50
all 5210
imp 5211 50
imp 5212 50
all 5213
imp 5214 50
imp 1231 1441
imp 5216 50
imp 5217 50
imp 1423 5218
imp 5219 50
imp 5220 50
imp 1408 5221
imp 5222 50
imp 5223 50
all 5224
imp 5225 50
imp 5226 50
all 5227
imp 5228 50
imp 5229 50
all 5230
imp 5231 50
imp 5232 50
all 5233
imp 5234 50
imp 5235 816
imp 5236 50
imp 5237 50
imp 698 5238
imp 5239 50
imp 5240 50
all 5241
imp 5242 50
imp 5243 50
all 5244
imp 5245 50
imp 1389 5246
all 5247
imp 5248 50
imp 1384 5249
imp 5250 50
imp 5251 50
imp 662 5252
imp 5253 50
imp 5254 50
all 5255
imp 5256 50
imp 5257 50
all 5258
imp 5259 50
imp 5260 50
imp 5215 5261
imp 5262 50
imp 5263 50
all 5264
imp 5265 50
imp 2170 5266
all 5267
imp 5268 50
imp 3512 5269
imp 5270 50
imp 5271 50
imp 5170 5272
imp 5273 50
imp 5274 50
imp 5166 5275
imp 5276 50
imp 5277 50
all 5278
imp 5279 50
imp 5280 50
all 5281
imp 5282 50
imp 5283 50
all 5284
imp 5285 50
imp 5286 50
all 5287
imp 5288 50
= 7 602
imp 5290 50
all 5291
imp 5292 50
imp 647 5293
imp 1368 5294
all 5295
all 5296
imp 551 5293
imp 1368 5298
all 5299
all 5300
= 131 679
imp 5302 50
all 5303
imp 5304 50
imp 5305 1068
imp 5306 50
imp 5307 50
all 5308
imp 5309 50
imp 5310 50
all 5311
imp 5312 50
imp 5313 50
all 5314
imp 5315 50
imp 1153 1950
imp 5317 50
imp 5318 50
imp 1932 5319
imp 5320 50
imp 5321 50
imp 1917 5322
imp 5323 50
imp 5324 50
all 5325
imp 5326 50
imp 5327 50
all 5328
imp 5329 50
imp 5330 50
all 5331
imp 5332 50
imp 5333 50
all 5334
imp 5335 50
imp 5336 816
imp 5337 50
imp 5338 50
imp 698 5339
imp 5340 50
imp 5341 50
all 5342
imp 5343 50
imp 5344 50
all 5345
imp 5346 50
imp 1898 5347
all 5348
imp 5349 50
imp 1894 5350
imp 5351 50
imp 5352 50
imp 662 5353
imp 5354 50
imp 5355 50
all 5356
imp 5357 50
imp 5358 50
all 5359
imp 5360 50
imp 1231 1950
imp 5362 50
imp 5363 50
imp 1932 5364
imp 5365 50
imp 5366 50
imp 1917 5367
imp 5368 50
imp 5369 50
all 5370
imp 5371 50
imp 5372 50
all 5373
imp 5374 50
imp 5375 50
all 5376
imp 5377 50
imp 5378 50
all 5379
imp 5380 50
imp 5381 816
imp 5382 50
imp 5383 50
imp 698 5384
imp 5385 50
imp 5386 50
all 5387
imp 5388 50
imp 5389 50
all 5390
imp 5391 50
imp 1898 5392
all 5393
imp 5394 50
imp 1894 5395
imp 5396 50
imp 5397 50
imp 662 5398
imp 5399 50
imp 5400 50
all 5401
imp 5402 50
imp 5403 50
all 5404
imp 5405 50
imp 5406 50
imp 5361 5407
imp 5408 50
imp 5409 50
all 5410
imp 5411 50
imp 2669 5412
all 5413
imp 5414 50
imp 5316 5415
imp 5416 50
imp 5417 50
imp 5301 5418
imp 5419 50
imp 5420 50
imp 5297 5421
imp 5422 50
imp 5423 50
all 5424
imp 5425 50
imp 5426 50
all 5427
imp 5428 50
imp 5429 50
all 5430
imp 5431 50
imp 5432 50
all 5433
imp 5434 50
= 7 1340
imp 5436 50
all 5437
imp 5438 50
imp 647 5439
imp 1878 5440
all 5441
all 5442
imp 551 5439
imp 1878 5444
all 5445
all 5446
= 131 1385
imp 5448 50
all 5449
imp 5450 50
imp 5451 1068
imp 5452 50
imp 5453 50
all 5454
imp 5455 50
imp 5456 50
all 5457
imp 5458 50
imp 5459 50
all 5460
imp 5461 50
imp 1153 2461
imp 5463 50
imp 5464 50
imp 2443 5465
imp 5466 50
imp 5467 50
imp 2428 5468
imp 5469 50
imp 5470 50
all 5471
imp 5472 50
imp 5473 50
all 5474
imp 5475 50
imp 5476 50
all 5477
imp 5478 50
imp 5479 50
all 5480
imp 5481 50
imp 5482 816
imp 5483 50
imp 5484 50
imp 698 5485
imp 5486 50
imp 5487 50
all 5488
imp 5489 50
imp 5490 50
all 5491
imp 5492 50
imp 2409 5493
all 5494
imp 5495 50
imp 2405 5496
imp 5497 50
imp 5498 50
imp 662 5499
imp 5500 50
imp 5501 50
all 5502
imp 5503 50
imp 5504 50
all 5505
imp 5506 50
imp 1231 2461
imp 5508 50
imp 5509 50
imp 2443 5510
imp 5511 50
imp 5512 50
imp 2428 5513
imp 5514 50
imp 5515 50
all 5516
imp 5517 50
imp 5518 50
all 5519
imp 5520 50
imp 5521 50
all 5522
imp 5523 50
imp 5524 50
all 5525
imp 5526 50
imp 5527 816
imp 5528 50
imp 5529 50
imp 698 5530
imp 5531 50
imp 5532 50
all 5533
imp 5534 50
imp 5535 50
all 5536
imp 5537 50
imp 2409 5538
all 5539
imp 5540 50
imp 2405 5541
imp 5542 50
imp 5543 50
imp 662 5544
imp 5545 50
imp 5546 50
all 5547
imp 5548 50
imp 5549 50
all 5550
imp 5551 50
imp 5552 50
imp 5507 5553
imp 5554 50
imp 5555 50
all 5556
imp 5557 50
imp 683 5558
all 5559
imp 5560 50
imp 5462 5561
imp 5562 50
imp 5563 50
imp 5447 5564
imp 5565 50
imp 5566 50
imp 5443 5567
imp 5568 50
imp 5569 50
all 5570
imp 5571 50
imp 5572 50
all 5573
imp 5574 50
imp 5575 50
all 5576
imp 5577 50
imp 5578 50
all 5579
imp 5580 50
= 7 663
imp 5582 50
all 5583
imp 5584 50
imp 647 5585
imp 2389 5586
all 5587
all 5588
imp 551 5585
imp 2389 5590
all 5591
all 5592
= 131 1103
imp 5594 50
all 5595
imp 5596 50
imp 5597 1068
imp 5598 50
imp 5599 50
all 5600
imp 5601 50
imp 5602 50
all 5603
imp 5604 50
imp 5605 50
all 5606
imp 5607 50
= 25 720
imp 5609 50
all 5610
imp 5611 50
= 8 1113
imp 5612 5613
+ 720 1
= 5615 17
imp 5616 50
all 5617
imp 5618 50
imp 5619 68
imp 5620 50
imp 5614 5621
imp 5622 50
imp 5623 774
imp 5624 50
imp 5625 50
imp 1153 5626
imp 5627 50
imp 5628 50
imp 2931 5629
imp 5630 50
imp 5631 50
imp 2916 5632
imp 5633 50
imp 5634 50
all 5635
imp 5636 50
imp 5637 50
all 5638
imp 5639 50
imp 5640 50
all 5641
imp 5642 50
imp 5643 50
all 5644
imp 5645 50
imp 5646 816
imp 5647 50
imp 5648 50
imp 698 5649
imp 5650 50
imp 5651 50
all 5652
imp 5653 50
imp 5654 50
all 5655
imp 5656 50
imp 2897 5657
all 5658
imp 5659 50
imp 2893 5660
imp 5661 50
imp 5662 50
imp 662 5663
imp 5664 50
imp 5665 50
all 5666
imp 5667 50
imp 5668 50
all 5669
imp 5670 50
imp 1231 5626
imp 5672 50
imp 5673 50
imp 2931 5674
imp 5675 50
imp 5676 50
imp 2916 5677
imp 5678 50
imp 5679 50
all 5680
imp 5681 50
imp 5682 50
all 5683
imp 5684 50
imp 5685 50
all 5686
imp 5687 50
imp 5688 50
all 5689
imp 5690 50
imp 5691 816
imp 5692 50
imp 5693 50
imp 698 5694
imp 5695 50
imp 5696 50
all 5697
imp 5698 50
imp 5699 50
all 5700
imp 5701 50
imp 2897 5702
all 5703
imp 5704 50
imp 2893 5705
imp 5706 50
imp 5707 50
imp 662 5708
imp 5709 50
imp 5710 50
all 5711
imp 5712 50
imp 5713 50
all 5714
imp 5715 50
imp 5716 50
imp 5671 5717
imp 5718 50
imp 5719 50
all 5720
imp 5721 50
imp 1389 5722
all 5723
imp 5724 50
imp 5608 5725
imp 5726 50
imp 5727 50
imp 5593 5728
imp 5729 50
imp 5730 50
imp 5589 5731
imp 5732 50
imp 5733 50
all 5734
imp 5735 50
imp 5736 50
all 5737
imp 5738 50
imp 5739 50
all 5740
imp 5741 50
imp 5742 50
all 5743
imp 5744 50
+ 663 1
* 2878 249
s 5747
= 5746 5748
imp 5749 50
all 5750
imp 5751 50
* 1 5748
+ 5753 597
= 105 5754
imp 5755 50
all 5756
imp 5757 50
imp 5758 50
imp 5752 5759
imp 5760 50
= 124 1113
imp 5762 50
all 5763
imp 5764 50
s 1129
= 131 5766
imp 5767 50
all 5768
imp 5769 50
+ 3274 17
= 1 5771
imp 5772 50
imp 5770 5773
imp 5774 50
imp 332 5775
imp 317 5776
imp 403 5777
imp 5765 5778
all 5779
all 5780
all 5781
all 5782
imp 5783 50
imp 5761 5784
imp 5785 50
imp 5786 50
imp 264 5787
imp 5788 50
= 60 699
imp 5790 50
all 5791
imp 5792 50
s 1113
* 5794 5
s 5795
= 131 5796
imp 5797 50
all 5798
imp 5799 50
* 1 5796
+ 5801 95
= 17 5802
imp 5803 50
all 5804
imp 5805 50
imp 5806 50
imp 5800 5807
imp 5808 50
= 7 720
imp 5810 50
all 5811
imp 5812 50
* 181 2419
+ 5814 155
s 5815
* 5816 3960
s 5817
= 124 5818
imp 5819 50
all 5820
imp 5821 50
* 1 5818
+ 5823 122
= 4247 5824
imp 5825 50
all 5826
imp 5827 50
imp 5828 50
imp 5822 5829
imp 5830 50
* 5816 3302
s 5832
= 131 5833
imp 5834 50
all 5835
imp 5836 50
* 1 5833
+ 5838 95
= 3646 5839
imp 5840 50
all 5841
imp 5842 50
imp 5843 50
imp 5837 5844
imp 5845 50
= 25 1399
imp 5847 50
all 5848
imp 5849 50
= 8 710
imp 5850 5851
+ 1399 1
= 5853 17
imp 5854 50
all 5855
imp 5856 50
imp 5857 68
imp 5858 50
imp 5852 5859
imp 5860 50
imp 5861 774
imp 5862 50
imp 5863 50
imp 752 5864
imp 5865 50
imp 5866 50
imp 5846 5867
imp 5868 50
imp 5869 50
imp 5831 5870
imp 5871 50
imp 5872 50
all 5873
imp 5874 50
imp 5875 50
all 5876
imp 5877 50
imp 5878 50
all 5879
imp 5880 50
imp 5881 50
all 5882
imp 5883 50
imp 5884 816
imp 5885 50
imp 5886 50
imp 698 5887
imp 5888 50
imp 5889 50
all 5890
imp 5891 50
imp 5892 50
all 5893
imp 5894 50
imp 5813 5895
all 5896
imp 5897 50
imp 5809 5898
imp 5899 50
imp 5900 50
imp 662 5901
imp 5902 50
imp 5903 50
all 5904
imp 5905 50
imp 5906 50
all 5907
imp 5908 50
imp 647 5909
imp 5793 5910
all 5911
all 5912
+ 1340 1
= 5914 3275
imp 5915 50
all 5916
imp 5917 50
+ 3280 628
= 17 5919
imp 5920 50
all 5921
imp 5922 50
imp 5923 50
imp 5918 5924
imp 5925 50
= 124 720
imp 5927 50
all 5928
imp 5929 50
* 1113 699
* 5931 1129
s 5932
= 131 5933
imp 5934 50
all 5935
imp 5936 50
* 699 1129
* 5938 753
s 5939
* 5940 5
+ 5941 17
= 1 5942
imp 5943 50
imp 5937 5944
imp 5945 50
imp 907 5946
imp 892 5947
imp 877 5948
imp 5930 5949
all 5950
all 5951
all 5952
all 5953
imp 5954 50
imp 5926 5955
imp 5956 50
imp 5957 50
imp 662 5958
imp 5959 50
imp 5960 50
imp 5913 5961
imp 5962 50
imp 5963 50
imp 5789 5964
imp 5965 50
imp 5966 50
all 5967
imp 5968 50
imp 5969 50
all 5970
imp 5971 50
imp 5972 50
all 5973
imp 5974 50
imp 5975 50
all 5976
imp 5977 50
imp 5978 50
all 5979
imp 5980 50
imp 5981 50
all 5982
imp 5983 50
imp 5984 50
all 5985
imp 5986 50
imp 5987 50
all 5988
= 7 1369
imp 5990 50
all 5991
imp 5992 50
imp 647 5993
imp 2877 5994
all 5995
all 5996
imp 551 5993
imp 2877 5998
all 5999
all 6000
= 131 758
imp 6002 50
all 6003
imp 6004 50
imp 6005 1068
imp 6006 50
imp 6007 50
all 6008
imp 6009 50
imp 6010 50
all 6011
imp 6012 50
imp 6013 50
all 6014
imp 6015 50
= 25 727
imp 6017 50
all 6018
imp 6019 50
= 8 720
imp 6020 6021
+ 727 1
= 6023 17
imp 6024 50
all 6025
imp 6026 50
imp 6027 68
imp 6028 50
imp 6022 6029
imp 6030 50
imp 6031 774
imp 6032 50
imp 6033 50
imp 1153 6034
imp 6035 50
imp 6036 50
imp 3326 6037
imp 6038 50
imp 6039 50
imp 3311 6040
imp 6041 50
imp 6042 50
all 6043
imp 6044 50
imp 6045 50
all 6046
imp 6047 50
imp 6048 50
all 6049
imp 6050 50
imp 6051 50
all 6052
imp 6053 50
imp 6054 816
imp 6055 50
imp 6056 50
imp 698 6057
imp 6058 50
imp 6059 50
all 6060
imp 6061 50
imp 6062 50
all 6063
imp 6064 50
imp 3292 6065
all 6066
imp 6067 50
imp 3288 6068
imp 6069 50
imp 6070 50
imp 662 6071
imp 6072 50
imp 6073 50
all 6074
imp 6075 50
imp 6076 50
all 6077
imp 6078 50
imp 1231 6034
imp 6080 50
imp 6081 50
imp 3326 6082
imp 6083 50
imp 6084 50
imp 3311 6085
imp 6086 50
imp 6087 50
all 6088
imp 6089 50
imp 6090 50
all 6091
imp 6092 50
imp 6093 50
all 6094
imp 6095 50
imp 6096 50
all 6097
imp 6098 50
imp 6099 816
imp 6100 50
imp 6101 50
imp 698 6102
imp 6103 50
imp 6104 50
all 6105
imp 6106 50
imp 6107 50
all 6108
imp 6109 50
imp 3292 6110
all 6111
imp 6112 50
imp 3288 6113
imp 6114 50
imp 6115 50
imp 662 6116
imp 6117 50
imp 6118 50
all 6119
imp 6120 50
imp 6121 50
all 6122
imp 6123 50
imp 6124 50
imp 6079 6125
imp 6126 50
imp 6127 50
all 6128
imp 6129 50
imp 1898 6130
all 6131
imp 6132 50
imp 6016 6133
imp 6134 50
imp 6135 50
imp 6001 6136
imp 6137 50
imp 6138 50
imp 5997 6139
imp 6140 50
imp 6141 50
all 6142
imp 6143 50
imp 6144 50
all 6145
imp 6146 50
imp 6147 50
all 6148
imp 6149 50
imp 6150 50
all 6151
imp 6152 50
= 7 1879
imp 6154 50
all 6155
imp 6156 50
imp 647 6157
imp 3272 6158
all 6159
all 6160
imp 551 6157
imp 3272 6162
all 6163
all 6164
= 131 753
imp 6166 50
all 6167
imp 6168 50
imp 6169 1068
imp 6170 50
imp 6171 50
all 6172
imp 6173 50
imp 6174 50
all 6175
imp 6176 50
imp 6177 50
all 6178
imp 6179 50
* 5766 5
s 6181
= 131 6182
imp 6183 50
all 6184
imp 6185 50
* 1 6182
+ 6187 95
= 17 6188
imp 6189 50
all 6190
imp 6191 50
imp 6192 50
imp 6186 6193
imp 6194 50
= 7 699
imp 6196 50
all 6197
imp 6198 50
* 181 1399
+ 6200 155
s 6201
* 6202 3302
s 6203
= 124 6204
imp 6205 50
all 6206
imp 6207 50
* 1 6204
+ 6209 122
= 3646 6210
imp 6211 50
all 6212
imp 6213 50
imp 6214 50
imp 6208 6215
imp 6216 50
* 6202 2419
s 6218
= 131 6219
imp 6220 50
all 6221
imp 6222 50
* 1 6219
+ 6224 95
= 2907 6225
imp 6226 50
all 6227
imp 6228 50
imp 6229 50
imp 6223 6230
imp 6231 50
= 25 703
imp 6233 50
all 6234
imp 6235 50
= 8 727
imp 6236 6237
+ 703 1
= 6239 17
imp 6240 50
all 6241
imp 6242 50
imp 6243 68
imp 6244 50
imp 6238 6245
imp 6246 50
imp 6247 774
imp 6248 50
imp 6249 50
imp 1153 6250
imp 6251 50
imp 6252 50
imp 6232 6253
imp 6254 50
imp 6255 50
imp 6217 6256
imp 6257 50
imp 6258 50
all 6259
imp 6260 50
imp 6261 50
all 6262
imp 6263 50
imp 6264 50
all 6265
imp 6266 50
imp 6267 50
all 6268
imp 6269 50
imp 6270 816
imp 6271 50
imp 6272 50
imp 698 6273
imp 6274 50
imp 6275 50
all 6276
imp 6277 50
imp 6278 50
all 6279
imp 6280 50
imp 6199 6281
all 6282
imp 6283 50
imp 6195 6284
imp 6285 50
imp 6286 50
imp 662 6287
imp 6288 50
imp 6289 50
all 6290
imp 6291 50
imp 6292 50
all 6293
imp 6294 50
imp 1231 6250
imp 6296 50
imp 6297 50
imp 6232 6298
imp 6299 50
imp 6300 50
imp 6217 6301
imp 6302 50
imp 6303 50
all 6304
imp 6305 50
imp 6306 50
all 6307
imp 6308 50
imp 6309 50
all 6310
imp 6311 50
imp 6312 50
all 6313
imp 6314 50
imp 6315 816
imp 6316 50
imp 6317 50
imp 698 6318
imp 6319 50
imp 6320 50
all 6321
imp 6322 50
imp 6323 50
all 6324
imp 6325 50
imp 6199 6326
all 6327
imp 6328 50
imp 6195 6329
imp 6330 50
imp 6331 50
imp 662 6332
imp 6333 50
imp 6334 50
all 6335
imp 6336 50
imp 6337 50
all 6338
imp 6339 50
imp 6340 50
imp 6295 6341
imp 6342 50
imp 6343 50
all 6344
imp 6345 50
imp 2409 6346
all 6347
imp 6348 50
imp 6180 6349
imp 6350 50
imp 6351 50
imp 6165 6352
imp 6353 50
imp 6354 50
imp 6161 6355
imp 6356 50
imp 6357 50
all 6358
imp 6359 50
imp 6360 50
all 6361
imp 6362 50
imp 6363 50
all 6364
imp 6365 50
imp 6366 50
all 6367
imp 6368 50
= 7 2390
imp 6370 50
all 6371
imp 6372 50
imp 647 6373
imp 3639 6374
all 6375
all 6376
imp 551 6373
imp 3639 6378
all 6379
all 6380
= 131 1129
imp 6382 50
all 6383
imp 6384 50
imp 6385 1068
imp 6386 50
imp 6387 50
all 6388
imp 6389 50
imp 6390 50
all 6391
imp 6392 50
imp 6393 50
all 6394
imp 6395 50
s 699
* 6397 5
s 6398
= 131 6399
imp 6400 50
all 6401
imp 6402 50
* 1 6399
+ 6404 95
= 17 6405
imp 6406 50
all 6407
imp 6408 50
imp 6409 50
imp 6403 6410
imp 6411 50
= 7 1113
imp 6413 50
all 6414
imp 6415 50
* 181 1908
+ 6417 155
s 6418
* 6419 3646
s 6420
= 124 6421
imp 6422 50
all 6423
imp 6424 50
* 1 6421
+ 6426 122
= 3960 6427
imp 6428 50
all 6429
imp 6430 50
imp 6431 50
imp 6425 6432
imp 6433 50
* 6419 2907
s 6435
= 131 6436
imp 6437 50
all 6438
imp 6439 50
* 1 6436
+ 6441 95
= 3302 6442
imp 6443 50
all 6444
imp 6445 50
imp 6446 50
imp 6440 6447
imp 6448 50
= 25 710
imp 6450 50
all 6451
imp 6452 50
= 8 703
imp 6453 6454
+ 710 1
= 6456 17
imp 6457 50
all 6458
imp 6459 50
imp 6460 68
imp 6461 50
imp 6455 6462
imp 6463 50
imp 6464 774
imp 6465 50
imp 6466 50
imp 1153 6467
imp 6468 50
imp 6469 50
imp 6449 6470
imp 6471 50
imp 6472 50
imp 6434 6473
imp 6474 50
imp 6475 50
all 6476
imp 6477 50
imp 6478 50
all 6479
imp 6480 50
imp 6481 50
all 6482
imp 6483 50
imp 6484 50
all 6485
imp 6486 50
imp 6487 816
imp 6488 50
imp 6489 50
imp 698 6490
imp 6491 50
imp 6492 50
all 6493
imp 6494 50
imp 6495 50
all 6496
imp 6497 50
imp 6416 6498
all 6499
imp 6500 50
imp 6412 6501
imp 6502 50
imp 6503 50
imp 662 6504
imp 6505 50
imp 6506 50
all 6507
imp 6508 50
imp 6509 50
all 6510
imp 6511 50
imp 1231 6467
imp 6513 50
imp 6514 50
imp 6449 6515
imp 6516 50
imp 6517 50
imp 6434 6518
imp 6519 50
imp 6520 50
all 6521
imp 6522 50
imp 6523 50
all 6524
imp 6525 50
imp 6526 50
all 6527
imp 6528 50
imp 6529 50
all 6530
imp 6531 50
imp 6532 816
imp 6533 50
imp 6534 50
imp 698 6535
imp 6536 50
imp 6537 50
all 6538
imp 6539 50
imp 6540 50
all 6541
imp 6542 50
imp 6416 6543
all 6544
imp 6545 50
imp 6412 6546
imp 6547 50
imp 6548 50
imp 662 6549
imp 6550 50
imp 6551 50
all 6552
imp 6553 50
imp 6554 50
all 6555
imp 6556 50
imp 6557 50
imp 6512 6558
imp 6559 50
imp 6560 50
all 6561
imp 6562 50
imp 2897 6563
all 6564
imp 6565 50
imp 6396 6566
imp 6567 50
imp 6568 50
imp 6381 6569
imp 6570 50
imp 6571 50
imp 6377 6572
imp 6573 50
imp 6574 50
all 6575
imp 6576 50
imp 6577 50
all 6578
imp 6579 50
imp 6580 50
all 6581
imp 6582 50
imp 6583 50
all 6584
imp 6585 50
= 60 1129
imp 6587 50
all 6588
imp 6589 50
= 7 2878
imp 6591 50
all 6592
imp 6593 50
imp 647 6594
imp 6590 6595
all 6596
all 6597
imp 551 6594
imp 6590 6599
all 6600
all 6601
= 131 699
imp 6603 50
all 6604
imp 6605 50
imp 6606 1068
imp 6607 50
imp 6608 50
all 6609
imp 6610 50
imp 6611 50
all 6612
imp 6613 50
imp 6614 50
all 6615
imp 6616 50
imp 1153 5864
imp 6618 50
imp 6619 50
imp 5846 6620
imp 6621 50
imp 6622 50
imp 5831 6623
imp 6624 50
imp 6625 50
all 6626
imp 6627 50
imp 6628 50
all 6629
imp 6630 50
imp 6631 50
all 6632
imp 6633 50
imp 6634 50
all 6635
imp 6636 50
imp 6637 816
imp 6638 50
imp 6639 50
imp 698 6640
imp 6641 50
imp 6642 50
all 6643
imp 6644 50
imp 6645 50
all 6646
imp 6647 50
imp 5813 6648
all 6649
imp 6650 50
imp 5809 6651
imp 6652 50
imp 6653 50
imp 662 6654
imp 6655 50
imp 6656 50
all 6657
imp 6658 50
imp 6659 50
all 6660
imp 6661 50
imp 1231 5864
imp 6663 50
imp 6664 50
imp 5846 6665
imp 6666 50
imp 6667 50
imp 5831 6668
imp 6669 50
imp 6670 50
all 6671
imp 6672 50
imp 6673 50
all 6674
imp 6675 50
imp 6676 50
all 6677
imp 6678 50
imp 6679 50
all 6680
imp 6681 50
imp 6682 816
imp 6683 50
imp 6684 50
imp 698 6685
imp 6686 50
imp 6687 50
all 6688
imp 6689 50
imp 6690 50
all 6691
imp 6692 50
imp 5813 6693
all 6694
imp 6695 50
imp 5809 6696
imp 6697 50
imp 6698 50
imp 662 6699
imp 6700 50
imp 6701 50
all 6702
imp 6703 50
imp 6704 50
all 6705
imp 6706 50
imp 6707 50
imp 6662 6708
imp 6709 50
imp 6710 50
all 6711
imp 6712 50
imp 3292 6713
all 6714
imp 6715 50
imp 6617 6716
imp 6717 50
imp 6718 50
imp 6602 6719
imp 6720 50
imp 6721 50
imp 6598 6722
imp 6723 50
imp 6724 50
all 6725
imp 6726 50
imp 6727 50
all 6728
imp 6729 50
imp 6730 50
all 6731
imp 6732 50
imp 6733 50
all 6734
imp 6735 50
= 7 3273
imp 6737 50
all 6738
imp 6739 50
imp 647 6740
imp 5793 6741
all 6742
all 6743
imp 551 6740
imp 5793 6745
all 6746
all 6747
= 131 1113
imp 6749 50
all 6750
imp 6751 50
imp 6752 1068
imp 6753 50
imp 6754 50
all 6755
imp 6756 50
imp 6757 50
all 6758
imp 6759 50
imp 6760 50
all 6761
imp 6762 50
s 720
* 6764 5
s 6765
= 131 6766
imp 6767 50
all 6768
imp 6769 50
* 1 6766
+ 6771 95
= 17 6772
imp 6773 50
all 6774
imp 6775 50
imp 6776 50
imp 6770 6777
imp 6778 50
= 7 727
imp 6780 50
all 6781
imp 6782 50
* 181 2907
+ 6784 155
s 6785
* 6786 4247
s 6787
= 124 6788
imp 6789 50
all 6790
imp 6791 50
* 1 6788
+ 6793 122
= 4519 6794
imp 6795 50
all 6796
imp 6797 50
imp 6798 50
imp 6792 6799
imp 6800 50
* 6786 3646
s 6802
= 131 6803
imp 6804 50
all 6805
imp 6806 50
* 1 6803
+ 6808 95
= 3960 6809
imp 6810 50
all 6811
imp 6812 50
imp 6813 50
imp 6807 6814
imp 6815 50
= 25 1908
imp 6817 50
all 6818
imp 6819 50
= 8 1399
imp 6820 6821
+ 1908 1
= 6823 17
imp 6824 50
all 6825
imp 6826 50
imp 6827 68
imp 6828 50
imp 6822 6829
imp 6830 50
imp 6831 774
imp 6832 50
imp 6833 50
imp 1153 6834
imp 6835 50
imp 6836 50
imp 6816 6837
imp 6838 50
imp 6839 50
imp 6801 6840
imp 6841 50
imp 6842 50
all 6843
imp 6844 50
imp 6845 50
all 6846
imp 6847 50
imp 6848 50
all 6849
imp 6850 50
imp 6851 50
all 6852
imp 6853 50
imp 6854 816
imp 6855 50
imp 6856 50
imp 698 6857
imp 6858 50
imp 6859 50
all 6860
imp 6861 50
imp 6862 50
all 6863
imp 6864 50
imp 6783 6865
all 6866
imp 6867 50
imp 6779 6868
imp 6869 50
imp 6870 50
imp 662 6871
imp 6872 50
imp 6873 50
all 6874
imp 6875 50
imp 6876 50
all 6877
imp 6878 50
imp 1231 6834
imp 6880 50
imp 6881 50
imp 6816 6882
imp 6883 50
imp 6884 50
imp 6801 6885
imp 6886 50
imp 6887 50
all 6888
imp 6889 50
imp 6890 50
all 6891
imp 6892 50
imp 6893 50
all 6894
imp 6895 50
imp 6896 50
all 6897
imp 6898 50
imp 6899 816
imp 6900 50
imp 6901 50
imp 698 6902
imp 6903 50
imp 6904 50
all 6905
imp 6906 50
imp 6907 50
all 6908
imp 6909 50
imp 6783 6910
all 6911
imp 6912 50
imp 6779 6913
imp 6914 50
imp 6915 50
imp 662 6916
imp 6917 50
imp 6918 50
all 6919
imp 6920 50
imp 6921 50
all 6922
imp 6923 50
imp 6924 50
imp 6879 6925
imp 6926 50
imp 6927 50
all 6928
imp 6929 50
imp 6199 6930
all 6931
imp 6932 50
imp 6763 6933
imp 6934 50
imp 6935 50
imp 6748 6936
imp 6937 50
imp 6938 50
imp 6744 6939
imp 6940 50
imp 6941 50
all 6942
imp 6943 50
imp 6944 50
all 6945
imp 6946 50
imp 6947 50
all 6948
imp 6949 50
imp 6950 50
all 6951
imp 6952 50
= 60 1113
imp 6954 50
all 6955
imp 6956 50
= 7 5766
imp 6958 50
all 6959
imp 6960 50
imp 647 6961
imp 6957 6962
all 6963
all 6964
imp 551 6961
imp 6957 6966
all 6967
all 6968
= 131 720
imp 6970 50
all 6971
imp 6972 50
imp 6973 1068
imp 6974 50
imp 6975 50
all 6976
imp 6977 50
imp 6978 50
all 6979
imp 6980 50
imp 6981 50
all 6982
imp 6983 50
s 727
* 6985 5
s 6986
= 131 6987
imp 6988 50
all 6989
imp 6990 50
* 1 6987
+ 6992 95
= 17 6993
imp 6994 50
all 6995
imp 6996 50
imp 6997 50
imp 6991 6998
imp 6999 50
= 7 703
imp 7001 50
all 7002
imp 7003 50
* 181 3302
+ 7005 155
s 7006
* 7007 4519
s 7008
= 124 7009
imp 7010 50
all 7011
imp 7012 50
* 1 7009
+ 7014 122
= 4763 7015
imp 7016 50
all 7017
imp 7018 50
imp 7019 50
imp 7013 7020
imp 7021 50
* 7007 3960
s 7023
= 131 7024
imp 7025 50
all 7026
imp 7027 50
* 1 7024
+ 7029 95
= 4247 7030
imp 7031 50
all 7032
imp 7033 50
imp 7034 50
imp 7028 7035
imp 7036 50
= 25 2419
imp 7038 50
all 7039
imp 7040 50
= 8 1908
imp 7041 7042
+ 2419 1
= 7044 17
imp 7045 50
all 7046
imp 7047 50
imp 7048 68
imp 7049 50
imp 7043 7050
imp 7051 50
imp 7052 774
imp 7053 50
imp 7054 50
imp 1153 7055
imp 7056 50
imp 7057 50
imp 7037 7058
imp 7059 50
imp 7060 50
imp 7022 7061
imp 7062 50
imp 7063 50
all 7064
imp 7065 50
imp 7066 50
all 7067
imp 7068 50
imp 7069 50
all 7070
imp 7071 50
imp 7072 50
all 7073
imp 7074 50
imp 7075 816
imp 7076 50
imp 7077 50
imp 698 7078
imp 7079 50
imp 7080 50
all 7081
imp 7082 50
imp 7083 50
all 7084
imp 7085 50
imp 7004 7086
all 7087
imp 7088 50
imp 7000 7089
imp 7090 50
imp 7091 50
imp 662 7092
imp 7093 50
imp 7094 50
all 7095
imp 7096 50
imp 7097 50
all 7098
imp 7099 50
imp 1231 7055
imp 7101 50
imp 7102 50
imp 7037 7103
imp 7104 50
imp 7105 50
imp 7022 7106
imp 7107 50
imp 7108 50
all 7109
imp 7110 50
imp 7111 50
all 7112
imp 7113 50
imp 7114 50
all 7115
imp 7116 50
imp 7117 50
all 7118
imp 7119 50
imp 7120 816
imp 7121 50
imp 7122 50
imp 698 7123
imp 7124 50
imp 7125 50
all 7126
imp 7127 50
imp 7128 50
all 7129
imp 7130 50
imp 7004 7131
all 7132
imp 7133 50
imp 7000 7134
imp 7135 50
imp 7136 50
imp 662 7137
imp 7138 50
imp 7139 50
all 7140
imp 7141 50
imp 7142 50
all 7143
imp 7144 50
imp 7145 50
imp 7100 7146
imp 7147 50
imp 7148 50
all 7149
imp 7150 50
imp 6416 7151
all 7152
imp 7153 50
imp 6984 7154
imp 7155 50
imp 7156 50
imp 6969 7157
imp 7158 50
imp 7159 50
imp 6965 7160
imp 7161 50
imp 7162 50
all 7163
imp 7164 50
imp 7165 50
all 7166
imp 7167 50
imp 7168 50
all 7169
imp 7170 50
imp 7171 50
all 7172
imp 7173 50
= 60 720
imp 7175 50
all 7176
imp 7177 50
= 7 6397
imp 7179 50
all 7180
imp 7181 50
imp 647 7182
imp 7178 7183
all 7184
all 7185
imp 551 7182
imp 7178 7187
all 7188
all 7189
= 131 727
imp 7191 50
all 7192
imp 7193 50
imp 7194 1068
imp 7195 50
imp 7196 50
all 7197
imp 7198 50
imp 7199 50
all 7200
imp 7201 50
imp 7202 50
all 7203
imp 7204 50
s 703
* 7206 5
s 7207
= 131 7208
imp 7209 50
all 7210
imp 7211 50
* 1 7208
+ 7213 95
= 17 7214
imp 7215 50
all 7216
imp 7217 50
imp 7218 50
imp 7212 7219
imp 7220 50
= 7 710
imp 7222 50
all 7223
imp 7224 50
* 181 3646
+ 7226 155
s 7227
* 7228 4763
s 7229
= 124 7230
imp 7231 50
all 7232
imp 7233 50
v n41
* 1 7230
+ 7236 122
= 7235 7237
imp 7238 50
all 7239
imp 7240 50
imp 7241 50
imp 7234 7242
imp 7243 50
* 7228 4247
s 7245
= 131 7246
imp 7247 50
all 7248
imp 7249 50
* 1 7246
+ 7251 95
= 4519 7252
imp 7253 50
all 7254
imp 7255 50
imp 7256 50
imp 7250 7257
imp 7258 50
= 25 2907
imp 7260 50
all 7261
imp 7262 50
= 8 2419
imp 7263 7264
+ 2907 1
= 7266 17
imp 7267 50
all 7268
imp 7269 50
imp 7270 68
imp 7271 50
imp 7265 7272
imp 7273 50
imp 7274 774
imp 7275 50
imp 7276 50
imp 1153 7277
imp 7278 50
imp 7279 50
imp 7259 7280
imp 7281 50
imp 7282 50
imp 7244 7283
imp 7284 50
imp 7285 50
all 7286
imp 7287 50
imp 7288 50
all 7289
imp 7290 50
imp 7291 50
all 7292
imp 7293 50
imp 7294 50
all 7295
imp 7296 50
imp 7297 816
imp 7298 50
imp 7299 50
imp 698 7300
imp 7301 50
imp 7302 50
all 7303
imp 7304 50
imp 7305 50
all 7306
imp 7307 50
imp 7225 7308
all 7309
imp 7310 50
imp 7221 7311
imp 7312 50
imp 7313 50
imp 662 7314
imp 7315 50
imp 7316 50
all 7317
imp 7318 50
imp 7319 50
all 7320
imp 7321 50
imp 1231 7277
imp 7323 50
imp 7324 50
imp 7259 7325
imp 7326 50
imp 7327 50
imp 7244 7328
imp 7329 50
imp 7330 50
all 7331
imp 7332 50
imp 7333 50
all 7334
imp 7335 50
imp 7336 50
all 7337
imp 7338 50
imp 7339 50
all 7340
imp 7341 50
imp 7342 816
imp 7343 50
imp 7344 50
imp 698 7345
imp 7346 50
imp 7347 50
all 7348
imp 7349 50
imp 7350 50
all 7351
imp 7352 50
imp 7225 7353
all 7354
imp 7355 50
imp 7221 7356
imp 7357 50
imp 7358 50
imp 662 7359
imp 7360 50
imp 7361 50
all 7362
imp 7363 50
imp 7364 50
all 7365
imp 7366 50
imp 7367 50
imp 7322 7368
imp 7369 50
imp 7370 50
all 7371
imp 7372 50
imp 5813 7373
all 7374
imp 7375 50
imp 7205 7376
imp 7377 50
imp 7378 50
imp 7190 7379
imp 7380 50
imp 7381 50
imp 7186 7382
imp 7383 50
imp 7384 50
all 7385
imp 7386 50
imp 7387 50
all 7388
imp 7389 50
imp 7390 50
all 7391
imp 7392 50
imp 7393 50
all 7394
imp 7395 50
= 60 727
imp 7397 50
all 7398
imp 7399 50
= 7 5794
imp 7401 50
all 7402
imp 7403 50
imp 647 7404
imp 7400 7405
all 7406
all 7407
imp 551 7404
imp 7400 7409
all 7410
all 7411
= 131 703
imp 7413 50
all 7414
imp 7415 50
imp 7416 1068
imp 7417 50
imp 7418 50
all 7419
imp 7420 50
imp 7421 50
all 7422
imp 7423 50
imp 7424 50
all 7425
imp 7426 50
s 710
* 7428 5
s 7429
= 131 7430
imp 7431 50
all 7432
imp 7433 50
* 1 7430
+ 7435 95
= 17 7436
imp 7437 50
all 7438
imp 7439 50
imp 7440 50
imp 7434 7441
imp 7442 50
= 7 1399
imp 7444 50
all 7445
imp 7446 50
* 181 3960
+ 7448 155
s 7449
* 7450 7235
s 7451
= 124 7452
imp 7453 50
all 7454
imp 7455 50
v n42
* 1 7452
+ 7458 122
= 7457 7459
imp 7460 50
all 7461
imp 7462 50
imp 7463 50
imp 7456 7464
imp 7465 50
* 7450 4519
s 7467
= 131 7468
imp 7469 50
all 7470
imp 7471 50
* 1 7468
+ 7473 95
= 4763 7474
imp 7475 50
all 7476
imp 7477 50
imp 7478 50
imp 7472 7479
imp 7480 50
= 25 3302
imp 7482 50
all 7483
imp 7484 50
= 8 2907
imp 7485 7486
+ 3302 1
= 7488 17
imp 7489 50
all 7490
imp 7491 50
imp 7492 68
imp 7493 50
imp 7487 7494
imp 7495 50
imp 7496 774
imp 7497 50
imp 7498 50
imp 1153 7499
imp 7500 50
imp 7501 50
imp 7481 7502
imp 7503 50
imp 7504 50
imp 7466 7505
imp 7506 50
imp 7507 50
all 7508
imp 7509 50
imp 7510 50
all 7511
imp 7512 50
imp 7513 50
all 7514
imp 7515 50
imp 7516 50
all 7517
imp 7518 50
imp 7519 816
imp 7520 50
imp 7521 50
imp 698 7522
imp 7523 50
imp 7524 50
all 7525
imp 7526 50
imp 7527 50
all 7528
imp 7529 50
imp 7447 7530
all 7531
imp 7532 50
imp 7443 7533
imp 7534 50
imp 7535 50
imp 662 7536
imp 7537 50
imp 7538 50
all 7539
imp 7540 50
imp 7541 50
all 7542
imp 7543 50
imp 1231 7499
imp 7545 50
imp 7546 50
imp 7481 7547
imp 7548 50
imp 7549 50
imp 7466 7550
imp 7551 50
imp 7552 50
all 7553
imp 7554 50
imp 7555 50
all 7556
imp 7557 50
imp 7558 50
all 7559
imp 7560 50
imp 7561 50
all 7562
imp 7563 50
imp 7564 816
imp 7565 50
imp 7566 50
imp 698 7567
imp 7568 50
imp 7569 50
all 7570
imp 7571 50
imp 7572 50
all 7573
imp 7574 50
imp 7447 7575
all 7576
imp 7577 50
imp 7443 7578
imp 7579 50
imp 7580 50
imp 662 7581
imp 7582 50
imp 7583 50
all 7584
imp 7585 50
imp 7586 50
all 7587
imp 7588 50
imp 7589 50
imp 7544 7590
imp 7591 50
imp 7592 50
all 7593
imp 7594 50
imp 6783 7595
all 7596
imp 7597 50
imp 7427 7598
imp 7599 50
imp 7600 50
imp 7412 7601
imp 7602 50
imp 7603 50
imp 7408 7604
imp 7605 50
imp 7606 50
all 7607
imp 7608 50
imp 7609 50
all 7610
imp 7611 50
imp 7612 50
all 7613
imp 7614 50
imp 7615 50
all 7616
imp 7617 50
= 1103 640
imp 7619 50
all 7620
imp 7621 50
imp 7622 50
imp 638 7623
imp 7624 50
imp 7625 7182
imp 7178 7626
all 7627
all 7628
= 758 1042
imp 7630 50
all 7631
imp 7632 50
imp 7633 50
imp 1040 7634
imp 7635 50
imp 7636 1065
imp 7637 50
imp 7638 50
imp 7194 7639
imp 7640 50
imp 7641 50
all 7642
imp 7643 50
imp 7644 50
all 7645
imp 7646 50
imp 7647 50
all 7648
imp 7649 50
= 710 1146
imp 7651 50
all 7652
imp 7653 50
imp 7654 50
imp 1144 7655
imp 7656 50
imp 7657 7277
imp 7658 50
imp 7659 50
imp 7259 7660
imp 7661 50
imp 7662 50
imp 7244 7663
imp 7664 50
imp 7665 50
all 7666
imp 7667 50
imp 7668 50
all 7669
imp 7670 50
imp 7671 50
all 7672
imp 7673 50
imp 7674 50
all 7675
imp 7676 50
imp 7677 816
imp 7678 50
imp 7679 50
imp 698 7680
imp 7681 50
imp 7682 50
all 7683
imp 7684 50
imp 7685 50
all 7686
imp 7687 50
imp 7225 7688
all 7689
imp 7690 50
imp 7221 7691
imp 7692 50
imp 7693 50
imp 662 7694
imp 7695 50
imp 7696 50
all 7697
imp 7698 50
imp 7699 50
all 7700
imp 7701 50
imp 7702 7368
imp 7703 50
imp 7704 50
all 7705
imp 7706 50
imp 5813 7707
all 7708
imp 7709 50
imp 7650 7710
imp 7711 50
imp 7712 50
imp 7190 7713
imp 7714 50
imp 7715 50
imp 7629 7716
imp 7717 50
imp 7718 50
all 7719
imp 7720 50
imp 7721 50
all 7722
imp 7723 50
imp 7724 50
all 7725
imp 7726 50
spec 7616 281 4998
* 59 679
s 7729
= 7 7730
imp 7731 50
all 7732
imp 7733 50
* 1 7730
+ 7735 5
= 1385 7736
imp 7737 50
all 7738
imp 7739 50
imp 7740 50
imp 7734 7741
imp 7742 50
imp 7743 6961
imp 6957 7744
all 7745
all 7746
* 130 1385
s 7748
= 60 7749
imp 7750 50
all 7751
imp 7752 50
* 1 7749
+ 7754 17
= 1103 7755
imp 7756 50
all 7757
imp 7758 50
imp 7759 50
imp 7753 7760
imp 7761 50
imp 7762 1065
imp 7763 50
imp 7764 50
imp 6973 7765
imp 7766 50
imp 7767 50
all 7768
imp 7769 50
imp 7770 50
all 7771
imp 7772 50
imp 7773 50
all 7774
imp 7775 50
* 737 727
s 7777
= 60 7778
imp 7779 50
all 7780
imp 7781 50
* 1 7778
+ 7783 17
= 703 7784
imp 7785 50
all 7786
imp 7787 50
imp 7788 50
imp 7782 7789
imp 7790 50
imp 7791 7055
imp 7792 50
imp 7793 50
imp 7037 7794
imp 7795 50
imp 7796 50
imp 7022 7797
imp 7798 50
imp 7799 50
all 7800
imp 7801 50
imp 7802 50
all 7803
imp 7804 50
imp 7805 50
all 7806
imp 7807 50
imp 7808 50
all 7809
imp 7810 50
imp 7811 816
imp 7812 50
imp 7813 50
imp 698 7814
imp 7815 50
imp 7816 50
all 7817
imp 7818 50
imp 7819 50
all 7820
imp 7821 50
imp 7004 7822
all 7823
imp 7824 50
imp 7000 7825
imp 7826 50
imp 7827 50
imp 662 7828
imp 7829 50
imp 7830 50
all 7831
imp 7832 50
imp 7833 50
all 7834
imp 7835 50
imp 7836 7146
imp 7837 50
imp 7838 50
all 7839
imp 7840 50
imp 6416 7841
all 7842
imp 7843 50
imp 7776 7844
imp 7845 50
imp 7846 50
imp 6969 7847
imp 7848 50
imp 7849 50
imp 7747 7850
imp 7851 50
imp 7852 50
all 7853
imp 7854 50
imp 7855 50
all 7856
imp 7857 50
spec 7725 293 4998
* 59 597
s 7860
= 7 7861
imp 7862 50
all 7863
imp 7864 50
* 1 7861
+ 7866 5
= 679 7867
imp 7868 50
all 7869
imp 7870 50
imp 7871 50
imp 7865 7872
imp 7873 50
imp 7874 6740
imp 5793 7875
all 7876
all 7877
= 181 544
imp 7879 50
all 7880
imp 7881 50
imp 7882 50
imp 533 7883
imp 7884 50
imp 7885 6740
imp 5793 7886
all 7887
all 7888
* 130 679
s 7890
= 60 7891
imp 7892 50
all 7893
imp 7894 50
* 1 7891
+ 7896 17
= 1385 7897
imp 7898 50
all 7899
imp 7900 50
imp 7901 50
imp 7895 7902
imp 7903 50
= 394 1054
imp 7905 50
all 7906
imp 7907 50
imp 7908 50
imp 1053 7909
imp 7910 50
imp 7911 1062
imp 7912 50
imp 7913 50
imp 7904 7914
imp 7915 50
imp 7916 50
imp 6752 7917
imp 7918 50
imp 7919 50
all 7920
imp 7921 50
imp 7922 50
all 7923
imp 7924 50
imp 7925 50
all 7926
imp 7927 50
* 737 720
s 7929
= 60 7930
imp 7931 50
all 7932
imp 7933 50
* 1 7930
+ 7935 17
= 727 7936
imp 7937 50
all 7938
imp 7939 50
imp 7940 50
imp 7934 7941
imp 7942 50
imp 7943 6834
imp 7944 50
imp 7945 50
imp 6816 7946
imp 7947 50
imp 7948 50
imp 6801 7949
imp 7950 50
imp 7951 50
all 7952
imp 7953 50
imp 7954 50
all 7955
imp 7956 50
imp 7957 50
all 7958
imp 7959 50
imp 7960 50
all 7961
imp 7962 50
imp 7963 816
imp 7964 50
imp 7965 50
imp 698 7966
imp 7967 50
imp 7968 50
all 7969
imp 7970 50
imp 7971 50
all 7972
imp 7973 50
imp 6783 7974
all 7975
imp 7976 50
imp 6779 7977
imp 7978 50
imp 7979 50
imp 662 7980
imp 7981 50
imp 7982 50
all 7983
imp 7984 50
imp 7985 50
all 7986
imp 7987 50
= 1385 1224
imp 7989 50
all 7990
imp 7991 50
imp 7992 50
imp 1222 7993
imp 7994 50
imp 7995 6834
imp 7996 50
imp 7997 50
imp 6816 7998
imp 7999 50
imp 8000 50
imp 6801 8001
imp 8002 50
imp 8003 50
all 8004
imp 8005 50
imp 8006 50
all 8007
imp 8008 50
imp 8009 50
all 8010
imp 8011 50
imp 8012 50
all 8013
imp 8014 50
imp 8015 816
imp 8016 50
imp 8017 50
imp 698 8018
imp 8019 50
imp 8020 50
all 8021
imp 8022 50
imp 8023 50
all 8024
imp 8025 50
imp 6783 8026
all 8027
imp 8028 50
imp 6779 8029
imp 8030 50
imp 8031 50
imp 662 8032
imp 8033 50
imp 8034 50
all 8035
imp 8036 50
imp 8037 50
all 8038
imp 8039 50
imp 8040 50
imp 7988 8041
imp 8042 50
imp 8043 50
all 8044
imp 8045 50
imp 6199 8046
all 8047
imp 8048 50
imp 7928 8049
imp 8050 50
imp 8051 50
imp 7889 8052
imp 8053 50
imp 8054 50
imp 7878 8055
imp 8056 50
imp 8057 50
all 8058
imp 8059 50
spec 7856 155 4998
* 59 628
s 8062
= 7 8063
imp 8064 50
all 8065
imp 8066 50
* 1 8063
+ 8068 5
= 597 8069
imp 8070 50
all 8071
imp 8072 50
imp 8073 50
imp 8067 8074
imp 8075 50
imp 8076 6594
imp 6590 8077
all 8078
all 8079
* 59 139
s 8081
= 7 8082
imp 8083 50
all 8084
imp 8085 50
* 1 8082
+ 8087 5
= 125 8088
imp 8089 50
all 8090
imp 8091 50
imp 8092 50
imp 8086 8093
imp 8094 50
imp 8095 6594
imp 6590 8096
all 8097
all 8098
* 130 597
s 8100
= 60 8101
imp 8102 50
all 8103
imp 8104 50
* 1 8101
+ 8106 17
= 679 8107
imp 8108 50
all 8109
imp 8110 50
imp 8111 50
imp 8105 8112
imp 8113 50
imp 481 1062
imp 8115 50
imp 8116 50
imp 8114 8117
imp 8118 50
imp 8119 50
imp 6606 8120
imp 8121 50
imp 8122 50
all 8123
imp 8124 50
imp 8125 50
all 8126
imp 8127 50
imp 8128 50
all 8129
imp 8130 50
* 737 1113
s 8132
= 60 8133
imp 8134 50
all 8135
imp 8136 50
* 1 8133
+ 8138 17
= 720 8139
imp 8140 50
all 8141
imp 8142 50
imp 8143 50
imp 8137 8144
imp 8145 50
imp 8146 5864
imp 8147 50
imp 8148 50
imp 5846 8149
imp 8150 50
imp 8151 50
imp 5831 8152
imp 8153 50
imp 8154 50
all 8155
imp 8156 50
imp 8157 50
all 8158
imp 8159 50
imp 8160 50
all 8161
imp 8162 50
imp 8163 50
all 8164
imp 8165 50
imp 8166 816
imp 8167 50
imp 8168 50
imp 698 8169
imp 8170 50
imp 8171 50
all 8172
imp 8173 50
imp 8174 50
all 8175
imp 8176 50
imp 5813 8177
all 8178
imp 8179 50
imp 5809 8180
imp 8181 50
imp 8182 50
imp 662 8183
imp 8184 50
imp 8185 50
all 8186
imp 8187 50
imp 8188 50
all 8189
imp 8190 50
imp 5909 50
imp 8191 8192
imp 8193 50
imp 8194 50
all 8195
imp 8196 50
imp 3292 8197
all 8198
imp 8199 50
imp 8131 8200
imp 8201 50
imp 8202 50
imp 8099 8203
imp 8204 50
imp 8205 50
imp 8080 8206
imp 8207 50
spec 8058 105 4998
* 87 286
s 8210
= 88 8211
imp 8212 50
all 8213
imp 8214 50
* 1 8211
+ 8216 0
= 293 8217
imp 8218 50
all 8219
imp 8220 50
imp 8221 50
imp 8215 8222
imp 8223 50
+ 1369 1
* 2878 286
s 8226
= 8225 8227
imp 8228 50
all 8229
imp 8230 50
* 1 8227
+ 8232 679
= 293 8233
imp 8234 50
all 8235
imp 8236 50
imp 8237 50
imp 8231 8238
imp 8239 50
* 123 679
s 8241
= 131 8242
imp 8243 50
all 8244
imp 8245 50
* 1 8242
+ 8247 95
= 1385 8248
imp 8249 50
all 8250
imp 8251 50
imp 8252 50
imp 8246 8253
imp 8254 50
* 123 628
s 8256
= 60 8257
imp 8258 50
all 8259
imp 8260 50
* 1 8257
+ 8262 17
= 597 8263
imp 8264 50
all 8265
imp 8266 50
imp 8267 50
imp 8261 8268
imp 8269 50
* 165 628
s 8271
= 7 8272
imp 8273 50
all 8274
imp 8275 50
* 1 8272
+ 8277 5
= 597 8278
imp 8279 50
all 8280
imp 8281 50
imp 8282 50
imp 8276 8283
imp 8284 50
imp 8285 5775
imp 8270 8286
imp 8255 8287
imp 5765 8288
all 8289
all 8290
all 8291
all 8292
imp 8293 50
imp 8240 8294
imp 8295 50
imp 8296 50
imp 8224 8297
imp 8298 50
* 87 293
s 8300
= 88 8301
imp 8302 50
all 8303
imp 8304 50
* 1 8301
+ 8306 0
= 281 8307
imp 8308 50
all 8309
imp 8310 50
imp 8311 50
imp 8305 8312
imp 8313 50
* 3273 293
s 8315
= 7 8316
imp 8317 50
all 8318
imp 8319 50
* 1 8316
+ 8321 5
= 281 8322
imp 8323 50
all 8324
imp 8325 50
imp 8326 50
imp 8320 8327
imp 8328 50
* 123 1385
s 8330
= 131 8331
imp 8332 50
all 8333
imp 8334 50
* 1 8331
+ 8336 95
= 1103 8337
imp 8338 50
all 8339
imp 8340 50
imp 8341 50
imp 8335 8342
imp 8343 50
* 123 597
s 8345
= 60 8346
imp 8347 50
all 8348
imp 8349 50
* 1 8346
+ 8351 17
= 679 8352
imp 8353 50
all 8354
imp 8355 50
imp 8356 50
imp 8350 8357
imp 8358 50
* 165 597
s 8360
= 7 8361
imp 8362 50
all 8363
imp 8364 50
* 1 8361
+ 8366 5
= 679 8367
imp 8368 50
all 8369
imp 8370 50
imp 8371 50
imp 8365 8372
imp 8373 50
= 131 6397
imp 8375 50
all 8376
imp 8377 50
+ 6181 17
= 1 8379
imp 8380 50
imp 8378 8381
imp 8382 50
imp 8374 8383
imp 8359 8384
imp 8344 8385
imp 5930 8386
all 8387
all 8388
all 8389
all 8390
imp 8391 50
imp 8329 8392
imp 8393 50
imp 8394 50
imp 8314 8395
imp 8396 50
imp 8397 7878
imp 240 8398
= 333 97
imp 8400 50
all 8401
imp 8402 50
imp 8403 50
imp 94 8404
imp 8405 50
* 5766 17
s 8407
= 7 8408
imp 8409 50
all 8410
imp 8411 50
* 1 8408
+ 8413 5
= 333 8414
imp 8415 50
all 8416
imp 8417 50
imp 8418 50
imp 8412 8419
imp 8420 50
= 124 727
imp 8422 50
all 8423
imp 8424 50
* 123 1103
s 8426
= 131 8427
imp 8428 50
all 8429
imp 8430 50
* 1 8427
+ 8432 95
= 758 8433
imp 8434 50
all 8435
imp 8436 50
imp 8437 50
imp 8431 8438
imp 8439 50
= 1385 157
imp 8441 50
all 8442
imp 8443 50
imp 8444 50
imp 154 8445
imp 8446 50
= 1385 173
imp 8448 50
all 8449
imp 8450 50
imp 8451 50
imp 171 8452
imp 8453 50
= 131 5794
imp 8455 50
all 8456
imp 8457 50
+ 6398 17
= 1 8459
imp 8460 50
imp 8458 8461
imp 8462 50
imp 8454 8463
imp 8447 8464
imp 8440 8465
imp 8425 8466
all 8467
all 8468
all 8469
all 8470
imp 8471 50
imp 8421 8472
imp 8473 50
imp 8474 50
imp 8406 8475
imp 8476 50
imp 8477 7747
imp 240 8478
all 8479
* 6397 17
s 8481
= 7 8482
imp 8483 50
all 8484
imp 8485 50
* 1 8482
+ 8487 5
= 95 8488
imp 8489 50
all 8490
imp 8491 50
imp 8492 50
imp 8486 8493
imp 8494 50
= 124 703
imp 8496 50
all 8497
imp 8498 50
* 123 758
s 8500
= 131 8501
imp 8502 50
all 8503
imp 8504 50
* 1 8501
+ 8506 95
= 753 8507
imp 8508 50
all 8509
imp 8510 50
imp 8511 50
imp 8505 8512
imp 8513 50
= 131 6764
imp 8515 50
all 8516
imp 8517 50
+ 5795 17
= 1 8519
imp 8520 50
imp 8518 8521
imp 8522 50
imp 180 8523
imp 164 8524
imp 8514 8525
imp 8499 8526
all 8527
all 8528
all 8529
all 8530
imp 8531 50
imp 8495 8532
imp 8533 50
imp 8534 50
imp 104 8535
imp 8536 50
* 59 1385
s 8538
= 7 8539
imp 8540 50
all 8541
imp 8542 50
* 1 8539
+ 8544 5
= 1103 8545
imp 8546 50
all 8547
imp 8548 50
imp 8549 50
imp 8543 8550
imp 8551 50
imp 8552 7182
imp 7178 8553
all 8554
all 8555
imp 8537 8556
imp 240 8557
all 8558
all 8559
* 5794 17
s 8561
= 7 8562
imp 8563 50
all 8564
imp 8565 50
* 1 8562
+ 8567 5
= 95 8568
imp 8569 50
all 8570
imp 8571 50
imp 8572 50
imp 8566 8573
imp 8574 50
= 124 710
imp 8576 50
all 8577
imp 8578 50
= 1129 141
imp 8580 50
all 8581
imp 8582 50
imp 8583 50
imp 138 8584
imp 8585 50
= 131 6985
imp 8587 50
all 8588
imp 8589 50
+ 6765 17
= 1 8591
imp 8592 50
imp 8590 8593
imp 8594 50
imp 180 8595
imp 164 8596
imp 8586 8597
imp 8579 8598
all 8599
all 8600
all 8601
all 8602
imp 8603 50
imp 8575 8604
imp 8605 50
imp 8606 50
imp 104 8607
imp 8608 50
= 758 217
imp 8610 50
all 8611
imp 8612 50
imp 8613 50
imp 215 8614
imp 8615 50
imp 8616 7404
imp 7400 8617
all 8618
all 8619
imp 8609 8620
imp 240 8621
all 8622
all 8623
all 8624
* 6764 17
s 8626
= 7 8627
imp 8628 50
all 8629
imp 8630 50
* 1 8627
+ 8632 5
= 95 8633
imp 8634 50
all 8635
imp 8636 50
imp 8637 50
imp 8631 8638
imp 8639 50
= 124 1399
imp 8641 50
all 8642
imp 8643 50
= 131 7206
imp 8645 50
all 8646
imp 8647 50
+ 6986 17
= 1 8649
imp 8650 50
imp 8648 8651
imp 8652 50
imp 180 8653
imp 164 8654
imp 148 8655
imp 8644 8656
all 8657
all 8658
all 8659
all 8660
imp 8661 50
imp 8640 8662
imp 8663 50
imp 8664 50
imp 104 8665
imp 8666 50
= 60 703
imp 8668 50
all 8669
imp 8670 50
= 7 6764
imp 8672 50
all 8673
imp 8674 50
imp 224 8675
imp 8671 8676
all 8677
all 8678
imp 8667 8679
imp 240 8680
all 8681
all 8682
all 8683
all 8684
= 131 7428
imp 8686 50
all 8687
imp 8688 50
+ 7207 17
= 1 8690
imp 8691 50
imp 8689 8692
imp 8693 50
imp 180 8694
imp 164 8695
imp 148 8696
imp 129 8697
all 8698
all 8699
all 8700
all 8701
imp 8702 50
imp 121 8703
imp 8704 50
imp 8705 50
imp 104 8706
imp 8707 50
= 7 6985
imp 8709 50
all 8710
imp 8711 50
imp 224 8712
imp 209 8713
all 8714
all 8715
imp 8708 8716
imp 240 8717
all 8718
all 8719
all 8720
all 8721
all 8722
spec 247 1369 4998
spec 8723 1103 8724
spec 8685 281 8725
spec 8625 293 8726
spec 8560 286 8727
spec 8480 394 8728
spec 8399 597 8729
mp 240 8730 4998
mp 8299 8731 4998
mp 8080 4998 8732
* 87 105
s 8734
= 88 8735
imp 8736 50
all 8737
imp 8738 50
* 1 8735
+ 8740 0
= 155 8741
imp 8742 50
all 8743
imp 8744 50
imp 8745 50
imp 8739 8746
imp 8747 50
* 3273 105
s 8749
= 7 8750
imp 8751 50
all 8752
imp 8753 50
* 1 8750
+ 8755 5
= 155 8756
imp 8757 50
all 8758
imp 8759 50
imp 8760 50
imp 8754 8761
imp 8762 50
* 123 394
s 8764
= 131 8765
imp 8766 50
all 8767
imp 8768 50
* 1 8765
+ 8770 95
= 286 8771
imp 8772 50
all 8773
imp 8774 50
imp 8775 50
imp 8769 8776
imp 8777 50
* 123 125
s 8779
= 60 8780
imp 8781 50
all 8782
imp 8783 50
* 1 8780
+ 8785 17
= 181 8786
imp 8787 50
all 8788
imp 8789 50
imp 8790 50
imp 8784 8791
imp 8792 50
* 165 125
s 8794
= 7 8795
imp 8796 50
all 8797
imp 8798 50
* 1 8795
+ 8800 5
= 181 8801
imp 8802 50
all 8803
imp 8804 50
imp 8805 50
imp 8799 8806
imp 8807 50
imp 8808 8383
imp 8793 8809
imp 8778 8810
imp 5930 8811
all 8812
all 8813
all 8814
all 8815
imp 8816 50
imp 8763 8817
imp 8818 50
imp 8819 50
imp 8748 8820
imp 8821 50
* 59 125
s 8823
= 7 8824
imp 8825 50
all 8826
imp 8827 50
* 1 8824
+ 8829 5
= 181 8830
imp 8831 50
all 8832
imp 8833 50
imp 8834 50
imp 8828 8835
imp 8836 50
imp 8837 6740
imp 5793 8838
all 8839
all 8840
imp 8822 8841
imp 240 8842
= 132 97
imp 8844 50
all 8845
imp 8846 50
imp 8847 50
imp 94 8848
imp 8849 50
= 132 8414
imp 8851 50
all 8852
imp 8853 50
imp 8854 50
imp 8412 8855
imp 8856 50
= 394 157
imp 8858 50
all 8859
imp 8860 50
imp 8861 50
imp 154 8862
imp 8863 50
= 394 173
imp 8865 50
all 8866
imp 8867 50
imp 8868 50
imp 171 8869
imp 8870 50
imp 8871 8463
imp 8864 8872
imp 302 8873
imp 8425 8874
all 8875
all 8876
all 8877
all 8878
imp 8879 50
imp 8857 8880
imp 8881 50
imp 8882 50
imp 8850 8883
imp 8884 50
* 59 181
s 8886
= 7 8887
imp 8888 50
all 8889
imp 8890 50
* 1 8887
+ 8892 5
= 394 8893
imp 8894 50
all 8895
imp 8896 50
imp 8897 50
imp 8891 8898
imp 8899 50
imp 8900 6961
imp 6957 8901
all 8902
all 8903
imp 8885 8904
imp 240 8905
all 8906
* 123 293
s 8908
= 131 8909
imp 8910 50
all 8911
imp 8912 50
* 1 8909
+ 8914 95
= 281 8915
imp 8916 50
all 8917
imp 8918 50
imp 8919 50
imp 8913 8920
imp 8921 50
imp 8922 8525
imp 8499 8923
all 8924
all 8925
all 8926
all 8927
imp 8928 50
imp 8495 8929
imp 8930 50
imp 8931 50
imp 104 8932
imp 8933 50
* 59 394
s 8935
= 7 8936
imp 8937 50
all 8938
imp 8939 50
* 1 8936
+ 8941 5
= 286 8942
imp 8943 50
all 8944
imp 8945 50
imp 8946 50
imp 8940 8947
imp 8948 50
imp 8949 7182
imp 7178 8950
all 8951
all 8952
imp 8934 8953
imp 240 8954
all 8955
all 8956
= 333 141
imp 8958 50
all 8959
imp 8960 50
imp 8961 50
imp 138 8962
imp 8963 50
imp 8964 8597
imp 8579 8965
all 8966
all 8967
all 8968
all 8969
imp 8970 50
imp 8575 8971
imp 8972 50
imp 8973 50
imp 104 8974
imp 8975 50
= 293 217
imp 8977 50
all 8978
imp 8979 50
imp 8980 50
imp 215 8981
imp 8982 50
imp 8983 7404
imp 7400 8984
all 8985
all 8986
imp 8976 8987
imp 240 8988
all 8989
all 8990
all 8991
spec 8685 155 8725
spec 8992 105 8993
spec 8957 249 8994
spec 8907 122 8995
spec 8843 628 8996
mp 240 8997 4998
mp 5789 8998 4998
mp 8099 4998 8999
imp 8131 50
= 597 628
imp 8114 482
imp 6606 9003
all 9004
all 9005
all 9006
+ 1879 1
= 9008 8316
imp 9009 50
all 9010
imp 9011 50
+ 8321 1385
= 281 9013
imp 9014 50
all 9015
imp 9016 50
imp 9017 50
imp 9012 9018
imp 9019 50
imp 9020 8392
imp 9021 50
imp 9022 50
imp 8314 9023
imp 9024 50
* 130 181
s 9026
= 7 9027
imp 9028 50
all 9029
imp 9030 50
* 1 9027
+ 9032 5
= 394 9033
imp 9034 50
all 9035
imp 9036 50
imp 9037 50
imp 9031 9038
imp 9039 50
imp 9040 77
imp 7904 9041
imp 6752 9042
all 9043
all 9044
all 9045
= 679 1
imp 9046 9047
imp 8822 9048
imp 9025 9049
* 87 281
s 9051
= 88 9052
imp 9053 50
all 9054
imp 9055 50
* 1 9052
+ 9057 0
= 333 9058
imp 9059 50
all 9060
imp 9061 50
imp 9062 50
imp 9056 9063
imp 9064 50
* 5766 281
s 9066
= 60 9067
imp 9068 50
all 9069
imp 9070 50
* 1 9067
+ 9072 17
= 333 9073
imp 9074 50
all 9075
imp 9076 50
imp 9077 50
imp 9071 9078
imp 9079 50
= 60 8242
imp 9081 50
all 9082
imp 9083 50
+ 8247 17
= 1385 9085
imp 9086 50
all 9087
imp 9088 50
imp 9089 50
imp 9084 9090
imp 9091 50
* 165 679
s 9093
= 7 9094
imp 9095 50
all 9096
imp 9097 50
* 1 9094
+ 9099 5
= 1385 9100
imp 9101 50
all 9102
imp 9103 50
imp 9104 50
imp 9098 9105
imp 9106 50
imp 9107 8463
imp 9092 9108
imp 8440 9109
imp 8425 9110
all 9111
all 9112
all 9113
all 9114
imp 9115 50
imp 9080 9116
imp 9117 50
imp 9118 50
imp 9065 9119
imp 9120 50
* 87 155
s 9122
= 88 9123
imp 9124 50
all 9125
imp 9126 50
* 1 9123
+ 9128 0
= 132 9129
imp 9130 50
all 9131
imp 9132 50
imp 9133 50
imp 9127 9134
imp 9135 50
* 5766 155
s 9137
= 7 9138
imp 9139 50
all 9140
imp 9141 50
* 1 9138
+ 9143 5
= 132 9144
imp 9145 50
all 9146
imp 9147 50
imp 9148 50
imp 9142 9149
imp 9150 50
= 60 389
imp 9152 50
all 9153
imp 9154 50
+ 395 17
= 394 9156
imp 9157 50
all 9158
imp 9159 50
imp 9160 50
imp 9155 9161
imp 9162 50
* 165 181
s 9164
= 7 9165
imp 9166 50
all 9167
imp 9168 50
* 1 9165
+ 9170 5
= 394 9171
imp 9172 50
all 9173
imp 9174 50
imp 9175 50
imp 9169 9176
imp 9177 50
imp 9178 8463
imp 9163 9179
imp 302 9180
imp 8425 9181
all 9182
all 9183
all 9184
all 9185
imp 9186 50
imp 9151 9187
imp 9188 50
imp 9189 50
imp 9136 9190
imp 9191 50
= 7 453
imp 9193 50
all 9194
imp 9195 50
+ 458 5
= 286 9197
imp 9198 50
all 9199
imp 9200 50
imp 9201 50
imp 9196 9202
imp 9203 50
imp 9204 77
imp 7762 9205
imp 6973 9206
all 9207
all 9208
all 9209
imp 9210 77
imp 9192 9211
imp 9121 9212
all 9213
* 87 333
s 9215
= 88 9216
imp 9217 50
all 9218
imp 9219 50
* 1 9216
+ 9221 0
= 628 9222
imp 9223 50
all 9224
imp 9225 50
imp 9226 50
imp 9220 9227
imp 9228 50
* 6397 333
s 9230
= 60 9231
imp 9232 50
all 9233
imp 9234 50
* 1 9231
+ 9236 17
= 628 9237
imp 9238 50
all 9239
imp 9240 50
imp 9241 50
imp 9235 9242
imp 9243 50
= 60 8331
imp 9245 50
all 9246
imp 9247 50
+ 8336 17
= 1103 9249
imp 9250 50
all 9251
imp 9252 50
imp 9253 50
imp 9248 9254
imp 9255 50
* 165 1385
s 9257
= 7 9258
imp 9259 50
all 9260
imp 9261 50
* 1 9258
+ 9263 5
= 1103 9264
imp 9265 50
all 9266
imp 9267 50
imp 9268 50
imp 9262 9269
imp 9270 50
imp 9271 8523
imp 9256 9272
imp 8514 9273
imp 8499 9274
all 9275
all 9276
all 9277
all 9278
imp 9279 50
imp 9244 9280
imp 9281 50
imp 9282 50
imp 9229 9283
imp 9284 50
= 139 365
imp 9286 50
all 9287
imp 9288 50
imp 9289 50
imp 363 9290
imp 9291 50
* 6397 95
s 9293
= 7 9294
imp 9295 50
all 9296
imp 9297 50
* 1 9294
+ 9299 5
= 139 9300
imp 9301 50
all 9302
imp 9303 50
imp 9304 50
imp 9298 9305
imp 9306 50
= 286 411
imp 9308 50
all 9309
imp 9310 50
imp 9311 50
imp 409 9312
imp 9313 50
= 286 426
imp 9315 50
all 9316
imp 9317 50
imp 9318 50
imp 424 9319
imp 9320 50
imp 9321 8523
imp 9314 9322
imp 8922 9323
imp 8499 9324
all 9325
all 9326
all 9327
all 9328
imp 9329 50
imp 9307 9330
imp 9331 50
imp 9332 50
imp 9292 9333
imp 9334 50
* 130 1103
s 9336
= 60 9337
imp 9338 50
all 9339
imp 9340 50
* 1 9337
+ 9342 17
= 758 9343
imp 9344 50
all 9345
imp 9346 50
imp 9347 50
imp 9341 9348
imp 9349 50
* 130 286
s 9351
= 7 9352
imp 9353 50
all 9354
imp 9355 50
* 1 9352
+ 9357 5
= 293 9358
imp 9359 50
all 9360
imp 9361 50
imp 9362 50
imp 9356 9363
imp 9364 50
imp 9365 77
imp 9350 9366
imp 7194 9367
all 9368
all 9369
all 9370
imp 9371 77
imp 9335 9372
imp 9285 9373
all 9374
all 9375
* 87 628
s 9377
= 88 9378
imp 9379 50
all 9380
imp 9381 50
* 1 9378
+ 9383 0
= 597 9384
imp 9385 50
all 9386
imp 9387 50
imp 9388 50
imp 9382 9389
imp 9390 50
* 5794 628
s 9392
= 60 9393
imp 9394 50
all 9395
imp 9396 50
* 1 9393
+ 9398 17
= 597 9399
imp 9400 50
all 9401
imp 9402 50
imp 9403 50
imp 9397 9404
imp 9405 50
* 123 753
s 9407
= 131 9408
imp 9409 50
all 9410
imp 9411 50
* 1 9408
+ 9413 95
= 1129 9414
imp 9415 50
all 9416
imp 9417 50
imp 9418 50
imp 9412 9419
imp 9420 50
= 60 8427
imp 9422 50
all 9423
imp 9424 50
+ 8432 17
= 758 9426
imp 9427 50
all 9428
imp 9429 50
imp 9430 50
imp 9425 9431
imp 9432 50
* 165 1103
s 9434
= 7 9435
imp 9436 50
all 9437
imp 9438 50
* 1 9435
+ 9440 5
= 758 9441
imp 9442 50
all 9443
imp 9444 50
imp 9445 50
imp 9439 9446
imp 9447 50
imp 9448 8595
imp 9433 9449
imp 9421 9450
imp 8579 9451
all 9452
all 9453
all 9454
all 9455
imp 9456 50
imp 9406 9457
imp 9458 50
imp 9459 50
imp 9391 9460
imp 9461 50
* 5794 95
s 9463
= 7 9464
imp 9465 50
all 9466
imp 9467 50
* 1 9464
+ 9469 5
= 122 9470
imp 9471 50
all 9472
imp 9473 50
imp 9474 50
imp 9468 9475
imp 9476 50
* 123 281
s 9478
= 131 9479
imp 9480 50
all 9481
imp 9482 50
* 1 9479
+ 9484 95
= 333 9485
imp 9486 50
all 9487
imp 9488 50
imp 9489 50
imp 9483 9490
imp 9491 50
imp 433 8595
imp 418 9493
imp 9492 9494
imp 8579 9495
all 9496
all 9497
all 9498
all 9499
imp 9500 50
imp 9477 9501
imp 9502 50
imp 9503 50
imp 372 9504
imp 9505 50
* 130 758
s 9507
= 60 9508
imp 9509 50
all 9510
imp 9511 50
* 1 9508
+ 9513 17
= 753 9514
imp 9515 50
all 9516
imp 9517 50
imp 9518 50
imp 9512 9519
imp 9520 50
* 130 293
s 9522
= 7 9523
imp 9524 50
all 9525
imp 9526 50
* 1 9523
+ 9528 5
= 281 9529
imp 9530 50
all 9531
imp 9532 50
imp 9533 50
imp 9527 9534
imp 9535 50
imp 9536 77
imp 9521 9537
imp 7416 9538
all 9539
all 9540
all 9541
imp 9542 77
imp 9506 9543
imp 9462 9544
all 9545
all 9546
all 9547
= 679 257
imp 9549 50
all 9550
imp 9551 50
imp 9552 50
imp 255 9553
imp 9554 50
* 6764 249
s 9556
= 60 9557
imp 9558 50
all 9559
imp 9560 50
* 1 9557
+ 9562 17
= 679 9563
imp 9564 50
all 9565
imp 9566 50
imp 9567 50
imp 9561 9568
imp 9569 50
* 123 1129
s 9571
= 131 9572
imp 9573 50
all 9574
imp 9575 50
* 1 9572
+ 9577 95
= 699 9578
imp 9579 50
all 9580
imp 9581 50
imp 9582 50
imp 9576 9583
imp 9584 50
= 753 310
imp 9586 50
all 9587
imp 9588 50
imp 9589 50
imp 308 9590
imp 9591 50
= 753 325
imp 9593 50
all 9594
imp 9595 50
imp 9596 50
imp 323 9597
imp 9598 50
imp 9599 8653
imp 9592 9600
imp 9585 9601
imp 8644 9602
all 9603
all 9604
all 9605
all 9606
imp 9607 50
imp 9570 9608
imp 9609 50
imp 9610 50
imp 9555 9611
imp 9612 50
* 6764 95
s 9614
= 7 9615
imp 9616 50
all 9617
imp 9618 50
* 1 9615
+ 9620 5
= 122 9621
imp 9622 50
all 9623
imp 9624 50
imp 9625 50
imp 9619 9626
imp 9627 50
* 123 333
s 9629
= 131 9630
imp 9631 50
all 9632
imp 9633 50
* 1 9630
+ 9635 95
= 628 9636
imp 9637 50
all 9638
imp 9639 50
imp 9640 50
imp 9634 9641
imp 9642 50
imp 433 8653
imp 418 9644
imp 9643 9645
imp 8644 9646
all 9647
all 9648
all 9649
all 9650
imp 9651 50
imp 9628 9652
imp 9653 50
imp 9654 50
imp 372 9655
imp 9656 50
= 131 710
imp 9658 50
all 9659
imp 9660 50
* 130 753
s 9662
= 60 9663
imp 9664 50
all 9665
imp 9666 50
* 1 9663
+ 9668 17
= 1129 9669
imp 9670 50
all 9671
imp 9672 50
imp 9673 50
imp 9667 9674
imp 9675 50
* 130 281
s 9677
= 7 9678
imp 9679 50
all 9680
imp 9681 50
* 1 9678
+ 9683 5
= 333 9684
imp 9685 50
all 9686
imp 9687 50
imp 9688 50
imp 9682 9689
imp 9690 50
imp 9691 77
imp 9676 9692
imp 9661 9693
all 9694
all 9695
all 9696
imp 9697 77
imp 9657 9698
imp 9613 9699
all 9700
all 9701
all 9702
all 9703
* 6985 249
s 9705
= 60 9706
imp 9707 50
all 9708
imp 9709 50
* 1 9706
+ 9711 17
= 105 9712
imp 9713 50
all 9714
imp 9715 50
imp 9716 50
imp 9710 9717
imp 9718 50
= 124 1908
imp 9720 50
all 9721
imp 9722 50
* 123 699
s 9724
= 131 9725
imp 9726 50
all 9727
imp 9728 50
* 1 9725
+ 9730 95
= 1113 9731
imp 9732 50
all 9733
imp 9734 50
imp 9735 50
imp 9729 9736
imp 9737 50
imp 332 8694
imp 317 9739
imp 9738 9740
imp 9723 9741
all 9742
all 9743
all 9744
all 9745
imp 9746 50
imp 9719 9747
imp 9748 50
imp 9749 50
imp 264 9750
imp 9751 50
* 6985 95
s 9753
= 7 9754
imp 9755 50
all 9756
imp 9757 50
* 1 9754
+ 9759 5
= 122 9760
imp 9761 50
all 9762
imp 9763 50
imp 9764 50
imp 9758 9765
imp 9766 50
= 131 8257
imp 9768 50
all 9769
imp 9770 50
+ 8262 95
= 597 9772
imp 9773 50
all 9774
imp 9775 50
imp 9776 50
imp 9771 9777
imp 9778 50
imp 433 8694
imp 418 9780
imp 9779 9781
imp 9723 9782
all 9783
all 9784
all 9785
all 9786
imp 9787 50
imp 9767 9788
imp 9789 50
imp 9790 50
imp 372 9791
imp 9792 50
= 131 1399
imp 9794 50
all 9795
imp 9796 50
* 130 1129
s 9798
= 60 9799
imp 9800 50
all 9801
imp 9802 50
* 1 9799
+ 9804 17
= 699 9805
imp 9806 50
all 9807
imp 9808 50
imp 9809 50
imp 9803 9810
imp 9811 50
* 130 333
s 9813
= 7 9814
imp 9815 50
all 9816
imp 9817 50
* 1 9814
+ 9819 5
= 628 9820
imp 9821 50
all 9822
imp 9823 50
imp 9824 50
imp 9818 9825
imp 9826 50
imp 9827 77
imp 9812 9828
imp 9797 9829
all 9830
all 9831
all 9832
imp 9833 77
imp 9793 9834
imp 9752 9835
all 9836
all 9837
all 9838
all 9839
all 9840
* 7206 249
s 9842
= 60 9843
imp 9844 50
all 9845
imp 9846 50
* 1 9843
+ 9848 17
= 105 9849
imp 9850 50
all 9851
imp 9852 50
imp 9853 50
imp 9847 9854
imp 9855 50
= 124 2419
imp 9857 50
all 9858
imp 9859 50
* 123 1113
s 9861
= 131 9862
imp 9863 50
all 9864
imp 9865 50
* 1 9862
+ 9867 95
= 720 9868
imp 9869 50
all 9870
imp 9871 50
imp 9872 50
imp 9866 9873
imp 9874 50
s 1399
= 131 9876
imp 9877 50
all 9878
imp 9879 50
+ 7429 17
= 1 9881
imp 9882 50
imp 9880 9883
imp 9884 50
imp 332 9885
imp 317 9886
imp 9875 9887
imp 9860 9888
all 9889
all 9890
all 9891
all 9892
imp 9893 50
imp 9856 9894
imp 9895 50
imp 9896 50
imp 264 9897
imp 9898 50
* 7206 95
s 9900
= 7 9901
imp 9902 50
all 9903
imp 9904 50
* 1 9901
+ 9906 5
= 122 9907
imp 9908 50
all 9909
imp 9910 50
imp 9911 50
imp 9905 9912
imp 9913 50
= 679 396
imp 9915 50
all 9916
imp 9917 50
imp 9918 50
imp 393 9919
imp 9920 50
imp 433 9885
imp 418 9922
imp 9921 9923
imp 9860 9924
all 9925
all 9926
all 9927
all 9928
imp 9929 50
imp 9914 9930
imp 9931 50
imp 9932 50
imp 372 9933
imp 9934 50
= 131 1908
imp 9936 50
all 9937
imp 9938 50
* 130 699
s 9940
= 60 9941
imp 9942 50
all 9943
imp 9944 50
* 1 9941
+ 9946 17
= 1113 9947
imp 9948 50
all 9949
imp 9950 50
imp 9951 50
imp 9945 9952
imp 9953 50
= 597 474
imp 9955 50
all 9956
imp 9957 50
imp 9958 50
imp 472 9959
imp 9960 50
imp 9961 77
imp 9954 9962
imp 9939 9963
all 9964
all 9965
all 9966
imp 9967 77
imp 9935 9968
imp 9899 9969
all 9970
all 9971
all 9972
all 9973
all 9974
all 9975
* 7428 249
s 9977
= 60 9978
imp 9979 50
all 9980
imp 9981 50
* 1 9978
+ 9983 17
= 105 9984
imp 9985 50
all 9986
imp 9987 50
imp 9988 50
imp 9982 9989
imp 9990 50
= 124 2907
imp 9992 50
all 9993
imp 9994 50
* 123 720
s 9996
= 131 9997
imp 9998 50
all 9999
imp 10000 50
* 1 9997
+ 10002 95
= 727 10003
imp 10004 50
all 10005
imp 10006 50
imp 10007 50
imp 10001 10008
imp 10009 50
s 1908
= 131 10011
imp 10012 50
all 10013
imp 10014 50
* 9876 5
+ 10016 17
= 1 10017
imp 10018 50
imp 10015 10019
imp 10020 50
imp 332 10021
imp 317 10022
imp 10010 10023
imp 9995 10024
all 10025
all 10026
all 10027
all 10028
imp 10029 50
imp 9991 10030
imp 10031 50
imp 10032 50
imp 264 10033
imp 10034 50
* 7428 95
s 10036
= 7 10037
imp 10038 50
all 10039
imp 10040 50
* 1 10037
+ 10042 5
= 122 10043
imp 10044 50
all 10045
imp 10046 50
imp 10047 50
imp 10041 10048
imp 10049 50
imp 433 10021
imp 418 10051
imp 403 10052
imp 9995 10053
all 10054
all 10055
all 10056
all 10057
imp 10058 50
imp 10050 10059
imp 10060 50
imp 10061 50
imp 372 10062
imp 10063 50
= 131 2419
imp 10065 50
all 10066
imp 10067 50
* 130 1113
s 10069
= 60 10070
imp 10071 50
all 10072
imp 10073 50
* 1 10070
+ 10075 17
= 720 10076
imp 10077 50
all 10078
imp 10079 50
imp 10080 50
imp 10074 10081
imp 10082 50
imp 10083 482
imp 10068 10084
all 10085
all 10086
all 10087
imp 10088 77
imp 10064 10089
imp 10035 10090
all 10091
all 10092
all 10093
all 10094
all 10095
all 10096
all 10097
* 9876 249
s 10099
= 60 10100
imp 10101 50
all 10102
imp 10103 50
* 1 10100
+ 10105 17
= 105 10106
imp 10107 50
all 10108
imp 10109 50
imp 10110 50
imp 10104 10111
imp 10112 50
= 124 3302
imp 10114 50
all 10115
imp 10116 50
= 703 295
imp 10118 50
all 10119
imp 10120 50
imp 10121 50
imp 292 10122
imp 10123 50
s 2419
= 131 10125
imp 10126 50
all 10127
imp 10128 50
* 10011 5
+ 10130 17
= 1 10131
imp 10132 50
imp 10129 10133
imp 10134 50
imp 332 10135
imp 317 10136
imp 10124 10137
imp 10117 10138
all 10139
all 10140
all 10141
all 10142
imp 10143 50
imp 10113 10144
imp 10145 50
imp 10146 50
imp 264 10147
imp 10148 50
* 9876 95
s 10150
= 7 10151
imp 10152 50
all 10153
imp 10154 50
* 1 10151
+ 10156 5
= 122 10157
imp 10158 50
all 10159
imp 10160 50
imp 10161 50
imp 10155 10162
imp 10163 50
imp 433 10135
imp 418 10165
imp 403 10166
imp 10117 10167
all 10168
all 10169
all 10170
all 10171
imp 10172 50
imp 10164 10173
imp 10174 50
imp 10175 50
imp 372 10176
imp 10177 50
= 131 2907
imp 10179 50
all 10180
imp 10181 50
= 727 459
imp 10183 50
all 10184
imp 10185 50
imp 10186 50
imp 457 10187
imp 10188 50
imp 10189 482
imp 10182 10190
all 10191
all 10192
all 10193
imp 10194 77
imp 10178 10195
imp 10149 10196
all 10197
all 10198
all 10199
all 10200
all 10201
all 10202
all 10203
all 10204
* 10011 249
s 10206
= 60 10207
imp 10208 50
all 10209
imp 10210 50
* 1 10207
+ 10212 17
= 105 10213
imp 10214 50
all 10215
imp 10216 50
imp 10217 50
imp 10211 10218
imp 10219 50
= 124 3646
imp 10221 50
all 10222
imp 10223 50
s 2907
= 131 10225
imp 10226 50
all 10227
imp 10228 50
* 10125 5
+ 10230 17
= 1 10231
imp 10232 50
imp 10229 10233
imp 10234 50
imp 332 10235
imp 317 10236
imp 302 10237
imp 10224 10238
all 10239
all 10240
all 10241
all 10242
imp 10243 50
imp 10220 10244
imp 10245 50
imp 10246 50
imp 264 10247
imp 10248 50
* 10011 95
s 10250
= 7 10251
imp 10252 50
all 10253
imp 10254 50
* 1 10251
+ 10256 5
= 122 10257
imp 10258 50
all 10259
imp 10260 50
imp 10261 50
imp 10255 10262
imp 10263 50
imp 433 10235
imp 418 10265
imp 403 10266
imp 10224 10267
all 10268
all 10269
all 10270
all 10271
imp 10272 50
imp 10264 10273
imp 10274 50
imp 10275 50
imp 372 10276
imp 10277 50
= 131 3302
imp 10279 50
all 10280
imp 10281 50
imp 10282 483
all 10283
all 10284
all 10285
imp 10286 77
imp 10278 10287
imp 10249 10288
all 10289
all 10290
all 10291
all 10292
all 10293
all 10294
all 10295
all 10296
all 10297
s 3302
= 131 10299
imp 10300 50
all 10301
imp 10302 50
* 10225 5
+ 10304 17
= 1 10305
imp 10306 50
imp 10303 10307
imp 10308 50
imp 332 10309
imp 317 10310
imp 302 10311
imp 285 10312
all 10313
all 10314
all 10315
all 10316
imp 10317 50
imp 280 10318
imp 10319 50
imp 10320 50
imp 264 10321
imp 10322 50
imp 433 10309
imp 418 10324
imp 403 10325
imp 285 10326
all 10327
all 10328
all 10329
all 10330
imp 10331 50
imp 387 10332
imp 10333 50
imp 10334 50
imp 372 10335
imp 10336 50
imp 10337 488
imp 10323 10338
all 10339
all 10340
all 10341
all 10342
all 10343
all 10344
all 10345
all 10346
all 10347
all 10348
spec 503 1369 4998
mp 502 10350 4998
spec 10349 1103 10351
spec 10298 281 10352
spec 10205 293 10353
spec 10098 155 10354
spec 9976 105 10355
spec 9841 286 10356
spec 9704 394 10357
spec 9548 249 10358
spec 9376 122 10359
spec 9214 597 10360
spec 9050 628 10361
mp 8299 10362 4998
mp 5789 10363 4998
imp 9365 1062
imp 10365 50
imp 10366 50
imp 9350 10367
imp 10368 50
imp 10369 50
imp 7194 10370
imp 10371 50
imp 10372 50
all 10373
imp 10374 50
imp 10375 50
all 10376
imp 10377 50
imp 10378 50
all 10379
imp 10380 50
s 249
+ 10382 1
= 10383 720
imp 10384 50
all 10385
imp 10386 50
* 10382 1385
s 10388
= 60 10389
imp 10390 50
all 10391
imp 10392 50
* 1 10389
+ 10394 17
= 1103 10395
imp 10396 50
all 10397
imp 10398 50
imp 10399 50
imp 10393 10400
imp 10401 50
* 10382 394
s 10403
= 7 10404
imp 10405 50
all 10406
imp 10407 50
* 1 10404
+ 10409 5
= 286 10410
imp 10411 50
all 10412
imp 10413 50
imp 10414 50
imp 10408 10415
imp 10416 50
imp 10417 1062
imp 10418 50
imp 10419 50
imp 10402 10420
imp 10421 50
imp 10422 50
imp 10387 10423
imp 10424 50
imp 10425 50
all 10426
imp 10427 50
imp 10428 50
all 10429
imp 10430 50
spec 10379 17 4998
= 7 389
imp 10433 50
all 10434
imp 10435 50
+ 395 5
= 394 10437
imp 10438 50
all 10439
imp 10440 50
imp 10441 50
imp 10436 10442
imp 10443 50
= 17 1
imp 10445 50
imp 10446 50
imp 10444 10447
imp 10448 50
imp 10449 50
imp 8255 10450
imp 10451 50
imp 10452 50
imp 5765 10453
imp 10454 50
imp 10455 50
all 10456
imp 10457 50
spec 10429 5 4998
spec 10456 1 4998
mp 6606 4998 4998
mp 8114 4998 4998
mp 481 4998 4998
mp 78 10463 4998
intro 10464
mp 8116 10462 10465
intro 10466
mp 8119 10461 10467
intro 10468
mp 8122 10460 10469
intro 10470
mp 10458 10459 10471
intro 10472
mp 10431 10432 10473
intro 10474
mp 10381 4998 10475
intro 10476
dne 10477
mp 77 4998 10478
intro 10479
mp 77 4998 4998
intro 10481
mp 78 10480 10482
intro 10483
dne 10484
intro 10485
intro 10486
intro 10487
gen 10488
gen 10489
gen 10490
mp 9007 10364 10491
mp 9002 4998 10492
intro 10493
dne 10494
mp 8131 4998 10495
intro 10496
mp 8131 4998 4998
intro 10498
mp 9001 10497 10499
intro 10500
dne 10501
mp 8131 4998 10502
* 59 286
s 10504
= 7 10505
imp 10506 50
all 10507
imp 10508 50
* 1 10505
+ 10510 5
= 293 10511
imp 10512 50
all 10513
imp 10514 50
imp 10515 50
imp 10509 10516
imp 10517 50
imp 10518 50
all 10519
* 59 293
s 10521
= 7 10522
imp 10523 50
all 10524
imp 10525 50
* 1 10522
+ 10527 5
= 281 10528
imp 10529 50
all 10530
imp 10531 50
imp 10532 50
imp 10526 10533
imp 10534 50
imp 10535 50
all 10536
imp 10537 50
= 333 544
imp 10539 50
all 10540
imp 10541 50
imp 10542 50
imp 533 10543
imp 10544 50
imp 10545 50
all 10546
imp 10547 50
all 10548
spec 561 394 4998
spec 10549 181 10550
spec 10538 1 10551
* 394 2907
+ 10553 155
s 10554
* 10555 4247
s 10556
= 124 10557
imp 10558 50
all 10559
imp 10560 50
* 1 10557
+ 10562 122
= 4519 10563
imp 10564 50
all 10565
imp 10566 50
imp 10567 50
imp 10561 10568
imp 10569 50
* 10555 3646
s 10571
= 131 10572
imp 10573 50
all 10574
imp 10575 50
* 1 10572
+ 10577 95
= 3960 10578
imp 10579 50
all 10580
imp 10581 50
imp 10582 50
imp 10576 10583
imp 10584 50
imp 10585 7946
imp 10586 50
imp 10587 50
imp 10570 10588
imp 10589 50
imp 10590 50
all 10591
imp 10592 50
imp 10593 50
all 10594
imp 10595 50
imp 10596 50
all 10597
imp 10598 50
imp 10599 50
all 10600
imp 10601 50
imp 10602 816
imp 10603 50
imp 10604 50
imp 698 10605
imp 10606 50
imp 10607 50
all 10608
imp 10609 50
imp 10610 50
all 10611
imp 10612 50
imp 6783 10613
all 10614
imp 10615 50
imp 6779 10616
imp 10617 50
imp 10618 50
imp 662 10619
imp 10620 50
imp 10621 50
all 10622
imp 10623 50
imp 10624 50
all 10625
imp 10626 50
* 737 679
s 10628
= 60 10629
imp 10630 50
all 10631
imp 10632 50
* 1 10629
+ 10634 17
= 1385 10635
imp 10636 50
all 10637
imp 10638 50
imp 10639 50
imp 10633 10640
imp 10641 50
imp 10642 6834
imp 10643 50
imp 10644 50
imp 10585 10645
imp 10646 50
imp 10647 50
imp 10570 10648
imp 10649 50
imp 10650 50
all 10651
imp 10652 50
imp 10653 50
all 10654
imp 10655 50
imp 10656 50
all 10657
imp 10658 50
imp 10659 50
all 10660
imp 10661 50
imp 10662 816
imp 10663 50
imp 10664 50
imp 698 10665
imp 10666 50
imp 10667 50
all 10668
imp 10669 50
imp 10670 50
all 10671
imp 10672 50
imp 6783 10673
all 10674
imp 10675 50
imp 6779 10676
imp 10677 50
imp 10678 50
imp 662 10679
imp 10680 50
imp 10681 50
all 10682
imp 10683 50
imp 10684 50
all 10685
imp 10686 50
imp 10687 50
imp 10627 10688
imp 10689 50
imp 10690 50
all 10691
imp 10692 50
= 7 1036
imp 10694 50
all 10695
imp 10696 50
+ 1041 5
= 155 10698
imp 10699 50
all 10700
imp 10701 50
imp 10702 50
imp 10697 10703
imp 10704 50
imp 10705 50
all 10706
* 59 155
s 10708
= 7 10709
imp 10710 50
all 10711
imp 10712 50
* 1 10709
+ 10714 5
= 132 10715
imp 10716 50
all 10717
imp 10718 50
imp 10719 50
imp 10713 10720
imp 10721 50
imp 10722 50
all 10723
imp 10724 50
= 139 544
imp 10726 50
all 10727
imp 10728 50
imp 10729 50
imp 533 10730
imp 10731 50
imp 10732 50
all 10733
imp 10734 50
all 10735
spec 561 249 4998
spec 10736 122 10737
spec 10725 5 10738
* 286 3302
+ 10740 155
s 10741
* 10742 4519
s 10743
= 124 10744
imp 10745 50
all 10746
imp 10747 50
* 1 10744
+ 10749 122
= 4763 10750
imp 10751 50
all 10752
imp 10753 50
imp 10754 50
imp 10748 10755
imp 10756 50
* 10742 3960
s 10758
= 131 10759
imp 10760 50
all 10761
imp 10762 50
* 1 10759
+ 10764 95
= 4247 10765
imp 10766 50
all 10767
imp 10768 50
imp 10769 50
imp 10763 10770
imp 10771 50
imp 10772 7794
imp 10773 50
imp 10774 50
imp 10757 10775
imp 10776 50
imp 10777 50
all 10778
imp 10779 50
imp 10780 50
all 10781
imp 10782 50
imp 10783 50
all 10784
imp 10785 50
imp 10786 50
all 10787
imp 10788 50
imp 10789 816
imp 10790 50
imp 10791 50
imp 698 10792
imp 10793 50
imp 10794 50
all 10795
imp 10796 50
imp 10797 50
all 10798
imp 10799 50
imp 7004 10800
all 10801
imp 10802 50
imp 7000 10803
imp 10804 50
imp 10805 50
imp 662 10806
imp 10807 50
imp 10808 50
all 10809
imp 10810 50
imp 10811 50
all 10812
imp 10813 50
* 737 1385
s 10815
= 60 10816
imp 10817 50
all 10818
imp 10819 50
* 1 10816
+ 10821 17
= 1103 10822
imp 10823 50
all 10824
imp 10825 50
imp 10826 50
imp 10820 10827
imp 10828 50
imp 10829 7055
imp 10830 50
imp 10831 50
imp 10772 10832
imp 10833 50
imp 10834 50
imp 10757 10835
imp 10836 50
imp 10837 50
all 10838
imp 10839 50
imp 10840 50
all 10841
imp 10842 50
imp 10843 50
all 10844
imp 10845 50
imp 10846 50
all 10847
imp 10848 50
imp 10849 816
imp 10850 50
imp 10851 50
imp 698 10852
imp 10853 50
imp 10854 50
all 10855
imp 10856 50
imp 10857 50
all 10858
imp 10859 50
imp 7004 10860
all 10861
imp 10862 50
imp 7000 10863
imp 10864 50
imp 10865 50
imp 662 10866
imp 10867 50
imp 10868 50
all 10869
imp 10870 50
imp 10871 50
all 10872
imp 10873 50
imp 10874 50
imp 10814 10875
imp 10876 50
imp 10877 50
all 10878
imp 10879 50
= 124 6766
imp 10881 50
all 10882
imp 10883 50
+ 6771 122
= 17 10885
imp 10886 50
all 10887
imp 10888 50
imp 10889 50
imp 10884 10890
imp 10891 50
imp 10892 10616
imp 10893 50
imp 10894 50
imp 662 10895
imp 10896 50
imp 10897 50
all 10898
imp 10899 50
imp 10900 50
all 10901
imp 10902 50
imp 10892 10676
imp 10904 50
imp 10905 50
imp 662 10906
imp 10907 50
imp 10908 50
all 10909
imp 10910 50
imp 10911 50
all 10912
imp 10913 50
imp 10914 50
imp 10903 10915
imp 10916 50
spec 10878 5 4998
= 60 9523
imp 10919 50
all 10920
imp 10921 50
+ 9528 17
= 281 10923
imp 10924 50
all 10925
imp 10926 50
imp 10927 50
imp 10922 10928
imp 10929 50
= 7 9479
imp 10931 50
all 10932
imp 10933 50
+ 9484 5
= 333 10935
imp 10936 50
all 10937
imp 10938 50
imp 10939 50
imp 10934 10940
imp 10941 50
imp 10942 10814
imp 5930 10943
* 59 333
s 10945
= 7 10946
imp 10947 50
all 10948
imp 10949 50
* 1 10946
+ 10951 5
= 628 10952
imp 10953 50
all 10954
imp 10955 50
imp 10956 50
imp 10950 10957
imp 10958 50
* 737 703
s 10960
= 60 10961
imp 10962 50
all 10963
imp 10964 50
* 1 10961
+ 10966 17
= 710 10967
imp 10968 50
all 10969
imp 10970 50
imp 10971 50
imp 10965 10972
imp 10973 50
imp 10974 7277
imp 10975 50
imp 10976 50
imp 7259 10977
imp 10978 50
imp 10979 50
imp 7244 10980
imp 10981 50
imp 10982 50
all 10983
imp 10984 50
imp 10985 50
all 10986
imp 10987 50
imp 10988 50
all 10989
imp 10990 50
imp 10991 50
all 10992
imp 10993 50
imp 10994 816
imp 10995 50
imp 10996 50
imp 698 10997
imp 10998 50
imp 10999 50
all 11000
imp 11001 50
imp 11002 50
all 11003
imp 11004 50
imp 7225 11005
all 11006
imp 11007 50
imp 7221 11008
imp 11009 50
imp 11010 50
imp 662 11011
imp 11012 50
imp 11013 50
all 11014
imp 11015 50
imp 11016 50
all 11017
imp 11018 50
imp 10959 11019
imp 7400 11020
all 11021
spec 11022 17 4998
spec 10944 5 11023
mp 6752 11024 4998
mp 10930 11025 4998
mp 10903 4998 11026
= 1 17
= 7 405
imp 11029 50
all 11030
imp 11031 50
+ 410 5
= 132 11033
imp 11034 50
all 11035
imp 11036 50
imp 11037 50
imp 11032 11038
imp 11039 50
imp 11040 10445
imp 9492 11041
imp 5930 11042
= 10383 727
imp 11044 50
all 11045
imp 11046 50
* 10382 333
s 11048
= 60 11049
imp 11050 50
all 11051
imp 11052 50
* 1 11049
+ 11054 17
= 628 11055
imp 11056 50
all 11057
imp 11058 50
imp 11059 50
imp 11053 11060
imp 11061 50
* 10382 132
s 11063
= 7 11064
imp 11065 50
all 11066
imp 11067 50
* 1 11064
+ 11069 5
= 139 11070
imp 11071 50
all 11072
imp 11073 50
imp 11074 50
imp 11068 11075
imp 11076 50
imp 11077 77
imp 11062 11078
imp 11047 11079
all 11080
* 130 628
s 11082
= 60 11083
imp 11084 50
all 11085
imp 11086 50
* 1 11083
+ 11088 17
= 597 11089
imp 11090 50
all 11091
imp 11092 50
imp 11093 50
imp 11087 11094
imp 11095 50
* 130 139
s 11097
= 7 11098
imp 11099 50
all 11100
imp 11101 50
* 1 11098
+ 11103 5
= 125 11104
imp 11105 50
all 11106
imp 11107 50
imp 11108 50
imp 11102 11109
imp 11110 50
imp 11111 77
imp 11096 11112
imp 7416 11113
all 11114
all 11115
= 679 679
* 87 122
s 11118
= 88 11119
imp 11120 50
all 11121
imp 11122 50
* 1 11119
+ 11124 0
= 249 11125
imp 11126 50
all 11127
imp 11128 50
imp 11129 50
imp 11123 11130
imp 11131 50
* 5794 122
s 11133
= 9008 11134
imp 11135 50
all 11136
imp 11137 50
* 1 11134
+ 11139 1385
= 249 11140
imp 11141 50
all 11142
imp 11143 50
imp 11144 50
imp 11138 11145
imp 11146 50
= 131 8780
imp 11148 50
all 11149
imp 11150 50
+ 8785 95
= 181 11152
imp 11153 50
all 11154
imp 11155 50
imp 11156 50
imp 11151 11157
imp 11158 50
= 60 134
imp 11160 50
all 11161
imp 11162 50
+ 140 17
= 139 11164
imp 11165 50
all 11166
imp 11167 50
imp 11168 50
imp 11163 11169
imp 11170 50
* 165 132
s 11172
= 7 11173
imp 11174 50
all 11175
imp 11176 50
* 1 11173
+ 11178 5
= 139 11179
imp 11180 50
all 11181
imp 11182 50
imp 11183 50
imp 11177 11184
imp 11185 50
* 703 727
* 11187 720
s 11188
= 131 11189
imp 11190 50
all 11191
imp 11192 50
* 727 720
* 11194 1113
s 11195
* 11196 5
+ 11197 17
= 1 11198
imp 11199 50
imp 11193 11200
imp 11201 50
imp 11186 11202
imp 11171 11203
imp 11159 11204
imp 8579 11205
all 11206
all 11207
all 11208
all 11209
imp 11210 50
imp 11147 11211
imp 11212 50
imp 11213 50
imp 11132 11214
imp 11215 50
* 87 394
s 11217
= 88 11218
imp 11219 50
all 11220
imp 11221 50
* 1 11218
+ 11223 0
= 286 11224
imp 11225 50
all 11226
imp 11227 50
imp 11228 50
imp 11222 11229
imp 11230 50
* 5794 394
s 11232
= 9008 11233
imp 11234 50
all 11235
imp 11236 50
* 1 11233
+ 11238 1385
= 286 11239
imp 11240 50
all 11241
imp 11242 50
imp 11243 50
imp 11237 11244
imp 11245 50
= 131 8346
imp 11247 50
all 11248
imp 11249 50
+ 8351 95
= 679 11251
imp 11252 50
all 11253
imp 11254 50
imp 11255 50
imp 11250 11256
imp 11257 50
= 60 9630
imp 11259 50
all 11260
imp 11261 50
+ 9635 17
= 628 11263
imp 11264 50
all 11265
imp 11266 50
imp 11267 50
imp 11262 11268
imp 11269 50
* 165 333
s 11271
= 7 11272
imp 11273 50
all 11274
imp 11275 50
* 1 11272
+ 11277 5
= 628 11278
imp 11279 50
all 11280
imp 11281 50
imp 11282 50
imp 11276 11283
imp 11284 50
imp 11285 11202
imp 11270 11286
imp 11258 11287
imp 8579 11288
all 11289
all 11290
all 11291
all 11292
imp 11293 50
imp 11246 11294
imp 11295 50
imp 11296 50
imp 11231 11297
imp 11298 50
+ 2390 1
* 6764 286
s 11301
= 11300 11302
imp 11303 50
all 11304
imp 11305 50
* 1 11302
+ 11307 1103
= 293 11308
imp 11309 50
all 11310
imp 11311 50
imp 11312 50
imp 11306 11313
imp 11314 50
* 710 703
* 11316 727
s 11317
= 131 11318
imp 11319 50
all 11320
imp 11321 50
* 11189 5
+ 11323 17
= 1 11324
imp 11325 50
imp 11322 11326
imp 11327 50
imp 8285 11328
imp 8270 11329
imp 8255 11330
imp 8644 11331
all 11332
all 11333
all 11334
all 11335
imp 11336 50
imp 11315 11337
imp 11338 50
imp 11339 50
imp 8224 11340
imp 11341 50
= 7 9557
imp 11343 50
all 11344
imp 11345 50
+ 9562 5
= 105 11347
imp 11348 50
all 11349
imp 11350 50
imp 11351 50
imp 11346 11352
imp 11353 50
imp 332 11328
imp 317 11355
imp 403 11356
imp 8644 11357
all 11358
all 11359
all 11360
all 11361
imp 11362 50
imp 11354 11363
imp 11364 50
imp 11365 50
imp 264 11366
imp 11367 50
= 1385 1
imp 9661 9003
all 11370
all 11371
all 11372
imp 11369 11373
imp 11368 11374
imp 11342 11375
* 6985 293
s 11377
= 60 11378
imp 11379 50
all 11380
imp 11381 50
* 1 11378
+ 11383 17
= 281 11384
imp 11385 50
all 11386
imp 11387 50
imp 11388 50
imp 11382 11389
imp 11390 50
* 1399 710
* 11392 703
s 11393
= 131 11394
imp 11395 50
all 11396
imp 11397 50
* 11318 5
+ 11399 17
= 1 11400
imp 11401 50
imp 11398 11402
imp 11403 50
imp 8374 11404
imp 8359 11405
imp 8344 11406
imp 9723 11407
all 11408
all 11409
all 11410
all 11411
imp 11412 50
imp 11391 11413
imp 11414 50
imp 11415 50
imp 8314 11416
imp 11417 50
* 6985 105
s 11419
= 7 11420
imp 11421 50
all 11422
imp 11423 50
* 1 11420
+ 11425 5
= 155 11426
imp 11427 50
all 11428
imp 11429 50
imp 11430 50
imp 11424 11431
imp 11432 50
imp 8808 11404
imp 8793 11434
imp 8778 11435
imp 9723 11436
all 11437
all 11438
all 11439
all 11440
imp 11441 50
imp 11433 11442
imp 11443 50
imp 11444 50
imp 8748 11445
imp 11446 50
imp 9797 9042
all 11448
all 11449
all 11450
imp 77 11451
imp 11447 11452
imp 11418 11453
all 11454
* 7206 281
s 11456
= 60 11457
imp 11458 50
all 11459
imp 11460 50
* 1 11457
+ 11462 17
= 333 11463
imp 11464 50
all 11465
imp 11466 50
imp 11467 50
imp 11461 11468
imp 11469 50
* 1908 1399
* 11471 710
s 11472
= 131 11473
imp 11474 50
all 11475
imp 11476 50
* 11394 5
+ 11478 17
= 1 11479
imp 11480 50
imp 11477 11481
imp 11482 50
imp 9107 11483
imp 9092 11484
imp 8440 11485
imp 9860 11486
all 11487
all 11488
all 11489
all 11490
imp 11491 50
imp 11470 11492
imp 11493 50
imp 11494 50
imp 9065 11495
imp 11496 50
= 132 365
imp 11498 50
all 11499
imp 11500 50
imp 11501 50
imp 363 11502
imp 11503 50
= 132 9907
imp 11505 50
all 11506
imp 11507 50
imp 11508 50
imp 9905 11509
imp 11510 50
= 394 411
imp 11512 50
all 11513
imp 11514 50
imp 11515 50
imp 409 11516
imp 11517 50
= 394 426
imp 11519 50
all 11520
imp 11521 50
imp 11522 50
imp 424 11523
imp 11524 50
imp 11525 11483
imp 11518 11526
imp 302 11527
imp 9860 11528
all 11529
all 11530
all 11531
all 11532
imp 11533 50
imp 11511 11534
imp 11535 50
imp 11536 50
imp 11504 11537
imp 11538 50
imp 9939 9206
all 11540
all 11541
all 11542
imp 77 11543
imp 11539 11544
imp 11497 11545
all 11546
all 11547
* 7428 333
s 11549
= 60 11550
imp 11551 50
all 11552
imp 11553 50
* 1 11550
+ 11555 17
= 628 11556
imp 11557 50
all 11558
imp 11559 50
imp 11560 50
imp 11554 11561
imp 11562 50
* 2419 1908
* 11564 1399
s 11565
= 131 11566
imp 11567 50
all 11568
imp 11569 50
* 11473 5
+ 11571 17
= 1 11572
imp 11573 50
imp 11570 11574
imp 11575 50
imp 9271 11576
imp 9256 11577
imp 8514 11578
imp 9995 11579
all 11580
all 11581
all 11582
all 11583
imp 11584 50
imp 11563 11585
imp 11586 50
imp 11587 50
imp 9229 11588
imp 11589 50
imp 433 11576
imp 418 11591
imp 8922 11592
imp 9995 11593
all 11594
all 11595
all 11596
all 11597
imp 11598 50
imp 10050 11599
imp 11600 50
imp 11601 50
imp 372 11602
imp 11603 50
imp 10068 9367
all 11605
all 11606
all 11607
imp 77 11608
imp 11604 11609
imp 11590 11610
all 11611
all 11612
all 11613
= 597 257
imp 11615 50
all 11616
imp 11617 50
imp 11618 50
imp 255 11619
imp 11620 50
= 597 10106
imp 11622 50
all 11623
imp 11624 50
imp 11625 50
imp 10104 11626
imp 11627 50
= 758 310
imp 11629 50
all 11630
imp 11631 50
imp 11632 50
imp 308 11633
imp 11634 50
= 758 325
imp 11636 50
all 11637
imp 11638 50
imp 11639 50
imp 323 11640
imp 11641 50
* 2907 2419
* 11643 1908
s 11644
= 131 11645
imp 11646 50
all 11647
imp 11648 50
* 11566 5
+ 11650 17
= 1 11651
imp 11652 50
imp 11649 11653
imp 11654 50
imp 11642 11655
imp 11635 11656
imp 9421 11657
imp 10117 11658
all 11659
all 11660
all 11661
all 11662
imp 11663 50
imp 11628 11664
imp 11665 50
imp 11666 50
imp 11621 11667
imp 11668 50
imp 433 11655
imp 418 11670
imp 9492 11671
imp 10117 11672
all 11673
all 11674
all 11675
all 11676
imp 11677 50
imp 10164 11678
imp 11679 50
imp 11680 50
imp 372 11681
imp 11682 50
imp 10182 9538
all 11684
all 11685
all 11686
imp 77 11687
imp 11683 11688
imp 11669 11689
all 11690
all 11691
all 11692
all 11693
* 3302 2907
* 11695 2419
s 11696
= 131 11697
imp 11698 50
all 11699
imp 11700 50
* 11645 5
+ 11702 17
= 1 11703
imp 11704 50
imp 11701 11705
imp 11706 50
imp 332 11707
imp 317 11708
imp 9585 11709
imp 10224 11710
all 11711
all 11712
all 11713
all 11714
imp 11715 50
imp 10220 11716
imp 11717 50
imp 11718 50
imp 264 11719
imp 11720 50
imp 433 11707
imp 418 11722
imp 9643 11723
imp 10224 11724
all 11725
all 11726
all 11727
all 11728
imp 11729 50
imp 10264 11730
imp 11731 50
imp 11732 50
imp 372 11733
imp 11734 50
imp 10282 9693
all 11736
all 11737
all 11738
imp 77 11739
imp 11735 11740
imp 11721 11741
all 11742
all 11743
all 11744
all 11745
all 11746
* 10125 249
s 11748
= 60 11749
imp 11750 50
all 11751
imp 11752 50
* 1 11749
+ 11754 17
= 105 11755
imp 11756 50
all 11757
imp 11758 50
imp 11759 50
imp 11753 11760
imp 11761 50
= 124 3960
imp 11763 50
all 11764
imp 11765 50
* 3646 3302
* 11767 2907
s 11768
= 131 11769
imp 11770 50
all 11771
imp 11772 50
* 11697 5
+ 11774 17
= 1 11775
imp 11776 50
imp 11773 11777
imp 11778 50
imp 332 11779
imp 317 11780
imp 9738 11781
imp 11766 11782
all 11783
all 11784
all 11785
all 11786
imp 11787 50
imp 11762 11788
imp 11789 50
imp 11790 50
imp 264 11791
imp 11792 50
* 10125 95
s 11794
= 7 11795
imp 11796 50
all 11797
imp 11798 50
* 1 11795
+ 11800 5
= 122 11801
imp 11802 50
all 11803
imp 11804 50
imp 11805 50
imp 11799 11806
imp 11807 50
= 597 396
imp 11809 50
all 11810
imp 11811 50
imp 11812 50
imp 393 11813
imp 11814 50
imp 433 11779
imp 418 11816
imp 11815 11817
imp 11766 11818
all 11819
all 11820
all 11821
all 11822
imp 11823 50
imp 11808 11824
imp 11825 50
imp 11826 50
imp 372 11827
imp 11828 50
= 131 3646
imp 11830 50
all 11831
imp 11832 50
= 628 474
imp 11834 50
all 11835
imp 11836 50
imp 11837 50
imp 472 11838
imp 11839 50
imp 11840 77
imp 9812 11841
imp 11833 11842
all 11843
all 11844
all 11845
imp 77 11846
imp 11829 11847
imp 11793 11848
all 11849
all 11850
all 11851
all 11852
all 11853
all 11854
* 10225 249
s 11856
= 60 11857
imp 11858 50
all 11859
imp 11860 50
* 1 11857
+ 11862 17
= 105 11863
imp 11864 50
all 11865
imp 11866 50
imp 11867 50
imp 11861 11868
imp 11869 50
= 124 4247
imp 11871 50
all 11872
imp 11873 50
* 3960 3646
* 11875 3302
s 11876
= 131 11877
imp 11878 50
all 11879
imp 11880 50
* 11769 5
+ 11882 17
= 1 11883
imp 11884 50
imp 11881 11885
imp 11886 50
imp 332 11887
imp 317 11888
imp 9875 11889
imp 11874 11890
all 11891
all 11892
all 11893
all 11894
imp 11895 50
imp 11870 11896
imp 11897 50
imp 11898 50
imp 264 11899
imp 11900 50
* 10225 95
s 11902
= 7 11903
imp 11904 50
all 11905
imp 11906 50
* 1 11903
+ 11908 5
= 122 11909
imp 11910 50
all 11911
imp 11912 50
imp 11913 50
imp 11907 11914
imp 11915 50
imp 433 11887
imp 418 11917
imp 403 11918
imp 11874 11919
all 11920
all 11921
all 11922
all 11923
imp 11924 50
imp 11916 11925
imp 11926 50
imp 11927 50
imp 372 11928
imp 11929 50
= 131 3960
imp 11931 50
all 11932
imp 11933 50
imp 9954 482
imp 11934 11935
all 11936
all 11937
all 11938
imp 77 11939
imp 11930 11940
imp 11901 11941
all 11942
all 11943
all 11944
all 11945
all 11946
all 11947
all 11948
* 10299 249
s 11950
= 60 11951
imp 11952 50
all 11953
imp 11954 50
* 1 11951
+ 11956 17
= 105 11957
imp 11958 50
all 11959
imp 11960 50
imp 11961 50
imp 11955 11962
imp 11963 50
= 124 4519
imp 11965 50
all 11966
imp 11967 50
= 727 295
imp 11969 50
all 11970
imp 11971 50
imp 11972 50
imp 292 11973
imp 11974 50
* 4247 3960
* 11976 3646
s 11977
= 131 11978
imp 11979 50
all 11980
imp 11981 50
* 11877 5
+ 11983 17
= 1 11984
imp 11985 50
imp 11982 11986
imp 11987 50
imp 332 11988
imp 317 11989
imp 11975 11990
imp 11968 11991
all 11992
all 11993
all 11994
all 11995
imp 11996 50
imp 11964 11997
imp 11998 50
imp 11999 50
imp 264 12000
imp 12001 50
* 10299 95
s 12003
= 7 12004
imp 12005 50
all 12006
imp 12007 50
* 1 12004
+ 12009 5
= 122 12010
imp 12011 50
all 12012
imp 12013 50
imp 12014 50
imp 12008 12015
imp 12016 50
imp 433 11988
imp 418 12018
imp 403 12019
imp 11968 12020
all 12021
all 12022
all 12023
all 12024
imp 12025 50
imp 12017 12026
imp 12027 50
imp 12028 50
imp 372 12029
imp 12030 50
= 131 4247
imp 12032 50
all 12033
imp 12034 50
= 720 459
imp 12036 50
all 12037
imp 12038 50
imp 12039 50
imp 457 12040
imp 12041 50
imp 12042 482
imp 12035 12043
all 12044
all 12045
all 12046
imp 77 12047
imp 12031 12048
imp 12002 12049
all 12050
all 12051
all 12052
all 12053
all 12054
all 12055
all 12056
all 12057
s 3646
* 12059 249
s 12060
= 60 12061
imp 12062 50
all 12063
imp 12064 50
* 1 12061
+ 12066 17
= 105 12067
imp 12068 50
all 12069
imp 12070 50
imp 12071 50
imp 12065 12072
imp 12073 50
= 124 4763
imp 12075 50
all 12076
imp 12077 50
* 4519 4247
* 12079 3960
s 12080
= 131 12081
imp 12082 50
all 12083
imp 12084 50
* 11978 5
+ 12086 17
= 1 12087
imp 12088 50
imp 12085 12089
imp 12090 50
imp 332 12091
imp 317 12092
imp 302 12093
imp 12078 12094
all 12095
all 12096
all 12097
all 12098
imp 12099 50
imp 12074 12100
imp 12101 50
imp 12102 50
imp 264 12103
imp 12104 50
* 12059 95
s 12106
= 7 12107
imp 12108 50
all 12109
imp 12110 50
* 1 12107
+ 12112 5
= 122 12113
imp 12114 50
all 12115
imp 12116 50
imp 12117 50
imp 12111 12118
imp 12119 50
imp 433 12091
imp 418 12121
imp 403 12122
imp 12078 12123
all 12124
all 12125
all 12126
all 12127
imp 12128 50
imp 12120 12129
imp 12130 50
imp 12131 50
imp 372 12132
imp 12133 50
= 131 4519
imp 12135 50
all 12136
imp 12137 50
imp 12138 483
all 12139
all 12140
all 12141
imp 77 12142
imp 12134 12143
imp 12105 12144
all 12145
all 12146
all 12147
all 12148
all 12149
all 12150
all 12151
all 12152
all 12153
* 4763 4519
* 12155 4247
s 12156
= 131 12157
imp 12158 50
all 12159
imp 12160 50
* 12081 5
+ 12162 17
= 1 12163
imp 12164 50
imp 12161 12165
imp 12166 50
imp 332 12167
imp 317 12168
imp 302 12169
imp 285 12170
all 12171
all 12172
all 12173
all 12174
imp 12175 50
imp 280 12176
imp 12177 50
imp 12178 50
imp 264 12179
imp 12180 50
imp 433 12167
imp 418 12182
imp 403 12183
imp 285 12184
all 12185
all 12186
all 12187
all 12188
imp 12189 50
imp 387 12190
imp 12191 50
imp 12192 50
imp 372 12193
imp 12194 50
imp 12195 563
imp 12181 12196
all 12197
all 12198
all 12199
all 12200
all 12201
all 12202
all 12203
all 12204
all 12205
all 12206
* 1129 753
* 12208 758
s 12209
spec 578 12210 4998
mp 577 12211 4998
spec 12207 699 12212
spec 12154 293 12213
spec 12058 286 12214
spec 11949 105 12215
spec 11855 249 12216
spec 11747 394 12217
spec 11694 181 12218
spec 11614 122 12219
spec 11548 95 12220
spec 11455 679 12221
spec 11376 679 12222
mp 11299 12223 4998
mp 11216 12224 4998
refl 679
law 12226
mp 11117 12225 12227
spec 11116 17 12228
spec 11081 5 12229
spec 11043 1 12230
mp 6752 12231 4998
mp 10930 12232 4998
mp 10705 12233 4998
refl 5
law 12235
subst 11028 5 1 12234 12236
imp 11040 10874
imp 5930 12238
* 59 132
s 12240
= 7 12241
imp 12242 50
all 12243
imp 12244 50
* 1 12241
+ 12246 5
= 139 12247
imp 12248 50
all 12249
imp 12250 50
imp 12251 50
imp 12245 12252
imp 12253 50
* 737 1103
s 12255
= 60 12256
imp 12257 50
all 12258
imp 12259 50
* 1 12256
+ 12261 17
= 758 12262
imp 12263 50
all 12264
imp 12265 50
imp 12266 50
imp 12260 12267
imp 12268 50
imp 12269 7277
imp 12270 50
imp 12271 50
imp 7259 12272
imp 12273 50
imp 12274 50
imp 7244 12275
imp 12276 50
imp 12277 50
all 12278
imp 12279 50
imp 12280 50
all 12281
imp 12282 50
imp 12283 50
all 12284
imp 12285 50
imp 12286 50
all 12287
imp 12288 50
imp 12289 816
imp 12290 50
imp 12291 50
imp 698 12292
imp 12293 50
imp 12294 50
all 12295
imp 12296 50
imp 12297 50
all 12298
imp 12299 50
imp 7225 12300
all 12301
imp 12302 50
imp 7221 12303
imp 12304 50
imp 12305 50
imp 662 12306
imp 12307 50
imp 12308 50
all 12309
imp 12310 50
imp 12311 50
all 12312
imp 12313 50
imp 12254 12314
imp 7400 12315
all 12316
spec 12317 17 4998
spec 12239 1 12318
mp 6752 12319 4998
mp 10705 12320 4998
subst 10874 1 5 12237 12321
mp 10914 11027 12322
intro 12323
mp 10917 10918 12324
intro 12325
mp 10880 4998 12326
intro 12327
gen 12328
mp 10707 10739 12329
intro 12330
dne 12331
mp 10693 4998 12332
intro 12333
gen 12334
mp 10520 10552 12335
intro 12336
dne 12337
intro 12338
gen 12339
mp 8199 10503 12340
intro 12341
mp 8202 9000 12342
intro 12343
mp 8205 8733 12344
intro 12345
mp 8208 8209 12346
intro 12347
mp 8060 8061 12348
intro 12349
mp 7858 7859 12350
intro 12351
mp 7727 7728 12352
intro 12353
intro 12354
mp 5960 4998 4998
intro 12356
intro 12357
mp 5962 4998 12358
intro 12359
dne 12360
mp 5960 12355 12361
intro 12362
mp 5913 4998 4998
intro 12364
intro 12365
mp 5962 4998 12366
intro 12367
dne 12368
mp 5913 12363 12369
intro 12370
mp 5963 4998 4998
intro 12372
intro 12373
mp 5965 4998 12374
intro 12375
dne 12376
mp 5963 12371 12377
intro 12378
mp 5789 4998 4998
intro 12380
intro 12381
mp 5965 4998 12382
intro 12383
dne 12384
mp 5789 12379 12385
intro 12386
mp 5966 12387 4998
mp 7618 4998 12388
intro 12389
gen 12390
mp 5968 4998 12391
intro 12392
dne 12393
mp 7396 4998 12394
intro 12395
gen 12396
mp 5971 4998 12397
intro 12398
dne 12399
mp 7174 4998 12400
intro 12401
gen 12402
mp 5974 4998 12403
intro 12404
dne 12405
mp 6953 4998 12406
intro 12407
gen 12408
mp 5977 4998 12409
intro 12410
dne 12411
mp 6736 4998 12412
intro 12413
gen 12414
mp 5980 4998 12415
intro 12416
dne 12417
mp 6586 4998 12418
intro 12419
gen 12420
mp 5983 4998 12421
intro 12422
dne 12423
mp 6369 4998 12424
intro 12425
gen 12426
mp 5986 4998 12427
intro 12428
dne 12429
mp 6153 4998 12430
intro 12431
gen 12432
mp 5989 4998 12433
intro 12434
dne 12435
intro 12436
mp 937 4998 4998
intro 12438
intro 12439
mp 939 4998 12440
intro 12441
dne 12442
mp 937 12437 12443
intro 12444
mp 845 4998 4998
intro 12446
intro 12447
mp 939 4998 12448
intro 12449
dne 12450
mp 845 12445 12451
intro 12452
mp 940 4998 4998
intro 12454
intro 12455
mp 942 4998 12456
intro 12457
dne 12458
mp 940 12453 12459
intro 12460
mp 627 4998 4998
intro 12462
intro 12463
mp 942 4998 12464
intro 12465
dne 12466
mp 627 12461 12467
intro 12468
mp 943 12469 4998
mp 5745 4998 12470
intro 12471
gen 12472
mp 945 4998 12473
intro 12474
dne 12475
mp 5581 4998 12476
intro 12477
gen 12478
mp 948 4998 12479
intro 12480
dne 12481
mp 5435 4998 12482
intro 12483
gen 12484
mp 951 4998 12485
intro 12486
dne 12487
mp 5289 4998 12488
intro 12489
gen 12490
mp 954 4998 12491
intro 12492
dne 12493
mp 5158 4998 12494
intro 12495
gen 12496
mp 957 4998 12497
intro 12498
dne 12499
mp 2839 4998 12500
intro 12501
gen 12502
mp 960 4998 12503
intro 12504
dne 12505
mp 2340 4998 12506
intro 12507
gen 12508
mp 963 4998 12509
intro 12510
dne 12511
mp 1827 4998 12512
intro 12513
gen 12514
mp 966 4998 12515
intro 12516
dne 12517
intro 12518
intro 12519
intro 12520
intro 12521
intro 12522
intro 12523
gen 12524
gen 12525
gen 12526
gen 12527
gen 12528
gen 12529
gen 12530
gen 12531
gen 12532
gen 12533
gen 12534
mp 1322 5027 12535
intro 12536
spec 576 1 4998
intro 12538
gen 12539
mp 579 12537 12540
intro 12541
imp 542 50
all 12543
* 685 1
+ 12545 5
= 12546 17
imp 12547 50
all 12548
imp 12549 50
imp 12550 50
imp 1053 12551
imp 12552 50
imp 12553 50
all 12554
imp 12555 50
* 70 5
spec 526 12557 4998
spec 12556 17 12558
imp 1061 50
all 12560
imp 12561 50
spec 12560 1 4998
= 12546 249
imp 12564 50
all 12565
imp 12566 50
imp 12567 50
imp 1053 12568
imp 12569 50
imp 12570 1061
* 634 1
+ 12572 5
= 12573 105
imp 12574 50
all 12575
imp 12576 50
imp 12577 50
imp 638 12578
imp 12579 50
imp 12580 647
all 12581
= 535 155
imp 12583 50
all 12584
imp 12585 50
imp 12586 50
imp 533 12587
imp 12588 50
= 155 544
imp 12590 50
all 12591
imp 12592 50
imp 12593 50
imp 533 12594
imp 12595 50
imp 12589 12596
all 12597
all 12598
spec 555 95 4998
spec 12599 17 12600
spec 12582 5 12601
spec 12571 1 12602
mp 542 12603 4998
mp 551 12563 12604
intro 12605
mp 12562 4998 12606
intro 12607
gen 12608
mp 12544 12559 12609
intro 12610
dne 12611
gen 12612
gen 12613
gen 12614
mp 562 12542 12615
intro 12616
mp 533 4998 4998
intro 12618
intro 12619
mp 541 4998 12620
intro 12621
dne 12622
mp 533 4998 12623
mp 539 4998 4998
intro 12625
intro 12626
mp 541 4998 12627
intro 12628
dne 12629
spec 693 1 4998
= 249 1
* 685 5
+ 12633 17
+ 1 17
= 12634 12635
= 12545 690
spec 47 529 4998
spec 12637 1 12638
refl 535
law 12640
subst 12636 534 543 12639 12641
= 1 12634
subst 12643 535 122 4998 12641
subst 12632 535 544 12642 12644
mp 545 12631 12645
intro 12646
mp 695 4998 12647
intro 12648
gen 12649
mp 538 12630 12650
intro 12651
dne 12652
mp 548 12624 12653
intro 12654
intro 12655
gen 12656
gen 12657
gen 12658
gen 12659
mp 556 12617 12660
intro 12661
= 515 59
imp 12663 50
all 12664
imp 12665 50
imp 12666 50
imp 513 12667
imp 12668 50
imp 12669 50
all 12670
imp 12671 50
imp 525 12672
all 12673
= 7 59
imp 12675 50
all 12676
imp 12677 50
* 59 1
+ 12679 5
= 12680 0
imp 12681 50
all 12682
imp 12683 50
imp 12684 50
imp 12678 12685
imp 12686 50
imp 12687 50
all 12688
imp 12689 50
ind 525
+ 39 0
= 12692 0
imp 12693 50
all 12694
imp 12695 50
imp 12696 50
imp 508 12697
imp 12698 50
spec 12688 0 4998
spec 508 1 4998
mp 508 4998 12701
* 70 0
+ 12703 0
= 12704 0
spec 12694 0 4998
* 6 0
+ 12707 0
= 12708 1
mul0 70
law 12710
add0 12703
law 12712
subst 12709 12703 0 12711 12713
mp 12705 12706 12714
intro 12715
mp 12696 12702 12716
intro 12717
mp 12699 12700 12718
intro 12719
mp 12690 12691 12720
= 7 123
imp 12722 50
all 12723
imp 12724 50
* 123 1
+ 12726 5
= 12727 130
imp 12728 50
all 12729
imp 12730 50
imp 12731 50
imp 12725 12732
imp 12733 50
imp 12734 50
all 12735
imp 12736 50
mp 519 4998 4998
intro 12738
intro 12739
mp 521 4998 12740
intro 12741
dne 12742
= 7 10382
imp 12744 50
all 12745
imp 12746 50
* 10382 1
+ 12748 5
= 12749 123
imp 12750 50
all 12751
imp 12752 50
imp 12753 50
imp 12747 12754
imp 12755 50
imp 12756 50
all 12757
imp 12758 50
= 6 130
imp 12760 50
s 59
+ 12762 1
= 12763 123
imp 12764 50
all 12765
imp 12766 50
+ 12726 59
= 12768 130
imp 12769 50
all 12770
imp 12771 50
imp 12772 50
imp 12767 12773
imp 12774 50
spec 12757 6 4998
= 60 123
imp 12777 50
all 12778
imp 12779 50
= 131 5
imp 12781 50
all 12782
imp 12783 50
= 59 1
imp 12785 50
+ 800 1
= 12787 5
imp 12788 50
all 12789
imp 12790 50
imp 12786 12791
imp 12784 12792
spec 85 6 4998
spec 12793 130 12794
mp 12780 12795 4998
mp 12761 12796 4998
mp 12767 4998 12797
+ 514 6
= 12799 59
spec 12770 1 4998
* 123 5
+ 12802 59
= 12803 1
s 515
+ 12802 17
s 12806
= 12807 70
refl 12805
law 12809
subst 12808 515 17 4998 12810
addS 514 5
law 12812
subst 12804 12805 59 12811 12813
mp 12800 12801 12814
intro 12815
mp 12772 12798 12816
intro 12817
mp 12775 12776 12818
intro 12819
mp 12759 4998 12820
intro 12821
= 88 123
imp 12823 50
all 12824
imp 12825 50
+ 12726 0
= 12827 130
imp 12828 50
all 12829
imp 12830 50
imp 12831 50
imp 12826 12832
imp 12833 50
spec 12757 0 4998
spec 508 95 4998
mp 12826 4998 12836
* 130 70
+ 12838 0
= 12839 59
spec 12829 70 4998
* 123 6
+ 12842 0
= 12843 1
+ 514 130
+ 12802 123
= 12846 1
+ 45 1
+ 45 59
= 12848 12849
= 1 123
= 1 59
refl 6
law 12853
subst 12852 6 130 4998 12854
refl 130
law 12856
subst 12851 130 6 12855 12857
+ 39 6
refl 12859
law 12860
subst 12850 6 130 12858 12861
subst 12847 12799 59 12814 12862
mulS 130 1
law 12864
add0 12838
law 12866
subst 12844 12838 12845 12865 12867
subst 12844 12845 59 12863 12868
mp 12840 12841 12869
intro 12870
mp 12831 12837 12871
intro 12872
mp 12834 12835 12873
intro 12874
mp 12759 4998 12875
intro 12876
mp 12761 12822 12877
intro 12878
dne 12879
mp 12759 4998 12880
intro 12881
gen 12882
mp 518 12743 12883
intro 12884
dne 12885
intro 12886
mp 513 4998 4998
intro 12888
intro 12889
mp 521 4998 12890
intro 12891
dne 12892
mp 513 12887 12893
mp 12737 4998 12894
intro 12895
gen 12896
mp 524 4998 12897
intro 12898
dne 12899
intro 12900
gen 12901
mp 12674 12721 12902
gen 12903
mp 527 12662 12904
intro 12905
imp 53 508
spec 66 0 4998
spec 12907 1 12908
spec 53 1 4998
mp 53 12909 12910
gen 12911
mp 509 12906 12912
intro 12913
spec 501 1 4998
intro 12915
gen 12916
mp 504 12914 12917
intro 12918
* 737 95
s 12920
= 7 12921
imp 12922 50
all 12923
imp 12924 50
* 1 12921
+ 12926 5
= 122 12927
imp 12928 50
all 12929
imp 12930 50
imp 12931 50
imp 12925 12932
imp 12933 50
= 124 181
imp 12935 50
all 12936
imp 12937 50
= 131 304
imp 12939 50
all 12940
imp 12941 50
+ 309 95
= 125 12943
imp 12944 50
all 12945
imp 12946 50
imp 12947 50
imp 12942 12948
imp 12949 50
= 131 394
imp 12951 50
all 12952
imp 12953 50
* 181 5
+ 12955 17
= 1 12956
imp 12957 50
imp 12954 12958
imp 12959 50
imp 433 12960
imp 418 12961
imp 12950 12962
imp 12938 12963
all 12964
all 12965
all 12966
all 12967
imp 12968 50
imp 12934 12969
imp 12970 50
imp 12971 50
imp 372 12972
imp 12973 50
= 60 139
imp 12975 50
all 12976
imp 12977 50
= 7 125
imp 12979 50
all 12980
imp 12981 50
imp 10722 12982
imp 12978 12983
all 12984
all 12985
imp 12974 12986
= 249 97
imp 12988 50
all 12989
imp 12990 50
imp 12991 50
imp 94 12992
imp 12993 50
s 132
* 12995 17
s 12996
= 7 12997
imp 12998 50
all 12999
imp 13000 50
* 1 12997
+ 13002 5
= 249 13003
imp 13004 50
all 13005
imp 13006 50
imp 13007 50
imp 13001 13008
imp 13009 50
= 124 394
imp 13011 50
all 13012
imp 13013 50
= 139 157
imp 13015 50
all 13016
imp 13017 50
imp 13018 50
imp 154 13019
imp 13020 50
= 139 173
imp 13022 50
all 13023
imp 13024 50
imp 13025 50
imp 171 13026
imp 13027 50
* 394 5
+ 13029 17
= 1 13030
imp 13031 50
imp 1034 13032
imp 13033 50
imp 13028 13034
imp 13021 13035
imp 11159 13036
imp 13014 13037
all 13038
all 13039
all 13040
all 13041
imp 13042 50
imp 13010 13043
imp 13044 50
imp 13045 50
imp 12994 13046
imp 13047 50
= 60 125
imp 13049 50
all 13050
imp 13051 50
= 7 181
imp 13053 50
all 13054
imp 13055 50
imp 12254 13056
imp 13052 13057
all 13058
all 13059
imp 13048 13060
all 13061
* 846 17
s 13063
= 7 13064
imp 13065 50
all 13066
imp 13067 50
* 1 13064
+ 13069 5
= 95 13070
imp 13071 50
all 13072
imp 13073 50
imp 13074 50
imp 13068 13075
imp 13076 50
= 124 286
imp 13078 50
all 13079
imp 13080 50
* 286 5
+ 13082 17
= 1 13083
imp 13084 50
imp 451 13085
imp 13086 50
imp 180 13087
imp 164 13088
imp 403 13089
imp 13081 13090
all 13091
all 13092
all 13093
all 13094
imp 13095 50
imp 13077 13096
imp 13097 50
imp 13098 50
imp 104 13099
imp 13100 50
= 60 181
imp 13102 50
all 13103
imp 13104 50
imp 8095 1083
imp 13105 13106
all 13107
all 13108
imp 13101 13109
all 13110
all 13111
* 968 17
s 13113
= 7 13114
imp 13115 50
all 13116
imp 13117 50
* 1 13114
+ 13119 5
= 95 13120
imp 13121 50
all 13122
imp 13123 50
imp 13124 50
imp 13118 13125
imp 13126 50
= 124 293
imp 13128 50
all 13129
imp 13130 50
= 286 141
imp 13132 50
all 13133
imp 13134 50
imp 13135 50
imp 138 13136
imp 13137 50
* 293 5
+ 13139 17
= 1 13140
imp 13141 50
imp 2139 13142
imp 13143 50
imp 180 13144
imp 164 13145
imp 13138 13146
imp 13131 13147
all 13148
all 13149
all 13150
all 13151
imp 13152 50
imp 13127 13153
imp 13154 50
imp 13155 50
imp 104 13156
imp 13157 50
= 181 217
imp 13159 50
all 13160
imp 13161 50
imp 13162 50
imp 215 13163
imp 13164 50
imp 13165 1641
imp 1018 13166
all 13167
all 13168
imp 13158 13169
all 13170
all 13171
all 13172
* 265 17
s 13174
= 7 13175
imp 13176 50
all 13177
imp 13178 50
* 1 13175
+ 13180 5
= 95 13181
imp 13182 50
all 13183
imp 13184 50
imp 13185 50
imp 13179 13186
imp 13187 50
imp 180 343
imp 164 13189
imp 148 13190
imp 285 13191
all 13192
all 13193
all 13194
all 13195
imp 13196 50
imp 13188 13197
imp 13198 50
imp 13199 50
imp 104 13200
imp 13201 50
imp 224 2154
imp 1614 13203
all 13204
all 13205
imp 13202 13206
all 13207
all 13208
all 13209
all 13210
* 333 5
+ 13212 17
= 1 13213
imp 13214 50
imp 3109 13215
imp 13216 50
imp 180 13217
imp 164 13218
imp 148 13219
imp 129 13220
all 13221
all 13222
all 13223
all 13224
imp 13225 50
imp 121 13226
imp 13227 50
imp 13228 50
imp 104 13229
imp 13230 50
imp 224 1102
imp 209 13232
all 13233
all 13234
imp 13231 13235
all 13236
all 13237
all 13238
all 13239
all 13240
spec 239 105 4998
spec 13241 249 13242
spec 13211 122 13243
spec 13173 95 13244
spec 13112 17 13245
spec 13062 5 13246
spec 12987 1 13247
intro 13248
gen 13249
gen 13250
gen 13251
gen 13252
gen 13253
gen 13254
gen 13255
mp 248 12919 13256
intro 13257
= 131 17
imp 13259 50
all 13260
imp 13261 50
spec 75 1 4998
mp 69 13263 4998
= 124 95
imp 13265 50
all 13266
imp 13267 50
spec 13266 1 4998
+ 123 5
= 13270 1
+ 95 5
= 1 95
+ 122 17
= 1 13274
refl 13272
law 13276
subst 13275 13272 17 4998 13277
refl 17
law 13279
subst 13273 17 13272 13278 13280
+ 122 1
= 13270 13282
subst 11028 5 70 4998 12236
+ 1 95
+ 87 13285
+ 95 70
+ 122 6
= 1 13288
= 13288 1
+ 95 88
+ 87 5
+ 122 13292
= 13293 1
+ 95 1
+ 87 13295
+ 122 5
+ 87 13297
= 13298 88
+ 1 122
= 13282 13300
spec 15 95 4998
spec 13301 1 13302
refl 13296
law 13304
subst 13299 13295 13285 13303 13305
+ 122 88
+ 87 13282
= 13307 13308
+ 249 8
+ 249 1
+ 5 13311
= 13310 13312
all 13313
spec 34 95 4998
spec 13314 87 13315
spec 13309 1 13316
subst 13294 13296 13286 13306 13317
= 13288 13282
= 6 1
+ 1 87
spec 15 1 4998
spec 14 87 13322
+ 5 87
= 1 13324
= 13324 1
+ 1 0
s 13327
+ 5 0
s 13329
= 13330 70
add0 1
law 13332
refl 13328
law 13334
subst 13331 13327 1 13333 13335
addS 1 0
law 13337
subst 13326 13328 70 13336 13338
refl 13321
law 13340
subst 13325 13321 70 13339 13341
subst 13320 13321 88 13323 13342
refl 13287
law 13344
subst 13319 70 88 13343 13345
subst 13290 13291 13286 13318 13346
subst 13289 13287 13286 13347 13345
+ 87 95
+ 13349 1
+ 87 122
+ 13351 5
= 13352 1
+ 13351 1
= 13354 13308
+ 13292 1
+ 87 8
= 13356 13357
all 13358
spec 23 87 4998
spec 13359 95 13360
spec 13355 1 13361
subst 13353 13296 13286 13306 13362
= 13270 13
= 123 1
+ 95 87
spec 13301 87 13302
+ 122 87
= 1 13368
= 13368 1
+ 95 0
s 13371
+ 122 0
s 13373
= 13374 70
add0 95
law 13376
refl 13372
law 13378
subst 13375 13371 95 13377 13379
addS 95 0
law 13381
subst 13370 13372 130 13380 13382
refl 13366
law 13384
subst 13369 13366 130 13383 13385
subst 13365 13366 13349 13367 13386
refl 131
law 13388
subst 13364 130 13349 13387 13389
subst 13271 13350 13286 13363 13390
subst 13271 13286 13287 13348 13391
subst 13283 70 5 13284 13392
subst 13271 13272 17 13281 13393
mp 13259 13269 13394
intro 13395
mp 13268 4998 13396
intro 13397
gen 13398
mp 73 13264 13399
intro 13400
dne 13401
mp 13262 4998 13402
intro 13403
= 95 1
= 95 13295
= 1 5
refl 1
law 13408
subst 13407 1 0 4998 13409
= 1 13371
+ 17 0
add0 17
law 13413
refl 13412
law 13415
subst 13411 13412 17 13414 13416
subst 13406 0 1 13410 13417
subst 13405 25 5 4998 13418
mp 1013 4998 13419
intro 13420
dne 13421
mp 13262 4998 13422
intro 13423
mp 69 13404 13424
intro 13425
dne 13426
mp 13262 4998 13427
intro 13428
gen 13429
mp 57 4998 13430
intro 13431
dne 13432
intro 13433
intro 13434
gen 13435
gen 13436
mp 86 13258 13437
intro 13438
= 70 0
imp 13440 50
= 6 70
imp 13442 50
all 13443
imp 13444 50
imp 13441 13445
imp 75 13446
all 13447
= 0 0
imp 13449 50
= 0 70
imp 13451 50
all 13452
imp 13453 50
imp 13450 13454
ind 75
refl 0
law 13457
mp 13449 4998 13458
intro 13459
dne 13460
intro 13461
mp 13455 13456 13462
= 70 70
spec 13443 1 4998
refl 70
law 13466
mp 13464 13465 13467
intro 13468
intro 13469
intro 13470
gen 13471
mp 13448 13463 13472
mp 76 13439 13473
intro 13474
= 131 59
imp 13476 50
all 13477
imp 13478 50
spec 13477 1 4998
+ 130 5
= 13481 70
= 1 13272
refl 25
law 13484
subst 13483 25 5 4998 13485
subst 11028 5 25 13486 12236
= 13481 1
+ 87 12635
s 25
s 13272
= 1 13491
= 13491 1
+ 12635 87
+ 5 95
+ 13495 87
= 13496 1
+ 87 17
+ 1 13498
+ 5 88
= 13500 13357
spec 34 1 4998
spec 33 87 13502
spec 13501 17 13503
+ 17 87
+ 1 13505
+ 5 13366
= 13507 8
= 13295 13285
spec 15 17 4998
spec 13509 87 13510
refl 13506
law 13512
subst 13508 13505 13498 13511 13513
+ 13495 1
+ 5 13295
= 13515 13516
spec 23 1 4998
spec 22 17 13518
spec 13517 87 13519
subst 13497 13506 13499 13514 13520
subst 13497 13499 13489 13504 13521
s 12635
= 1 13496
+ 12635 0
s 13525
+ 13495 0
s 13527
= 13528 70
add0 12635
law 13530
refl 13526
law 13532
subst 13529 13525 12635 13531 13533
addS 12635 0
law 13535
subst 13497 13526 13523 13534 13536
refl 13494
law 13538
subst 13524 13494 13523 13537 13539
= 13491 70
spec 13509 1 13510
refl 13490
law 13543
subst 13541 25 12635 13542 13544
subst 13493 13523 13494 13540 13545
subst 13493 13494 13489 13522 13546
subst 13492 13490 13489 13547 13544
+ 13498 1
+ 13349 5
= 13550 1
+ 87 25
+ 87 13272
= 13553 88
refl 13552
law 13555
subst 13554 25 12635 13542 13556
= 13350 13296
spec 13359 17 13360
spec 13558 1 13559
subst 13551 13552 13489 13557 13560
= 13481 13
= 130 1
= 1 13366
= 13366 1
s 13412
= 13372 70
refl 13566
law 13568
subst 13567 13412 17 13414 13569
addS 17 0
law 13571
subst 13565 13566 59 13570 13572
refl 13505
law 13574
subst 13564 13505 59 13573 13575
subst 13563 13505 13498 13511 13576
refl 60
law 13578
subst 13562 59 13498 13577 13579
subst 13488 13549 13489 13561 13580
subst 13488 13489 13490 13548 13581
subst 13482 25 5 13487 13582
mp 61 13480 13583
intro 13584
mp 13479 4998 13585
intro 13586
gen 13587
mp 57 4998 13588
intro 13589
dne 13590
intro 13591
gen 13592
gen 13593
mp 67 13475 13594
intro 13595
spec 51 1 4998
spec 3 1 4998
mp 3 13597 13598
intro 13599
gen 13600
mp 54 13596 13601
intro 13602
* 5 70
= 13604 12557
imp 46 13605
all 13606
* 1 0
= 13608 36
ind 46
* 5 0
= 13611 1
* 0 5
= 1 13613
spec 37 1 4998
refl 36
law 13616
subst 13614 36 0 13615 13617
mul0 1
law 13619
subst 13612 0 36 13618 13620
mp 13609 13610 13621
* 17 6
= 13623 1
+ 40 5
* 17 5
+ 13626 17
= 13627 1
+ 45 5
* 6 17
= 1 13630
spec 43 1 4998
spec 42 5 13632
refl 12557
law 13634
subst 13631 12557 13629 13633 13635
= 13627 12635
refl 13625
law 13638
subst 13637 40 45 4998 13639
subst 13628 13629 12557 13636 13640
mulS 5 1
law 13642
subst 13624 13625 12557 13641 13643
intro 13644
gen 13645
mp 13607 13622 13646
gen 13647
mp 48 13603 13648
intro 13649
* 6 70
+ 13604 70
= 13651 13652
imp 42 13653
all 13654
+ 13608 0
= 12703 13656
ind 42
= 12707 1
= 0 1
+ 13611 0
= 1 13661
add0 13608
law 13663
refl 13656
law 13665
subst 13662 13656 13608 13664 13666
= 1 13611
refl 13608
law 13669
subst 13668 13608 0 13620 13670
subst 13660 13608 13656 13667 13671
subst 13659 0 13656 13672 12711
mp 13657 13658 13673
* 59 6
= 13675 1
* 59 5
+ 13677 59
= 13678 1
+ 41 6
+ 13626 5
+ 13681 59
= 13682 1
+ 41 5
s 13684
+ 13681 17
s 13686
= 13687 1
+ 13625 1
s 13689
+ 13627 5
s 13691
= 13692 1
+ 13625 70
+ 13627 6
+ 1 6
= 13695 13696
= 1 13623
refl 13604
law 13699
subst 13698 13604 13625 13643 13700
refl 13694
law 13702
subst 13697 13625 13604 13701 13703
= 1 13695
addS 13625 1
law 13706
subst 13705 13694 13690 13707 13703
subst 13693 13694 13652 13704 13708
= 13687 70
+ 13681 1
+ 13626 1
+ 13712 5
= 13711 13713
* 95 17
+ 13715 5
+ 13716 1
+ 13715 1
+ 13718 5
= 13717 13719
all 13720
spec 29 40 4998
spec 13721 1 13722
spec 13714 5 13723
refl 13685
law 13725
subst 13710 13684 13689 13724 13726
subst 13688 13690 13652 13709 13727
addS 41 5
law 13729
subst 13683 13685 13652 13728 13730
+ 1 59
= 13678 13732
subst 13733 39 41 4998 12861
subst 13679 13680 13652 13731 13734
mulS 6 1
law 13736
subst 13676 12859 13652 13735 13737
intro 13738
gen 13739
mp 13655 13674 13740
gen 13741
mp 44 13650 13742
intro 13743
* 0 70
= 13745 0
imp 37 13746
all 13747
* 0 0
= 13749 0
ind 37
mul0 0
law 13752
mp 13750 13751 13753
* 0 6
= 13755 1
+ 36 0
+ 13613 0
= 13758 1
add0 36
law 13760
subst 13759 36 0 4998 13761
mulS 0 1
law 13763
subst 13756 13757 0 13762 13764
intro 13765
gen 13766
mp 13748 13754 13767
mp 38 13744 13768
intro 13769
+ 95 18
= 13771 1
+ 95 17
+ 13773 5
= 13774 1
+ 5 17
+ 13776 1
+ 17 95
+ 13778 1
+ 17 13295
= 13779 13780
+ 13272 1
+ 95 8
= 13782 13783
all 13784
spec 23 5 4998
spec 13785 17 13786
spec 13781 1 13787
= 13774 13
spec 13509 5 13510
refl 19
law 13791
subst 13789 18 13776 13790 13792
subst 13775 13777 31 13788 13793
= 1 13774
+ 13773 1
+ 95 25
= 13796 13797
+ 13297 1
+ 122 8
= 13799 13800
all 13801
spec 23 17 4998
spec 13802 5 13803
spec 13798 1 13804
subst 13795 19 20 13805 13792
subst 13772 19 31 13794 13806
gen 13807
gen 13808
gen 13809
mp 35 13770 13810
intro 13811
+ 17 13
+ 13272 17
= 1 13814
spec 13802 1 13803
spec 13784 5 13816
refl 26
law 13818
subst 13815 26 13813 13817 13819
= 13771 13295
= 25 12635
spec 15 5 4998
spec 13822 1 13823
refl 20
law 13825
subst 13821 8 13 13824 13826
subst 13772 13813 26 13820 13827
subst 13775 20 26 13828 13805
gen 13829
gen 13830
gen 13831
mp 30 13812 13832
intro 13833
+ 18 70
+ 5 70
+ 17 13836
= 13835 13837
imp 21 13838
all 13839
+ 8 0
+ 5 13327
= 13841 13842
ind 21
+ 18 0
= 13845 1
= 18 25
= 1 13329
refl 13327
law 13849
subst 13848 13327 1 13333 13850
refl 8
law 13852
subst 13847 1 13327 13851 13853
add0 8
law 13855
subst 13846 8 13842 13854 13856
mp 13843 13844 13857
+ 13773 6
= 13859 1
s 19
s 13774
= 13862 1
s 20
s 13771
= 13865 1
+ 17 9
+ 95 798
= 13868 13295
+ 17 6
= 1 13870
addS 5 1
law 13872
refl 13836
law 13874
subst 13871 13836 9 13873 13875
refl 13867
law 13877
subst 13869 9 13836 13876 13878
= 1 13868
addS 17 8
law 13881
subst 13880 13867 13864 13882 13878
subst 13866 13867 13837 13879 13883
= 13862 70
refl 13861
law 13886
subst 13885 19 20 4998 13887
subst 13863 13864 13837 13884 13888
addS 18 1
law 13890
subst 13860 13861 13837 13889 13891
intro 13892
gen 13893
mp 13840 13858 13894
gen 13895
gen 13896
mp 24 13834 13897
intro 13898
+ 70 5
= 13836 13900
imp 14 13901
all 13902
= 13327 2
ind 14
= 13329 1
+ 0 5
= 1 13907
refl 2
law 13909
subst 13908 2 1 13598 13910
subst 13906 1 2 13911 13333
mp 13904 13905 13912
= 13870 1
= 798 1
s 13
+ 6 17
= 1 13917
spec 11 1 4998
spec 10 5 13919
refl 13900
law 13921
subst 13918 13900 13916 13920 13922
= 798 70
refl 9
law 13925
subst 13924 8 13 4998 13926
subst 13915 13916 13900 13923 13927
subst 13914 9 13900 13928 13873
intro 13929
gen 13930
mp 13903 13913 13931
gen 13932
mp 16 13899 13933
intro 13934
+ 6 70
s 13836
= 13936 13937
imp 10 13938
all 13939
+ 70 0
= 13941 13328
ind 10
+ 6 0
= 13944 1
subst 13442 1 13327 13851 13467
add0 70
law 13947
subst 13945 70 13328 13946 13948
mp 13942 13943 13949
+ 59 6
= 13951 1
s 7
+ 59 5
s 13954
= 13955 1
s 9
s 798
= 13958 70
refl 13957
law 13960
subst 13959 9 13836 13876 13961
= 13955 70
refl 13953
law 13964
subst 13963 7 9 4998 13965
subst 13956 13957 13937 13962 13966
addS 6 1
law 13968
subst 13952 13953 13937 13967 13969
intro 13970
gen 13971
mp 13940 13950 13972
gen 13973
mp 12 13935 13974
intro 13975
+ 0 70
= 13977 70
imp 3 13978
all 13979
+ 0 0
= 13981 0
ind 3
add0 0
law 13984
mp 13982 13983 13985
+ 0 6
= 13987 1
s 2
s 13907
= 13990 70
refl 13989
law 13992
subst 13991 2 1 4998 13993
addS 0 1
law 13995
subst 13988 13989 70 13994 13996
intro 13997
gen 13998
mp 13980 13986 13999
mp 4 13976 14000"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → (n13 = n14))))))) → (n10 = n11)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((n10 = n11) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → (n13 = n14)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n8) + n19) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n8)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ n7)) → False)) → False) → ((n22 = (((Nat.succ n7) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12))) → False)) → False) → (((∀ n30 : Nat, ((n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n23 : Nat, ((n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n9)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ n7)) → False)) → False) → ((n22 = (((Nat.succ n7) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12))) → False)) → False) → (((∀ n30 : Nat, ((n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n23 : Nat, ((n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n9) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n17 : Nat, ((n11 = ((n17 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n5) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → (((n16 = n17) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n4) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n5) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n26 : Nat, ((n11 = ((n26 * (Nat.succ ((Nat.succ n19) * n12))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, (((n24 + n26) = n7) → False)) → False) → ((n24 + n25) = n7)) → ((((∀ n26 : Nat, (((n7 + n26) = n24) → False)) → False) → (n25 = 0)) → False)) → False) → ((n21 = ((n22 * n24) + (n23 * n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n5) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n26 : Nat, ((n13 = ((n26 * (Nat.succ ((Nat.succ n19) * n14))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, (((n24 + n26) = n7) → False)) → False) → ((n24 + n25) = n7)) → ((((∀ n26 : Nat, (((n7 + n26) = n24) → False)) → False) → (n25 = 0)) → False)) → False) → ((n21 = ((n22 * n24) + (n23 * n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) → (n13 = n14))))))) → (n10 = n11)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((n10 = n11) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) → (n13 = n14)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n8) + n19) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n8)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ n7))) ∧ (n22 = (((Nat.succ n7) * n21) + n20))))))))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12)))) ∧ (∃ n30 : Nat, (n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n23 : Nat, (n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20))))))))))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n9) + n19) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n9)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ n7))) ∧ (n22 = (((Nat.succ n7) * n21) + n20))))))))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12)))) ∧ (∃ n30 : Nat, (n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n23 : Nat, (n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20))))))))))))))))))))))) → (((n8 = n9) → False) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n17 : Nat, (n11 = ((n17 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ n7))))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → (∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ n7))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n5)) ∧ (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) ∧ ((n16 = n17) → False))))))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n4)) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n5)) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)))) ∧ (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n26 : Nat, (n11 = ((n26 * (Nat.succ ((Nat.succ n19) * n12))) + n24)))) ∧ ((((∃ n26 : Nat, ((n24 + n26) = n7)) → ((n24 + n25) = n7)) ∧ ((∃ n26 : Nat, ((n7 + n26) = n24)) → (n25 = 0))) ∧ (n21 = ((n22 * n24) + (n23 * n25))))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))))))))))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n5)) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)))) ∧ (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n26 : Nat, (n13 = ((n26 * (Nat.succ ((Nat.succ n19) * n14))) + n24)))) ∧ ((((∃ n26 : Nat, ((n24 + n26) = n7)) → ((n24 + n25) = n7)) ∧ ((∃ n26 : Nat, ((n7 + n26) = n24)) → (n25 = 0))) ∧ (n21 = ((n22 * n24) + (n23 * n25))))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))))))))))))))))))))))))))))))))))))))))))) :=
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
