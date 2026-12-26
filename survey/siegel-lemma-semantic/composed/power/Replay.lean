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
s 83
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 6 33
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
all 139
imp 81 140"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
+ 121 1
= 145 18
imp 146 80
all 147
imp 148 80
imp 149 103
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 80
all 157
imp 158 80
imp 94 159
all 160
all 161
= 7 5
imp 163 80
all 164
imp 165 80
imp 166 80
all 167
= 1 0
imp 169 80
s 1
= 5 171
imp 172 80
all 173
imp 174 80
imp 170 175
all 176
imp 94 80
= 8 17
imp 179 80
all 180
imp 181 80
imp 178 182
all 183
all 184
imp 90 80
= 155 5
imp 187 80
all 188
imp 189 80
imp 186 190
imp 94 191
all 192
all 193
imp 182 90
imp 94 195
all 196
all 197
s 51
+ 199 1
* 51 5
s 201
= 200 202
imp 203 80
all 204
imp 205 80
* 1 202
+ 207 51
= 17 208
imp 209 80
all 210
imp 211 80
imp 212 80
imp 206 213
imp 214 80
= 155 0
imp 216 80
all 217
imp 218 80
* 154 98
s 220
= 7 221
imp 222 80
all 223
imp 224 80
* 1 221
+ 226 5
= 113 227
imp 228 80
all 229
imp 230 80
imp 231 80
imp 225 232
imp 233 80
v n5
* 5 235
s 236
+ 237 1
s 154
* 239 98
s 240
= 238 241
imp 242 80
all 243
imp 244 80
* 1 241
+ 246 236
= 113 247
imp 248 80
all 249
imp 250 80
imp 251 80
imp 245 252
imp 253 80
imp 234 254
imp 219 255
all 256
all 257
imp 215 80
imp 258 259
imp 260 80
imp 261 80
imp 215 262
imp 263 80
imp 264 80
all 265
imp 266 80
imp 267 80
all 268
imp 269 80
all 270
s 98
+ 272 1
s 113
* 274 5
s 275
= 273 276
imp 277 80
all 278
imp 279 80
* 1 276
+ 281 98
= 17 282
imp 283 80
all 284
imp 285 80
imp 286 80
imp 280 287
imp 288 80
v n6
= 155 290
imp 291 80
all 292
imp 293 80
v n7
* 154 295
s 296
= 7 297
imp 298 80
all 299
imp 300 80
v n8
* 1 297
+ 303 5
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
imp 301 309
imp 310 80
imp 311 234
imp 294 312
all 313
all 314
imp 315 80
imp 289 316
imp 317 80
imp 318 80
all 319
imp 320 80
imp 321 80
all 322
imp 323 80
all 324
all 325
all 326
all 327
imp 328 324
all 329
all 330
all 331
all 332
+ 51 1
= 334 6
imp 335 80
all 336
imp 337 80
all 338
imp 159 94
all 340
all 341
= 7 272
imp 343 80
all 344
imp 345 80
* 272 1
+ 347 5
= 348 17
imp 349 80
all 350
imp 351 80
imp 352 80
imp 346 353
imp 354 80
imp 355 80
all 356
imp 357 80
all 358
all 359
* 221 1
+ 361 5
= 362 113
imp 363 80
all 364
imp 365 80
imp 366 80
imp 225 367
imp 368 80
imp 369 234
all 370
all 371
all 372
all 373
imp 234 80
all 375
imp 376 80
all 377
all 378
all 379
= 7 17
imp 381 80
all 382
imp 383 80
imp 178 384
all 385
all 386
+ 274 1
s 235
= 388 389
imp 390 80
all 391
imp 392 80
+ 275 98
= 394 235
* 274 1
+ 396 17
= 397 235
imp 398 182
imp 395 399
imp 393 400
all 401
all 402
all 403
all 404
all 405
all 406
= 155 272
imp 408 80
all 409
imp 410 80
+ 347 17
= 412 113
imp 413 80
all 414
imp 415 80
imp 416 80
imp 411 417
imp 418 80
= 348 113
imp 420 80
all 421
imp 422 80
imp 423 80
imp 346 424
imp 425 80
imp 426 90
imp 419 427
all 428
all 429
all 430
all 431
imp 234 369
all 433
all 434
all 435
all 436
* 272 113
s 438
= 155 439
imp 440 80
all 441
imp 442 80
* 1 439
+ 444 17
= 235 445
imp 446 80
all 447
imp 448 80
imp 449 80
imp 443 450
imp 451 80
= 7 439
imp 453 80
all 454
imp 455 80
+ 444 5
= 235 457
imp 458 80
all 459
imp 460 80
imp 461 80
imp 456 462
imp 463 80
imp 464 90
imp 452 465
all 466
all 467
all 468
all 469
all 470
= 155 235
imp 472 80
all 473
imp 474 80
* 154 302
s 476
= 7 477
imp 478 80
all 479
imp 480 80
v n9
* 1 477
+ 483 5
= 482 484
imp 485 80
all 486
imp 487 80
imp 488 80
imp 481 489
imp 490 80
* 154 290
s 492
= 7 493
imp 494 80
all 495
imp 496 80
* 1 493
+ 498 5
= 295 499
imp 500 80
all 501
imp 502 80
imp 503 80
imp 497 504
imp 505 80
imp 491 506
imp 475 507
all 508
all 509
= 155 98
imp 511 80
all 512
imp 513 80
* 154 113
s 515
= 7 516
imp 517 80
all 518
imp 519 80
* 1 516
+ 521 5
= 235 522
imp 523 80
all 524
imp 525 80
imp 526 80
imp 520 527
imp 528 80
imp 529 506
imp 514 530
imp 510 531
all 532
all 533
all 534
all 535
all 536
all 537
all 538
* 5 295
s 540
+ 541 1
= 542 241
imp 543 80
all 544
imp 545 80
+ 246 540
= 113 547
imp 548 80
all 549
imp 550 80
imp 551 80
imp 546 552
imp 553 80
imp 234 554
imp 294 555
all 556
all 557
imp 289 80
imp 558 559
imp 560 80
imp 561 80
imp 215 562
imp 563 80
imp 564 80
all 565
imp 566 80
imp 567 80
all 568
imp 569 80
s 290
= 155 571
imp 572 80
all 573
imp 574 80
imp 575 555
all 576
all 577
* 98 235
s 579
+ 580 1
s 274
* 582 5
s 583
= 581 584
imp 585 80
all 586
imp 587 80
* 1 584
+ 589 579
= 17 590
imp 591 80
all 592
imp 593 80
imp 594 80
imp 588 595
imp 596 80
imp 597 80
imp 578 598
imp 599 80
imp 600 80
imp 215 601
imp 602 80
imp 603 80
all 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 570 609
imp 328 610
all 611
all 612
all 613
imp 570 80
all 615
imp 616 80
all 617
imp 328 618
all 619
hyp
spec 619 1 621
mp 328 622 621
gen 623
intro 624
intro 625
= 273 584
imp 627 80
all 628
imp 629 80
+ 589 98
= 17 631
imp 632 80
all 633
imp 634 80
imp 635 80
imp 630 636
imp 637 80
imp 638 80
imp 578 639
imp 640 80
imp 641 80
imp 215 642
imp 643 80
imp 644 80
all 645
imp 646 80
imp 647 80
all 648
imp 649 80
imp 650 80
all 651
imp 652 80
imp 617 653
all 654
* 5 290
s 656
+ 657 1
= 658 241
imp 659 80
all 660
imp 661 80
+ 246 656
= 113 663
imp 664 80
all 665
imp 666 80
imp 667 80
imp 662 668
imp 669 80
imp 234 670
imp 219 671
all 672
all 673
= 273 202
imp 675 80
all 676
imp 677 80
+ 207 98
= 17 679
imp 680 80
all 681
imp 682 80
imp 683 80
imp 678 684
imp 685 80
imp 686 80
imp 674 687
imp 688 80
imp 689 80
imp 215 690
imp 691 80
imp 692 80
all 693
imp 694 80
imp 695 80
all 696
imp 697 80
imp 698 80
all 699
imp 700 80
ind 617
spec 699 51 621
spec 270 1 621
mp 270 703 704
intro 705
mp 701 702 706
s 295
= 155 708
imp 709 80
all 710
imp 711 80
* 5 302
s 713
+ 714 1
= 715 241
imp 716 80
all 717
imp 718 80
+ 246 713
= 113 720
imp 721 80
all 722
imp 723 80
imp 724 80
imp 719 725
imp 726 80
imp 234 727
imp 712 728
all 729
all 730
s 389
* 732 5
s 733
= 273 734
imp 735 80
all 736
imp 737 80
* 1 734
+ 739 98
= 17 740
imp 741 80
all 742
imp 743 80
imp 744 80
imp 738 745
imp 746 80
imp 747 80
imp 731 748
imp 749 80
imp 750 80
imp 215 751
imp 752 80
imp 753 80
all 754
imp 755 80
imp 756 80
all 757
imp 758 80
imp 759 80
all 760
imp 761 80
* 1 17
spec 760 763 621
= 155 295
imp 765 80
all 766
imp 767 80
imp 768 728
all 769
all 770
* 389 5
s 772
= 273 773
imp 774 80
all 775
imp 776 80
* 1 773
+ 778 98
= 17 779
imp 780 80
all 781
imp 782 80
imp 783 80
imp 777 784
imp 785 80
imp 786 80
imp 771 787
imp 788 80
imp 789 80
imp 215 790
imp 791 80
imp 792 80
all 793
imp 794 80
imp 795 80
all 796
imp 797 80
* 98 290
s 799
+ 800 1
= 801 734
imp 802 80
all 803
imp 804 80
+ 739 799
= 17 806
imp 807 80
all 808
imp 809 80
imp 810 80
imp 805 811
imp 812 80
imp 813 80
imp 731 814
imp 815 80
imp 816 80
imp 215 817
imp 818 80
imp 819 80
all 820
imp 821 80
imp 822 80
all 823
imp 824 80
imp 798 825
imp 328 826
* 5 482
s 828
+ 829 1
= 830 241
imp 831 80
all 832
imp 833 80
+ 246 828
= 113 835
imp 836 80
all 837
imp 838 80
imp 839 80
imp 834 840
imp 841 80
imp 234 842
imp 294 843
all 844
all 845
imp 846 559
imp 847 80
imp 848 80
imp 215 849
imp 850 80
imp 851 80
all 852
imp 853 80
imp 854 80
all 855
imp 856 80
imp 575 843
all 858
all 859
* 98 295
s 861
+ 862 1
= 863 584
imp 864 80
all 865
imp 866 80
+ 589 861
= 17 868
imp 869 80
all 870
imp 871 80
imp 872 80
imp 867 873
imp 874 80
imp 875 80
imp 860 876
imp 877 80
imp 878 80
imp 215 879
imp 880 80
imp 881 80
all 882
imp 883 80
imp 884 80
all 885
imp 886 80
imp 857 887
imp 328 888
all 889
spec 613 17 621
spec 890 5 891
spec 827 1 892
mp 328 893 621
mp 570 894 621
mp 609 764 895
intro 896
mp 762 621 897
intro 898
gen 899
mp 616 621 900
intro 901
dne 902
intro 903
gen 904
mp 655 707 905
intro 906
gen 907
mp 620 626 908
intro 909
* 113 290
s 911
+ 912 1
= 913 734
imp 914 80
all 915
imp 916 80
+ 739 911
= 17 918
imp 919 80
all 920
imp 921 80
imp 922 80
imp 917 923
imp 924 80
imp 925 80
imp 731 926
imp 927 80
imp 928 80
imp 215 929
imp 930 80
imp 931 80
all 932
imp 933 80
imp 934 80
all 935
imp 936 80
s 302
= 155 938
imp 939 80
all 940
imp 941 80
imp 942 843
all 943
all 944
* 235 295
s 946
+ 947 1
s 571
* 949 5
s 950
= 948 951
imp 952 80
all 953
imp 954 80
* 1 951
+ 956 946
= 17 957
imp 958 80
all 959
imp 960 80
imp 961 80
imp 955 962
imp 963 80
imp 964 80
imp 945 965
imp 966 80
imp 967 80
imp 215 968
imp 969 80
imp 970 80
all 971
imp 972 80
imp 973 80
all 974
imp 975 80
* 154 235
s 977
= 7 978
imp 979 80
all 980
imp 981 80
* 1 978
+ 983 5
= 290 984
imp 985 80
all 986
imp 987 80
imp 988 80
imp 982 989
imp 990 80
imp 991 234
imp 942 992
all 993
all 994
imp 995 80
imp 964 996
imp 997 80
imp 998 80
all 999
imp 1000 80
imp 1001 80
all 1002
s 708
* 1004 5
s 1005
= 273 1006
imp 1007 80
all 1008
imp 1009 80
* 1 1006
+ 1011 98
= 17 1012
imp 1013 80
all 1014
imp 1015 80
imp 1016 80
imp 1010 1017
imp 1018 80
s 482
= 155 1020
imp 1021 80
all 1022
imp 1023 80
imp 506 234
imp 1024 1025
all 1026
all 1027
imp 1028 80
imp 1019 1029
imp 1030 80
imp 1031 80
all 1032
imp 1033 80
imp 1034 80
all 1035
imp 1036 80
imp 328 1037
* 17 113
= 482 304
imp 1040 80
all 1041
imp 1042 80
imp 1043 80
imp 301 1044
imp 1045 80
imp 1046 234
imp 294 1047
all 1048
all 1049
imp 1050 80
imp 289 1051
imp 1052 80
imp 1053 80
all 1054
imp 1055 80
imp 1056 80
all 1057
imp 1058 80
imp 328 1059
all 1060
all 1061
spec 332 5 621
spec 1062 1 1063
spec 330 272 1064
spec 1038 1039 1065
mp 328 1066 621
v n10
* 5 1068
s 1069
+ 1070 1
= 1071 241
imp 1072 80
all 1073
imp 1074 80
+ 246 1069
= 113 1076
imp 1077 80
all 1078
imp 1079 80
imp 1080 80
imp 1075 1081
imp 1082 80
imp 234 1083
imp 1024 1084
all 1085
all 1086
* 290 302
s 1088
+ 1089 1
= 1090 1006
imp 1091 80
all 1092
imp 1093 80
+ 1011 1088
= 17 1095
imp 1096 80
all 1097
imp 1098 80
imp 1099 80
imp 1094 1100
imp 1101 80
imp 1102 80
imp 1087 1103
imp 1104 80
imp 1105 80
imp 215 1106
imp 1107 80
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
all 1112
imp 1113 80
s 1068
= 155 1115
imp 1116 80
all 1117
imp 1118 80
v n11
* 5 1120
s 1121
+ 1122 1
= 1123 241
imp 1124 80
all 1125
imp 1126 80
+ 246 1121
= 113 1128
imp 1129 80
all 1130
imp 1131 80
imp 1132 80
imp 1127 1133
imp 1134 80
imp 234 1135
imp 1119 1136
all 1137
all 1138
* 295 482
s 1140
+ 1141 1
s 938
* 1143 5
s 1144
= 1142 1145
imp 1146 80
all 1147
imp 1148 80
* 1 1145
+ 1150 1140
= 17 1151
imp 1152 80
all 1153
imp 1154 80
imp 1155 80
imp 1149 1156
imp 1157 80
imp 1158 80
imp 1139 1159
imp 1160 80
imp 1161 80
imp 215 1162
imp 1163 80
imp 1164 80
all 1165
imp 1166 80
imp 1167 80
all 1168
imp 1169 80
= 98 208
imp 1171 80
all 1172
imp 1173 80
imp 1174 80
imp 206 1175
imp 1176 80
= 235 227
imp 1178 80
all 1179
imp 1180 80
imp 1181 80
imp 225 1182
imp 1183 80
= 235 1076
imp 1185 80
all 1186
imp 1187 80
imp 1188 80
imp 1075 1189
imp 1190 80
imp 1184 1191
imp 1024 1192
all 1193
all 1194
= 98 1095
imp 1196 80
all 1197
imp 1198 80
imp 1199 80
imp 1094 1200
imp 1201 80
imp 1202 80
imp 1195 1203
imp 1204 80
imp 1205 80
imp 1177 1206
imp 1207 80
imp 1208 80
all 1209
imp 1210 80
spec 1168 5 621
spec 1209 1 621
* 51 98
s 1214
= 200 1215
imp 1216 80
all 1217
imp 1218 80
* 1 1215
+ 1220 51
= 113 1221
imp 1222 80
all 1223
imp 1224 80
imp 1225 80
imp 1219 1226
imp 1227 80
= 334 571
imp 1229 80
all 1230
imp 1231 80
= 334 708
imp 1233 80
all 1234
imp 1235 80
* 51 113
s 1237
= 7 1238
imp 1239 80
all 1240
imp 1241 80
* 1 1238
+ 1243 5
= 235 1244
imp 1245 80
all 1246
imp 1247 80
imp 1248 80
imp 1242 1249
imp 1250 80
* 51 17
s 1252
= 7 1253
imp 1254 80
all 1255
imp 1256 80
* 1 1253
+ 1258 5
= 98 1259
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1257 1264
imp 1265 80
imp 1251 1266
imp 1236 1267
spec 994 0 621
spec 1268 51 1269
spec 338 235 621
mp 1232 1270 1271
mp 1228 1272 621
mp 215 621 1273
= 5 295
imp 1275 80
= 155 302
imp 1277 80
all 1278
imp 1279 80
* 239 235
s 1281
= 830 1282
imp 1283 80
all 1284
imp 1285 80
* 1 1282
+ 1287 828
= 290 1288
imp 1289 80
all 1290
imp 1291 80
imp 1292 80
imp 1286 1293
imp 1294 80
+ 239 1
= 1296 938
imp 1297 80
all 1298
imp 1299 80
s 272
+ 1301 1
= 1302 1020
imp 1303 80
all 1304
imp 1305 80
* 1301 290
s 1307
= 7 1308
imp 1309 80
all 1310
imp 1311 80
* 1 1308
+ 1313 5
= 295 1314
imp 1315 80
all 1316
imp 1317 80
imp 1318 80
imp 1312 1319
imp 1320 80
* 1301 113
s 1322
= 7 1323
imp 1324 80
all 1325
imp 1326 80
* 1 1323
+ 1328 5
= 235 1329
imp 1330 80
all 1331
imp 1332 80
imp 1333 80
imp 1327 1334
imp 1335 80
imp 1321 1336
imp 1306 1337
* 1 302
imp 311 991
imp 1119 1340
all 1341
spec 1342 6 621
spec 1338 1339 1343
= 273 5
imp 1345 80
all 1346
imp 1347 80
= 1302 6
imp 1349 80
all 1350
imp 1351 80
imp 1348 1352
spec 161 6 621
spec 1353 295 1354
mp 1280 1355 621
mp 1300 1344 1356
= 273 482
imp 1358 80
all 1359
imp 1360 80
* 272 290
s 1362
= 7 1363
imp 1364 80
all 1365
imp 1366 80
* 1 1363
+ 1368 5
= 295 1369
imp 1370 80
all 1371
imp 1372 80
imp 1373 80
imp 1367 1374
imp 1375 80
= 1071 1308
imp 1377 80
all 1378
imp 1379 80
+ 1313 1069
= 295 1381
imp 1382 80
all 1383
imp 1384 80
imp 1385 80
imp 1380 1386
imp 1387 80
imp 1376 1388
imp 1361 1389
= 155 1068
imp 1391 80
all 1392
imp 1393 80
* 239 295
s 1395
= 1123 1396
imp 1397 80
all 1398
imp 1399 80
* 1 1396
+ 1401 1121
= 302 1402
imp 1403 80
all 1404
imp 1405 80
imp 1406 80
imp 1400 1407
imp 1408 80
imp 311 1409
imp 1394 1410
all 1411
spec 1412 5 621
spec 1390 1 1413
mp 1280 1414 621
all 1342
s 1120
= 155 1417
imp 1418 80
all 1419
imp 1420 80
imp 1421 507
all 1422
all 1423
= 273 1020
imp 1425 80
all 1426
imp 1427 80
imp 464 1376
imp 1428 1429
imp 1424 1430
v n12
s 1432
= 155 1433
imp 1434 80
all 1435
imp 1436 80
* 154 482
s 1438
= 7 1439
imp 1440 80
all 1441
imp 1442 80
* 1 1439
+ 1444 5
= 1068 1445
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
imp 1443 1450
imp 1451 80
imp 1452 311
imp 1437 1453
all 1454
all 1455
imp 991 311
imp 1119 1457
imp 1456 1458
all 1459
* 154 1068
s 1461
= 7 1462
imp 1463 80
all 1464
imp 1465 80
* 1 1462
+ 1467 5
= 1120 1468
imp 1469 80
all 1470
imp 1471 80
imp 1472 80
imp 1466 1473
imp 1474 80
imp 1475 491
imp 475 1476
all 1477
all 1478
imp 506 491
imp 514 1480
imp 1479 1481
all 1482
all 1483
* 154 1120
s 1485
= 7 1486
imp 1487 80
all 1488
imp 1489 80
* 1 1486
+ 1491 5
= 1432 1492
imp 1493 80
all 1494
imp 1495 80
imp 1496 80
imp 1490 1497
imp 1498 80
= 1068 499
imp 1500 80
all 1501
imp 1502 80
imp 1503 80
imp 497 1504
imp 1505 80
imp 1499 1506
imp 475 1507
all 1508
all 1509
= 302 522
imp 1511 80
all 1512
imp 1513 80
imp 1514 80
imp 520 1515
imp 1516 80
imp 1517 1452
imp 514 1518
imp 1510 1519
all 1520
all 1521
all 1522
* 154 1432
s 1524
= 7 1525
imp 1526 80
all 1527
imp 1528 80
v n13
* 1 1525
+ 1531 5
= 1530 1532
imp 1533 80
all 1534
imp 1535 80
imp 1536 80
imp 1529 1537
imp 1538 80
imp 1539 506
imp 475 1540
all 1541
all 1542
imp 529 1475
imp 514 1544
imp 1543 1545
all 1546
all 1547
all 1548
all 1549
v n14
= 1551 484
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
imp 481 1556
imp 1557 80
imp 1558 506
imp 475 1559
all 1560
all 1561
= 1432 499
imp 1563 80
all 1564
imp 1565 80
imp 1566 80
imp 497 1567
imp 1568 80
imp 529 1569
imp 514 1570
imp 1562 1571
all 1572
all 1573
all 1574
all 1575
all 1576
spec 538 235 621
spec 1577 113 1578
spec 1550 98 1579
spec 1523 17 1580
spec 1484 708 1581
spec 1460 5 1582
spec 1431 1 1583
mp 1416 1584 621
mp 942 1585 621
mp 234 1586 621
mp 991 1415 1587
mp 1295 1357 1588
intro 1589
= 25 302
imp 1591 80
all 1592
imp 1593 80
= 17 1
imp 1595 80
imp 1596 1348
imp 107 1597
spec 193 5 621
spec 1598 295 1599
= 273 6
imp 1601 80
all 1602
imp 1603 80
imp 1604 107
spec 341 5 621
spec 1605 295 1606
mp 942 1607 621
mp 1594 1600 1608
mp 1276 1609 621
mp 1280 1590 1610
mp 842 621 1611
intro 1612
* 17 1068
s 1614
+ 1615 1
s 6
* 1617 113
s 1618
= 1616 1619
imp 1620 80
all 1621
imp 1622 80
* 1 1619
+ 1624 1614
= 235 1625
imp 1626 80
all 1627
imp 1628 80
imp 1629 80
imp 1623 1630
imp 1631 80
= 1 17
refl 5
law 1634
subst 1633 5 295 621 1635
s 1020
* 1637 113
s 1638
= 1071 1639
imp 1640 80
all 1641
imp 1642 80
* 1 1639
+ 1644 1069
= 235 1645
imp 1646 80
all 1647
imp 1648 80
imp 1649 80
imp 1643 1650
imp 1651 80
* 938 98
s 1653
= 7 1654
imp 1655 80
all 1656
imp 1657 80
* 1 1654
+ 1659 5
= 113 1660
imp 1661 80
all 1662
imp 1663 80
imp 1664 80
imp 1658 1665
imp 1666 80
+ 708 1
= 1668 1654
imp 1669 80
all 1670
imp 1671 80
+ 1659 295
= 113 1673
imp 1674 80
all 1675
imp 1676 80
imp 1677 80
imp 1672 1678
imp 1679 80
+ 938 1
* 1020 113
s 1682
= 1681 1683
imp 1684 80
all 1685
imp 1686 80
* 1 1683
+ 1688 302
= 235 1689
imp 1690 80
all 1691
imp 1692 80
imp 1693 80
imp 1687 1694
imp 1695 80
= 7 1683
imp 1697 80
all 1698
imp 1699 80
+ 1688 5
= 235 1701
imp 1702 80
all 1703
imp 1704 80
imp 1705 80
imp 1700 1706
imp 1707 80
= 295 1
imp 1708 1709
imp 1696 1710
* 1115 235
s 1712
= 155 1713
imp 1714 80
all 1715
imp 1716 80
* 1 1713
+ 1718 17
= 290 1719
imp 1720 80
all 1721
imp 1722 80
imp 1723 80
imp 1717 1724
imp 1725 80
= 7 1713
imp 1727 80
all 1728
imp 1729 80
+ 1718 5
= 290 1731
imp 1732 80
all 1733
imp 1734 80
imp 1735 80
imp 1730 1736
imp 1737 80
imp 1738 90
imp 1726 1739
all 1740
= 155 1363
imp 1742 80
all 1743
imp 1744 80
+ 1368 17
= 295 1746
imp 1747 80
all 1748
imp 1749 80
imp 1750 80
imp 1745 1751
imp 1752 80
imp 1376 90
imp 1753 1754
all 1755
all 1756
= 302 445
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
imp 443 1762
imp 1763 80
= 302 457
imp 1765 80
all 1766
imp 1767 80
imp 1768 80
imp 456 1769
imp 1770 80
imp 1771 90
imp 1764 1772
all 1773
all 1774
all 1775
spec 470 98 621
spec 1776 17 1777
spec 1757 295 1778
spec 1741 290 1779
spec 1711 1 1780
* 938 235
s 1782
= 1668 1783
imp 1784 80
all 1785
imp 1786 80
* 1 1783
+ 1788 295
= 290 1789
imp 1790 80
all 1791
imp 1792 80
imp 1793 80
imp 1787 1794
imp 1795 80
= 1681 938
imp 1797 80
all 1798
imp 1799 80
+ 1020 1
= 1801 1020
imp 1802 80
all 1803
imp 1804 80
* 1020 290
s 1806
= 7 1807
imp 1808 80
all 1809
imp 1810 80
* 1 1807
+ 1812 5
= 295 1813
imp 1814 80
all 1815
imp 1816 80
imp 1817 80
imp 1811 1818
imp 1819 80
imp 1820 1708
imp 1805 1821
spec 1342 295 621
spec 1822 290 1823
spec 83 708 621
mp 1800 1824 1825
mp 1796 1826 621
mp 1680 1781 1827
* 6 113
s 1829
= 155 1830
imp 1831 80
all 1832
imp 1833 80
* 1 1830
+ 1835 17
= 235 1836
imp 1837 80
all 1838
imp 1839 80
imp 1840 80
imp 1834 1841
imp 1842 80
subst 1843 5 295 621 621
mp 1667 1828 1844
subst 1652 290 1 1845 621
subst 1632 295 5 1636 1846
mp 842 621 1847
intro 1848
mp 1276 1613 1849
intro 1850
dne 1851
intro 1852
intro 1853
gen 1854
gen 1855
mp 945 621 1856
mp 964 1857 621
intro 1858
mp 967 1274 1859
intro 1860
mp 970 1213 1861
intro 1862
mp 1211 1212 1863
intro 1864
intro 1865
mp 995 621 621
intro 1867
intro 1868
mp 997 621 1869
intro 1870
dne 1871
mp 995 1866 1872
intro 1873
mp 964 621 621
intro 1875
intro 1876
mp 997 621 1877
intro 1878
dne 1879
mp 964 1874 1880
intro 1881
mp 998 1882 621
mp 1170 621 1883
intro 1884
gen 1885
mp 1000 621 1886
intro 1887
dne 1888
mp 1114 621 1889
intro 1890
gen 1891
mp 1003 1067 1892
intro 1893
dne 1894
intro 1895
mp 289 621 621
intro 1897
intro 1898
mp 560 621 1899
intro 1900
dne 1901
mp 289 1896 1902
intro 1903
mp 558 621 621
intro 1905
intro 1906
mp 560 621 1907
intro 1908
dne 1909
mp 558 1904 1910
intro 1911
mp 561 621 621
intro 1913
intro 1914
mp 563 621 1915
intro 1916
dne 1917
mp 561 1912 1918
intro 1919
mp 215 621 621
intro 1921
intro 1922
mp 563 621 1923
intro 1924
dne 1925
mp 215 1920 1926
intro 1927
mp 564 1928 621
mp 976 621 1929
intro 1930
gen 1931
mp 566 621 1932
intro 1933
dne 1934
mp 937 621 1935
intro 1936
gen 1937
mp 569 621 1938
intro 1939
dne 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
mp 614 910 1946
intro 1947
* 272 295
s 1949
= 7 1950
imp 1951 80
all 1952
imp 1953 80
* 1 1950
+ 1955 5
= 302 1956
imp 1957 80
all 1958
imp 1959 80
imp 1960 80
imp 1954 1961
imp 1962 80
imp 1963 80
all 1964
imp 491 80
all 1966
imp 1967 80
= 1068 227
imp 1969 80
all 1970
imp 1971 80
imp 1972 80
imp 225 1973
imp 1974 80
imp 1975 80
all 1976
imp 1977 80
all 1978
spec 379 290 621
spec 1979 235 1980
spec 1968 5 1981
= 155 1950
imp 1983 80
all 1984
imp 1985 80
+ 1955 17
= 302 1987
imp 1988 80
all 1989
imp 1990 80
imp 1991 80
imp 1986 1992
imp 1993 80
* 274 302
s 1995
= 7 1996
imp 1997 80
all 1998
imp 1999 80
* 1 1996
+ 2001 5
= 482 2002
imp 2003 80
all 2004
imp 2005 80
imp 2006 80
imp 2000 2007
imp 2008 80
* 272 235
s 2010
= 155 2011
imp 2012 80
all 2013
imp 2014 80
* 1 2011
+ 2016 17
= 290 2017
imp 2018 80
all 2019
imp 2020 80
imp 2021 80
imp 2015 2022
imp 2023 80
= 7 2011
imp 2025 80
all 2026
imp 2027 80
+ 2016 5
= 290 2029
imp 2030 80
all 2031
imp 2032 80
imp 2033 80
imp 2028 2034
imp 2035 80
* 274 290
s 2037
= 155 2038
imp 2039 80
all 2040
imp 2041 80
* 1 2038
+ 2043 17
= 295 2044
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
imp 2042 2049
imp 2050 80
= 7 2038
imp 2052 80
all 2053
imp 2054 80
+ 2043 5
= 295 2056
imp 2057 80
all 2058
imp 2059 80
imp 2060 80
imp 2055 2061
imp 2062 80
imp 2063 90
imp 2051 2064
* 389 295
s 2066
= 155 2067
imp 2068 80
all 2069
imp 2070 80
* 1 2067
+ 2072 17
= 302 2073
imp 2074 80
all 2075
imp 2076 80
imp 2077 80
imp 2071 2078
imp 2079 80
= 7 2067
imp 2081 80
all 2082
imp 2083 80
+ 2072 5
= 302 2085
imp 2086 80
all 2087
imp 2088 80
imp 2089 80
imp 2084 2090
imp 2091 80
imp 2092 90
imp 2080 2093
all 2094
* 272 302
s 2096
= 155 2097
imp 2098 80
all 2099
imp 2100 80
* 1 2097
+ 2102 17
= 482 2103
imp 2104 80
all 2105
imp 2106 80
imp 2107 80
imp 2101 2108
imp 2109 80
= 7 2097
imp 2111 80
all 2112
imp 2113 80
+ 2102 5
= 482 2115
imp 2116 80
all 2117
imp 2118 80
imp 2119 80
imp 2114 2120
imp 2121 80
imp 2122 90
imp 2110 2123
all 2124
all 2125
= 1068 445
imp 2127 80
all 2128
imp 2129 80
imp 2130 80
imp 443 2131
imp 2132 80
= 1068 457
imp 2134 80
all 2135
imp 2136 80
imp 2137 80
imp 456 2138
imp 2139 80
imp 2140 90
imp 2133 2141
all 2142
all 2143
all 2144
spec 470 235 621
spec 2145 113 2146
spec 2126 17 2147
spec 2095 1 2148
spec 2065 5 2149
= 273 113
imp 2151 80
all 2152
imp 2153 80
= 388 235
imp 2155 80
all 2156
imp 2157 80
imp 2009 2063
imp 2158 2159
imp 294 1453
all 2161
spec 2162 17 621
spec 2160 1 2163
mp 2154 2164 621
mp 1963 2165 621
mp 2036 2150 2166
mp 2024 2167 621
subst 2009 1 5 2168 621
mp 1994 621 2169
intro 2170
gen 2171
mp 1965 1982 2172
intro 2173
dne 2174
intro 2175
intro 2176
intro 2177
gen 2178
gen 2179
gen 2180
gen 2181
gen 2182
gen 2183
gen 2184
mp 539 1948 2185
intro 2186
* 439 1
+ 2188 5
= 2189 235
imp 2190 80
all 2191
imp 2192 80
imp 2193 80
imp 456 2194
imp 2195 80
+ 2188 17
= 2197 235
imp 2198 80
all 2199
imp 2200 80
imp 2201 80
imp 443 2202
imp 2203 80
* 274 235
s 2205
= 273 2206
imp 2207 80
all 2208
imp 2209 80
* 2206 1
+ 2211 98
= 2212 290
imp 2213 80
all 2214
imp 2215 80
imp 2216 80
imp 2210 2217
imp 2218 80
= 7 2206
imp 2220 80
all 2221
imp 2222 80
+ 2211 5
= 2224 290
imp 2225 80
all 2226
imp 2227 80
imp 2228 80
imp 2223 2229
imp 2230 80
imp 2231 1595
imp 2219 2232
* 389 290
s 2234
= 155 2235
imp 2236 80
all 2237
imp 2238 80
* 2235 1
+ 2240 17
= 2241 295
imp 2242 80
all 2243
imp 2244 80
imp 2245 80
imp 2239 2246
imp 2247 80
= 7 2235
imp 2249 80
all 2250
imp 2251 80
+ 2240 5
= 2253 295
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
imp 2252 2258
imp 2259 80
imp 2260 90
imp 2248 2261
all 2262
= 412 302
imp 2264 80
all 2265
imp 2266 80
imp 2267 80
imp 411 2268
imp 2269 80
= 348 302
imp 2271 80
all 2272
imp 2273 80
imp 2274 80
imp 346 2275
imp 2276 80
imp 2277 90
imp 2270 2278
all 2279
all 2280
spec 431 113 621
spec 2281 220 2282
spec 2263 5 2283
spec 2233 1 2284
* 1 2206
+ 2286 5
= 290 2287
imp 2288 80
all 2289
imp 2290 80
imp 2291 80
imp 2223 2292
imp 2293 80
imp 2294 2231
* 493 1
+ 2296 5
= 2297 295
imp 2298 80
all 2299
imp 2300 80
imp 2301 80
imp 497 2302
imp 2303 80
imp 506 2304
all 2305
= 302 227
imp 2307 80
all 2308
imp 2309 80
imp 2310 80
imp 225 2311
imp 2312 80
= 362 302
imp 2314 80
all 2315
imp 2316 80
imp 2317 80
imp 225 2318
imp 2319 80
imp 2313 2320
all 2321
all 2322
spec 436 113 621
spec 2323 98 2324
spec 2306 17 2325
spec 2295 5 2326
mp 452 2327 621
mp 2204 2285 2328
spec 2295 1 2326
mp 464 2330 621
mp 2196 2329 2331
intro 2332
intro 2333
gen 2334
gen 2335
gen 2336
gen 2337
gen 2338
mp 471 2187 2339
intro 2340
mp 225 621 621
intro 2342
intro 2343
mp 233 621 2344
intro 2345
dne 2346
mp 225 621 2347
mp 231 621 621
intro 2349
intro 2350
mp 233 621 2351
intro 2352
dne 2353
spec 2199 1 621
* 439 5
+ 2356 17
= 2357 1
= 1 235
refl 113
law 2360
subst 2359 113 227 621 2361
= 2357 42
= 2188 444
spec 63 221 621
spec 2364 1 2365
refl 362
law 2367
subst 2363 361 226 2366 2368
subst 2358 227 113 2362 2369
mp 363 2355 2370
intro 2371
mp 2201 621 2372
intro 2373
gen 2374
mp 230 2354 2375
intro 2376
dne 2377
mp 366 2348 2378
intro 2379
intro 2380
gen 2381
gen 2382
gen 2383
gen 2384
mp 437 2341 2385
intro 2386
imp 398 80
all 2388
= 98 17
+ 275 17
= 394 2391
+ 1 113
+ 1 98
= 2393 2394
= 113 98
imp 2395 2396
+ 1 235
= 2398 13
= 235 5
imp 2399 2400
all 2401
spec 46 98 621
spec 2402 17 2403
spec 2397 275 2404
* 389 17
+ 2406 113
= 2407 1
= 290 1
* 389 1
+ 2410 98
+ 2406 98
= 2411 2412
= 1 5
= 8 98
imp 2415 80
all 2416
imp 2417 80
imp 2418 1595
imp 107 2419
spec 197 5 621
spec 2420 1 2421
= 273 389
imp 2423 80
all 2424
imp 2425 80
= 388 571
imp 2427 80
all 2428
imp 2429 80
+ 772 98
= 2431 290
+ 2410 113
= 2433 290
imp 2434 182
imp 2432 2435
imp 2430 2436
+ 389 1
= 2438 708
imp 2439 80
all 2440
imp 2441 80
* 571 5
+ 2443 113
= 2444 295
* 571 1
+ 2446 235
= 2447 295
imp 2448 182
imp 2445 2449
imp 2442 2450
all 2451
+ 571 1
= 2453 938
imp 2454 80
all 2455
imp 2456 80
* 708 5
+ 2458 235
= 2459 302
* 708 1
+ 2461 17
= 2462 302
imp 2463 182
imp 2460 2464
imp 2457 2465
all 2466
all 2467
= 388 1020
imp 2469 80
all 2470
imp 2471 80
* 938 5
+ 2473 98
= 2474 482
* 938 1
+ 2476 17
= 2477 482
imp 2478 182
imp 2475 2479
imp 2472 2480
all 2481
all 2482
all 2483
= 394 1068
= 397 1068
imp 2486 182
imp 2485 2487
imp 393 2488
all 2489
all 2490
all 2491
all 2492
spec 406 235 621
spec 2493 113 2494
spec 2484 17 2495
spec 2468 98 2496
spec 2452 1 2497
spec 2437 5 2498
mp 2426 2499 621
mp 398 2500 621
mp 395 2501 621
mp 94 2422 2502
= 2438 571
imp 2504 80
all 2505
imp 2506 80
= 2407 290
= 2411 290
imp 2509 2418
imp 2508 2510
imp 2507 2511
= 2453 708
imp 2513 80
all 2514
imp 2515 80
+ 2443 235
= 2517 295
+ 2446 113
= 2519 295
imp 2520 182
imp 2518 2521
imp 2516 2522
all 2523
= 1668 938
imp 2525 80
all 2526
imp 2527 80
+ 2458 290
= 2529 302
imp 2530 2464
imp 2528 2531
all 2532
all 2533
spec 2484 98 2495
spec 2534 17 2535
spec 2524 5 2536
spec 2512 1 2537
mp 393 2538 621
mp 395 2539 621
mp 398 2540 621
mp 182 2503 2541
subst 1633 5 1 2542 1635
refl 1
law 2544
subst 2414 1 5 2543 2545
refl 2391
law 2547
subst 2413 5 1 2546 2548
= 1 2431
refl 397
law 2551
subst 2550 397 235 621 2552
subst 2409 397 2391 2549 2553
subst 2408 235 2391 2554 621
mp 2392 2405 2555
mp 2390 621 2556
intro 2557
gen 2558
mp 2389 621 2559
intro 2560
dne 2561
mp 37 621 2562
intro 2563
gen 2564
mp 415 621 2565
intro 2566
dne 2567
intro 2568
mp 423 621 621
intro 2570
intro 2571
mp 425 621 2572
intro 2573
dne 2574
mp 423 2569 2575
intro 2576
mp 346 621 621
intro 2578
intro 2579
mp 425 621 2580
intro 2581
dne 2582
mp 346 2577 2583
intro 2584
mp 426 2585 621
intro 2586
mp 416 621 621
intro 2588
intro 2589
mp 418 621 2590
intro 2591
dne 2592
mp 416 2587 2593
intro 2594
mp 411 621 621
intro 2596
intro 2597
mp 418 621 2598
intro 2599
dne 2600
mp 411 2595 2601
intro 2602
mp 419 2603 621
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
gen 2609
mp 432 2387 2610
intro 2611
s 2407
+ 2613 1
= 2614 2407
imp 2615 80
all 2616
imp 2617 80
spec 167 394 621
+ 2431 1
= 2620 2407
imp 2621 80
all 2622
imp 2623 80
= 2614 2431
imp 2625 80
all 2626
imp 2627 80
* 571 98
+ 2629 235
s 2630
+ 2631 1
* 571 17
+ 2633 113
= 2632 2634
imp 2635 80
all 2636
imp 2637 80
+ 2634 1
= 2639 5
imp 2640 80
all 2641
imp 2642 80
= 2632 5
imp 2644 80
all 2645
imp 2646 80
imp 2643 2647
imp 2638 2648
* 708 113
+ 2650 290
s 2651
+ 2652 1
= 2653 17
imp 2654 80
all 2655
imp 2656 80
= 2653 5
imp 2658 80
all 2659
imp 2660 80
imp 94 2661
imp 2657 2662
all 2663
s 394
spec 111 2665 621
spec 2664 397 2666
spec 2649 394 2667
+ 2406 389
+ 2669 1
= 2670 2431
imp 2671 80
all 2672
imp 2673 80
= 2614 2669
imp 2675 80
all 2676
imp 2677 80
+ 2629 571
= 2632 2679
imp 2680 80
all 2681
imp 2682 80
+ 2679 1
= 2684 5
imp 2685 80
all 2686
imp 2687 80
imp 2688 2647
imp 2683 2689
+ 275 274
spec 2664 2691 2666
spec 2690 397 2692
+ 2406 274
+ 2694 1
= 2695 2669
imp 2696 80
all 2697
imp 2698 80
= 2614 2694
imp 2700 80
all 2701
imp 2702 80
+ 2629 389
= 2632 2704
imp 2705 80
all 2706
imp 2707 80
+ 2704 1
= 2709 5
imp 2710 80
all 2711
imp 2712 80
imp 2713 2647
imp 2708 2714
+ 275 272
spec 2664 2716 2666
spec 2715 2691 2717
= 2665 2716
= 2613 1
imp 2720 2647
spec 96 2665 621
spec 2721 2716 2722
= 1 2694
addS 275 98
law 2725
refl 2716
law 2727
subst 2724 2716 2665 2726 2728
mp 2719 2723 2729
mp 2703 2718 2730
+ 2406 1
= 2732 2406
imp 2733 80
all 2734
imp 2735 80
+ 2629 1
= 2737 2629
imp 2738 80
all 2739
imp 2740 80
= 2438 5
imp 2742 80
all 2743
imp 2744 80
+ 2629 5
= 2709 2746
imp 2747 80
all 2748
imp 2749 80
imp 2745 2750
imp 2741 2751
+ 2650 1
= 2753 2650
imp 2754 80
all 2755
imp 2756 80
+ 2650 17
+ 2758 1
+ 2650 5
= 2759 2760
imp 2761 80
all 2762
imp 2763 80
imp 94 2764
imp 2757 2765
all 2766
+ 1782 1
= 2768 98
imp 2769 80
all 2770
imp 2771 80
+ 1782 17
+ 2773 1
= 2774 121
imp 2775 80
all 2776
imp 2777 80
imp 94 2778
imp 2772 2779
all 2780
all 2781
spec 130 275 621
spec 2782 275 2783
spec 2767 272 2784
spec 2752 274 2785
spec 83 275 621
mp 2736 2786 2787
mp 393 2788 621
mp 2699 2731 2789
mp 2678 2693 2790
+ 772 1
= 2792 2431
imp 2793 80
all 2794
imp 2795 80
= 2670 772
imp 2797 80
all 2798
imp 2799 80
= 2684 2633
imp 2801 80
all 2802
imp 2803 80
+ 2633 1
= 2805 5
imp 2806 80
all 2807
imp 2808 80
imp 2809 2688
imp 2804 2810
+ 2650 708
+ 2812 1
= 2813 17
imp 2814 80
all 2815
imp 2816 80
= 2813 5
imp 2818 80
all 2819
imp 2820 80
imp 94 2821
imp 2817 2822
all 2823
spec 111 2691 621
spec 2824 396 2825
spec 2811 397 2826
* 389 154
+ 2828 1
= 2829 772
imp 2830 80
all 2831
imp 2832 80
= 2670 2828
imp 2834 80
all 2835
imp 2836 80
* 571 272
= 2684 2838
imp 2839 80
all 2840
imp 2841 80
+ 2838 1
= 2843 5
imp 2844 80
all 2845
imp 2846 80
imp 2847 2688
imp 2842 2848
* 274 6
spec 2824 2850 2825
spec 2849 396 2851
= 2691 2850
= 2669 1
imp 2854 2688
spec 96 2691 621
spec 2855 2850 2856
= 1 2828
mulS 274 5
law 2859
refl 2850
law 2861
subst 2858 2850 2691 2860 2862
mp 2853 2857 2863
mp 2837 2852 2864
= 2438 389
imp 2866 80
all 2867
imp 2868 80
= 2453 571
imp 2870 80
all 2871
imp 2872 80
= 2843 2443
imp 2874 80
all 2875
imp 2876 80
imp 1348 2877
imp 2873 2878
= 1668 708
imp 2880 80
all 2881
imp 2882 80
* 708 17
+ 2884 1
= 2885 2458
imp 2886 80
all 2887
imp 2888 80
imp 94 2889
imp 2883 2890
all 2891
= 1681 98
imp 2893 80
all 2894
imp 2895 80
* 938 17
+ 2897 1
= 2898 134
imp 2899 80
all 2900
imp 2901 80
imp 94 2902
imp 2896 2903
all 2904
all 2905
spec 143 274 621
spec 2906 274 2907
spec 2892 6 2908
spec 2879 1 2909
spec 83 274 621
mp 2869 2910 2911
mp 190 2912 621
mp 2833 2865 2913
mp 2800 2827 2914
= 397 397
spec 2794 17 621
mp 2916 2917 2552
intro 2918
mp 2796 2915 2919
mp 2674 2791 2920
mp 2628 2668 2921
= 397 394
= 2431 1
imp 2924 2643
spec 96 397 621
spec 2925 394 2926
= 1 2407
refl 394
law 2929
subst 2928 394 235 621 2930
subst 2924 235 394 2931 621
mp 2923 2927 2932
mp 2624 2922 2933
mp 2618 2619 2934
intro 2935
imp 182 80
spec 386 1 621
spec 385 5 2938
mp 2937 2939 621
mp 190 2936 2940
intro 2941
dne 2942
intro 2943
intro 2944
intro 2945
gen 2946
gen 2947
gen 2948
gen 2949
gen 2950
gen 2951
mp 407 2612 2952
intro 2953
imp 2414 80
spec 193 1 621
spec 192 5 2956
imp 107 80
imp 2958 2418
spec 184 5 621
spec 2959 1 2960
mp 178 2961 621
mp 182 2957 2962
imp 1595 107
spec 96 5 621
spec 2964 1 2965
subst 2414 1 5 621 2545
mp 90 2966 2967
mp 94 621 2968
intro 2969
mp 2955 2963 2970
intro 2971
gen 2972
gen 2973
mp 387 2954 2974
intro 2975
imp 369 80
all 2977
= 2189 17
imp 2979 80
all 2980
imp 2981 80
imp 2982 80
imp 456 2983
imp 2984 80
imp 2985 80
all 2986
imp 2987 80
* 171 5
spec 359 2989 621
spec 2988 17 2990
imp 464 80
all 2992
imp 2993 80
spec 2992 1 621
imp 2196 464
* 978 1
+ 2997 5
= 2998 290
imp 2999 80
all 3000
imp 3001 80
imp 3002 80
imp 982 3003
imp 3004 80
imp 3005 991
all 3006
= 362 295
imp 3008 80
all 3009
imp 3010 80
imp 3011 80
imp 225 3012
imp 3013 80
= 295 227
imp 3015 80
all 3016
imp 3017 80
imp 3018 80
imp 225 3019
imp 3020 80
imp 3014 3021
all 3022
all 3023
spec 373 98 621
spec 3024 17 3025
spec 3007 5 3026
spec 2996 1 3027
mp 369 3028 621
mp 234 2995 3029
intro 3030
mp 2994 621 3031
intro 3032
gen 3033
mp 2978 2991 3034
intro 3035
dne 3036
gen 3037
gen 3038
gen 3039
mp 380 2976 3040
intro 3041
mp 368 621 2344
intro 3043
dne 3044
mp 225 621 3045
mp 366 621 621
intro 3047
intro 3048
mp 368 621 3049
intro 3050
dne 3051
spec 447 1 621
= 235 1
= 1 2357
subst 3055 362 113 621 2368
subst 3054 362 227 2369 3056
mp 228 3053 3057
intro 3058
mp 449 621 3059
intro 3060
gen 3061
mp 365 3052 3062
intro 3063
dne 3064
mp 231 3046 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
mp 374 3042 3072
intro 3073
= 348 154
imp 3075 80
all 3076
imp 3077 80
imp 3078 80
imp 346 3079
imp 3080 80
imp 3081 80
all 3082
imp 3083 80
imp 358 3084
all 3085
= 7 154
imp 3087 80
all 3088
imp 3089 80
* 154 1
+ 3091 5
= 3092 0
imp 3093 80
all 3094
imp 3095 80
imp 3096 80
imp 3090 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
ind 358
+ 55 0
= 3104 0
imp 3105 80
all 3106
imp 3107 80
imp 3108 80
imp 338 3109
imp 3110 80
spec 3100 0 621
spec 338 1 621
mp 338 621 3113
* 171 0
+ 3115 0
= 3116 0
spec 3106 0 621
* 6 0
+ 3119 0
= 3120 1
mul0 171
law 3122
add0 3115
law 3124
subst 3121 3115 0 3123 3125
mp 3117 3118 3126
intro 3127
mp 3108 3114 3128
intro 3129
mp 3111 3112 3130
intro 3131
mp 3102 3103 3132
= 7 274
imp 3134 80
all 3135
imp 3136 80
+ 396 5
= 3138 272
imp 3139 80
all 3140
imp 3141 80
imp 3142 80
imp 3137 3143
imp 3144 80
imp 3145 80
all 3146
imp 3147 80
mp 352 621 621
intro 3149
intro 3150
mp 354 621 3151
intro 3152
dne 3153
= 7 389
imp 3155 80
all 3156
imp 3157 80
+ 2410 5
= 3159 274
imp 3160 80
all 3161
imp 3162 80
imp 3163 80
imp 3158 3164
imp 3165 80
imp 3166 80
all 3167
imp 3168 80
= 6 272
imp 3170 80
= 1296 274
imp 3172 80
all 3173
imp 3174 80
+ 396 154
= 3176 272
imp 3177 80
all 3178
imp 3179 80
imp 3180 80
imp 3175 3181
imp 3182 80
spec 3167 6 621
= 155 274
imp 3185 80
all 3186
imp 3187 80
= 154 1
imp 3189 80
= 1302 5
imp 3191 80
all 3192
imp 3193 80
imp 3190 3194
imp 1348 3195
spec 193 6 621
spec 3196 272 3197
mp 3188 3198 621
mp 3171 3199 621
mp 3175 621 3200
+ 347 6
= 3202 154
spec 3178 1 621
+ 275 154
= 3205 1
s 348
s 2391
= 3208 171
refl 3207
law 3210
subst 3209 348 17 621 3211
addS 347 5
law 3213
subst 3206 3207 154 3212 3214
mp 3203 3204 3215
intro 3216
mp 3180 3201 3217
intro 3218
mp 3183 3184 3219
intro 3220
mp 3169 621 3221
intro 3222
= 334 274
imp 3224 80
all 3225
imp 3226 80
+ 396 0
= 3228 272
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
imp 3227 3233
imp 3234 80
spec 3167 0 621
spec 338 98 621
mp 3227 621 3237
* 272 171
+ 3239 0
= 3240 154
spec 3230 171 621
+ 2850 0
= 3243 1
+ 347 272
= 2691 1
+ 61 1
+ 61 154
= 3247 3248
= 1 274
= 1 154
refl 6
law 3252
subst 3251 6 272 621 3253
refl 272
law 3255
subst 3250 272 6 3254 3256
+ 55 6
refl 3258
law 3259
subst 3249 6 272 3257 3260
subst 3246 3202 154 3215 3261
mulS 272 1
law 3263
add0 3239
law 3265
subst 3244 3239 3245 3264 3266
subst 3244 3245 154 3262 3267
mp 3241 3242 3268
intro 3269
mp 3232 3238 3270
intro 3271
mp 3235 3236 3272
intro 3273
mp 3169 621 3274
intro 3275
mp 3171 3223 3276
intro 3277
dne 3278
mp 3169 621 3279
intro 3280
gen 3281
mp 351 3154 3282
intro 3283
dne 3284
intro 3285
mp 354 621 2580
intro 3287
dne 3288
mp 346 3286 3289
mp 3148 621 3290
intro 3291
gen 3292
mp 357 621 3293
intro 3294
dne 3295
intro 3296
gen 3297
mp 3086 3133 3298
gen 3299
mp 360 3074 3300
intro 3301
+ 17 51
+ 3303 1
+ 5 51
= 3304 3305
imp 3306 80
all 3307
imp 3308 80
+ 113 5
+ 3310 1
= 3311 18
imp 3312 80
all 3313
imp 3314 80
= 114 17
imp 3316 80
all 3317
imp 3318 80
imp 3315 3319
all 3320
spec 152 5 621
spec 3321 1 3322
spec 150 51 3323
= 155 3305
imp 3325 80
all 3326
imp 3327 80
= 3304 154
imp 3329 80
all 3330
imp 3331 80
+ 98 51
+ 3333 1
= 3334 272
imp 3335 80
all 3336
imp 3337 80
= 3334 5
imp 3339 80
all 3340
imp 3341 80
imp 1348 3342
imp 3338 3343
+ 1 51
+ 113 51
+ 3346 1
= 3347 17
imp 3348 80
all 3349
imp 3350 80
= 3347 5
imp 3352 80
all 3353
imp 3354 80
imp 94 3355
imp 3351 3356
all 3357
spec 111 3305 621
spec 3358 6 3359
spec 3344 3345 3360
= 3305 6
= 3303 1
imp 3363 3342
spec 96 3305 621
spec 3364 6 3365
+ 51 5
= 25 42
spec 15 5 621
spec 3368 51 3369
= 1 3303
+ 5 0
s 3372
+ 17 0
s 3374
= 3375 171
add0 5
law 3377
refl 3373
law 3379
subst 3376 3372 5 3378 3380
addS 5 0
law 3382
subst 3363 3373 6 3381 3383
refl 3305
law 3385
subst 3371 3305 6 3384 3386
subst 3189 3305 3367 3370 3387
subst 3251 6 3367 3388 3253
subst 3363 3367 6 3389 3370
mp 3362 3366 3390
mp 3332 3361 3391
= 7 3305
imp 3393 80
all 3394
imp 3395 80
= 273 154
imp 3397 80
all 3398
imp 3399 80
imp 190 1348
imp 3400 3401
= 388 17
imp 3403 80
all 3404
imp 3405 80
= 388 5
imp 3407 80
all 3408
imp 3409 80
imp 94 3410
imp 3406 3411
all 3412
spec 111 6 621
spec 3413 171 3414
spec 3402 3345 3415
mp 159 3416 621
= 171 3345
= 6 1
imp 3419 190
spec 96 171 621
spec 3420 3345 3421
= 1 3305
spec 15 1 621
spec 14 51 3424
refl 3345
law 3426
subst 3423 3345 334 3425 3427
= 3305 1
+ 1 0
s 3430
= 3373 171
add0 1
law 3433
refl 3431
law 3435
subst 3432 3430 1 3434 3436
addS 1 0
law 3438
subst 3429 3431 171 3437 3439
subst 3423 3345 171 3440 3427
subst 3419 3345 334 3425 3441
subst 3419 334 3345 3428 3442
mp 3418 3422 3443
mp 3396 3417 3444
mp 3328 3392 3445
mp 3309 3324 3446
intro 3447
gen 3448
gen 3449
mp 342 3302 3450
intro 3451
imp 88 338
spec 161 0 621
spec 3453 1 3454
spec 88 1 621
mp 88 3455 3456
gen 3457
mp 339 3452 3458
intro 3459
imp 491 234
imp 768 3461
all 3462
all 3463
imp 3464 80
imp 786 3465
imp 3466 80
imp 3467 80
all 3468
imp 3469 80
imp 3470 80
all 3471
imp 3472 80
imp 1452 234
imp 294 3474
all 3475
all 3476
imp 3477 80
imp 289 3478
imp 3479 80
imp 3480 80
all 3481
imp 3482 80
imp 3483 80
all 3484
imp 3485 80
all 3486
= 1120 304
imp 3488 80
all 3489
imp 3490 80
imp 3491 80
imp 301 3492
imp 3493 80
imp 3494 234
imp 294 3495
all 3496
all 3497
imp 3498 80
imp 289 3499
imp 3500 80
imp 3501 80
all 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
all 3507
all 3508
spec 327 98 621
spec 3509 17 3510
spec 3487 5 3511
spec 3473 1 3512
intro 3513
gen 3514
gen 3515
gen 3516
gen 3517
mp 333 3460 3518
intro 3519
= 51 208
imp 3521 80
all 3522
imp 3523 80
imp 3524 80
imp 206 3525
imp 3526 80
= 51 227
imp 3528 80
all 3529
imp 3530 80
imp 3531 80
imp 225 3532
imp 3533 80
* 5 113
s 3535
+ 3536 1
= 3537 241
imp 3538 80
all 3539
imp 3540 80
+ 246 3535
= 51 3542
imp 3543 80
all 3544
imp 3545 80
imp 3546 80
imp 3541 3547
imp 3548 80
imp 3534 3549
imp 219 3550
all 3551
all 3552
imp 3527 80
imp 3553 3554
imp 3555 80
imp 3556 80
imp 3527 3557
imp 3558 80
imp 3559 80
all 3560
imp 3561 80
spec 268 51 621
* 51 51
s 3564
= 200 3565
imp 3566 80
all 3567
imp 3568 80
* 1 3565
+ 3570 51
= 51 3571
imp 3572 80
all 3573
imp 3574 80
imp 3575 80
imp 3569 3576
imp 3577 80
* 154 51
s 3579
= 7 3580
imp 3581 80
all 3582
imp 3583 80
* 1 3580
+ 3585 5
= 51 3586
imp 3587 80
all 3588
imp 3589 80
imp 3590 80
imp 3584 3591
imp 3592 80
* 5 98
s 3594
+ 3595 1
* 239 51
s 3597
= 3596 3598
imp 3599 80
all 3600
imp 3601 80
* 1 3598
+ 3603 3594
= 51 3604
imp 3605 80
all 3606
imp 3607 80
imp 3608 80
imp 3602 3609
imp 3610 80
imp 3593 3611
imp 219 3612
all 3613
all 3614
imp 3578 80
imp 3615 3616
imp 3617 80
imp 3618 80
imp 3578 3619
imp 3620 80
spec 3560 51 621
+ 199 0
= 3623 3565
spec 3567 0 621
= 3623 1
+ 51 51
= 1 3565
= 3565 1
= 1 3627
= 3627 1
+ 51 0
s 3632
= 3633 171
add0 51
law 3635
refl 3633
law 3637
subst 3634 3632 51 3636 3638
addS 51 0
law 3640
subst 3631 3633 199 3639 3641
refl 3627
law 3643
subst 3630 3627 199 3642 3644
= 3565 171
spec 53 51 621
refl 3565
law 3648
subst 3646 3564 51 3647 3649
subst 3629 199 3627 3645 3650
subst 3628 3565 3627 3651 3649
+ 3627 0
add0 3627
law 3654
= 3623 3430
refl 3623
law 3657
subst 3656 199 3627 3645 3658
subst 3626 3653 3627 3655 3659
subst 3626 3627 3565 3652 3660
mp 3624 3625 3661
intro 3662
mp 3569 621 3663
* 0 3565
+ 3665 51
= 51 3666
spec 3573 0 621
= 1 3666
= 3666 1
+ 0 51
spec 3 51 621
= 3666 3345
= 3665 1
* 0 3627
spec 49 3627 621
= 3665 48
refl 3665
law 3678
subst 3677 3565 3627 3651 3679
subst 3674 3675 0 3676 3680
refl 3666
law 3682
subst 3673 3665 0 3681 3683
subst 3670 3671 51 3672 3684
subst 3669 3666 51 3685 3683
mp 3667 3668 3686
intro 3687
mp 3575 3664 3688
intro 3689
mp 3578 621 3690
= 155 17
imp 3692 80
all 3693
imp 3694 80
spec 167 5 621
= 2 17
imp 3697 80
all 3698
imp 3699 80
= 273 0
imp 3701 80
all 3702
imp 3703 80
imp 88 1348
imp 3704 3705
spec 3413 0 3414
spec 3706 5 3707
mp 219 3708 621
spec 88 5 621
mp 3700 3709 3710
mp 3695 3696 3711
intro 3712
dne 3713
intro 3714
intro 3715
gen 3716
gen 3717
mp 3615 621 3718
mp 3578 3719 3690
intro 3720
mp 3618 3691 3721
intro 3722
mp 3621 3622 3723
intro 3724
mp 3562 3563 3725
intro 3726
gen 3727
mp 271 3520 3728
intro 3729
= 273 17
imp 3731 80
all 3732
imp 3733 80
imp 94 1348
imp 3734 3735
spec 3413 1 3414
spec 3736 5 3737
spec 1598 1 1599
mp 94 3739 621
mp 186 3740 621
mp 190 3738 3741
mp 182 3742 621
mp 3695 3696 3743
intro 3744
dne 3745
intro 3746
intro 3747
gen 3748
gen 3749
mp 198 3730 3750
intro 3751
spec 176 1 621
mp 170 3753 621
= 388 98
imp 3755 80
all 3756
imp 3757 80
spec 3756 1 621
+ 274 5
= 3760 1
= 1 98
= 1 119
refl 121
law 3764
subst 3763 121 17 621 3765
refl 17
law 3767
subst 3762 17 121 3766 3768
= 3760 114
subst 1633 5 171 621 1635
+ 51 2394
+ 98 171
+ 113 6
= 1 3774
= 3774 1
+ 98 334
+ 113 3367
= 3778 1
+ 51 99
+ 51 3310
= 3781 334
= 114 2393
spec 15 98 621
spec 3783 1 3784
refl 3780
law 3786
subst 3782 99 2394 3785 3787
+ 113 334
+ 51 114
= 3789 3790
+ 235 8
+ 235 1
+ 5 3793
= 3792 3794
all 3795
spec 34 98 621
spec 3796 51 3797
spec 3791 1 3798
subst 3779 3780 3772 3788 3799
= 3774 114
refl 3773
law 3802
subst 3801 171 334 3442 3803
subst 3776 3777 3772 3800 3804
subst 3775 3773 3772 3805 3803
+ 51 98
+ 3807 1
+ 51 113
+ 3809 5
= 3810 1
+ 3809 1
= 3812 3790
+ 3367 1
+ 51 8
= 3814 3815
all 3816
spec 23 51 621
spec 3817 98 3818
spec 3813 1 3819
subst 3811 3780 3772 3788 3820
= 3760 13
= 274 1
spec 3783 51 3784
= 1 3346
= 3346 1
+ 98 0
s 3827
+ 113 0
s 3829
= 3830 171
add0 98
law 3832
refl 3828
law 3834
subst 3831 3827 98 3833 3835
addS 98 0
law 3837
subst 3826 3828 272 3836 3838
refl 3333
law 3840
subst 3825 3333 272 3839 3841
subst 3823 3333 3807 3824 3842
refl 273
law 3844
subst 3822 272 3807 3843 3845
subst 3761 3808 3772 3821 3846
subst 3761 3772 3773 3806 3847
subst 3770 171 5 3771 3848
subst 3761 121 17 3769 3849
mp 3731 3759 3850
intro 3851
mp 3758 621 3852
intro 3853
gen 3854
mp 174 3754 3855
intro 3856
dne 3857
mp 3734 621 3858
intro 3859
= 98 1
= 98 99
subst 2414 1 0 621 2545
= 1 3827
add0 17
law 3865
refl 3374
law 3867
subst 3864 3374 17 3866 3868
subst 3862 0 1 3863 3869
subst 3861 25 5 621 3870
mp 37 621 3871
intro 3872
dne 3873
mp 3734 621 3874
intro 3875
mp 170 3860 3876
intro 3877
dne 3878
mp 3734 621 3879
intro 3880
gen 3881
mp 93 621 3882
intro 3883
dne 3884
intro 3885
intro 3886
gen 3887
gen 3888
mp 194 3752 3889
intro 3890
imp 190 80
= 8 154
imp 3893 80
all 3894
imp 3895 80
imp 3892 3896
all 3897
imp 184 3898
all 3899
imp 88 80
= 8 0
imp 3902 80
all 3903
imp 3904 80
imp 3901 3905
all 3906
ind 184
mp 88 621 3456
intro 3909
dne 3910
intro 3911
gen 3912
mp 3907 3908 3913
= 25 272
imp 3915 80
all 3916
imp 3917 80
= 8 274
imp 3919 80
all 3920
imp 3921 80
spec 161 1 621
spec 160 17 3923
= 114 5
imp 3925 80
all 3926
imp 3927 80
imp 3928 80
= 8 113
imp 3930 80
all 3931
imp 3932 80
imp 3929 3933
spec 3934 1 621
= 388 6
imp 3936 80
all 3937
imp 3938 80
imp 3928 3939
spec 161 17 621
spec 3940 1 3941
mp 107 3942 621
subst 3410 171 5 3771 3943
mp 3734 621 3944
intro 3945
mp 2958 3935 3946
mp 2418 3924 3947
subst 3922 171 5 3771 3948
mp 3918 621 3949
intro 3950
gen 3951
mp 174 3754 3952
intro 3953
dne 3954
mp 3896 621 3955
intro 3956
= 8 272
imp 3958 80
all 3959
imp 3960 80
spec 88 6 621
subst 3961 0 1 3863 3962
mp 3896 621 3963
intro 3964
mp 170 3957 3965
intro 3966
dne 3967
intro 3968
gen 3969
intro 3970
gen 3971
mp 3900 3914 3972
mp 185 3891 3973
intro 3974
= 171 0
imp 3976 80
= 6 171
imp 3978 80
all 3979
imp 3980 80
imp 3977 3981
imp 176 3982
all 3983
= 0 0
imp 3985 80
= 0 171
imp 3987 80
all 3988
imp 3989 80
imp 3986 3990
ind 176
refl 0
law 3993
mp 3985 621 3994
intro 3995
dne 3996
intro 3997
mp 3991 3992 3998
= 171 171
spec 3979 1 621
refl 171
law 4002
mp 4000 4001 4003
intro 4004
intro 4005
intro 4006
gen 4007
mp 3984 3999 4008
mp 177 3975 4009
intro 4010
nz 1
law 4012
+ 5 171
= 4014 3372
+ 1 6
= 4016 3430
= 6 0
imp 4017 4018
+ 1 154
= 4020 13
= 154 5
imp 4021 4022
all 4023
spec 46 171 621
spec 4024 0 4025
spec 4019 5 4026
+ 17 6
= 4028 1
+ 154 5
= 4030 1
= 1 3374
refl 3372
law 4033
subst 4032 3372 5 3378 4034
subst 4031 5 3372 4035 621
+ 51 13
= 1 4030
+ 51 17
+ 4039 5
= 4040 1
+ 51 18
= 4042 334
spec 3368 1 3369
refl 3815
law 4045
subst 4043 8 13 4044 4046
+ 4039 1
+ 51 25
= 4048 4049
spec 3817 5 3818
spec 4050 1 4051
subst 4041 3815 4037 4047 4052
= 4030 13
refl 7
law 4055
subst 4054 6 3367 3388 4056
subst 4031 3814 4037 4053 4057
subst 4038 7 4037 4058 4056
+ 5 334
+ 17 3367
= 4061 1
+ 17 334
= 4063 4049
+ 98 8
+ 5 99
= 4065 4066
all 4067
spec 34 5 621
spec 4068 51 4069
spec 4064 1 4070
subst 4062 3815 4037 4047 4071
= 4028 25
refl 4014
law 4074
subst 4073 171 334 3442 4075
subst 4029 4060 4037 4072 4076
subst 4029 4037 7 4059 4077
subst 4029 7 3372 4036 4078
mp 4015 4027 4079
mp 3976 4013 4080
mp 80 621 4081
intro 4082
gen 4083
mp 165 621 4084
intro 4085
dne 4086
intro 4087
gen 4088
mp 168 4011 4089
intro 4090
spec 3398 1 621
+ 272 5
= 4093 171
= 1 121
refl 25
law 4096
subst 4095 25 5 621 4097
subst 1633 5 25 4098 1635
= 4093 1
+ 51 42
s 25
s 121
= 1 4103
= 4103 1
+ 42 51
+ 5 98
+ 4107 51
= 4108 1
+ 1 4039
= 4060 3815
spec 34 1 621
spec 33 51 4112
spec 4111 17 4113
+ 1 3303
+ 5 3333
= 4116 8
= 99 2394
spec 15 17 621
spec 4118 51 4119
refl 4115
law 4121
subst 4117 3303 4039 4120 4122
+ 4107 1
= 4124 4066
spec 23 1 621
spec 22 17 4126
spec 4125 51 4127
subst 4109 4115 4110 4123 4128
subst 4109 4110 4101 4114 4129
s 42
= 1 4108
+ 42 0
s 4133
+ 4107 0
s 4135
= 4136 171
add0 42
law 4138
refl 4134
law 4140
subst 4137 4133 42 4139 4141
addS 42 0
law 4143
subst 4109 4134 4131 4142 4144
refl 4106
law 4146
subst 4132 4106 4131 4145 4147
= 4103 171
spec 4118 1 4119
refl 4102
law 4151
subst 4149 25 42 4150 4152
subst 4105 4131 4106 4148 4153
subst 4105 4106 4101 4130 4154
subst 4104 4102 4101 4155 4152
+ 3807 5
= 4157 1
+ 51 121
= 4159 334
refl 4049
law 4161
subst 4160 25 42 4150 4162
= 3808 3780
spec 3817 17 3818
spec 4164 1 4165
subst 4158 4049 4101 4163 4166
= 4093 13
= 272 1
= 1 3333
= 3333 1
= 3828 171
refl 3375
law 4173
subst 4172 3374 17 3866 4174
addS 17 0
law 4176
subst 4171 3375 154 4175 4177
refl 3303
law 4179
subst 4170 3303 154 4178 4180
subst 4169 3303 4039 4120 4181
refl 155
law 4183
subst 4168 154 4039 4182 4184
subst 4100 4048 4101 4167 4185
subst 4100 4101 4102 4156 4186
subst 4094 25 5 4099 4187
mp 156 4092 4188
intro 4189
mp 3400 621 4190
intro 4191
gen 4192
mp 93 621 4193
intro 4194
dne 4195
intro 4196
gen 4197
gen 4198
mp 162 4091 4199
intro 4200
spec 116 1 621
+ 99 5
= 4203 18
= 3311 99
= 3310 98
imp 4205 4206
+ 235 17
+ 4208 1
= 4209 8
= 4208 5
imp 4210 4211
all 4212
spec 40 99 621
spec 4213 17 4214
spec 4207 5 4215
+ 3310 17
= 4217 1
+ 1 4107
+ 119 5
= 1 4220
= 4220 1
+ 17 113
+ 4223 5
= 4224 1
+ 5 2394
spec 4068 1 4069
spec 32 98 4227
+ 17 3310
= 4229 25
refl 4066
law 4231
subst 4230 99 2394 3785 4232
+ 4223 1
+ 17 114
= 4234 4235
= 145 4065
all 4237
spec 23 5 621
spec 4238 98 4239
spec 4236 1 4240
subst 4225 4066 4226 4233 4241
subst 4225 4226 4219 4228 4242
= 4220 13
spec 3783 5 3784
refl 145
law 4246
subst 4244 121 4107 4245 4247
subst 4222 4124 4219 4243 4248
subst 4221 145 4219 4249 4247
+ 2394 5
+ 5 113
+ 4252 17
= 4253 1
+ 1 121
+ 5 119
= 4256 8
refl 4255
law 4258
subst 4257 121 4107 4245 4259
+ 4252 1
+ 5 114
= 4261 4262
spec 22 98 4126
spec 4263 5 4264
subst 4254 4255 4219 4260 4265
= 4217 42
refl 4203
law 4268
subst 4267 99 2394 3785 4269
subst 4218 4251 4219 4266 4270
subst 4218 4219 145 4250 4271
subst 4218 145 18 621 4272
mp 4204 4216 4273
mp 100 4202 4274
intro 4275
mp 118 621 4276
intro 4277
gen 4278
mp 148 621 4279
intro 4280
dne 4281
intro 4282
gen 4283
gen 4284
gen 4285
mp 153 4201 4286
intro 4287
* 235 98
+ 4289 1
= 4290 132
imp 4291 80
all 4292
imp 4293 80
* 290 113
+ 4295 1
= 4296 4289
imp 4297 80
all 4298
imp 4299 80
* 113 1
+ 3594 4301
+ 4289 4302
= 4303 132
spec 4298 4302 621
+ 1039 61
+ 4295 4306
* 1 98
= 4307 4308
+ 235 5
+ 290 17
= 1 4311
refl 4310
law 4313
subst 4312 4310 113 621 4314
subst 2359 113 4310 4315 2361
* 4311 5
+ 1039 4317
+ 4295 4318
* 4311 1
= 4319 4320
= 1 3310
refl 99
law 4323
subst 4322 99 17 621 4324
subst 3762 17 99 4325 3768
= 4319 1
* 1 235
+ 3594 579
+ 4328 4329
+ 61 4330
* 4310 99
* 4311 3310
= 1 4333
= 4333 1
+ 5 235
* 4336 2394
+ 17 290
* 4338 4252
= 4339 1
+ 61 3594
+ 4328 579
+ 4341 4342
* 5 17
+ 4344 1039
+ 656 911
+ 4345 4346
= 4347 1
+ 3594 4342
+ 61 4349
+ 1039 4346
+ 4344 4351
+ 4344 1
= 4352 4353
+ 656 1
+ 1039 4355
+ 1039 1
+ 656 4357
= 4356 4358
+ 579 8
+ 579 1
+ 5 4361
= 4360 4362
all 4363
spec 34 3594 621
spec 4364 4328 4365
spec 4359 579 4366
refl 4350
law 4368
subst 4354 4349 4330 4367 4369
+ 4345 1
+ 4344 4357
= 4371 4372
* 17 98
+ 4374 5
+ 4375 1
+ 4374 8
= 4376 4377
all 4378
spec 23 61 621
spec 4379 3594 4380
spec 4373 4342 4381
subst 4348 4350 4331 4370 4382
* 5 2394
* 235 2394
+ 4384 4385
* 17 4252
* 290 4252
+ 4387 4388
= 4389 1
+ 4341 4385
+ 4345 4388
= 4392 4371
= 4388 1
* 235 1
+ 4395 4289
* 290 5
+ 4397 4295
= 4398 1
+ 4328 4289
+ 656 4295
= 4401 4355
* 290 1
* 1 290
= 4403 4404
spec 63 235 621
spec 4405 98 4406
refl 4400
law 4408
subst 4402 4289 579 4407 4409
+ 1 4295
= 4398 4411
spec 4405 1 4406
refl 4396
law 4414
subst 4412 4395 4328 4413 4415
subst 4399 4400 4342 4410 4416
* 290 8
+ 4397 4403
= 4418 4419
* 295 8
* 295 5
* 295 1
+ 4422 4423
= 4421 4424
all 4425
spec 71 235 621
spec 4426 1 4427
spec 4420 98 4428
subst 4394 4396 4342 4417 4429
refl 4391
law 4431
subst 4393 4385 4342 4430 4432
+ 1 4388
= 4389 4434
= 4387 1
+ 56 3594
+ 66 1039
+ 1 1039
= 4438 4439
= 67 763
spec 63 5 621
spec 4441 1 4442
refl 4437
law 4444
subst 4440 56 61 4443 4445
* 98 8
* 98 1
+ 134 4448
= 4447 4449
all 4450
spec 71 5 621
spec 4451 1 4452
spec 69 98 4453
subst 4436 4437 4341 4446 4454
refl 4386
law 4456
subst 4435 4384 4341 4455 4457
subst 4390 4391 4343 4433 4458
* 4338 1
+ 67 4403
= 4460 4461
* 121 1
+ 4448 56
= 4463 4464
all 4465
spec 77 5 621
spec 4466 235 4467
spec 4462 2394 4468
subst 4340 4386 4343 4459 4469
subst 4340 4343 4331 4383 4470
* 4336 99
* 4338 3310
= 4473 4460
refl 4472
law 4475
subst 4474 99 2394 3785 4476
* 1 3310
= 4333 4478
+ 290 1
+ 1 290
= 4480 4481
spec 15 235 621
spec 4482 5 4483
refl 4332
law 4485
subst 4479 4310 4336 4484 4486
subst 4335 4472 4337 4477 4487
subst 4335 4337 4331 4471 4488
subst 4334 4332 4331 4489 4486
+ 4328 3594
+ 61 4491
+ 579 4492
+ 656 1039
+ 4344 4494
+ 911 4495
= 4496 1
+ 579 4491
+ 61 4498
+ 911 4494
+ 4344 4500
= 4501 4353
= 4500 1
+ 579 3594
+ 4328 4504
+ 911 1039
+ 656 4506
= 4507 4355
+ 911 1
+ 1 911
= 4509 4510
spec 15 579 621
spec 4511 3594 4512
refl 4505
law 4514
subst 4508 4504 4329 4513 4515
+ 911 4355
+ 656 4509
= 4517 4518
+ 946 8
+ 946 1
+ 5 4521
= 4520 4522
all 4523
spec 34 579 621
spec 4524 4328 4525
spec 4519 3594 4526
subst 4503 4505 4330 4516 4527
refl 4499
law 4529
subst 4502 4498 4330 4528 4530
+ 911 4353
+ 4344 4509
= 4532 4533
spec 4524 61 4525
spec 4534 4491 4535
subst 4497 4499 4331 4531 4536
* 4310 1
+ 3594 4538
+ 579 4539
+ 911 4318
= 4541 4509
= 4318 1
+ 61 4328
+ 3594 4544
+ 4344 656
+ 1039 4546
= 4547 1
+ 3594 4328
+ 61 4549
+ 1039 656
+ 4344 4551
= 4552 4353
= 4357 4439
spec 15 3594 621
spec 4554 4328 4555
refl 4550
law 4557
subst 4553 4549 4491 4556 4558
+ 1039 4353
= 4560 4372
spec 4364 61 4365
spec 4561 4328 4562
subst 4548 4550 4492 4559 4563
= 4318 4357
= 4317 1
* 4336 1
* 4338 5
= 4568 1
+ 56 4395
+ 66 4397
= 4571 1
+ 61 4395
+ 4344 4397
= 4574 4353
refl 4573
law 4576
subst 4575 4395 4328 4413 4577
+ 1 4397
= 4571 4579
refl 4570
law 4581
subst 4580 56 61 4443 4582
subst 4572 4573 4544 4578 4583
spec 4462 1 4468
subst 4569 4570 4544 4584 4585
= 4317 61
refl 4538
law 4588
subst 4587 4310 4336 4484 4589
subst 4566 4567 4544 4586 4590
refl 4539
law 4592
subst 4565 4538 4544 4591 4593
subst 4543 4545 4492 4564 4594
refl 4540
law 4596
subst 4542 4539 4492 4595 4597
+ 1 4318
= 4319 4599
+ 4289 4539
refl 4601
law 4602
subst 4600 4289 579 4407 4603
subst 4327 4540 4493 4598 4604
subst 4327 4493 4331 4537 4605
subst 4327 4331 4332 4490 4606
subst 4321 99 17 4326 4607
subst 4309 4310 113 4316 4608
mp 4304 4305 4609
intro 4610
mp 4300 621 4611
intro 4612
gen 4613
mp 102 621 4614
intro 4615
dne 4616
mp 4294 621 4617
intro 4618
gen 4619
mp 117 621 4620
intro 4621
dne 4622
intro 4623
intro 4624
gen 4625
gen 4626
gen 4627
gen 4628
mp 144 4288 4629
intro 4630
+ 235 98
+ 4632 1
= 4633 119
imp 4634 80
all 4635
imp 4636 80
+ 290 113
+ 4638 1
= 4639 4632
imp 4640 80
all 4641
imp 4642 80
+ 4632 8
= 4644 119
spec 4641 8 621
+ 4638 18
= 4647 2394
+ 4311 1
= 4647 4649
= 4647 1
+ 98 235
+ 5 4652
+ 1 4653
+ 4310 99
+ 4311 3310
= 1 4656
= 4656 1
+ 4336 2394
+ 4338 4252
= 4660 1
+ 1 4652
+ 5 4662
spec 32 4652 4227
+ 235 2394
+ 5 4665
+ 290 4252
+ 17 4667
= 4668 25
= 4667 1
+ 1 4632
+ 5 4638
= 4672 8
spec 4482 98 4483
refl 4671
law 4675
subst 4673 4632 4652 4674 4676
+ 290 8
+ 5 4480
= 4678 4679
+ 295 8
+ 295 1
+ 5 4682
= 4681 4683
all 4684
spec 34 235 621
spec 4685 1 4686
spec 4680 98 4687
subst 4670 4671 4662 4677 4688
refl 4666
law 4690
subst 4669 4665 4662 4689 4691
+ 4338 1
+ 17 4480
= 4693 4694
spec 4238 235 4239
spec 4695 2394 4696
subst 4661 4666 4663 4692 4697
subst 4661 4663 4654 4664 4698
+ 4336 99
+ 4338 3310
= 4701 4693
refl 4700
law 4703
subst 4702 99 2394 3785 4704
+ 1 3310
= 4656 4706
refl 4655
law 4708
subst 4707 4310 4336 4484 4709
subst 4658 4700 4659 4705 4710
subst 4658 4659 4654 4699 4711
subst 4657 4655 4654 4712 4709
+ 4652 13
+ 113 290
+ 5 17
+ 4715 4716
= 4717 1
+ 1 4336
+ 98 4719
+ 5 4338
+ 113 4721
= 4722 1
+ 98 4336
+ 1 4724
+ 113 4338
+ 5 4726
= 4727 8
+ 113 25
= 4729 4235
spec 3796 5 3797
spec 4730 235 4731
refl 4725
law 4733
subst 4728 4724 4653 4732 4734
+ 113 8
= 4736 4262
spec 3796 1 3797
spec 4737 4336 4738
subst 4723 4725 4654 4735 4739
+ 235 13
+ 98 4741
+ 290 4716
+ 113 4743
= 4744 114
= 4743 1
+ 1 4310
+ 5 4311
= 4748 8
refl 4747
law 4750
subst 4749 4310 4336 4484 4751
spec 4680 5 4687
subst 4746 4747 4719 4752 4753
refl 4742
law 4755
subst 4745 4741 4719 4754 4756
+ 4715 1
+ 113 4480
= 4758 4759
+ 4310 1
= 4761 3792
all 4762
spec 23 98 621
spec 4763 235 4764
spec 4760 13 4765
subst 4718 4742 4720 4757 4766
subst 4718 4720 4654 4740 4767
+ 4652 8
+ 4715 18
= 4770 4758
refl 4769
law 4772
subst 4771 8 13 4044 4773
+ 1 18
= 4647 4775
refl 4644
law 4777
subst 4776 4632 4652 4674 4778
subst 4651 4769 4714 4774 4779
subst 4651 4714 4654 4768 4780
subst 4651 4654 4655 4713 4781
subst 4650 99 17 4326 4782
subst 4648 4310 113 4316 4783
mp 4645 4646 4784
intro 4785
mp 4643 621 4786
intro 4787
gen 4788
mp 102 621 4789
intro 4790
dne 4791
mp 4637 621 4792
intro 4793
gen 4794
mp 117 621 4795
intro 4796
dne 4797
intro 4798
intro 4799
gen 4800
gen 4801
gen 4802
gen 4803
mp 131 4631 4804
intro 4805
= 3793 98
imp 4807 80
all 4808
imp 4809 80
= 4736 17
spec 4808 8 621
+ 235 18
= 4813 1
= 4813 13
= 1 113
= 1 4208
refl 3310
law 4818
subst 4817 3310 98 621 4819
refl 98
law 4821
subst 4816 98 3310 4820 4822
+ 1 4252
+ 4208 5
= 1 4825
= 4825 1
+ 17 235
+ 4828 5
= 4829 1
+ 5 2393
spec 32 113 4227
+ 17 4310
= 4833 25
= 3793 2398
spec 15 113 621
spec 4835 1 4836
refl 4262
law 4838
subst 4834 114 2393 4837 4839
+ 4828 1
+ 17 3793
= 4841 4842
spec 4238 113 4239
spec 4843 1 4844
subst 4830 4262 4831 4840 4845
subst 4830 4831 4824 4832 4846
= 4825 13
spec 4835 5 4836
refl 3311
law 4850
subst 4848 3310 4252 4849 4851
subst 4827 4261 4824 4847 4852
subst 4826 3311 4824 4853 4851
+ 113 13
+ 235 4716
= 4856 1
+ 5 4208
= 4858 8
refl 4706
law 4860
subst 4859 3310 4252 4849 4861
all 4680
spec 34 113 621
spec 4863 1 4864
spec 3795 5 4865
subst 4857 4706 4824 4862 4866
= 4813 3793
refl 4736
law 4869
subst 4868 8 13 4044 4870
subst 4814 4855 4824 4867 4871
subst 4814 4824 3311 4854 4872
subst 4815 3310 98 4823 4873
subst 4814 99 17 4326 4874
mp 4811 4812 4875
intro 4876
mp 4810 621 4877
intro 4878
gen 4879
mp 102 621 4880
intro 4881
dne 4882
mp 3319 621 4883
intro 4884
gen 4885
mp 102 621 4886
intro 4887
dne 4888
intro 4889
intro 4890
gen 4891
gen 4892
gen 4893
mp 112 4806 4894
intro 4895
= 3372 1
spec 92 0 621
= 3374 1
subst 4899 5 1 621 3378
mp 4897 4898 4900
intro 4901
intro 4902
gen 4903
gen 4904
mp 97 4896 4905
intro 4906
spec 86 1 621
spec 3 1 621
mp 3 4908 4909
intro 4910
gen 4911
mp 89 4907 4912
intro 4913
= 3430 1
spec 81 0 621
mp 4915 4916 3434
intro 4917
gen 4918
mp 84 4914 4919
intro 4920
+ 98 17
* 4922 5
= 4923 1
* 1 18
* 5 4922
= 4926 1
+ 763 61
+ 3594 4344
= 4929 1
+ 67 61
+ 134 4344
+ 134 1
= 4932 4933
spec 63 1 621
spec 62 5 4935
refl 4931
law 4937
subst 4934 61 56 4936 4938
+ 1 4344
= 4929 4940
spec 62 17 4935
refl 4928
law 4943
subst 4941 763 67 4942 4944
subst 4930 4931 74 4939 4945
* 5 99
+ 3594 56
= 4947 4948
spec 71 1 621
spec 70 17 4950
spec 4949 5 4951
subst 4927 4928 74 4946 4952
* 4922 1
* 1 4922
= 4954 4955
spec 63 18 621
spec 4956 1 4957
subst 4924 4925 74 4953 4958
gen 4959
gen 4960
gen 4961
mp 78 4921 4962
intro 4963
* 17 4014
* 17 171
+ 66 4966
= 4965 4967
imp 69 4968
all 4969
* 5 3430
* 5 0
+ 56 4972
= 4971 4973
ind 69
* 17 3372
= 4976 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4980 4981
* 17 0
= 1 4983
mul0 5
law 4985
refl 4972
law 4987
subst 4984 4972 0 4986 4988
refl 4979
law 4990
subst 4982 0 4972 4989 4991
= 1 4980
add0 56
law 4994
subst 4993 4979 56 4995 4991
subst 4978 4979 4973 4992 4996
= 4976 67
refl 4971
law 4999
subst 4998 3430 1 3434 5000
subst 4977 56 4973 4997 5001
mp 4974 4975 5002
* 98 4028
= 5004 1
* 17 9
s 18
* 98 5007
= 5008 1
+ 65 17
* 98 18
+ 5011 98
= 5012 1
+ 68 17
* 98 17
+ 5015 134
+ 5016 98
= 5017 1
+ 67 17
+ 66 5019
+ 134 98
+ 5015 5021
+ 5015 1
= 5022 5023
* 98 6
= 1 5025
mulS 17 1
law 5027
refl 4966
law 5029
subst 5026 4966 5019 5028 5030
refl 5020
law 5032
subst 5024 5019 4966 5031 5033
+ 5016 1
+ 5015 4933
= 5035 5036
* 113 98
+ 5038 5
+ 5039 1
+ 5038 8
= 5040 5041
all 5042
spec 23 66 621
spec 5043 67 5044
spec 5037 17 5045
subst 5018 5020 4967 5034 5046
= 5012 2394
refl 5010
law 5049
subst 5048 65 68 621 5050
subst 5013 5014 4967 5047 5051
mulS 17 8
law 5053
subst 5009 5010 4967 5052 5054
= 5004 4448
addS 5 1
law 5057
refl 4965
law 5059
subst 5056 4014 9 5058 5060
subst 5005 5006 4967 5055 5061
intro 5062
gen 5063
mp 4970 5003 5064
gen 5065
gen 5066
mp 72 4964 5067
intro 5068
* 5 171
= 5070 2989
imp 62 5071
all 5072
* 1 0
= 5074 48
ind 62
= 4972 1
* 0 5
= 1 5078
spec 49 1 621
refl 48
law 5081
subst 5079 48 0 5080 5082
mul0 1
law 5084
subst 5077 0 48 5083 5085
mp 5075 5076 5086
* 17 6
= 5088 1
+ 56 5
+ 66 17
= 5091 1
+ 61 5
* 6 17
= 1 5094
spec 59 1 621
spec 58 5 5096
refl 2989
law 5098
subst 5095 2989 5093 5097 5099
= 5091 42
refl 5090
law 5102
subst 5101 56 61 621 5103
subst 5092 5093 2989 5100 5104
mulS 5 1
law 5106
subst 5089 5090 2989 5105 5107
intro 5108
gen 5109
mp 5073 5087 5110
gen 5111
mp 64 5069 5112
intro 5113
* 6 171
+ 5070 171
= 5115 5116
imp 58 5117
all 5118
+ 5074 0
= 3115 5120
ind 58
= 3119 1
= 0 1
+ 4972 0
= 1 5125
add0 5074
law 5127
refl 5120
law 5129
subst 5126 5120 5074 5128 5130
= 1 4972
refl 5074
law 5133
subst 5132 5074 0 5085 5134
subst 5124 5074 5120 5131 5135
subst 5123 0 5120 5136 3123
mp 5121 5122 5137
* 154 6
= 5139 1
* 154 5
+ 5141 154
= 5142 1
+ 57 6
+ 66 5
+ 5145 154
= 5146 1
+ 57 5
s 5148
+ 5145 17
s 5150
= 5151 1
+ 5090 1
s 5153
+ 5091 5
s 5155
= 5156 1
+ 5090 171
+ 5091 6
= 5159 4016
= 1 5088
refl 5070
law 5162
subst 5161 5070 5090 5107 5163
refl 5158
law 5165
subst 5160 5090 5070 5164 5166
= 1 5159
addS 5090 1
law 5169
subst 5168 5158 5154 5170 5166
subst 5157 5158 5116 5167 5171
= 5151 171
+ 5145 1
+ 4981 5
= 5174 5175
+ 5015 5
+ 5177 1
+ 5023 5
= 5178 5179
all 5180
spec 29 56 621
spec 5181 1 5182
spec 5176 5 5183
refl 5149
law 5185
subst 5173 5148 5153 5184 5186
subst 5152 5154 5116 5172 5187
addS 57 5
law 5189
subst 5147 5149 5116 5188 5190
= 5142 4020
subst 5192 55 57 621 3260
subst 5143 5144 5116 5191 5193
mulS 6 1
law 5195
subst 5140 3258 5116 5194 5196
intro 5197
gen 5198
mp 5119 5138 5199
gen 5200
mp 60 5114 5201
intro 5202
* 51 171
= 5204 171
imp 53 5205
all 5206
* 51 0
= 5208 0
ind 53
mul0 51
law 5211
mp 5209 5210 5212
* 51 6
= 5214 1
+ 52 51
+ 201 51
= 5217 1
+ 52 0
s 5219
+ 201 0
s 5221
= 5222 1
s 52
= 202 171
refl 5224
law 5226
subst 5225 52 1 621 5227
= 5222 171
add0 52
law 5230
refl 5220
law 5232
subst 5229 5219 52 5231 5233
subst 5223 5224 171 5228 5234
addS 52 0
law 5236
subst 5218 5220 171 5235 5237
mulS 51 1
law 5239
subst 5215 5216 171 5238 5240
intro 5241
gen 5242
mp 5207 5213 5243
mp 54 5203 5244
intro 5245
* 0 171
= 5247 0
imp 49 5248
all 5249
* 0 0
= 5251 0
ind 49
mul0 0
law 5254
mp 5252 5253 5255
* 0 6
= 5257 1
+ 48 0
+ 5078 0
= 5260 1
add0 48
law 5262
subst 5261 48 0 621 5263
mulS 0 1
law 5265
subst 5258 5259 0 5264 5266
intro 5267
gen 5268
mp 5250 5256 5269
mp 50 5246 5270
intro 5271
= 99 25
imp 5273 2390
= 114 8
= 113 5
imp 5275 5276
all 5277
spec 40 17 621
spec 5278 5 5279
spec 5274 1 5280
= 121 1
= 4107 1
spec 14 5 3424
subst 5283 13 8 5284 621
subst 5282 42 8 5285 4150
mp 36 5281 5286
intro 5287
gen 5288
gen 5289
gen 5290
mp 47 5272 5291
intro 5292
+ 17 171
= 5294 4014
imp 5295 37
imp 38 5296
all 5297
= 3372 3430
imp 5299 90
ind 38
subst 4899 3430 1 3434 621
subst 1595 3372 1 5302 4035
intro 5303
mp 5300 5301 5304
= 4102 9
inj 25 8
law 5307
+ 98 6
= 5309 1
subst 5310 4014 9 5058 621
= 1 5309
addS 17 1
law 5313
refl 5294
law 5315
subst 5312 5294 4102 5314 5316
subst 4105 5294 9 5311 5317
mp 5306 5308 5318
mp 36 621 5319
intro 5320
intro 5321
gen 5322
mp 5298 5305 5323
gen 5324
gen 5325
mp 41 5293 5326
intro 5327
+ 98 18
= 5329 1
+ 4922 5
= 5331 1
+ 4716 1
+ 17 98
+ 5334 1
+ 17 99
= 5335 5336
spec 4238 17 4239
spec 5337 1 5338
= 5331 13
spec 4118 5 4119
refl 19
law 5342
subst 5340 18 4716 5341 5343
subst 5332 5333 31 5339 5344
= 1 5331
+ 4922 1
+ 98 25
= 5347 5348
= 3311 4736
all 5350
spec 23 17 621
spec 5351 5 5352
spec 5349 1 5353
subst 5346 19 20 5354 5343
subst 5330 19 31 5345 5355
gen 5356
gen 5357
gen 5358
mp 35 5328 5359
intro 5360
+ 17 13
+ 121 17
= 1 5363
spec 5351 1 5352
spec 4237 5 5365
refl 26
law 5367
subst 5364 26 5362 5366 5368
= 5329 99
refl 20
law 5371
subst 5370 8 13 4044 5372
subst 5330 5362 26 5369 5373
subst 5332 20 26 5374 5354
gen 5375
gen 5376
gen 5377
mp 30 5361 5378
intro 5379
+ 18 171
+ 17 4014
= 5381 5382
imp 21 5383
all 5384
+ 8 0
+ 5 3430
= 5386 5387
ind 21
+ 18 0
= 5390 1
= 18 25
= 1 3372
refl 3430
law 5394
subst 5393 3430 1 3434 5395
refl 8
law 5397
subst 5392 1 3430 5396 5398
add0 8
law 5400
subst 5391 8 5387 5399 5401
mp 5388 5389 5402
+ 4922 6
= 5404 1
s 19
s 5331
= 5407 1
s 20
s 5329
= 5410 1
+ 17 9
+ 98 5007
= 5413 99
= 1 4028
subst 5415 4014 9 5058 4075
refl 5412
law 5417
subst 5414 9 4014 5416 5418
= 1 5413
addS 17 8
law 5421
subst 5420 5412 5409 5422 5418
subst 5411 5412 5382 5419 5423
= 5407 171
refl 5406
law 5426
subst 5425 19 20 621 5427
subst 5408 5409 5382 5424 5428
addS 18 1
law 5430
subst 5405 5406 5382 5429 5431
intro 5432
gen 5433
mp 5385 5403 5434
gen 5435
gen 5436
mp 24 5380 5437
intro 5438
+ 171 5
= 4014 5440
imp 14 5441
all 5442
= 3430 2
ind 14
+ 0 5
= 1 5446
refl 2
law 5448
subst 5447 2 1 4909 5449
subst 4897 1 2 5450 3434
mp 5444 5445 5451
= 5007 1
s 13
+ 6 17
= 1 5455
spec 11 1 621
spec 10 5 5457
refl 5440
law 5459
subst 5456 5440 5454 5458 5460
= 5007 171
refl 9
law 5463
subst 5462 8 13 621 5464
subst 5453 5454 5440 5461 5465
subst 4029 9 5440 5466 5058
intro 5467
gen 5468
mp 5443 5452 5469
gen 5470
mp 16 5439 5471
intro 5472
+ 6 171
s 4014
= 5474 5475
imp 10 5476
all 5477
+ 171 0
= 5479 3431
ind 10
+ 6 0
= 5482 1
subst 3978 1 3430 5396 4003
add0 171
law 5485
subst 5483 171 3431 5484 5486
mp 5480 5481 5487
+ 154 6
= 5489 1
s 7
s 4030
= 5492 1
s 9
s 5007
= 5495 171
refl 5494
law 5497
subst 5496 9 4014 5416 5498
= 5492 171
refl 5491
law 5501
subst 5500 7 9 621 5502
subst 5493 5494 5475 5499 5503
addS 6 1
law 5505
subst 5490 5491 5475 5504 5506
intro 5507
gen 5508
mp 5478 5488 5509
gen 5510
mp 12 5473 5511
intro 5512
+ 0 171
= 5514 171
imp 3 5515
all 5516
+ 0 0
= 5518 0
ind 3
add0 0
law 5521
mp 5519 5520 5522
+ 0 6
= 5524 1
s 2
s 5446
= 5527 171
refl 5526
law 5529
subst 5528 2 1 621 5530
addS 0 1
law 5532
subst 5525 5526 171 5531 5533
intro 5534
gen 5535
mp 5517 5523 5536
mp 4 5513 5537"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))) :=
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
