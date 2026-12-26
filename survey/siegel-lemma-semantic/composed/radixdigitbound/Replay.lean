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
all 161"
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
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
all 137
all 138
* 86 120
s 140
= 7 141
imp 142 77
all 143
imp 144 77
* 141 1
+ 146 5
v n4
= 147 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
* 1 141
+ 156 5
= 148 157
imp 158 77
all 159
imp 160 77
imp 161 77
imp 145 162
imp 163 77
imp 155 164
all 165
all 166
all 167
all 168
imp 164 77
all 170
imp 171 77
all 172
all 173
all 174
* 39 17
s 176
= 114 177
imp 178 77
all 179
imp 180 77
* 1 177
+ 182 0
= 120 183
imp 184 77
all 185
imp 186 77
imp 187 77
imp 181 188
imp 189 77
v n6
s 191
* 192 17
s 193
= 7 194
imp 195 77
all 196
imp 197 77
* 1 194
+ 199 5
= 120 200
imp 201 77
all 202
imp 203 77
imp 204 77
imp 198 205
imp 206 77
s 148
+ 208 1
v n10
= 209 210
imp 211 77
all 212
imp 213 77
+ 121 1
v n8
* 208 216
s 217
= 215 218
imp 219 77
all 220
imp 221 77
v n9
* 1 218
+ 224 120
= 223 225
imp 226 77
all 227
imp 228 77
imp 229 77
imp 222 230
imp 231 77
* 208 191
s 233
= 87 234
imp 235 77
all 236
imp 237 77
v n7
* 1 234
+ 240 17
= 239 241
imp 242 77
all 243
imp 244 77
imp 245 77
imp 238 246
imp 247 77
s 208
* 249 191
s 250
= 7 251
imp 252 77
all 253
imp 254 77
* 1 251
+ 256 5
= 239 257
imp 258 77
all 259
imp 260 77
imp 261 77
imp 255 262
imp 263 77
v n11
= 215 265
imp 266 77
all 267
imp 268 77
* 210 5
+ 270 17
= 1 271
imp 272 77
imp 269 273
imp 274 77
imp 264 275
imp 248 276
imp 232 277
imp 214 278
all 279
all 280
all 281
all 282
imp 283 77
imp 207 284
imp 285 77
imp 286 77
imp 190 287
imp 288 77
= 87 216
imp 290 77
all 291
imp 292 77
* 86 191
s 294
= 7 295
imp 296 77
all 297
imp 298 77
* 1 295
+ 300 5
= 239 301
imp 302 77
all 303
imp 304 77
imp 305 77
imp 299 306
imp 307 77
= 7 223
imp 309 77
all 310
imp 311 77
imp 308 312
imp 293 313
all 314
all 315
imp 289 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
hyp
intro 325
v n5
* 121 327
s 328
= 7 329
imp 330 77
all 331
imp 332 77
* 1 329
+ 334 5
= 191 335
imp 336 77
all 337
imp 338 77
imp 339 77
imp 333 340
imp 341 77
imp 342 77
all 343
imp 308 77
all 345
imp 346 77
= 216 157
imp 348 77
all 349
imp 350 77
imp 351 77
imp 145 352
imp 353 77
imp 354 77
all 355
imp 356 77
all 357
spec 174 148 325
spec 358 120 359
spec 347 5 360
= 87 210
imp 362 77
all 363
imp 364 77
imp 264 77
all 366
* 86 239
s 368
= 7 369
imp 370 77
all 371
imp 372 77
* 1 369
+ 374 5
= 216 375
imp 376 77
all 377
imp 378 77
imp 379 77
imp 373 380
imp 381 77
imp 382 77
all 383
imp 384 77
= 223 157
imp 386 77
all 387
imp 388 77
imp 389 77
imp 145 390
imp 391 77
imp 392 77
all 393
imp 394 77
all 395
spec 174 327 325
spec 396 148 397
spec 385 86 398
s 327
+ 400 1
= 401 265
imp 402 77
all 403
imp 404 77
* 400 223
s 406
= 209 407
imp 408 77
all 409
imp 410 77
* 1 407
+ 412 148
= 210 413
imp 414 77
all 415
imp 416 77
imp 417 77
imp 411 418
imp 419 77
* 400 239
s 421
= 215 422
imp 423 77
all 424
imp 425 77
* 1 422
+ 427 120
= 216 428
imp 429 77
all 430
imp 431 77
imp 432 77
imp 426 433
imp 434 77
s 400
* 436 239
s 437
= 7 438
imp 439 77
all 440
imp 441 77
* 1 438
+ 443 5
= 216 444
imp 445 77
all 446
imp 447 77
imp 448 77
imp 442 449
imp 450 77
v n12
= 209 452
imp 453 77
all 454
imp 455 77
* 265 17
+ 457 120
= 1 458
imp 459 77
imp 456 460
imp 461 77
imp 451 462
imp 435 463
imp 420 464
imp 405 465
+ 192 1
= 467 452
imp 468 77
all 469
imp 470 77
* 192 210
s 472
= 401 473
imp 474 77
all 475
imp 476 77
* 1 473
+ 478 327
= 265 479
imp 480 77
all 481
imp 482 77
imp 483 77
imp 477 484
imp 485 77
* 192 216
s 487
= 87 488
imp 489 77
all 490
imp 491 77
* 1 488
+ 493 17
= 223 494
imp 495 77
all 496
imp 497 77
imp 498 77
imp 492 499
imp 500 77
s 192
* 502 216
s 503
= 7 504
imp 505 77
all 506
imp 507 77
* 1 504
+ 509 5
= 223 510
imp 511 77
all 512
imp 513 77
imp 514 77
imp 508 515
imp 516 77
v n13
= 401 518
imp 519 77
all 520
imp 521 77
* 452 5
+ 523 148
= 1 524
imp 525 77
imp 522 526
imp 527 77
imp 517 528
imp 501 529
imp 486 530
imp 471 531
all 532
s 239
+ 534 1
= 535 518
imp 536 77
all 537
imp 538 77
* 534 265
s 540
= 215 541
imp 542 77
all 543
imp 544 77
* 1 541
+ 546 120
= 452 547
imp 548 77
all 549
imp 550 77
imp 551 77
imp 545 552
imp 553 77
* 534 223
s 555
= 87 556
imp 557 77
all 558
imp 559 77
* 1 556
+ 561 17
= 210 562
imp 563 77
all 564
imp 565 77
imp 566 77
imp 560 567
imp 568 77
s 534
* 570 223
s 571
= 7 572
imp 573 77
all 574
imp 575 77
* 1 572
+ 577 5
= 210 578
imp 579 77
all 580
imp 581 77
imp 582 77
imp 576 583
imp 584 77
v n14
= 215 586
imp 587 77
all 588
imp 589 77
* 518 5
+ 591 17
= 1 592
imp 593 77
imp 590 594
imp 595 77
imp 585 596
imp 569 597
imp 554 598
imp 539 599
all 600
all 601
= 209 586
imp 603 77
all 604
imp 605 77
* 208 452
s 607
= 215 608
imp 609 77
all 610
imp 611 77
* 1 608
+ 613 120
= 518 614
imp 615 77
all 616
imp 617 77
imp 618 77
imp 612 619
imp 620 77
* 208 210
s 622
= 87 623
imp 624 77
all 625
imp 626 77
* 1 623
+ 628 17
= 265 629
imp 630 77
all 631
imp 632 77
imp 633 77
imp 627 634
imp 635 77
* 249 210
s 637
= 7 638
imp 639 77
all 640
imp 641 77
* 1 638
+ 643 5
= 265 644
imp 645 77
all 646
imp 647 77
imp 648 77
imp 642 649
imp 650 77
v n15
= 215 652
imp 653 77
all 654
imp 655 77
* 586 5
+ 657 17
= 1 658
imp 659 77
imp 656 660
imp 661 77
imp 651 662
imp 636 663
imp 621 664
imp 606 665
all 666
all 667
all 668
spec 669 120 325
spec 602 17 670
spec 533 5 671
spec 466 1 672
mp 214 673 325
mp 232 674 325
mp 248 675 325
mp 264 676 325
mp 269 325 325
intro 678
intro 679
mp 274 677 680
intro 681
dne 682
mp 269 325 683
intro 684
gen 685
mp 367 399 686
intro 687
dne 688
mp 365 325 689
intro 690
gen 691
mp 344 361 692
intro 693
dne 694
intro 695
intro 696
gen 697
gen 698
intro 699
mp 283 325 325
intro 701
intro 702
mp 285 325 703
intro 704
dne 705
mp 283 700 706
intro 707
mp 207 325 325
intro 709
intro 710
mp 285 325 711
intro 712
dne 713
mp 207 708 714
intro 715
mp 286 325 325
intro 717
intro 718
mp 288 325 719
intro 720
dne 721
mp 286 716 722
intro 723
mp 190 325 325
intro 725
intro 726
mp 288 325 727
intro 728
dne 729
mp 190 724 730
intro 731
mp 289 732 325
intro 733
gen 734
gen 735
gen 736
gen 737
gen 738
gen 739
gen 740
mp 324 326 741
intro 742
imp 155 77
all 744
* 121 148
s 746
= 7 747
imp 748 77
all 749
imp 750 77
* 747 1
+ 752 5
= 753 17
imp 754 77
all 755
imp 756 77
imp 757 77
imp 751 758
imp 759 77
imp 760 77
all 761
imp 762 77
* 97 5
spec 138 764 325
spec 763 17 765
* 1 747
+ 767 5
= 327 768
imp 769 77
all 770
imp 771 77
imp 772 77
imp 751 773
imp 774 77
imp 775 77
all 776
imp 777 77
spec 776 1 325
= 753 327
imp 780 77
all 781
imp 782 77
imp 783 77
imp 751 784
imp 785 77
imp 786 775
* 86 327
s 788
= 7 789
imp 790 77
all 791
imp 792 77
* 789 1
+ 794 5
= 795 191
imp 796 77
all 797
imp 798 77
imp 799 77
imp 793 800
imp 801 77
* 1 789
+ 803 5
= 191 804
imp 805 77
all 806
imp 807 77
imp 808 77
imp 793 809
imp 810 77
imp 802 811
all 812
= 147 239
imp 814 77
all 815
imp 816 77
imp 817 77
imp 145 818
imp 819 77
= 239 157
imp 821 77
all 822
imp 823 77
imp 824 77
imp 145 825
imp 826 77
imp 820 827
all 828
all 829
spec 168 120 325
spec 830 17 831
spec 813 5 832
spec 787 1 833
mp 155 834 325
mp 164 779 835
intro 836
mp 778 325 837
intro 838
gen 839
mp 745 766 840
intro 841
dne 842
gen 843
gen 844
gen 845
mp 175 743 846
intro 847
mp 145 325 325
intro 849
intro 850
mp 154 325 851
intro 852
dne 853
mp 145 325 854
mp 152 325 325
intro 856
intro 857
mp 154 325 858
intro 859
dne 860
+ 767 17
= 327 862
imp 863 77
all 864
imp 865 77
spec 864 1 325
= 327 1
* 747 5
+ 869 17
+ 1 17
= 870 871
= 752 767
spec 54 141 325
spec 873 1 874
refl 147
law 876
subst 872 146 156 875 877
= 1 870
subst 879 147 148 325 877
subst 868 147 157 878 880
mp 158 867 881
intro 882
mp 866 325 883
intro 884
gen 885
mp 151 861 886
intro 887
dne 888
mp 161 855 889
intro 890
intro 891
gen 892
gen 893
gen 894
gen 895
mp 169 848 896
intro 897
= 127 86
imp 899 77
all 900
imp 901 77
imp 902 77
imp 125 903
imp 904 77
imp 905 77
all 906
imp 907 77
imp 137 908
all 909
= 7 86
imp 911 77
all 912
imp 913 77
* 86 1
+ 915 5
= 916 0
imp 917 77
all 918
imp 919 77
imp 920 77
imp 914 921
imp 922 77
imp 923 77
all 924
imp 925 77
ind 137
+ 46 0
= 928 0
imp 929 77
all 930
imp 931 77
imp 932 77
imp 118 933
imp 934 77
spec 924 0 325
spec 118 1 325
mp 118 325 937
* 97 0
+ 939 0
= 940 0
spec 930 0 325
* 6 0
+ 943 0
= 944 1
mul0 97
law 946
add0 939
law 948
subst 945 939 0 947 949
mp 941 942 950
intro 951
mp 932 938 952
intro 953
mp 935 936 954
intro 955
mp 926 927 956
= 7 208
imp 958 77
all 959
imp 960 77
* 208 1
+ 962 5
= 963 121
imp 964 77
all 965
imp 966 77
imp 967 77
imp 961 968
imp 969 77
imp 970 77
all 971
imp 972 77
mp 131 325 325
intro 974
intro 975
mp 133 325 976
intro 977
dne 978
= 7 400
imp 980 77
all 981
imp 982 77
* 400 1
+ 984 5
= 985 208
imp 986 77
all 987
imp 988 77
imp 989 77
imp 983 990
imp 991 77
imp 992 77
all 993
imp 994 77
= 6 121
imp 996 77
s 86
+ 998 1
= 999 208
imp 1000 77
all 1001
imp 1002 77
+ 962 86
= 1004 121
imp 1005 77
all 1006
imp 1007 77
imp 1008 77
imp 1003 1009
imp 1010 77
spec 993 6 325
= 87 208
imp 1013 77
all 1014
imp 1015 77
= 215 5
imp 1017 77
all 1018
imp 1019 77
= 86 1
imp 1021 77
s 121
+ 1023 1
= 1024 5
imp 1025 77
all 1026
imp 1027 77
imp 1022 1028
imp 1020 1029
spec 112 6 325
spec 1030 121 1031
mp 1016 1032 325
mp 997 1033 325
mp 1003 325 1034
+ 126 6
= 1036 86
spec 1006 1 325
* 208 5
+ 1039 86
= 1040 1
s 127
+ 1039 17
s 1043
= 1044 97
refl 1042
law 1046
subst 1045 127 17 325 1047
addS 126 5
law 1049
subst 1041 1042 86 1048 1050
mp 1037 1038 1051
intro 1052
mp 1008 1035 1053
intro 1054
mp 1011 1012 1055
intro 1056
mp 995 325 1057
intro 1058
= 114 208
imp 1060 77
all 1061
imp 1062 77
+ 962 0
= 1064 121
imp 1065 77
all 1066
imp 1067 77
imp 1068 77
imp 1063 1069
imp 1070 77
spec 993 0 325
spec 118 120 325
mp 1063 325 1073
* 121 97
+ 1075 0
= 1076 86
spec 1066 97 325
* 208 6
+ 1079 0
= 1080 1
+ 126 121
+ 1039 208
= 1083 1
+ 52 1
+ 52 86
= 1085 1086
= 1 208
= 1 86
refl 6
law 1090
subst 1089 6 121 325 1091
refl 121
law 1093
subst 1088 121 6 1092 1094
+ 46 6
refl 1096
law 1097
subst 1087 6 121 1095 1098
subst 1084 1036 86 1051 1099
mulS 121 1
law 1101
add0 1075
law 1103
subst 1081 1075 1082 1102 1104
subst 1081 1082 86 1100 1105
mp 1077 1078 1106
intro 1107
mp 1068 1074 1108
intro 1109
mp 1071 1072 1110
intro 1111
mp 995 325 1112
intro 1113
mp 997 1059 1114
intro 1115
dne 1116
mp 995 325 1117
intro 1118
gen 1119
mp 130 979 1120
intro 1121
dne 1122
intro 1123
mp 125 325 325
intro 1125
intro 1126
mp 133 325 1127
intro 1128
dne 1129
mp 125 1124 1130
mp 973 325 1131
intro 1132
gen 1133
mp 136 325 1134
intro 1135
dne 1136
intro 1137
gen 1138
mp 910 957 1139
gen 1140
mp 139 898 1141
intro 1142
imp 80 118
spec 93 0 325
spec 1144 1 1145
spec 80 1 325
mp 80 1146 1147
gen 1148
mp 119 1143 1149
intro 1150
= 215 17
imp 1152 77
all 1153
imp 1154 77
spec 102 1 325
mp 96 1156 325
= 209 120
imp 1158 77
all 1159
imp 1160 77
spec 1159 1 325
+ 208 5
= 1163 1
+ 120 5
= 1 120
+ 148 17
= 1 1167
refl 1165
law 1169
subst 1168 1165 17 325 1170
refl 17
law 1172
subst 1166 17 1165 1171 1173
+ 148 1
= 1163 1175
= 1 17
refl 5
law 1178
subst 1177 5 97 325 1179
+ 1 120
+ 39 1181
+ 120 97
+ 148 6
= 1 1184
= 1184 1
+ 120 114
+ 39 5
+ 148 1188
= 1189 1
+ 120 1
+ 39 1191
+ 148 5
+ 39 1193
= 1194 114
+ 1 148
= 1175 1196
spec 15 120 325
spec 1197 1 1198
refl 1192
law 1200
subst 1195 1191 1181 1199 1201
+ 148 114
+ 39 1175
= 1203 1204
+ 327 8
+ 327 1
+ 5 1207
= 1206 1208
all 1209
spec 34 120 325
spec 1210 39 1211
spec 1205 1 1212
subst 1190 1192 1182 1202 1213
= 1184 1175
= 6 1
+ 1 39
spec 15 1 325
spec 14 39 1218
+ 5 39
= 1 1220
= 1220 1
+ 1 0
s 1223
+ 5 0
s 1225
= 1226 97
add0 1
law 1228
refl 1224
law 1230
subst 1227 1223 1 1229 1231
addS 1 0
law 1233
subst 1222 1224 97 1232 1234
refl 1217
law 1236
subst 1221 1217 97 1235 1237
subst 1216 1217 114 1219 1238
refl 1183
law 1240
subst 1215 97 114 1239 1241
subst 1186 1187 1182 1214 1242
subst 1185 1183 1182 1243 1241
+ 39 120
+ 1245 1
+ 39 148
+ 1247 5
= 1248 1
+ 1247 1
= 1250 1204
+ 1188 1
+ 39 8
= 1252 1253
all 1254
spec 23 39 325
spec 1255 120 1256
spec 1251 1 1257
subst 1249 1192 1182 1202 1258
= 1163 13
= 208 1
+ 120 39
spec 1197 39 1198
+ 148 39
= 1 1264
= 1264 1
+ 120 0
s 1267
+ 148 0
s 1269
= 1270 97
add0 120
law 1272
refl 1268
law 1274
subst 1271 1267 120 1273 1275
addS 120 0
law 1277
subst 1266 1268 121 1276 1278
refl 1262
law 1280
subst 1265 1262 121 1279 1281
subst 1261 1262 1245 1263 1282
refl 215
law 1284
subst 1260 121 1245 1283 1285
subst 1164 1246 1182 1259 1286
subst 1164 1182 1183 1244 1287
subst 1176 97 5 1180 1288
subst 1164 1165 17 1174 1289
mp 1152 1162 1290
intro 1291
mp 1161 325 1292
intro 1293
gen 1294
mp 100 1157 1295
intro 1296
dne 1297
mp 1155 325 1298
intro 1299
= 17 5
= 120 1
= 120 1191
= 1 5
refl 1
law 1305
subst 1304 1 0 325 1306
= 1 1267
+ 17 0
add0 17
law 1310
refl 1309
law 1312
subst 1308 1309 17 1311 1313
subst 1303 0 1 1307 1314
subst 1302 25 5 325 1315
mp 1301 325 1316
intro 1317
dne 1318
mp 1155 325 1319
intro 1320
mp 96 1300 1321
intro 1322
dne 1323
mp 1155 325 1324
intro 1325
gen 1326
mp 84 325 1327
intro 1328
dne 1329
intro 1330
intro 1331
gen 1332
gen 1333
mp 113 1151 1334
intro 1335
= 97 0
imp 1337 77
= 6 97
imp 1339 77
all 1340
imp 1341 77
imp 1338 1342
imp 102 1343
all 1344
= 0 0
imp 1346 77
= 0 97
imp 1348 77
all 1349
imp 1350 77
imp 1347 1351
ind 102
refl 0
law 1354
mp 1346 325 1355
intro 1356
dne 1357
intro 1358
mp 1352 1353 1359
= 97 97
spec 1340 1 325
refl 97
law 1363
mp 1361 1362 1364
intro 1365
intro 1366
intro 1367
gen 1368
mp 1345 1360 1369
mp 103 1336 1370
intro 1371
= 215 86
imp 1373 77
all 1374
imp 1375 77
spec 1374 1 325
+ 121 5
= 1378 97
= 1 1165
refl 25
law 1381
subst 1380 25 5 325 1382
subst 1177 5 25 1383 1179
= 1378 1
+ 39 871
s 25
s 1165
= 1 1388
= 1388 1
+ 871 39
+ 5 120
+ 1392 39
= 1393 1
+ 39 17
+ 1 1395
+ 5 114
= 1397 1253
spec 34 1 325
spec 33 39 1399
spec 1398 17 1400
+ 17 39
+ 1 1402
+ 5 1262
= 1404 8
= 1191 1181
spec 15 17 325
spec 1406 39 1407
refl 1403
law 1409
subst 1405 1402 1395 1408 1410
+ 1392 1
+ 5 1191
= 1412 1413
spec 23 1 325
spec 22 17 1415
spec 1414 39 1416
subst 1394 1403 1396 1411 1417
subst 1394 1396 1386 1401 1418
s 871
= 1 1393
+ 871 0
s 1422
+ 1392 0
s 1424
= 1425 97
add0 871
law 1427
refl 1423
law 1429
subst 1426 1422 871 1428 1430
addS 871 0
law 1432
subst 1394 1423 1420 1431 1433
refl 1391
law 1435
subst 1421 1391 1420 1434 1436
= 1388 97
spec 1406 1 1407
refl 1387
law 1440
subst 1438 25 871 1439 1441
subst 1390 1420 1391 1437 1442
subst 1390 1391 1386 1419 1443
subst 1389 1387 1386 1444 1441
+ 1395 1
+ 1245 5
= 1447 1
+ 39 25
+ 39 1165
= 1450 114
refl 1449
law 1452
subst 1451 25 871 1439 1453
= 1246 1192
spec 1255 17 1256
spec 1455 1 1456
subst 1448 1449 1386 1454 1457
= 1378 13
= 121 1
= 1 1262
= 1262 1
s 1309
= 1268 97
refl 1463
law 1465
subst 1464 1309 17 1311 1466
addS 17 0
law 1468
subst 1462 1463 86 1467 1469
refl 1402
law 1471
subst 1461 1402 86 1470 1472
subst 1460 1402 1395 1408 1473
refl 87
law 1475
subst 1459 86 1395 1474 1476
subst 1385 1446 1386 1458 1477
subst 1385 1386 1387 1445 1478
subst 1379 25 5 1384 1479
mp 88 1377 1480
intro 1481
mp 1376 325 1482
intro 1483
gen 1484
mp 84 325 1485
intro 1486
dne 1487
intro 1488
gen 1489
gen 1490
mp 94 1372 1491
intro 1492
spec 78 1 325
spec 3 1 325
mp 3 1494 1495
intro 1496
gen 1497
mp 81 1493 1498
intro 1499
* 57 97
* 5 97
* 17 1502
= 1501 1503
imp 72 1504
all 1505
* 47 0
* 1 0
* 5 1508
= 1507 1509
ind 72
* 57 0
= 1512 1
= 0 1
* 5 0
* 17 0
= 1516 58
= 1 1515
mul0 1
law 1519
refl 1508
law 1521
subst 1518 1508 0 1520 1522
refl 1515
law 1524
subst 1517 0 1508 1523 1525
= 1 1516
mul0 5
law 1528
subst 1527 1515 0 1529 1525
subst 1514 1515 1509 1526 1530
mul0 47
law 1532
subst 1513 0 1509 1531 1533
mp 1510 1511 1534
* 120 17
* 1536 6
= 1537 1
+ 70 57
* 1536 5
+ 1540 1536
= 1541 1
+ 71 57
* 120 57
+ 1544 1536
= 1545 1
+ 47 5
* 17 1547
+ 57 17
* 120 1549
* 120 1
= 1550 1551
* 17 6
= 1 1553
mulS 5 1
law 1555
refl 1502
law 1557
subst 1554 1502 1547 1556 1558
refl 1548
law 1560
subst 1552 1547 1502 1559 1561
= 1 1550
+ 57 1
* 120 1564
+ 1544 1551
= 1565 1566
* 148 8
* 148 5
* 148 1
+ 1569 1570
= 1568 1571
all 1572
spec 62 17 325
spec 1573 47 1574
spec 1567 5 1575
subst 1563 1548 1543 1576 1561
subst 1546 1548 1503 1562 1577
+ 1 1536
= 1541 1579
refl 1539
law 1581
subst 1580 70 71 325 1582
subst 1542 1543 1503 1578 1583
mulS 57 1
law 1585
subst 1538 1539 1503 1584 1586
intro 1587
gen 1588
mp 1506 1535 1589
gen 1590
gen 1591
mp 75 1500 1592
intro 1593
+ 120 17
* 1595 5
= 1596 1
* 1 18
* 5 1595
= 1599 1
* 1 17
+ 1601 52
* 5 120
* 5 17
+ 1603 1604
= 1605 1
+ 58 52
* 120 5
+ 1608 1604
+ 1608 1
= 1609 1610
spec 54 1 325
spec 53 5 1612
refl 1607
law 1614
subst 1611 52 47 1613 1615
+ 1 1604
= 1605 1617
spec 53 17 1612
refl 1602
law 1620
subst 1618 1601 58 1619 1621
subst 1606 1607 65 1616 1622
* 5 1191
+ 1603 47
= 1624 1625
spec 62 1 325
spec 61 17 1627
spec 1626 5 1628
subst 1600 1602 65 1623 1629
* 1595 1
* 1 1595
= 1631 1632
spec 54 18 325
spec 1633 1 1634
subst 1597 1598 65 1630 1635
gen 1636
gen 1637
gen 1638
mp 69 1594 1639
intro 1640
+ 5 97
* 17 1642
* 17 97
+ 57 1644
= 1643 1645
imp 60 1646
all 1647
* 5 1223
+ 47 1515
= 1649 1650
ind 60
* 17 1225
= 1653 1
= 57 1
+ 47 0
+ 57 0
= 1657 1564
refl 1656
law 1659
subst 1658 0 1515 1530 1660
= 1 1657
add0 47
law 1663
subst 1662 1656 47 1664 1660
subst 1655 1656 1650 1661 1665
= 1653 58
refl 1649
law 1668
subst 1667 1223 1 1229 1669
subst 1654 47 1650 1666 1670
mp 1651 1652 1671
+ 17 6
* 120 1673
= 1674 1
* 17 9
s 18
* 120 1677
= 1678 1
+ 56 17
* 120 18
+ 1681 120
= 1682 1
+ 59 17
+ 1536 1608
+ 1685 120
= 1686 1
+ 58 17
+ 57 1688
+ 1608 120
+ 1536 1690
+ 1536 1
= 1691 1692
* 120 6
= 1 1694
mulS 17 1
law 1696
refl 1644
law 1698
subst 1695 1644 1688 1697 1699
refl 1689
law 1701
subst 1693 1688 1644 1700 1702
+ 1685 1
+ 1536 1610
= 1704 1705
* 148 120
+ 1707 5
+ 1708 1
+ 1707 8
= 1709 1710
all 1711
spec 23 57 325
spec 1712 58 1713
spec 1706 17 1714
subst 1687 1689 1645 1703 1715
= 1682 1181
refl 1680
law 1718
subst 1717 56 59 325 1719
subst 1683 1684 1645 1716 1720
mulS 17 8
law 1722
subst 1679 1680 1645 1721 1723
= 1674 1551
addS 5 1
law 1726
refl 1643
law 1728
subst 1725 1642 9 1727 1729
subst 1675 1676 1645 1724 1730
intro 1731
gen 1732
mp 1648 1672 1733
gen 1734
gen 1735
mp 63 1641 1736
intro 1737
= 1502 764
imp 53 1739
all 1740
= 1508 36
ind 53
= 1515 1
* 0 5
= 1 1745
spec 37 1 325
refl 36
law 1748
subst 1746 36 0 1747 1749
subst 1744 0 36 1750 1520
mp 1742 1743 1751
= 1553 1
= 1549 1
+ 52 5
* 6 17
= 1 1756
spec 50 1 325
spec 49 5 1758
refl 764
law 1760
subst 1757 764 1755 1759 1761
= 1549 871
refl 1547
law 1764
subst 1763 47 52 325 1765
subst 1754 1755 764 1762 1766
subst 1753 1547 764 1767 1556
intro 1768
gen 1769
mp 1741 1752 1770
gen 1771
mp 55 1738 1772
intro 1773
* 6 97
+ 1502 97
= 1775 1776
imp 49 1777
all 1778
+ 1508 0
= 939 1780
ind 49
= 943 1
+ 1515 0
= 1 1784
add0 1508
law 1786
refl 1780
law 1788
subst 1785 1780 1508 1787 1789
subst 1514 1508 1780 1790 1523
subst 1783 0 1780 1791 947
mp 1781 1782 1792
* 86 6
= 1794 1
* 86 5
+ 1796 86
= 1797 1
+ 48 6
+ 57 5
+ 1800 86
= 1801 1
+ 48 5
s 1803
+ 1800 17
s 1805
= 1806 1
+ 1547 1
s 1808
+ 1549 5
s 1810
= 1811 1
+ 1547 97
+ 1549 6
+ 1 6
= 1814 1815
refl 1813
law 1817
subst 1816 1547 1502 1559 1818
= 1 1814
addS 1547 1
law 1821
subst 1820 1813 1809 1822 1818
subst 1812 1813 1776 1819 1823
= 1806 97
+ 1800 1
+ 1564 5
= 1826 1827
+ 1536 5
+ 1829 1
+ 1692 5
= 1830 1831
all 1832
spec 29 47 325
spec 1833 1 1834
spec 1828 5 1835
refl 1804
law 1837
subst 1825 1803 1808 1836 1838
subst 1807 1809 1776 1824 1839
addS 48 5
law 1841
subst 1802 1804 1776 1840 1842
+ 1 86
= 1797 1844
subst 1845 46 48 325 1098
subst 1798 1799 1776 1843 1846
mulS 6 1
law 1848
subst 1795 1096 1776 1847 1849
intro 1850
gen 1851
mp 1779 1793 1852
gen 1853
mp 51 1774 1854
intro 1855
* 39 97
= 1857 97
imp 44 1858
all 1859
* 39 0
= 1861 0
ind 44
mul0 39
law 1864
mp 1862 1863 1865
* 39 6
= 1867 1
+ 43 39
* 39 5
+ 1870 39
= 1871 1
+ 43 0
s 1873
+ 1870 0
s 1875
= 1876 1
s 43
s 1870
= 1879 97
refl 1878
law 1881
subst 1880 43 1 325 1882
= 1876 97
add0 43
law 1885
refl 1874
law 1887
subst 1884 1873 43 1886 1888
subst 1877 1878 97 1883 1889
addS 43 0
law 1891
subst 1872 1874 97 1890 1892
mulS 39 1
law 1894
subst 1868 1869 97 1893 1895
intro 1896
gen 1897
mp 1860 1866 1898
mp 45 1856 1899
intro 1900
* 5 39
= 1902 1
+ 1508 1
+ 1515 5
= 1905 1
= 1905 13
refl 1904
law 1908
subst 1907 1508 0 1520 1909
subst 1906 2 1 1495 1910
mulS 1 0
law 1912
subst 1903 1904 1 1911 1913
gen 1914
mp 42 1901 1915
intro 1916
* 0 97
= 1918 0
imp 37 1919
all 1920
* 0 0
= 1922 0
ind 37
mul0 0
law 1925
mp 1923 1924 1926
* 0 6
= 1928 1
+ 36 0
+ 1745 0
= 1931 1
add0 36
law 1933
subst 1932 36 0 325 1934
mulS 0 1
law 1936
subst 1929 1930 0 1935 1937
intro 1938
gen 1939
mp 1921 1927 1940
mp 38 1917 1941
intro 1942
+ 120 18
= 1944 1
+ 1595 5
= 1946 1
+ 5 17
+ 1948 1
+ 17 120
+ 1950 1
+ 17 1191
= 1951 1952
+ 1165 1
+ 120 8
= 1954 1955
all 1956
spec 23 5 325
spec 1957 17 1958
spec 1953 1 1959
= 1946 13
spec 1406 5 1407
refl 19
law 1963
subst 1961 18 1948 1962 1964
subst 1947 1949 31 1960 1965
= 1 1946
+ 1595 1
+ 120 25
= 1968 1969
+ 1193 1
+ 148 8
= 1971 1972
all 1973
spec 23 17 325
spec 1974 5 1975
spec 1970 1 1976
subst 1967 19 20 1977 1964
subst 1945 19 31 1966 1978
gen 1979
gen 1980
gen 1981
mp 35 1943 1982
intro 1983
+ 17 13
+ 1165 17
= 1 1986
spec 1974 1 1975
spec 1956 5 1988
refl 26
law 1990
subst 1987 26 1985 1989 1991
= 1944 1191
= 25 871
spec 15 5 325
spec 1994 1 1995
refl 20
law 1997
subst 1993 8 13 1996 1998
subst 1945 1985 26 1992 1999
subst 1947 20 26 2000 1977
gen 2001
gen 2002
gen 2003
mp 30 1984 2004
intro 2005
+ 18 97
+ 17 1642
= 2007 2008
imp 21 2009
all 2010
+ 8 0
+ 5 1223
= 2012 2013
ind 21
+ 18 0
= 2016 1
= 18 25
= 1 1225
refl 1223
law 2020
subst 2019 1223 1 1229 2021
refl 8
law 2023
subst 2018 1 1223 2022 2024
add0 8
law 2026
subst 2017 8 2013 2025 2027
mp 2014 2015 2028
+ 1595 6
= 2030 1
s 19
s 1946
= 2033 1
s 20
s 1944
= 2036 1
+ 17 9
+ 120 1677
= 2039 1191
= 1 1673
refl 1642
law 2042
subst 2041 1642 9 1727 2043
refl 2038
law 2045
subst 2040 9 1642 2044 2046
= 1 2039
addS 17 8
law 2049
subst 2048 2038 2035 2050 2046
subst 2037 2038 2008 2047 2051
= 2033 97
refl 2032
law 2054
subst 2053 19 20 325 2055
subst 2034 2035 2008 2052 2056
addS 18 1
law 2058
subst 2031 2032 2008 2057 2059
intro 2060
gen 2061
mp 2011 2029 2062
gen 2063
gen 2064
mp 24 2006 2065
intro 2066
+ 97 5
= 1642 2068
imp 14 2069
all 2070
= 1223 2
ind 14
= 1225 1
+ 0 5
= 1 2075
refl 2
law 2077
subst 2076 2 1 1495 2078
subst 2074 1 2 2079 1229
mp 2072 2073 2080
= 1673 1
= 1677 1
s 13
+ 6 17
= 1 2085
spec 11 1 325
spec 10 5 2087
refl 2068
law 2089
subst 2086 2068 2084 2088 2090
= 1677 97
refl 9
law 2093
subst 2092 8 13 325 2094
subst 2083 2084 2068 2091 2095
subst 2082 9 2068 2096 1727
intro 2097
gen 2098
mp 2071 2081 2099
gen 2100
mp 16 2067 2101
intro 2102
+ 6 97
s 1642
= 2104 2105
imp 10 2106
all 2107
+ 97 0
= 2109 1224
ind 10
+ 6 0
= 2112 1
subst 1339 1 1223 2022 1364
add0 97
law 2115
subst 2113 97 1224 2114 2116
mp 2110 2111 2117
+ 86 6
= 2119 1
s 7
+ 86 5
s 2122
= 2123 1
s 9
s 1677
= 2126 97
refl 2125
law 2128
subst 2127 9 1642 2044 2129
= 2123 97
refl 2121
law 2132
subst 2131 7 9 325 2133
subst 2124 2125 2105 2130 2134
addS 6 1
law 2136
subst 2120 2121 2105 2135 2137
intro 2138
gen 2139
mp 2108 2118 2140
gen 2141
mp 12 2103 2142
intro 2143
+ 0 97
= 2145 97
imp 3 2146
all 2147
+ 0 0
= 2149 0
ind 3
add0 0
law 2152
mp 2150 2151 2153
+ 0 6
= 2155 1
s 2
s 2075
= 2158 97
refl 2157
law 2160
subst 2159 2 1 325 2161
addS 0 1
law 2163
subst 2156 2157 97 2162 2164
intro 2165
gen 2166
mp 2148 2154 2167
mp 4 2144 2168"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))))))))))) :=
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
