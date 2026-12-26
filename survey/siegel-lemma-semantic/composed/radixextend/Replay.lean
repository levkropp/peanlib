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
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
s 40
* 101 4
s 102
= 3 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 0
= 91 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 5 2
v n12
= 117 118
imp 119 10
all 120
imp 121 10
v n10
* 5 123
s 124
= 3 125
imp 126 10
all 127
imp 128 10
v n11
* 2 125
+ 131 0
= 130 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 129 137
imp 138 10
* 5 40
s 140
= 25 141
imp 142 10
all 143
imp 144 10
v n9
* 2 141
+ 147 14
= 146 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 145 153
imp 154 10
s 5
* 156 40
s 157
= 32 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 6
= 146 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
v n13
= 3 172
imp 173 10
all 174
imp 175 10
* 118 6
+ 177 14
= 2 178
imp 179 10
imp 176 180
imp 181 10
imp 171 182
imp 155 183
imp 139 184
imp 122 185
all 186
all 187
all 188
all 189
imp 190 10
imp 116 191
imp 192 10
imp 193 10
imp 100 194
imp 195 10
* 101 26
s 197
= 25 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 14
= 33 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
= 25 146
imp 212 10
all 213
imp 214 10
* 40 14
+ 216 6
= 2 217
* 83 6
s 219
= 84 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 82
= 14 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
s 123
s 234
* 235 6
s 236
= 3 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 0
= 14 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
v n14
s 251
= 117 252
imp 253 10
all 254
imp 255 10
* 5 118
s 257
= 3 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 0
= 172 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
* 5 91
s 272
= 25 273
imp 274 10
all 275
imp 276 10
* 2 273
+ 278 14
= 26 279
imp 280 10
all 281
imp 282 10
imp 283 10
imp 277 284
imp 285 10
* 156 91
s 287
= 32 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 6
= 26 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
v n15
= 3 302
imp 303 10
all 304
imp 305 10
* 251 6
+ 307 14
= 2 308
imp 309 10
imp 306 310
imp 311 10
imp 301 312
imp 286 313
imp 271 314
imp 256 315
all 316
all 317
all 318
all 319
imp 320 10
imp 250 321
imp 322 10
imp 323 10
imp 233 324
imp 325 10
imp 326 10
all 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 218 332
imp 215 333
imp 211 334
imp 196 335
all 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
imp 81 345"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
+ 117 1
= 141 18
imp 142 76
all 143
imp 144 76
imp 145 99
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 76
all 153
imp 154 76
imp 90 155
all 156
all 157
= 7 5
imp 159 76
all 160
imp 161 76
imp 162 76
all 163
= 1 0
imp 165 76
s 1
= 5 167
imp 168 76
all 169
imp 170 76
imp 166 171
all 172
imp 90 76
= 8 17
imp 175 76
all 176
imp 177 76
imp 174 178
all 179
all 180
imp 86 76
= 151 5
imp 183 76
all 184
imp 185 76
imp 182 186
imp 90 187
all 188
all 189
imp 178 86
imp 90 191
all 192
all 193
s 94
+ 195 1
s 109
* 197 5
s 198
= 196 199
imp 200 76
all 201
imp 202 76
* 1 199
+ 204 94
= 17 205
imp 206 76
all 207
imp 208 76
imp 209 76
imp 203 210
imp 211 76
v n6
= 151 213
imp 214 76
all 215
imp 216 76
v n7
* 150 218
s 219
= 7 220
imp 221 76
all 222
imp 223 76
v n8
* 1 220
+ 226 5
= 225 227
imp 228 76
all 229
imp 230 76
imp 231 76
imp 224 232
imp 233 76
* 150 94
s 235
= 7 236
imp 237 76
all 238
imp 239 76
* 1 236
+ 241 5
= 109 242
imp 243 76
all 244
imp 245 76
imp 246 76
imp 240 247
imp 248 76
imp 234 249
imp 217 250
all 251
all 252
imp 253 76
imp 212 254
imp 255 76
imp 256 76
all 257
imp 258 76
imp 259 76
all 260
imp 261 76
all 262
all 263
all 264
all 265
imp 266 262
all 267
all 268
all 269
all 270
s 0
+ 272 1
= 273 6
imp 274 76
all 275
imp 276 76
all 277
imp 155 90
all 279
all 280
= 7 195
imp 282 76
all 283
imp 284 76
* 195 1
+ 286 5
= 287 17
imp 288 76
all 289
imp 290 76
imp 291 76
imp 285 292
imp 293 76
imp 294 76
all 295
imp 296 76
all 297
all 298
* 236 1
+ 300 5
= 301 109
imp 302 76
all 303
imp 304 76
imp 305 76
imp 240 306
imp 307 76
imp 308 249
all 309
all 310
all 311
all 312
imp 249 76
all 314
imp 315 76
all 316
all 317
all 318
= 7 17
imp 320 76
all 321
imp 322 76
imp 174 323
all 324
all 325
+ 197 1
v n5
s 328
= 327 329
imp 330 76
all 331
imp 332 76
+ 198 94
= 334 328
* 197 1
+ 336 17
= 337 328
imp 338 178
imp 335 339
imp 333 340
all 341
all 342
all 343
all 344
all 345
all 346
= 151 195
imp 348 76
all 349
imp 350 76
+ 286 17
= 352 109
imp 353 76
all 354
imp 355 76
imp 356 76
imp 351 357
imp 358 76
= 287 109
imp 360 76
all 361
imp 362 76
imp 363 76
imp 285 364
imp 365 76
imp 366 86
imp 359 367
all 368
all 369
all 370
all 371
imp 249 308
all 373
all 374
all 375
all 376
* 195 109
s 378
= 151 379
imp 380 76
all 381
imp 382 76
* 1 379
+ 384 17
= 328 385
imp 386 76
all 387
imp 388 76
imp 389 76
imp 383 390
imp 391 76
= 7 379
imp 393 76
all 394
imp 395 76
+ 384 5
= 328 397
imp 398 76
all 399
imp 400 76
imp 401 76
imp 396 402
imp 403 76
imp 404 86
imp 392 405
all 406
all 407
all 408
all 409
all 410
= 151 328
imp 412 76
all 413
imp 414 76
* 150 225
s 416
= 7 417
imp 418 76
all 419
imp 420 76
v n9
* 1 417
+ 423 5
= 422 424
imp 425 76
all 426
imp 427 76
imp 428 76
imp 421 429
imp 430 76
* 150 213
s 432
= 7 433
imp 434 76
all 435
imp 436 76
* 1 433
+ 438 5
= 218 439
imp 440 76
all 441
imp 442 76
imp 443 76
imp 437 444
imp 445 76
imp 431 446
imp 415 447
all 448
all 449
= 151 94
imp 451 76
all 452
imp 453 76
* 150 109
s 455
= 7 456
imp 457 76
all 458
imp 459 76
* 1 456
+ 461 5
= 328 462
imp 463 76
all 464
imp 465 76
imp 466 76
imp 460 467
imp 468 76
imp 469 446
imp 454 470
imp 450 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
* 272 109
s 480
= 273 481
imp 482 76
all 483
imp 484 76
* 1 481
+ 486 0
= 328 487
imp 488 76
all 489
imp 490 76
imp 491 76
imp 485 492
imp 493 76
s 225
* 495 109
s 496
= 196 497
imp 498 76
all 499
imp 500 76
* 1 497
+ 502 94
= 328 503
imp 504 76
all 505
imp 506 76
imp 507 76
imp 501 508
imp 509 76
v n12
= 327 511
imp 512 76
all 513
imp 514 76
v n10
* 197 516
s 517
= 196 518
imp 519 76
all 520
imp 521 76
v n11
* 1 518
+ 524 94
= 523 525
imp 526 76
all 527
imp 528 76
imp 529 76
imp 522 530
imp 531 76
* 197 225
s 533
= 151 534
imp 535 76
all 536
imp 537 76
* 1 534
+ 539 17
= 422 540
imp 541 76
all 542
imp 543 76
imp 544 76
imp 538 545
imp 546 76
s 197
* 548 225
s 549
= 7 550
imp 551 76
all 552
imp 553 76
* 1 550
+ 555 5
= 422 556
imp 557 76
all 558
imp 559 76
imp 560 76
imp 554 561
imp 562 76
v n13
= 196 564
imp 565 76
all 566
imp 567 76
* 511 5
+ 569 17
= 1 570
imp 571 76
imp 568 572
imp 573 76
imp 563 574
imp 547 575
imp 532 576
imp 515 577
all 578
all 579
all 580
all 581
imp 582 76
imp 510 583
imp 584 76
imp 585 76
imp 494 586
imp 587 76
* 495 213
s 589
= 151 590
imp 591 76
all 592
imp 593 76
* 1 590
+ 595 17
= 218 596
imp 597 76
all 598
imp 599 76
imp 600 76
imp 594 601
imp 602 76
= 151 422
imp 604 76
all 605
imp 606 76
* 225 17
+ 608 5
= 1 609
* 272 5
s 611
= 273 612
imp 613 76
all 614
imp 615 76
* 1 612
+ 617 0
= 17 618
imp 619 76
all 620
imp 621 76
imp 622 76
imp 616 623
imp 624 76
s 516
s 626
* 627 5
s 628
= 196 629
imp 630 76
all 631
imp 632 76
* 1 629
+ 634 94
= 17 635
imp 636 76
all 637
imp 638 76
imp 639 76
imp 633 640
imp 641 76
v n14
s 643
= 327 644
imp 645 76
all 646
imp 647 76
* 197 511
s 649
= 196 650
imp 651 76
all 652
imp 653 76
* 1 650
+ 655 94
= 564 656
imp 657 76
all 658
imp 659 76
imp 660 76
imp 654 661
imp 662 76
* 197 328
s 664
= 151 665
imp 666 76
all 667
imp 668 76
* 1 665
+ 670 17
= 213 671
imp 672 76
all 673
imp 674 76
imp 675 76
imp 669 676
imp 677 76
* 548 328
s 679
= 7 680
imp 681 76
all 682
imp 683 76
* 1 680
+ 685 5
= 213 686
imp 687 76
all 688
imp 689 76
imp 690 76
imp 684 691
imp 692 76
v n15
= 196 694
imp 695 76
all 696
imp 697 76
* 643 5
+ 699 17
= 1 700
imp 701 76
imp 698 702
imp 703 76
imp 693 704
imp 678 705
imp 663 706
imp 648 707
all 708
all 709
all 710
all 711
imp 712 76
imp 642 713
imp 714 76
imp 715 76
imp 625 716
imp 717 76
imp 718 76
all 719
imp 720 76
imp 721 76
all 722
imp 723 76
imp 610 724
imp 607 725
imp 603 726
imp 588 727
imp 266 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
* 272 328
s 739
= 273 740
imp 741 76
all 742
imp 743 76
* 1 740
+ 745 0
= 213 746
imp 747 76
all 748
imp 749 76
imp 750 76
imp 744 751
imp 752 76
s 422
* 754 328
s 755
= 327 756
imp 757 76
all 758
imp 759 76
* 1 756
+ 761 109
= 213 762
imp 763 76
all 764
imp 765 76
imp 766 76
imp 760 767
imp 768 76
= 327 564
imp 770 76
all 771
imp 772 76
* 197 523
s 774
= 196 775
imp 776 76
all 777
imp 778 76
* 1 775
+ 780 94
= 511 781
imp 782 76
all 783
imp 784 76
imp 785 76
imp 779 786
imp 787 76
* 197 422
s 789
= 151 790
imp 791 76
all 792
imp 793 76
* 1 790
+ 795 17
= 516 796
imp 797 76
all 798
imp 799 76
imp 800 76
imp 794 801
imp 802 76
* 548 422
s 804
= 7 805
imp 806 76
all 807
imp 808 76
* 1 805
+ 810 5
= 516 811
imp 812 76
all 813
imp 814 76
imp 815 76
imp 809 816
imp 817 76
= 196 643
imp 819 76
all 820
imp 821 76
* 564 5
+ 823 17
= 1 824
imp 825 76
imp 822 826
imp 827 76
imp 818 828
imp 803 829
imp 788 830
imp 773 831
all 832
all 833
all 834
all 835
imp 836 76
imp 769 837
imp 838 76
imp 839 76
imp 753 840
imp 841 76
* 754 218
s 843
= 196 844
imp 845 76
all 846
imp 847 76
* 1 844
+ 849 94
= 225 850
imp 851 76
all 852
imp 853 76
imp 854 76
imp 848 855
imp 856 76
= 196 516
imp 858 76
all 859
imp 860 76
* 422 94
+ 862 17
= 1 863
s 523
s 865
* 866 5
s 867
= 196 868
imp 869 76
all 870
imp 871 76
* 1 868
+ 873 94
= 17 874
imp 875 76
all 876
imp 877 76
imp 878 76
imp 872 879
imp 880 76
s 694
= 327 882
imp 883 76
all 884
imp 885 76
* 197 564
s 887
= 196 888
imp 889 76
all 890
imp 891 76
* 1 888
+ 893 94
= 643 894
imp 895 76
all 896
imp 897 76
imp 898 76
imp 892 899
imp 900 76
v n16
= 196 902
imp 903 76
all 904
imp 905 76
* 694 5
+ 907 17
= 1 908
imp 909 76
imp 906 910
imp 911 76
imp 693 912
imp 678 913
imp 901 914
imp 886 915
all 916
all 917
all 918
all 919
imp 920 76
imp 881 921
imp 922 76
imp 923 76
imp 625 924
imp 925 76
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
imp 864 932
imp 861 933
imp 857 934
imp 842 935
imp 266 936
* 272 213
s 938
= 273 939
imp 940 76
all 941
imp 942 76
* 1 939
+ 944 0
= 218 945
imp 946 76
all 947
imp 948 76
imp 949 76
imp 943 950
imp 951 76
+ 329 1
* 626 213
s 954
= 953 955
imp 956 76
all 957
imp 958 76
* 1 955
+ 960 328
= 218 961
imp 962 76
all 963
imp 964 76
imp 965 76
imp 959 966
imp 967 76
= 327 643
imp 969 76
all 970
imp 971 76
= 151 518
imp 973 76
all 974
imp 975 76
+ 524 17
= 523 977
imp 978 76
all 979
imp 980 76
imp 981 76
imp 976 982
imp 983 76
* 548 516
s 985
= 7 986
imp 987 76
all 988
imp 989 76
* 1 986
+ 991 5
= 523 992
imp 993 76
all 994
imp 995 76
imp 996 76
imp 990 997
imp 998 76
imp 999 704
imp 984 1000
imp 663 1001
imp 972 1002
all 1003
all 1004
all 1005
all 1006
imp 1007 76
imp 968 1008
imp 1009 76
imp 1010 76
imp 952 1011
imp 1012 76
* 626 225
s 1014
= 151 1015
imp 1016 76
all 1017
imp 1018 76
* 1 1015
+ 1020 17
= 422 1021
imp 1022 76
all 1023
imp 1024 76
imp 1025 76
imp 1019 1026
imp 1027 76
= 151 523
imp 1029 76
all 1030
imp 1031 76
* 516 109
+ 1033 5
= 1 1034
s 511
s 1036
* 1037 5
s 1038
= 196 1039
imp 1040 76
all 1041
imp 1042 76
* 1 1039
+ 1044 94
= 17 1045
imp 1046 76
all 1047
imp 1048 76
imp 1049 76
imp 1043 1050
imp 1051 76
s 902
= 327 1053
imp 1054 76
all 1055
imp 1056 76
* 197 643
s 1058
= 196 1059
imp 1060 76
all 1061
imp 1062 76
* 1 1059
+ 1064 94
= 694 1065
imp 1066 76
all 1067
imp 1068 76
imp 1069 76
imp 1063 1070
imp 1071 76
v n17
= 196 1073
imp 1074 76
all 1075
imp 1076 76
* 902 5
+ 1078 17
= 1 1079
imp 1080 76
imp 1077 1081
imp 1082 76
imp 693 1083
imp 678 1084
imp 1072 1085
imp 1057 1086
all 1087
all 1088
all 1089
all 1090
imp 1091 76
imp 1052 1092
imp 1093 76
imp 1094 76
imp 625 1095
imp 1096 76
imp 1097 76
all 1098
imp 1099 76
imp 1100 76
all 1101
imp 1102 76
imp 1035 1103
imp 1032 1104
imp 1028 1105
imp 1013 1106
imp 266 1107
all 1108
* 272 218
s 1110
= 273 1111
imp 1112 76
all 1113
imp 1114 76
* 1 1111
+ 1116 0
= 225 1117
imp 1118 76
all 1119
imp 1120 76
imp 1121 76
imp 1115 1122
imp 1123 76
* 865 218
s 1125
= 196 1126
imp 1127 76
all 1128
imp 1129 76
* 1 1126
+ 1131 94
= 225 1132
imp 1133 76
all 1134
imp 1135 76
imp 1136 76
imp 1130 1137
imp 1138 76
= 327 694
imp 1140 76
all 1141
imp 1142 76
= 151 775
imp 1144 76
all 1145
imp 1146 76
+ 780 17
= 511 1148
imp 1149 76
all 1150
imp 1151 76
imp 1152 76
imp 1147 1153
imp 1154 76
* 548 523
s 1156
= 7 1157
imp 1158 76
all 1159
imp 1160 76
* 1 1157
+ 1162 5
= 511 1163
imp 1164 76
all 1165
imp 1166 76
imp 1167 76
imp 1161 1168
imp 1169 76
imp 1170 912
imp 1155 1171
imp 901 1172
imp 1143 1173
all 1174
all 1175
all 1176
all 1177
imp 1178 76
imp 1139 1179
imp 1180 76
imp 1181 76
imp 1124 1182
imp 1183 76
* 865 422
s 1185
= 151 1186
imp 1187 76
all 1188
imp 1189 76
* 1 1186
+ 1191 17
= 516 1192
imp 1193 76
all 1194
imp 1195 76
imp 1196 76
imp 1190 1197
imp 1198 76
= 151 511
imp 1200 76
all 1201
imp 1202 76
* 523 17
+ 1204 5
= 1 1205
s 564
s 1207
* 1208 5
s 1209
= 196 1210
imp 1211 76
all 1212
imp 1213 76
* 1 1210
+ 1215 94
= 17 1216
imp 1217 76
all 1218
imp 1219 76
imp 1220 76
imp 1214 1221
imp 1222 76
s 1073
= 327 1224
imp 1225 76
all 1226
imp 1227 76
* 197 694
s 1229
= 196 1230
imp 1231 76
all 1232
imp 1233 76
* 1 1230
+ 1235 94
= 902 1236
imp 1237 76
all 1238
imp 1239 76
imp 1240 76
imp 1234 1241
imp 1242 76
v n18
= 196 1244
imp 1245 76
all 1246
imp 1247 76
* 1073 5
+ 1249 17
= 1 1250
imp 1251 76
imp 1248 1252
imp 1253 76
imp 693 1254
imp 678 1255
imp 1243 1256
imp 1228 1257
all 1258
all 1259
all 1260
all 1261
imp 1262 76
imp 1223 1263
imp 1264 76
imp 1265 76
imp 625 1266
imp 1267 76
imp 1268 76
all 1269
imp 1270 76
imp 1271 76
all 1272
imp 1273 76
imp 1206 1274
imp 1203 1275
imp 1199 1276
imp 1184 1277
imp 266 1278
all 1279
all 1280
= 422 487
imp 1282 76
all 1283
imp 1284 76
imp 1285 76
imp 485 1286
imp 1287 76
* 1036 109
s 1289
= 196 1290
imp 1291 76
all 1292
imp 1293 76
* 1 1290
+ 1295 94
= 422 1296
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
imp 1294 1301
imp 1302 76
= 327 902
imp 1304 76
all 1305
imp 1306 76
= 564 540
imp 1308 76
all 1309
imp 1310 76
imp 1311 76
imp 538 1312
imp 1313 76
= 564 556
imp 1315 76
all 1316
imp 1317 76
imp 1318 76
imp 554 1319
imp 1320 76
imp 1321 1083
imp 1314 1322
imp 1072 1323
imp 1307 1324
all 1325
all 1326
all 1327
all 1328
imp 1329 76
imp 1303 1330
imp 1331 76
imp 1332 76
imp 1288 1333
imp 1334 76
* 1036 516
s 1336
= 151 1337
imp 1338 76
all 1339
imp 1340 76
* 1 1337
+ 1342 17
= 523 1343
imp 1344 76
all 1345
imp 1346 76
imp 1347 76
imp 1341 1348
imp 1349 76
= 151 564
imp 1351 76
all 1352
imp 1353 76
* 511 17
+ 1355 5
= 1 1356
s 644
* 1358 5
s 1359
= 196 1360
imp 1361 76
all 1362
imp 1363 76
* 1 1360
+ 1365 94
= 17 1366
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
imp 1364 1371
imp 1372 76
s 1244
= 327 1374
imp 1375 76
all 1376
imp 1377 76
* 197 902
s 1379
= 196 1380
imp 1381 76
all 1382
imp 1383 76
* 1 1380
+ 1385 94
= 1073 1386
imp 1387 76
all 1388
imp 1389 76
imp 1390 76
imp 1384 1391
imp 1392 76
v n19
= 196 1394
imp 1395 76
all 1396
imp 1397 76
* 1244 5
+ 1399 17
= 1 1400
imp 1401 76
imp 1398 1402
imp 1403 76
imp 693 1404
imp 678 1405
imp 1393 1406
imp 1378 1407
all 1408
all 1409
all 1410
all 1411
imp 1412 76
imp 1373 1413
imp 1414 76
imp 1415 76
imp 625 1416
imp 1417 76
imp 1418 76
all 1419
imp 1420 76
imp 1421 76
all 1422
imp 1423 76
imp 1357 1424
imp 1354 1425
imp 1350 1426
imp 1335 1427
imp 266 1428
all 1429
all 1430
all 1431
* 1207 109
s 1433
= 196 1434
imp 1435 76
all 1436
imp 1437 76
* 1 1434
+ 1439 94
= 328 1440
imp 1441 76
all 1442
imp 1443 76
imp 1444 76
imp 1438 1445
imp 1446 76
= 327 1073
imp 1448 76
all 1449
imp 1450 76
imp 563 1254
imp 547 1452
imp 1243 1453
imp 1451 1454
all 1455
all 1456
all 1457
all 1458
imp 1459 76
imp 1447 1460
imp 1461 76
imp 1462 76
imp 494 1463
imp 1464 76
* 1207 523
s 1466
= 151 1467
imp 1468 76
all 1469
imp 1470 76
* 1 1467
+ 1472 17
= 511 1473
imp 1474 76
all 1475
imp 1476 76
imp 1477 76
imp 1471 1478
imp 1479 76
= 151 643
imp 1481 76
all 1482
imp 1483 76
* 564 17
+ 1485 5
= 1 1486
s 882
* 1488 5
s 1489
= 196 1490
imp 1491 76
all 1492
imp 1493 76
* 1 1490
+ 1495 94
= 17 1496
imp 1497 76
all 1498
imp 1499 76
imp 1500 76
imp 1494 1501
imp 1502 76
s 1394
= 327 1504
imp 1505 76
all 1506
imp 1507 76
* 197 1073
s 1509
= 196 1510
imp 1511 76
all 1512
imp 1513 76
* 1 1510
+ 1515 94
= 1244 1516
imp 1517 76
all 1518
imp 1519 76
imp 1520 76
imp 1514 1521
imp 1522 76
v n20
= 196 1524
imp 1525 76
all 1526
imp 1527 76
* 1394 5
+ 1529 17
= 1 1530
imp 1531 76
imp 1528 1532
imp 1533 76
imp 693 1534
imp 678 1535
imp 1523 1536
imp 1508 1537
all 1538
all 1539
all 1540
all 1541
imp 1542 76
imp 1503 1543
imp 1544 76
imp 1545 76
imp 625 1546
imp 1547 76
imp 1548 76
all 1549
imp 1550 76
imp 1551 76
all 1552
imp 1553 76
imp 1487 1554
imp 1484 1555
imp 1480 1556
imp 1465 1557
imp 266 1558
all 1559
all 1560
all 1561
all 1562
* 644 109
s 1564
= 196 1565
imp 1566 76
all 1567
imp 1568 76
* 1 1565
+ 1570 94
= 328 1571
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
imp 1569 1576
imp 1577 76
= 327 1244
imp 1579 76
all 1580
imp 1581 76
= 1073 525
imp 1583 76
all 1584
imp 1585 76
imp 1586 76
imp 522 1587
imp 1588 76
imp 563 1404
imp 547 1590
imp 1589 1591
imp 1582 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 76
imp 1578 1598
imp 1599 76
imp 1600 76
imp 494 1601
imp 1602 76
* 644 213
s 1604
= 151 1605
imp 1606 76
all 1607
imp 1608 76
* 1 1605
+ 1610 17
= 564 1611
imp 1612 76
all 1613
imp 1614 76
imp 1615 76
imp 1609 1616
imp 1617 76
= 151 694
imp 1619 76
all 1620
imp 1621 76
* 643 17
+ 1623 5
= 1 1624
s 1053
* 1626 5
s 1627
= 196 1628
imp 1629 76
all 1630
imp 1631 76
* 1 1628
+ 1633 94
= 17 1634
imp 1635 76
all 1636
imp 1637 76
imp 1638 76
imp 1632 1639
imp 1640 76
s 1524
= 327 1642
imp 1643 76
all 1644
imp 1645 76
= 1394 656
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
imp 654 1651
imp 1652 76
v n21
= 196 1654
imp 1655 76
all 1656
imp 1657 76
* 1524 5
+ 1659 17
= 1 1660
imp 1661 76
imp 1658 1662
imp 1663 76
imp 693 1664
imp 678 1665
imp 1653 1666
imp 1646 1667
all 1668
all 1669
all 1670
all 1671
imp 1672 76
imp 1641 1673
imp 1674 76
imp 1675 76
imp 625 1676
imp 1677 76
imp 1678 76
all 1679
imp 1680 76
imp 1681 76
all 1682
imp 1683 76
imp 1625 1684
imp 1622 1685
imp 1618 1686
imp 1603 1687
imp 266 1688
all 1689
all 1690
all 1691
all 1692
all 1693
* 882 109
s 1695
= 196 1696
imp 1697 76
all 1698
imp 1699 76
* 1 1696
+ 1701 94
= 328 1702
imp 1703 76
all 1704
imp 1705 76
imp 1706 76
imp 1700 1707
imp 1708 76
= 327 1394
imp 1710 76
all 1711
imp 1712 76
imp 563 1534
imp 547 1714
imp 532 1715
imp 1713 1716
all 1717
all 1718
all 1719
all 1720
imp 1721 76
imp 1709 1722
imp 1723 76
imp 1724 76
imp 494 1725
imp 1726 76
* 882 213
s 1728
= 151 1729
imp 1730 76
all 1731
imp 1732 76
* 1 1729
+ 1734 17
= 218 1735
imp 1736 76
all 1737
imp 1738 76
imp 1739 76
imp 1733 1740
imp 1741 76
= 151 902
imp 1743 76
all 1744
imp 1745 76
* 694 17
+ 1747 5
= 1 1748
s 1224
* 1750 5
s 1751
= 196 1752
imp 1753 76
all 1754
imp 1755 76
* 1 1752
+ 1757 94
= 17 1758
imp 1759 76
all 1760
imp 1761 76
imp 1762 76
imp 1756 1763
imp 1764 76
s 1654
= 327 1766
imp 1767 76
all 1768
imp 1769 76
v n22
= 196 1771
imp 1772 76
all 1773
imp 1774 76
* 1654 5
+ 1776 17
= 1 1777
imp 1778 76
imp 1775 1779
imp 1780 76
imp 693 1781
imp 678 1782
imp 663 1783
imp 1770 1784
all 1785
all 1786
all 1787
all 1788
imp 1789 76
imp 1765 1790
imp 1791 76
imp 1792 76
imp 625 1793
imp 1794 76
imp 1795 76
all 1796
imp 1797 76
imp 1798 76
all 1799
imp 1800 76
imp 1749 1801
imp 1746 1802
imp 1742 1803
imp 1727 1804
imp 266 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
imp 563 1664
imp 547 1813
imp 532 1814
imp 515 1815
all 1816
all 1817
all 1818
all 1819
imp 1820 76
imp 510 1821
imp 1822 76
imp 1823 76
imp 494 1824
imp 1825 76
= 151 1073
imp 1827 76
all 1828
imp 1829 76
* 902 17
+ 1831 5
= 1 1832
v n23
= 196 1834
imp 1835 76
all 1836
imp 1837 76
* 1771 5
+ 1839 17
= 1 1840
imp 1841 76
imp 1838 1842
imp 1843 76
imp 693 1844
imp 678 1845
imp 663 1846
imp 648 1847
all 1848
all 1849
all 1850
all 1851
imp 1852 76
imp 642 1853
imp 1854 76
imp 1855 76
imp 625 1856
imp 1857 76
imp 1858 76
all 1859
imp 1860 76
imp 1861 76
all 1862
imp 1863 76
imp 1833 1864
imp 1830 1865
imp 603 1866
imp 1826 1867
imp 266 1868
all 1869
all 1870
all 1871
all 1872
all 1873
all 1874
all 1875
hyp
spec 737 225 1877
spec 1876 218 1878
spec 1812 213 1879
spec 1694 328 1880
spec 1563 109 1881
spec 1432 94 1882
spec 1281 17 1883
spec 1109 5 1884
spec 937 1 1885
mp 266 1886 1877
gen 1887
gen 1888
gen 1889
gen 1890
gen 1891
gen 1892
gen 1893
gen 1894
gen 1895
intro 1896
intro 1897
= 151 1036
imp 1899 76
all 1900
imp 1901 76
imp 431 249
imp 1902 1903
all 1904
all 1905
imp 1906 76
imp 642 1907
imp 1908 76
imp 1909 76
all 1910
imp 1911 76
imp 1912 76
all 1913
= 151 1207
imp 1915 76
all 1916
imp 1917 76
* 150 422
s 1919
= 7 1920
imp 1921 76
all 1922
imp 1923 76
* 1 1920
+ 1925 5
= 516 1926
imp 1927 76
all 1928
imp 1929 76
imp 1930 76
imp 1924 1931
imp 1932 76
imp 1933 249
imp 1918 1934
all 1935
all 1936
imp 1937 76
imp 881 1938
imp 1939 76
imp 1940 76
all 1941
imp 1942 76
imp 1943 76
all 1944
imp 1945 76
imp 266 1946
* 150 516
s 1948
= 7 1949
imp 1950 76
all 1951
imp 1952 76
* 1 1949
+ 1954 5
= 523 1955
imp 1956 76
all 1957
imp 1958 76
imp 1959 76
imp 1953 1960
imp 1961 76
imp 1962 249
imp 217 1963
all 1964
all 1965
imp 1966 76
imp 212 1967
imp 1968 76
imp 1969 76
all 1970
imp 1971 76
imp 1972 76
all 1973
imp 1974 76
imp 266 1975
all 1976
s 218
= 511 227
imp 1979 76
all 1980
imp 1981 76
imp 1982 76
imp 224 1983
imp 1984 76
imp 1985 249
imp 217 1986
all 1987
all 1988
imp 1989 76
imp 212 1990
imp 1991 76
imp 1992 76
all 1993
imp 1994 76
imp 1995 76
all 1996
imp 1997 76
imp 266 1998
all 1999
all 2000
spec 270 109 1877
spec 2001 94 2002
spec 1977 1978 2003
spec 1947 1 2004
mp 266 2005 1877
= 327 868
imp 2007 76
all 2008
imp 2009 76
+ 873 109
= 17 2011
imp 2012 76
all 2013
imp 2014 76
imp 2015 76
imp 2010 2016
imp 2017 76
imp 2018 921
imp 2019 76
imp 2020 76
imp 625 2021
imp 2022 76
imp 2023 76
all 2024
imp 2025 76
imp 2026 76
all 2027
imp 2028 76
= 953 1039
imp 2030 76
all 2031
imp 2032 76
+ 1044 328
= 17 2034
imp 2035 76
all 2036
imp 2037 76
imp 2038 76
imp 2033 2039
imp 2040 76
imp 2041 1092
imp 2042 76
imp 2043 76
imp 625 2044
imp 2045 76
imp 2046 76
all 2047
imp 2048 76
imp 2049 76
all 2050
imp 2051 76
= 94 618
imp 2053 76
all 2054
imp 2055 76
imp 2056 76
imp 616 2057
imp 2058 76
= 94 2011
imp 2060 76
all 2061
imp 2062 76
imp 2063 76
imp 2010 2064
imp 2065 76
= 218 671
imp 2067 76
all 2068
imp 2069 76
imp 2070 76
imp 669 2071
imp 2072 76
= 218 686
imp 2074 76
all 2075
imp 2076 76
imp 2077 76
imp 684 2078
imp 2079 76
imp 2080 912
imp 2073 2081
imp 901 2082
imp 886 2083
all 2084
all 2085
all 2086
all 2087
imp 2088 76
imp 2066 2089
imp 2090 76
imp 2091 76
imp 2059 2092
imp 2093 76
imp 2094 76
all 2095
imp 2096 76
spec 2050 5 1877
spec 2095 1 1877
= 273 626
imp 2100 76
all 2101
imp 2102 76
= 273 865
imp 2104 76
all 2105
imp 2106 76
= 7 1111
imp 2108 76
all 2109
imp 2110 76
+ 1116 5
= 225 2112
imp 2113 76
all 2114
imp 2115 76
imp 2116 76
imp 2111 2117
imp 2118 76
* 272 17
s 2120
= 7 2121
imp 2122 76
all 2123
imp 2124 76
* 1 2121
+ 2126 5
= 94 2127
imp 2128 76
all 2129
imp 2130 76
imp 2131 76
imp 2125 2132
imp 2133 76
imp 2119 2134
imp 2107 2135
spec 1905 0 1877
spec 2136 0 2137
spec 277 422 1877
mp 2103 2138 2139
mp 952 2140 1877
mp 625 1877 2141
mp 642 1877 1877
= 94 564
imp 2144 76
= 953 694
imp 2146 76
all 2147
imp 2148 76
* 329 564
s 2150
= 327 2151
imp 2152 76
all 2153
imp 2154 76
* 1 2151
+ 2156 109
= 643 2157
imp 2158 76
all 2159
imp 2160 76
imp 2161 76
imp 2155 2162
imp 2163 76
* 329 523
s 2165
= 196 2166
imp 2167 76
all 2168
imp 2169 76
* 1 2166
+ 2171 94
= 511 2172
imp 2173 76
all 2174
imp 2175 76
imp 2176 76
imp 2170 2177
imp 2178 76
s 329
* 2180 523
s 2181
= 7 2182
imp 2183 76
all 2184
imp 2185 76
* 1 2182
+ 2187 5
= 511 2188
imp 2189 76
all 2190
imp 2191 76
imp 2192 76
imp 2186 2193
imp 2194 76
+ 1747 94
= 1 2196
imp 2197 76
imp 1307 2198
imp 2199 76
imp 2195 2200
imp 2179 2201
imp 2164 2202
imp 2149 2203
s 213
+ 2205 1
= 2206 902
imp 2207 76
all 2208
imp 2209 76
* 2205 643
s 2211
= 953 2212
imp 2213 76
all 2214
imp 2215 76
* 1 2212
+ 2217 328
= 694 2218
imp 2219 76
all 2220
imp 2221 76
imp 2222 76
imp 2216 2223
imp 2224 76
* 2205 511
s 2226
= 151 2227
imp 2228 76
all 2229
imp 2230 76
* 1 2227
+ 2232 17
= 564 2233
imp 2234 76
all 2235
imp 2236 76
imp 2237 76
imp 2231 2238
imp 2239 76
s 2205
* 2241 511
s 2242
= 7 2243
imp 2244 76
all 2245
imp 2246 76
* 1 2243
+ 2248 5
= 564 2249
imp 2250 76
all 2251
imp 2252 76
imp 2253 76
imp 2247 2254
imp 2255 76
= 953 1073
imp 2257 76
all 2258
imp 2259 76
+ 1078 109
= 1 2261
imp 2262 76
imp 2260 2263
imp 2264 76
imp 2256 2265
imp 2240 2266
imp 2225 2267
imp 2210 2268
all 2269
+ 1978 1
= 2271 1073
imp 2272 76
all 2273
imp 2274 76
* 1978 694
s 2276
= 196 2277
imp 2278 76
all 2279
imp 2280 76
* 1 2277
+ 2282 94
= 902 2283
imp 2284 76
all 2285
imp 2286 76
imp 2287 76
imp 2281 2288
imp 2289 76
* 1978 564
s 2291
= 151 2292
imp 2293 76
all 2294
imp 2295 76
* 1 2292
+ 2297 17
= 643 2298
imp 2299 76
all 2300
imp 2301 76
imp 2302 76
imp 2296 2303
imp 2304 76
s 1978
* 2306 564
s 2307
= 7 2308
imp 2309 76
all 2310
imp 2311 76
* 1 2308
+ 2313 5
= 643 2314
imp 2315 76
all 2316
imp 2317 76
imp 2318 76
imp 2312 2319
imp 2320 76
imp 2321 1254
imp 2305 2322
imp 2290 2323
imp 2275 2324
all 2325
all 2326
= 151 1059
imp 2328 76
all 2329
imp 2330 76
+ 1064 17
= 694 2332
imp 2333 76
all 2334
imp 2335 76
imp 2336 76
imp 2331 2337
imp 2338 76
* 548 643
s 2340
= 7 2341
imp 2342 76
all 2343
imp 2344 76
* 1 2341
+ 2346 5
= 694 2347
imp 2348 76
all 2349
imp 2350 76
imp 2351 76
imp 2345 2352
imp 2353 76
imp 2354 1404
imp 2339 2355
imp 1393 2356
imp 1582 2357
all 2358
all 2359
all 2360
spec 2361 94 1877
spec 2327 17 2362
spec 2270 5 2363
spec 2204 1 2364
= 110 643
imp 2366 76
all 2367
imp 2368 76
+ 328 1
= 2370 5
imp 2371 76
all 2372
imp 2373 76
= 109 1
imp 2375 76
= 953 5
imp 2377 76
all 2378
imp 2379 76
imp 2376 2380
imp 2374 2381
spec 189 94 1877
spec 2382 564 2383
= 953 6
imp 2385 76
all 2386
imp 2387 76
imp 2388 2374
spec 280 94 1877
spec 2389 564 2390
mp 648 2391 1877
mp 2369 2384 2392
mp 2145 2393 1877
mp 972 2365 2394
mp 663 2395 1877
= 151 1053
imp 2397 76
all 2398
imp 2399 76
* 150 511
s 2401
= 7 2402
imp 2403 76
all 2404
imp 2405 76
* 1 2402
+ 2407 5
= 564 2408
imp 2409 76
all 2410
imp 2411 76
imp 2412 76
imp 2406 2413
imp 2414 76
imp 2415 234
imp 2400 2416
all 2417
all 2418
= 151 1224
imp 2420 76
all 2421
imp 2422 76
* 150 564
s 2424
= 7 2425
imp 2426 76
all 2427
imp 2428 76
* 1 2425
+ 2430 5
= 643 2431
imp 2432 76
all 2433
imp 2434 76
imp 2435 76
imp 2429 2436
imp 2437 76
imp 2438 431
imp 2423 2439
all 2440
all 2441
= 953 882
imp 2443 76
all 2444
imp 2445 76
* 329 213
s 2447
= 7 2448
imp 2449 76
all 2450
imp 2451 76
* 1 2448
+ 2453 5
= 218 2454
imp 2455 76
all 2456
imp 2457 76
imp 2458 76
imp 2452 2459
imp 2460 76
= 7 2166
imp 2462 76
all 2463
imp 2464 76
+ 2171 5
= 511 2466
imp 2467 76
all 2468
imp 2469 76
imp 2470 76
imp 2465 2471
imp 2472 76
imp 2461 2473
imp 2446 2474
imp 2442 2475
= 151 1374
imp 2477 76
all 2478
imp 2479 76
* 150 643
s 2481
= 7 2482
imp 2483 76
all 2484
imp 2485 76
* 1 2482
+ 2487 5
= 694 2488
imp 2489 76
all 2490
imp 2491 76
imp 2492 76
imp 2486 2493
imp 2494 76
imp 2495 1933
imp 2480 2496
all 2497
all 2498
imp 234 2415
imp 2400 2500
imp 2499 2501
all 2502
* 150 694
s 2504
= 7 2505
imp 2506 76
all 2507
imp 2508 76
* 1 2505
+ 2510 5
= 902 2511
imp 2512 76
all 2513
imp 2514 76
imp 2515 76
imp 2509 2516
imp 2517 76
imp 2518 1962
imp 415 2519
all 2520
all 2521
imp 431 2438
imp 454 2523
imp 2522 2524
all 2525
all 2526
* 150 902
s 2528
= 7 2529
imp 2530 76
all 2531
imp 2532 76
* 1 2529
+ 2534 5
= 1073 2535
imp 2536 76
all 2537
imp 2538 76
imp 2539 76
imp 2533 2540
imp 2541 76
= 511 439
imp 2543 76
all 2544
imp 2545 76
imp 2546 76
imp 437 2547
imp 2548 76
imp 2542 2549
imp 415 2550
all 2551
all 2552
= 516 462
imp 2554 76
all 2555
imp 2556 76
imp 2557 76
imp 460 2558
imp 2559 76
imp 2560 2495
imp 454 2561
imp 2553 2562
all 2563
all 2564
all 2565
* 150 1073
s 2567
= 7 2568
imp 2569 76
all 2570
imp 2571 76
* 1 2568
+ 2573 5
= 1244 2574
imp 2575 76
all 2576
imp 2577 76
imp 2578 76
imp 2572 2579
imp 2580 76
imp 2581 446
imp 415 2582
all 2583
all 2584
imp 469 2518
imp 454 2586
imp 2585 2587
all 2588
all 2589
all 2590
all 2591
= 1394 424
imp 2593 76
all 2594
imp 2595 76
imp 2596 76
imp 421 2597
imp 2598 76
imp 2599 446
imp 415 2600
all 2601
all 2602
= 1073 439
imp 2604 76
all 2605
imp 2606 76
imp 2607 76
imp 437 2608
imp 2609 76
imp 469 2610
imp 454 2611
imp 2603 2612
all 2613
all 2614
all 2615
all 2616
all 2617
spec 478 516 1877
spec 2618 422 2619
spec 2592 328 2620
spec 2566 109 2621
spec 2527 1207 2622
spec 2503 94 2623
spec 2476 5 2624
mp 2419 2625 1877
mp 648 2626 1877
mp 678 2627 1877
mp 984 2396 2628
+ 548 1
= 2630 644
imp 2631 76
all 2632
imp 2633 76
+ 2180 1
= 2635 882
imp 2636 76
all 2637
imp 2638 76
* 2180 213
s 2640
= 7 2641
imp 2642 76
all 2643
imp 2644 76
* 1 2641
+ 2646 5
= 218 2647
imp 2648 76
all 2649
imp 2650 76
imp 2651 76
imp 2645 2652
imp 2653 76
imp 2654 2195
imp 2639 2655
imp 2442 2656
spec 2503 195 2623
spec 2657 1 2658
mp 2419 2659 1877
= 2635 6
imp 2661 76
all 2662
imp 2663 76
imp 2380 2664
spec 157 195 1877
spec 2665 564 2666
mp 972 2667 2394
mp 2634 2660 2668
mp 693 2669 1877
mp 999 2629 2670
mp 704 1877 2671
intro 2672
= 7 902
imp 2674 76
all 2675
imp 2676 76
= 1 94
+ 495 1
* 644 511
s 2680
= 2679 2681
imp 2682 76
all 2683
imp 2684 76
* 1 2681
+ 2686 225
= 564 2687
imp 2688 76
all 2689
imp 2690 76
imp 2691 76
imp 2685 2692
imp 2693 76
= 196 2681
imp 2695 76
all 2696
imp 2697 76
+ 2686 94
= 564 2699
imp 2700 76
all 2701
imp 2702 76
imp 2703 76
imp 2698 2704
imp 2705 76
* 882 564
s 2707
= 327 2708
imp 2709 76
all 2710
imp 2711 76
* 1 2708
+ 2713 109
= 643 2714
imp 2715 76
all 2716
imp 2717 76
imp 2718 76
imp 2712 2719
imp 2720 76
= 7 2708
imp 2722 76
all 2723
imp 2724 76
+ 2713 5
= 643 2726
imp 2727 76
all 2728
imp 2729 76
imp 2730 76
imp 2725 2731
imp 2732 76
= 94 1
imp 2733 2734
imp 2721 2735
* 1053 643
s 2737
= 151 2738
imp 2739 76
all 2740
imp 2741 76
* 1 2738
+ 2743 17
= 694 2744
imp 2745 76
all 2746
imp 2747 76
imp 2748 76
imp 2742 2749
imp 2750 76
= 7 2738
imp 2752 76
all 2753
imp 2754 76
+ 2743 5
= 694 2756
imp 2757 76
all 2758
imp 2759 76
imp 2760 76
imp 2755 2761
imp 2762 76
imp 2763 86
imp 2751 2764
all 2765
* 195 694
s 2767
= 151 2768
imp 2769 76
all 2770
imp 2771 76
* 1 2768
+ 2773 17
= 902 2774
imp 2775 76
all 2776
imp 2777 76
imp 2778 76
imp 2772 2779
imp 2780 76
= 7 2768
imp 2782 76
all 2783
imp 2784 76
+ 2773 5
= 902 2786
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
imp 2785 2791
imp 2792 76
imp 2793 86
imp 2781 2794
all 2795
all 2796
= 1073 385
imp 2798 76
all 2799
imp 2800 76
imp 2801 76
imp 383 2802
imp 2803 76
= 1073 397
imp 2805 76
all 2806
imp 2807 76
imp 2808 76
imp 396 2809
imp 2810 76
imp 2811 86
imp 2804 2812
all 2813
all 2814
all 2815
spec 410 511 1877
spec 2816 523 2817
spec 2797 564 2818
spec 2766 17 2819
spec 2736 218 2820
* 6 564
s 2822
= 327 2823
imp 2824 76
all 2825
imp 2826 76
* 1 2823
+ 2828 109
= 643 2829
imp 2830 76
all 2831
imp 2832 76
imp 2833 76
imp 2827 2834
imp 2835 76
subst 2836 94 564 1877 1877
mp 2706 2821 2837
mp 2694 2838 1877
refl 17
law 2840
subst 2678 17 218 2839 2841
subst 2677 218 17 2842 1877
mp 698 1877 2843
= 218 1
* 643 225
+ 2846 218
* 694 422
+ 2848 225
= 2849 1
+ 699 218
+ 1747 225
+ 1747 1
= 2852 2853
refl 2851
law 2855
subst 2854 218 17 2842 2856
* 694 1
+ 2858 225
= 2849 2859
= 1 17
+ 754 1
* 644 516
s 2863
= 2862 2864
imp 2865 76
all 2866
imp 2867 76
* 1 2864
+ 2869 422
= 523 2870
imp 2871 76
all 2872
imp 2873 76
imp 2874 76
imp 2868 2875
imp 2876 76
= 151 2864
imp 2878 76
all 2879
imp 2880 76
+ 2869 17
= 523 2882
imp 2883 76
all 2884
imp 2885 76
imp 2886 76
imp 2881 2887
imp 2888 76
* 882 523
s 2890
= 196 2891
imp 2892 76
all 2893
imp 2894 76
* 1 2891
+ 2896 94
= 511 2897
imp 2898 76
all 2899
imp 2900 76
imp 2901 76
imp 2895 2902
imp 2903 76
= 7 2891
imp 2905 76
all 2906
imp 2907 76
+ 2896 5
= 511 2909
imp 2910 76
all 2911
imp 2912 76
imp 2913 76
imp 2908 2914
imp 2915 76
= 17 1
imp 2916 2917
imp 2904 2918
* 1053 511
s 2920
= 151 2921
imp 2922 76
all 2923
imp 2924 76
* 1 2921
+ 2926 17
= 564 2927
imp 2928 76
all 2929
imp 2930 76
imp 2931 76
imp 2925 2932
imp 2933 76
= 7 2921
imp 2935 76
all 2936
imp 2937 76
+ 2926 5
= 564 2939
imp 2940 76
all 2941
imp 2942 76
imp 2943 76
imp 2938 2944
imp 2945 76
imp 2946 86
imp 2934 2947
all 2948
* 195 564
s 2950
= 151 2951
imp 2952 76
all 2953
imp 2954 76
* 1 2951
+ 2956 17
= 643 2957
imp 2958 76
all 2959
imp 2960 76
imp 2961 76
imp 2955 2962
imp 2963 76
= 7 2951
imp 2965 76
all 2966
imp 2967 76
+ 2956 5
= 643 2969
imp 2970 76
all 2971
imp 2972 76
imp 2973 76
imp 2968 2974
imp 2975 76
imp 2976 86
imp 2964 2977
all 2978
all 2979
= 694 385
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
imp 383 2985
imp 2986 76
= 694 397
imp 2988 76
all 2989
imp 2990 76
imp 2991 76
imp 396 2992
imp 2993 76
imp 2994 86
imp 2987 2995
all 2996
all 2997
all 2998
spec 410 516 1877
spec 2999 422 3000
spec 2980 564 3001
spec 2949 5 3002
spec 2919 225 3003
* 644 328
s 3005
= 151 3006
imp 3007 76
all 3008
imp 3009 76
* 1 3006
+ 3011 17
= 213 3012
imp 3013 76
all 3014
imp 3015 76
imp 3016 76
imp 3010 3017
imp 3018 76
+ 644 1
= 3020 644
imp 3021 76
all 3022
imp 3023 76
+ 882 1
= 3025 882
imp 3026 76
all 3027
imp 3028 76
= 7 1729
imp 3030 76
all 3031
imp 3032 76
+ 1734 5
= 218 3034
imp 3035 76
all 3036
imp 3037 76
imp 3038 76
imp 3033 3039
imp 3040 76
imp 3041 2916
imp 3029 3042
imp 2442 3043
spec 2503 564 2623
spec 3044 5 3045
mp 2419 3046 1877
spec 79 1207 1877
mp 3024 3047 3048
* 6 213
s 3050
= 196 3051
imp 3052 76
all 3053
imp 3054 76
* 1 3051
+ 3056 94
= 218 3057
imp 3058 76
all 3059
imp 3060 76
imp 3061 76
imp 3055 3062
imp 3063 76
subst 3064 94 564 1877 1877
mp 3019 3049 3065
mp 2889 3004 3066
mp 2877 3067 1877
refl 5
law 3069
subst 2861 5 225 3068 3070
refl 2847
law 3072
subst 2860 225 5 3071 3073
subst 2850 2851 700 2857 3074
subst 2845 2847 700 3075 1877
* 1358 328
s 3077
= 2271 3078
imp 3079 76
all 3080
imp 3081 76
* 1 3078
+ 3083 218
= 213 3084
imp 3085 76
all 3086
imp 3087 76
imp 3088 76
imp 3082 3089
imp 3090 76
= 7 3078
imp 3092 76
all 3093
imp 3094 76
+ 3083 5
= 213 3096
imp 3097 76
all 3098
imp 3099 76
imp 3100 76
imp 3095 3101
imp 3102 76
* 1488 213
s 3104
= 151 3105
imp 3106 76
all 3107
imp 3108 76
* 1 3105
+ 3110 17
= 218 3111
imp 3112 76
all 3113
imp 3114 76
imp 3115 76
imp 3109 3116
imp 3117 76
= 7 3105
imp 3119 76
all 3120
imp 3121 76
+ 3110 5
= 218 3123
imp 3124 76
all 3125
imp 3126 76
imp 3127 76
imp 3122 3128
imp 3129 76
imp 3130 86
imp 3118 3131
* 1626 218
s 3133
= 151 3134
imp 3135 76
all 3136
imp 3137 76
* 1 3134
+ 3139 17
= 225 3140
imp 3141 76
all 3142
imp 3143 76
imp 3144 76
imp 3138 3145
imp 3146 76
= 7 3134
imp 3148 76
all 3149
imp 3150 76
+ 3139 5
= 225 3152
imp 3153 76
all 3154
imp 3155 76
imp 3156 76
imp 3151 3157
imp 3158 76
imp 3159 86
imp 3147 3160
all 3161
* 195 225
s 3163
= 151 3164
imp 3165 76
all 3166
imp 3167 76
* 1 3164
+ 3169 17
= 422 3170
imp 3171 76
all 3172
imp 3173 76
imp 3174 76
imp 3168 3175
imp 3176 76
= 7 3164
imp 3178 76
all 3179
imp 3180 76
+ 3169 5
= 422 3182
imp 3183 76
all 3184
imp 3185 76
imp 3186 76
imp 3181 3187
imp 3188 76
imp 3189 86
imp 3177 3190
all 3191
all 3192
= 516 385
imp 3194 76
all 3195
imp 3196 76
imp 3197 76
imp 383 3198
imp 3199 76
= 516 397
imp 3201 76
all 3202
imp 3203 76
imp 3204 76
imp 396 3205
imp 3206 76
imp 3207 86
imp 3200 3208
all 3209
all 3210
all 3211
spec 410 328 1877
spec 3212 109 3213
spec 3193 1207 3214
spec 3162 1 3215
spec 3132 213 3216
s 6
* 3218 213
s 3219
= 151 3220
imp 3221 76
all 3222
imp 3223 76
* 1 3220
+ 3225 17
= 218 3226
imp 3227 76
all 3228
imp 3229 76
imp 3230 76
imp 3224 3231
imp 3232 76
subst 3233 94 564 1877 1877
mp 3103 3217 3234
mp 3091 3235 1877
subst 86 213 700 3076 3236
mp 701 2844 3237
intro 3238
mp 704 1877 3239
intro 3240
mp 2145 2673 3241
intro 3242
dne 3243
intro 3244
intro 3245
intro 3246
intro 3247
gen 3248
gen 3249
gen 3250
gen 3251
mp 712 2143 3252
intro 3253
mp 715 2142 3254
intro 3255
mp 718 2099 3256
intro 3257
mp 2097 2098 3258
intro 3259
intro 3260
mp 1906 1877 1877
intro 3262
intro 3263
mp 1908 1877 3264
intro 3265
dne 3266
mp 1906 3261 3267
intro 3268
intro 2143
intro 3270
mp 1908 1877 3271
intro 3272
dne 3273
mp 642 3269 3274
intro 3275
mp 1909 3276 1877
mp 2052 1877 3277
intro 3278
gen 3279
mp 1911 1877 3280
intro 3281
dne 3282
mp 2029 1877 3283
intro 3284
gen 3285
mp 1914 2006 3286
intro 3287
dne 3288
intro 3289
mp 582 1877 1877
intro 3291
intro 3292
mp 584 1877 3293
intro 3294
dne 3295
mp 582 3290 3296
intro 3297
mp 510 1877 1877
intro 3299
intro 3300
mp 584 1877 3301
intro 3302
dne 3303
mp 510 3298 3304
intro 3305
mp 585 1877 1877
intro 3307
intro 3308
mp 587 1877 3309
intro 3310
dne 3311
mp 585 3306 3312
intro 3313
mp 494 1877 1877
intro 3315
intro 3316
mp 587 1877 3317
intro 3318
dne 3319
mp 494 3314 3320
intro 3321
mp 588 3322 1877
intro 3323
intro 3324
intro 3325
intro 3326
intro 3327
gen 3328
gen 3329
gen 3330
gen 3331
gen 3332
gen 3333
gen 3334
gen 3335
gen 3336
mp 738 1898 3337
intro 3338
* 195 218
s 3340
= 7 3341
imp 3342 76
all 3343
imp 3344 76
* 1 3341
+ 3346 5
= 225 3347
imp 3348 76
all 3349
imp 3350 76
imp 3351 76
imp 3345 3352
imp 3353 76
imp 3354 76
all 3355
imp 431 76
all 3357
imp 3358 76
= 516 242
imp 3360 76
all 3361
imp 3362 76
imp 3363 76
imp 240 3364
imp 3365 76
imp 3366 76
all 3367
imp 3368 76
all 3369
spec 318 213 1877
spec 3370 328 3371
spec 3359 5 3372
= 151 3341
imp 3374 76
all 3375
imp 3376 76
+ 3346 17
= 225 3378
imp 3379 76
all 3380
imp 3381 76
imp 3382 76
imp 3377 3383
imp 3384 76
= 7 534
imp 3386 76
all 3387
imp 3388 76
+ 539 5
= 422 3390
imp 3391 76
all 3392
imp 3393 76
imp 3394 76
imp 3389 3395
imp 3396 76
* 195 328
s 3398
= 151 3399
imp 3400 76
all 3401
imp 3402 76
* 1 3399
+ 3404 17
= 213 3405
imp 3406 76
all 3407
imp 3408 76
imp 3409 76
imp 3403 3410
imp 3411 76
= 7 3399
imp 3413 76
all 3414
imp 3415 76
+ 3404 5
= 213 3417
imp 3418 76
all 3419
imp 3420 76
imp 3421 76
imp 3416 3422
imp 3423 76
* 197 213
s 3425
= 151 3426
imp 3427 76
all 3428
imp 3429 76
* 1 3426
+ 3431 17
= 218 3432
imp 3433 76
all 3434
imp 3435 76
imp 3436 76
imp 3430 3437
imp 3438 76
= 7 3426
imp 3440 76
all 3441
imp 3442 76
+ 3431 5
= 218 3444
imp 3445 76
all 3446
imp 3447 76
imp 3448 76
imp 3443 3449
imp 3450 76
imp 3451 86
imp 3439 3452
* 329 218
s 3454
= 151 3455
imp 3456 76
all 3457
imp 3458 76
* 1 3455
+ 3460 17
= 225 3461
imp 3462 76
all 3463
imp 3464 76
imp 3465 76
imp 3459 3466
imp 3467 76
= 7 3455
imp 3469 76
all 3470
imp 3471 76
+ 3460 5
= 225 3473
imp 3474 76
all 3475
imp 3476 76
imp 3477 76
imp 3472 3478
imp 3479 76
imp 3480 86
imp 3468 3481
all 3482
spec 3193 17 3214
spec 3483 1 3484
spec 3453 5 3485
= 196 109
imp 3487 76
all 3488
imp 3489 76
= 327 328
imp 3491 76
all 3492
imp 3493 76
imp 3397 3451
imp 3494 3495
imp 1933 234
imp 217 3497
all 3498
spec 3499 17 1877
spec 3496 1 3500
mp 3490 3501 1877
mp 3354 3502 1877
mp 3424 3486 3503
mp 3412 3504 1877
subst 3397 1 5 3505 1877
mp 3385 1877 3506
intro 3507
gen 3508
mp 3356 3373 3509
intro 3510
dne 3511
intro 3512
intro 3513
intro 3514
gen 3515
gen 3516
gen 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 479 3339 3522
intro 3523
* 379 1
+ 3525 5
= 3526 328
imp 3527 76
all 3528
imp 3529 76
imp 3530 76
imp 396 3531
imp 3532 76
+ 3525 17
= 3534 328
imp 3535 76
all 3536
imp 3537 76
imp 3538 76
imp 383 3539
imp 3540 76
= 196 665
imp 3542 76
all 3543
imp 3544 76
* 665 1
+ 3546 94
= 3547 213
imp 3548 76
all 3549
imp 3550 76
imp 3551 76
imp 3545 3552
imp 3553 76
= 7 665
imp 3555 76
all 3556
imp 3557 76
+ 3546 5
= 3559 213
imp 3560 76
all 3561
imp 3562 76
imp 3563 76
imp 3558 3564
imp 3565 76
imp 3566 2917
imp 3554 3567
= 151 2448
imp 3569 76
all 3570
imp 3571 76
* 2448 1
+ 3573 17
= 3574 218
imp 3575 76
all 3576
imp 3577 76
imp 3578 76
imp 3572 3579
imp 3580 76
+ 3573 5
= 3582 218
imp 3583 76
all 3584
imp 3585 76
imp 3586 76
imp 2452 3587
imp 3588 76
imp 3589 86
imp 3581 3590
all 3591
= 352 225
imp 3593 76
all 3594
imp 3595 76
imp 3596 76
imp 351 3597
imp 3598 76
= 287 225
imp 3600 76
all 3601
imp 3602 76
imp 3603 76
imp 285 3604
imp 3605 76
imp 3606 86
imp 3599 3607
all 3608
all 3609
spec 371 109 1877
spec 3610 235 3611
spec 3592 5 3612
spec 3568 1 3613
+ 670 5
= 213 3615
imp 3616 76
all 3617
imp 3618 76
imp 3619 76
imp 3558 3620
imp 3621 76
imp 3622 3566
* 433 1
+ 3624 5
= 3625 218
imp 3626 76
all 3627
imp 3628 76
imp 3629 76
imp 437 3630
imp 3631 76
imp 446 3632
all 3633
= 225 242
imp 3635 76
all 3636
imp 3637 76
imp 3638 76
imp 240 3639
imp 3640 76
= 301 225
imp 3642 76
all 3643
imp 3644 76
imp 3645 76
imp 240 3646
imp 3647 76
imp 3641 3648
all 3649
all 3650
spec 376 109 1877
spec 3651 94 3652
spec 3634 17 3653
spec 3623 5 3654
mp 392 3655 1877
mp 3541 3614 3656
spec 3623 1 3654
mp 404 3658 1877
mp 3533 3657 3659
intro 3660
intro 3661
gen 3662
gen 3663
gen 3664
gen 3665
gen 3666
mp 411 3524 3667
intro 3668
mp 240 1877 1877
intro 3670
intro 3671
mp 248 1877 3672
intro 3673
dne 3674
mp 240 1877 3675
mp 246 1877 1877
intro 3677
intro 3678
mp 248 1877 3679
intro 3680
dne 3681
spec 3536 1 1877
* 379 5
+ 3684 17
= 3685 1
= 1 328
refl 109
law 3688
subst 3687 109 242 1877 3689
= 3685 42
= 3525 384
spec 59 236 1877
spec 3692 1 3693
refl 301
law 3695
subst 3691 300 241 3694 3696
subst 3686 242 109 3690 3697
mp 302 3683 3698
intro 3699
mp 3538 1877 3700
intro 3701
gen 3702
mp 245 3682 3703
intro 3704
dne 3705
mp 305 3676 3706
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 377 3669 3713
intro 3714
imp 338 76
all 3716
= 94 17
+ 198 17
= 334 3719
+ 1 109
+ 1 94
= 3721 3722
= 109 94
imp 3723 3724
+ 1 328
= 3726 13
= 328 5
imp 3727 3728
all 3729
spec 46 94 1877
spec 3730 17 3731
spec 3725 198 3732
* 329 17
+ 3734 109
= 3735 1
= 213 1
* 329 1
+ 3738 94
+ 3734 94
= 3739 3740
= 1 5
= 8 94
imp 3743 76
all 3744
imp 3745 76
imp 3746 2917
imp 103 3747
spec 193 5 1877
spec 3748 1 3749
= 196 329
imp 3751 76
all 3752
imp 3753 76
= 327 2205
imp 3755 76
all 3756
imp 3757 76
* 329 5
+ 3759 94
= 3760 213
+ 3738 109
= 3762 213
imp 3763 178
imp 3761 3764
imp 3758 3765
= 953 1978
imp 3767 76
all 3768
imp 3769 76
* 2205 5
+ 3771 109
= 3772 218
* 2205 1
+ 3774 328
= 3775 218
imp 3776 178
imp 3773 3777
imp 3770 3778
all 3779
= 2206 495
imp 3781 76
all 3782
imp 3783 76
* 1978 5
+ 3785 328
= 3786 225
* 1978 1
+ 3788 17
= 3789 225
imp 3790 178
imp 3787 3791
imp 3784 3792
all 3793
all 3794
= 327 754
imp 3796 76
all 3797
imp 3798 76
* 495 5
+ 3800 94
= 3801 422
* 495 1
+ 3803 17
= 3804 422
imp 3805 178
imp 3802 3806
imp 3799 3807
all 3808
all 3809
all 3810
= 334 516
= 337 516
imp 3813 178
imp 3812 3814
imp 333 3815
all 3816
all 3817
all 3818
all 3819
spec 346 328 1877
spec 3820 109 3821
spec 3811 17 3822
spec 3795 94 3823
spec 3780 1 3824
spec 3766 5 3825
mp 3754 3826 1877
mp 338 3827 1877
mp 335 3828 1877
mp 90 3750 3829
= 953 2205
imp 3831 76
all 3832
imp 3833 76
= 3735 213
= 3739 213
imp 3836 3746
imp 3835 3837
imp 3834 3838
= 2206 1978
imp 3840 76
all 3841
imp 3842 76
+ 3771 328
= 3844 218
+ 3774 109
= 3846 218
imp 3847 178
imp 3845 3848
imp 3843 3849
all 3850
= 2271 495
imp 3852 76
all 3853
imp 3854 76
+ 3785 213
= 3856 225
imp 3857 3791
imp 3855 3858
all 3859
all 3860
spec 3811 94 3822
spec 3861 17 3862
spec 3851 5 3863
spec 3839 1 3864
mp 333 3865 1877
mp 335 3866 1877
mp 338 3867 1877
mp 178 3830 3868
subst 2861 5 1 3869 3070
refl 1
law 3871
subst 3742 1 5 3870 3872
refl 3719
law 3874
subst 3741 5 1 3873 3875
= 1 3760
refl 337
law 3878
subst 3877 337 328 1877 3879
subst 3737 337 3719 3876 3880
subst 3736 328 3719 3881 1877
mp 3720 3733 3882
mp 3718 1877 3883
intro 3884
gen 3885
mp 3717 1877 3886
intro 3887
dne 3888
mp 37 1877 3889
intro 3890
gen 3891
mp 355 1877 3892
intro 3893
dne 3894
intro 3895
mp 363 1877 1877
intro 3897
intro 3898
mp 365 1877 3899
intro 3900
dne 3901
mp 363 3896 3902
intro 3903
mp 285 1877 1877
intro 3905
intro 3906
mp 365 1877 3907
intro 3908
dne 3909
mp 285 3904 3910
intro 3911
mp 366 3912 1877
intro 3913
mp 356 1877 1877
intro 3915
intro 3916
mp 358 1877 3917
intro 3918
dne 3919
mp 356 3914 3920
intro 3921
mp 351 1877 1877
intro 3923
intro 3924
mp 358 1877 3925
intro 3926
dne 3927
mp 351 3922 3928
intro 3929
mp 359 3930 1877
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
gen 3936
mp 372 3715 3937
intro 3938
s 3735
+ 3940 1
= 3941 3735
imp 3942 76
all 3943
imp 3944 76
spec 163 334 1877
+ 3760 1
= 3947 3735
imp 3948 76
all 3949
imp 3950 76
= 3941 3760
imp 3952 76
all 3953
imp 3954 76
* 2205 94
+ 3956 328
s 3957
+ 3958 1
* 2205 17
+ 3960 109
= 3959 3961
imp 3962 76
all 3963
imp 3964 76
+ 3961 1
= 3966 5
imp 3967 76
all 3968
imp 3969 76
= 3959 5
imp 3971 76
all 3972
imp 3973 76
imp 3970 3974
imp 3965 3975
* 1978 109
+ 3977 213
s 3978
+ 3979 1
= 3980 17
imp 3981 76
all 3982
imp 3983 76
= 3980 5
imp 3985 76
all 3986
imp 3987 76
imp 90 3988
imp 3984 3989
all 3990
s 334
spec 107 3992 1877
spec 3991 337 3993
spec 3976 334 3994
+ 3734 329
+ 3996 1
= 3997 3760
imp 3998 76
all 3999
imp 4000 76
= 3941 3996
imp 4002 76
all 4003
imp 4004 76
+ 3956 2205
= 3959 4006
imp 4007 76
all 4008
imp 4009 76
+ 4006 1
= 4011 5
imp 4012 76
all 4013
imp 4014 76
imp 4015 3974
imp 4010 4016
+ 198 197
spec 3991 4018 3993
spec 4017 337 4019
+ 3734 197
+ 4021 1
= 4022 3996
imp 4023 76
all 4024
imp 4025 76
= 3941 4021
imp 4027 76
all 4028
imp 4029 76
+ 3956 329
= 3959 4031
imp 4032 76
all 4033
imp 4034 76
+ 4031 1
= 4036 5
imp 4037 76
all 4038
imp 4039 76
imp 4040 3974
imp 4035 4041
+ 198 195
spec 3991 4043 3993
spec 4042 4018 4044
= 3992 4043
= 3940 1
imp 4047 3974
spec 92 3992 1877
spec 4048 4043 4049
= 1 4021
addS 198 94
law 4052
refl 4043
law 4054
subst 4051 4043 3992 4053 4055
mp 4046 4050 4056
mp 4030 4045 4057
+ 3734 1
= 4059 3734
imp 4060 76
all 4061
imp 4062 76
+ 3956 1
= 4064 3956
imp 4065 76
all 4066
imp 4067 76
+ 3956 5
= 4036 4069
imp 4070 76
all 4071
imp 4072 76
imp 2380 4073
imp 4068 4074
+ 3977 1
= 4076 3977
imp 4077 76
all 4078
imp 4079 76
+ 3977 17
+ 4081 1
+ 3977 5
= 4082 4083
imp 4084 76
all 4085
imp 4086 76
imp 90 4087
imp 4080 4088
all 4089
* 495 328
+ 4091 1
= 4092 94
imp 4093 76
all 4094
imp 4095 76
+ 4091 17
+ 4097 1
= 4098 117
imp 4099 76
all 4100
imp 4101 76
imp 90 4102
imp 4096 4103
all 4104
all 4105
spec 126 198 1877
spec 4106 198 4107
spec 4090 195 4108
spec 4075 197 4109
spec 79 198 1877
mp 4063 4110 4111
mp 333 4112 1877
mp 4026 4058 4113
mp 4005 4020 4114
+ 3759 1
= 4116 3760
imp 4117 76
all 4118
imp 4119 76
= 3997 3759
imp 4121 76
all 4122
imp 4123 76
= 4011 3960
imp 4125 76
all 4126
imp 4127 76
+ 3960 1
= 4129 5
imp 4130 76
all 4131
imp 4132 76
imp 4133 4015
imp 4128 4134
+ 3977 1978
+ 4136 1
= 4137 17
imp 4138 76
all 4139
imp 4140 76
= 4137 5
imp 4142 76
all 4143
imp 4144 76
imp 90 4145
imp 4141 4146
all 4147
spec 107 4018 1877
spec 4148 336 4149
spec 4135 337 4150
* 329 150
+ 4152 1
= 4153 3759
imp 4154 76
all 4155
imp 4156 76
= 3997 4152
imp 4158 76
all 4159
imp 4160 76
* 2205 195
= 4011 4162
imp 4163 76
all 4164
imp 4165 76
+ 4162 1
= 4167 5
imp 4168 76
all 4169
imp 4170 76
imp 4171 4015
imp 4166 4172
* 197 6
spec 4148 4174 4149
spec 4173 336 4175
= 4018 4174
= 3996 1
imp 4178 4015
spec 92 4018 1877
spec 4179 4174 4180
= 1 4152
mulS 197 5
law 4183
refl 4174
law 4185
subst 4182 4174 4018 4184 4186
mp 4177 4181 4187
mp 4161 4176 4188
= 953 329
imp 4190 76
all 4191
imp 4192 76
= 2206 2205
imp 4194 76
all 4195
imp 4196 76
= 196 5
imp 4198 76
all 4199
imp 4200 76
= 4167 3771
imp 4202 76
all 4203
imp 4204 76
imp 4201 4205
imp 4197 4206
= 2271 1978
imp 4208 76
all 4209
imp 4210 76
* 1978 17
+ 4212 1
= 4213 3785
imp 4214 76
all 4215
imp 4216 76
imp 90 4217
imp 4211 4218
all 4219
= 2679 94
imp 4221 76
all 4222
imp 4223 76
* 495 17
+ 4225 1
= 4226 130
imp 4227 76
all 4228
imp 4229 76
imp 90 4230
imp 4224 4231
all 4232
all 4233
spec 139 197 1877
spec 4234 197 4235
spec 4220 6 4236
spec 4207 1 4237
spec 79 197 1877
mp 4193 4238 4239
mp 186 4240 1877
mp 4157 4189 4241
mp 4124 4151 4242
= 337 337
spec 4118 17 1877
mp 4244 4245 3879
intro 4246
mp 4120 4243 4247
mp 4001 4115 4248
mp 3955 3995 4249
= 337 334
= 3760 1
imp 4252 3970
spec 92 337 1877
spec 4253 334 4254
= 1 3735
refl 334
law 4257
subst 4256 334 328 1877 4258
subst 4252 328 334 4259 1877
mp 4251 4255 4260
mp 3951 4250 4261
mp 3945 3946 4262
intro 4263
imp 178 76
spec 325 1 1877
spec 324 5 4266
mp 4265 4267 1877
mp 186 4264 4268
intro 4269
dne 4270
intro 4271
intro 4272
intro 4273
gen 4274
gen 4275
gen 4276
gen 4277
gen 4278
gen 4279
mp 347 3939 4280
intro 4281
imp 3742 76
spec 189 1 1877
spec 188 5 4284
imp 103 76
imp 4286 3746
spec 180 5 1877
spec 4287 1 4288
mp 174 4289 1877
mp 178 4285 4290
imp 2917 103
spec 92 5 1877
spec 4292 1 4293
subst 3742 1 5 1877 3872
mp 86 4294 4295
mp 90 1877 4296
intro 4297
mp 4283 4291 4298
intro 4299
gen 4300
gen 4301
mp 326 4282 4302
intro 4303
imp 308 76
all 4305
= 3526 17
imp 4307 76
all 4308
imp 4309 76
imp 4310 76
imp 396 4311
imp 4312 76
imp 4313 76
all 4314
imp 4315 76
* 167 5
spec 298 4317 1877
spec 4316 17 4318
imp 404 76
all 4320
imp 4321 76
spec 4320 1 1877
imp 3533 404
* 150 328
s 4325
= 7 4326
imp 4327 76
all 4328
imp 4329 76
* 4326 1
+ 4331 5
= 4332 213
imp 4333 76
all 4334
imp 4335 76
imp 4336 76
imp 4330 4337
imp 4338 76
* 1 4326
+ 4340 5
= 213 4341
imp 4342 76
all 4343
imp 4344 76
imp 4345 76
imp 4330 4346
imp 4347 76
imp 4339 4348
all 4349
= 301 218
imp 4351 76
all 4352
imp 4353 76
imp 4354 76
imp 240 4355
imp 4356 76
= 218 242
imp 4358 76
all 4359
imp 4360 76
imp 4361 76
imp 240 4362
imp 4363 76
imp 4357 4364
all 4365
all 4366
spec 312 94 1877
spec 4367 17 4368
spec 4350 5 4369
spec 4324 1 4370
mp 308 4371 1877
mp 249 4323 4372
intro 4373
mp 4322 1877 4374
intro 4375
gen 4376
mp 4306 4319 4377
intro 4378
dne 4379
gen 4380
gen 4381
gen 4382
mp 319 4304 4383
intro 4384
mp 307 1877 3672
intro 4386
dne 4387
mp 240 1877 4388
mp 305 1877 1877
intro 4390
intro 4391
mp 307 1877 4392
intro 4393
dne 4394
spec 387 1 1877
= 328 1
= 1 3685
subst 4398 301 109 1877 3696
subst 4397 301 242 3697 4399
mp 243 4396 4400
intro 4401
mp 389 1877 4402
intro 4403
gen 4404
mp 304 4395 4405
intro 4406
dne 4407
mp 246 4389 4408
intro 4409
intro 4410
gen 4411
gen 4412
gen 4413
gen 4414
mp 313 4385 4415
intro 4416
= 287 150
imp 4418 76
all 4419
imp 4420 76
imp 4421 76
imp 285 4422
imp 4423 76
imp 4424 76
all 4425
imp 4426 76
imp 297 4427
all 4428
= 7 150
imp 4430 76
all 4431
imp 4432 76
* 150 1
+ 4434 5
= 4435 0
imp 4436 76
all 4437
imp 4438 76
imp 4439 76
imp 4433 4440
imp 4441 76
imp 4442 76
all 4443
imp 4444 76
ind 297
+ 51 0
= 4447 0
imp 4448 76
all 4449
imp 4450 76
imp 4451 76
imp 277 4452
imp 4453 76
spec 4443 0 1877
spec 277 1 1877
mp 277 1877 4456
* 167 0
+ 4458 0
= 4459 0
spec 4449 0 1877
* 6 0
+ 4462 0
= 4463 1
mul0 167
law 4465
add0 4458
law 4467
subst 4464 4458 0 4466 4468
mp 4460 4461 4469
intro 4470
mp 4451 4457 4471
intro 4472
mp 4454 4455 4473
intro 4474
mp 4445 4446 4475
= 7 197
imp 4477 76
all 4478
imp 4479 76
+ 336 5
= 4481 195
imp 4482 76
all 4483
imp 4484 76
imp 4485 76
imp 4480 4486
imp 4487 76
imp 4488 76
all 4489
imp 4490 76
mp 291 1877 1877
intro 4492
intro 4493
mp 293 1877 4494
intro 4495
dne 4496
= 7 329
imp 4498 76
all 4499
imp 4500 76
+ 3738 5
= 4502 197
imp 4503 76
all 4504
imp 4505 76
imp 4506 76
imp 4501 4507
imp 4508 76
imp 4509 76
all 4510
imp 4511 76
= 6 195
imp 4513 76
s 150
+ 4515 1
= 4516 197
imp 4517 76
all 4518
imp 4519 76
+ 336 150
= 4521 195
imp 4522 76
all 4523
imp 4524 76
imp 4525 76
imp 4520 4526
imp 4527 76
spec 4510 6 1877
= 151 197
imp 4530 76
all 4531
imp 4532 76
= 150 1
imp 4534 76
s 195
+ 4536 1
= 4537 5
imp 4538 76
all 4539
imp 4540 76
imp 4535 4541
imp 4201 4542
spec 189 6 1877
spec 4543 195 4544
mp 4533 4545 1877
mp 4514 4546 1877
mp 4520 1877 4547
+ 286 6
= 4549 150
spec 4523 1 1877
+ 198 150
= 4552 1
s 287
s 3719
= 4555 167
refl 4554
law 4557
subst 4556 287 17 1877 4558
addS 286 5
law 4560
subst 4553 4554 150 4559 4561
mp 4550 4551 4562
intro 4563
mp 4525 4548 4564
intro 4565
mp 4528 4529 4566
intro 4567
mp 4512 1877 4568
intro 4569
= 273 197
imp 4571 76
all 4572
imp 4573 76
+ 336 0
= 4575 195
imp 4576 76
all 4577
imp 4578 76
imp 4579 76
imp 4574 4580
imp 4581 76
spec 4510 0 1877
spec 277 94 1877
mp 4574 1877 4584
* 195 167
+ 4586 0
= 4587 150
spec 4577 167 1877
+ 4174 0
= 4590 1
+ 286 195
= 4018 1
+ 57 1
+ 57 150
= 4594 4595
= 1 197
= 1 150
refl 6
law 4599
subst 4598 6 195 1877 4600
refl 195
law 4602
subst 4597 195 6 4601 4603
+ 51 6
refl 4605
law 4606
subst 4596 6 195 4604 4607
subst 4593 4549 150 4562 4608
mulS 195 1
law 4610
add0 4586
law 4612
subst 4591 4586 4592 4611 4613
subst 4591 4592 150 4609 4614
mp 4588 4589 4615
intro 4616
mp 4579 4585 4617
intro 4618
mp 4582 4583 4619
intro 4620
mp 4512 1877 4621
intro 4622
mp 4514 4570 4623
intro 4624
dne 4625
mp 4512 1877 4626
intro 4627
gen 4628
mp 290 4497 4629
intro 4630
dne 4631
intro 4632
mp 293 1877 3907
intro 4634
dne 4635
mp 285 4633 4636
mp 4491 1877 4637
intro 4638
gen 4639
mp 296 1877 4640
intro 4641
dne 4642
intro 4643
gen 4644
mp 4429 4476 4645
gen 4646
mp 299 4417 4647
intro 4648
+ 17 272
+ 4650 1
+ 5 272
= 4651 4652
imp 4653 76
all 4654
imp 4655 76
+ 109 5
+ 4657 1
= 4658 18
imp 4659 76
all 4660
imp 4661 76
= 110 17
imp 4663 76
all 4664
imp 4665 76
imp 4662 4666
all 4667
spec 148 5 1877
spec 4668 1 4669
spec 146 272 4670
= 151 4652
imp 4672 76
all 4673
imp 4674 76
= 4651 150
imp 4676 76
all 4677
imp 4678 76
+ 94 272
+ 4680 1
= 4681 195
imp 4682 76
all 4683
imp 4684 76
= 4681 5
imp 4686 76
all 4687
imp 4688 76
imp 4201 4689
imp 4685 4690
+ 1 272
+ 109 272
+ 4693 1
= 4694 17
imp 4695 76
all 4696
imp 4697 76
= 4694 5
imp 4699 76
all 4700
imp 4701 76
imp 90 4702
imp 4698 4703
all 4704
spec 107 4652 1877
spec 4705 6 4706
spec 4691 4692 4707
= 4652 6
= 4650 1
imp 4710 4689
spec 92 4652 1877
spec 4711 6 4712
+ 272 5
= 25 42
spec 15 5 1877
spec 4715 272 4716
= 1 4650
+ 5 0
s 4719
+ 17 0
s 4721
= 4722 167
add0 5
law 4724
refl 4720
law 4726
subst 4723 4719 5 4725 4727
addS 5 0
law 4729
subst 4710 4720 6 4728 4730
refl 4652
law 4732
subst 4718 4652 6 4731 4733
subst 4534 4652 4714 4717 4734
subst 4598 6 4714 4735 4600
subst 4710 4714 6 4736 4717
mp 4709 4713 4737
mp 4679 4708 4738
= 7 4652
imp 4740 76
all 4741
imp 4742 76
= 196 150
imp 4744 76
all 4745
imp 4746 76
imp 186 4201
imp 4747 4748
= 327 17
imp 4750 76
all 4751
imp 4752 76
= 327 5
imp 4754 76
all 4755
imp 4756 76
imp 90 4757
imp 4753 4758
all 4759
spec 107 6 1877
spec 4760 167 4761
spec 4749 4692 4762
mp 155 4763 1877
= 167 4692
= 6 1
imp 4766 186
spec 92 167 1877
spec 4767 4692 4768
= 1 4652
spec 15 1 1877
spec 14 272 4771
refl 4692
law 4773
subst 4770 4692 273 4772 4774
= 4652 1
+ 1 0
s 4777
= 4720 167
add0 1
law 4780
refl 4778
law 4782
subst 4779 4777 1 4781 4783
addS 1 0
law 4785
subst 4776 4778 167 4784 4786
subst 4770 4692 167 4787 4774
subst 4766 4692 273 4772 4788
subst 4766 273 4692 4775 4789
mp 4765 4769 4790
mp 4743 4764 4791
mp 4675 4739 4792
mp 4656 4671 4793
intro 4794
gen 4795
gen 4796
mp 281 4649 4797
intro 4798
imp 84 277
spec 157 0 1877
spec 4800 1 4801
spec 84 1 1877
mp 84 4802 4803
gen 4804
mp 278 4799 4805
intro 4806
s 3759
= 196 4808
imp 4809 76
all 4810
imp 4811 76
* 1 4808
+ 4813 94
= 17 4814
imp 4815 76
all 4816
imp 4817 76
imp 4818 76
imp 4812 4819
imp 4820 76
= 151 218
imp 4822 76
all 4823
imp 4824 76
imp 4825 1903
all 4826
all 4827
imp 4828 76
imp 4821 4829
imp 4830 76
imp 4831 76
all 4832
imp 4833 76
imp 4834 76
all 4835
imp 4836 76
imp 217 1934
all 4838
all 4839
imp 4840 76
imp 212 4841
imp 4842 76
imp 4843 76
all 4844
imp 4845 76
imp 4846 76
all 4847
imp 4848 76
all 4849
= 523 227
imp 4851 76
all 4852
imp 4853 76
imp 4854 76
imp 224 4855
imp 4856 76
imp 4857 249
imp 217 4858
all 4859
all 4860
imp 4861 76
imp 212 4862
imp 4863 76
imp 4864 76
all 4865
imp 4866 76
imp 4867 76
all 4868
imp 4869 76
all 4870
all 4871
spec 265 94 1877
spec 4872 17 4873
spec 4850 5 4874
spec 4837 1 4875
intro 4876
gen 4877
gen 4878
gen 4879
gen 4880
mp 271 4807 4881
intro 4882
= 151 17
imp 4884 76
all 4885
imp 4886 76
spec 163 5 1877
= 196 17
imp 4889 76
all 4890
imp 4891 76
imp 90 4201
imp 4892 4893
spec 4760 1 4761
spec 4894 5 4895
imp 2917 76
imp 4897 4201
imp 103 4898
spec 189 5 1877
spec 4899 1 4900
mp 90 4901 1877
mp 182 4902 1877
mp 186 4896 4903
mp 178 4904 1877
mp 4887 4888 4905
intro 4906
dne 4907
intro 4908
intro 4909
gen 4910
gen 4911
mp 194 4883 4912
intro 4913
spec 172 1 1877
mp 166 4915 1877
= 327 94
imp 4917 76
all 4918
imp 4919 76
spec 4918 1 1877
+ 197 5
= 4922 1
= 1 115
refl 117
law 4925
subst 4924 117 17 1877 4926
subst 2678 17 117 4927 2841
= 4922 110
subst 2861 5 167 1877 3070
+ 272 3722
+ 94 167
+ 109 6
= 1 4933
= 4933 1
+ 94 273
+ 109 4714
= 4937 1
+ 272 95
+ 272 4657
= 4940 273
= 110 3721
spec 15 94 1877
spec 4942 1 4943
refl 4939
law 4945
subst 4941 95 3722 4944 4946
+ 109 273
+ 272 110
= 4948 4949
+ 328 8
+ 5 2370
= 4951 4952
all 4953
spec 34 94 1877
spec 4954 272 4955
spec 4950 1 4956
subst 4938 4939 4931 4947 4957
= 4933 110
refl 4932
law 4960
subst 4959 167 273 4789 4961
subst 4935 4936 4931 4958 4962
subst 4934 4932 4931 4963 4961
+ 272 94
+ 4965 1
+ 272 109
+ 4967 5
= 4968 1
+ 4967 1
= 4970 4949
+ 4714 1
+ 272 8
= 4972 4973
all 4974
spec 23 272 1877
spec 4975 94 4976
spec 4971 1 4977
subst 4969 4939 4931 4947 4978
= 4922 13
= 197 1
spec 4942 272 4943
= 1 4693
= 4693 1
+ 94 0
s 4985
+ 109 0
s 4987
= 4988 167
add0 94
law 4990
refl 4986
law 4992
subst 4989 4985 94 4991 4993
addS 94 0
law 4995
subst 4984 4986 195 4994 4996
refl 4680
law 4998
subst 4983 4680 195 4997 4999
subst 4981 4680 4965 4982 5000
refl 196
law 5002
subst 4980 195 4965 5001 5003
subst 4923 4966 4931 4979 5004
subst 4923 4931 4932 4964 5005
subst 4929 167 5 4930 5006
subst 4923 117 17 4928 5007
mp 4889 4921 5008
intro 5009
mp 4920 1877 5010
intro 5011
gen 5012
mp 170 4916 5013
intro 5014
dne 5015
mp 4892 1877 5016
intro 5017
= 94 95
subst 3742 1 0 1877 3872
= 1 4985
add0 17
law 5022
refl 4721
law 5024
subst 5021 4721 17 5023 5025
subst 5019 0 1 5020 5026
subst 2734 25 5 1877 5027
mp 37 1877 5028
intro 5029
dne 5030
mp 4892 1877 5031
intro 5032
mp 166 5018 5033
intro 5034
dne 5035
mp 4892 1877 5036
intro 5037
gen 5038
mp 89 1877 5039
intro 5040
dne 5041
intro 5042
intro 5043
gen 5044
gen 5045
mp 190 4914 5046
intro 5047
imp 186 76
= 8 150
imp 5050 76
all 5051
imp 5052 76
imp 5049 5053
all 5054
imp 180 5055
all 5056
imp 84 76
= 8 0
imp 5059 76
all 5060
imp 5061 76
imp 5058 5062
all 5063
ind 180
mp 84 1877 4803
intro 5066
dne 5067
intro 5068
gen 5069
mp 5064 5065 5070
= 25 195
imp 5072 76
all 5073
imp 5074 76
= 8 197
imp 5076 76
all 5077
imp 5078 76
spec 157 1 1877
spec 156 17 5080
= 110 5
imp 5082 76
all 5083
imp 5084 76
imp 5085 76
= 8 109
imp 5087 76
all 5088
imp 5089 76
imp 5086 5090
spec 5091 1 1877
= 327 6
imp 5093 76
all 5094
imp 5095 76
imp 5085 5096
spec 157 17 1877
spec 5097 1 5098
mp 103 5099 1877
subst 4757 167 5 4930 5100
mp 4892 1877 5101
intro 5102
mp 4286 5092 5103
mp 3746 5081 5104
subst 5079 167 5 4930 5105
mp 5075 1877 5106
intro 5107
gen 5108
mp 170 4916 5109
intro 5110
dne 5111
mp 5053 1877 5112
intro 5113
= 8 195
imp 5115 76
all 5116
imp 5117 76
spec 84 6 1877
subst 5118 0 1 5020 5119
mp 5053 1877 5120
intro 5121
mp 166 5114 5122
intro 5123
dne 5124
intro 5125
gen 5126
intro 5127
gen 5128
mp 5057 5071 5129
mp 181 5048 5130
intro 5131
= 167 0
imp 5133 76
= 6 167
imp 5135 76
all 5136
imp 5137 76
imp 5134 5138
imp 172 5139
all 5140
= 0 0
imp 5142 76
= 0 167
imp 5144 76
all 5145
imp 5146 76
imp 5143 5147
ind 172
refl 0
law 5150
mp 5142 1877 5151
intro 5152
dne 5153
intro 5154
mp 5148 5149 5155
= 167 167
spec 5136 1 1877
refl 167
law 5159
mp 5157 5158 5160
intro 5161
intro 5162
intro 5163
gen 5164
mp 5141 5156 5165
mp 173 5132 5166
intro 5167
nz 1
law 5169
+ 5 167
= 5171 4719
+ 1 6
= 5173 4777
= 6 0
imp 5174 5175
+ 1 150
= 5177 13
= 150 5
imp 5178 5179
all 5180
spec 46 167 1877
spec 5181 0 5182
spec 5176 5 5183
+ 17 6
= 5185 1
+ 150 5
= 5187 1
= 1 4721
refl 4719
law 5190
subst 5189 4719 5 4725 5191
subst 5188 5 4719 5192 1877
+ 272 13
= 1 5187
+ 272 17
+ 5196 5
= 5197 1
+ 272 18
= 5199 273
spec 4715 1 4716
refl 4973
law 5202
subst 5200 8 13 5201 5203
+ 5196 1
+ 272 25
= 5205 5206
spec 4975 5 4976
spec 5207 1 5208
subst 5198 4973 5194 5204 5209
= 5187 13
refl 7
law 5212
subst 5211 6 4714 4735 5213
subst 5188 4972 5194 5210 5214
subst 5195 7 5194 5215 5213
+ 5 273
+ 17 4714
= 5218 1
+ 17 273
= 5220 5206
+ 94 8
+ 5 95
= 5222 5223
all 5224
spec 34 5 1877
spec 5225 272 5226
spec 5221 1 5227
subst 5219 4973 5194 5204 5228
= 5185 25
refl 5171
law 5231
subst 5230 167 273 4789 5232
subst 5186 5217 5194 5229 5233
subst 5186 5194 7 5216 5234
subst 5186 7 4719 5193 5235
mp 5172 5184 5236
mp 5133 5170 5237
mp 76 1877 5238
intro 5239
gen 5240
mp 161 1877 5241
intro 5242
dne 5243
intro 5244
gen 5245
mp 164 5168 5246
intro 5247
spec 4745 1 1877
+ 195 5
= 5250 167
= 1 117
refl 25
law 5253
subst 5252 25 5 1877 5254
subst 2861 5 25 5255 3070
= 5250 1
+ 272 42
s 25
s 117
= 1 5260
= 5260 1
+ 42 272
+ 5 94
+ 5264 272
= 5265 1
+ 1 5196
= 5217 4973
spec 34 1 1877
spec 33 272 5269
spec 5268 17 5270
+ 1 4650
+ 5 4680
= 5273 8
= 95 3722
spec 15 17 1877
spec 5275 272 5276
refl 5272
law 5278
subst 5274 4650 5196 5277 5279
+ 5264 1
= 5281 5223
spec 23 1 1877
spec 22 17 5283
spec 5282 272 5284
subst 5266 5272 5267 5280 5285
subst 5266 5267 5258 5271 5286
s 42
= 1 5265
+ 42 0
s 5290
+ 5264 0
s 5292
= 5293 167
add0 42
law 5295
refl 5291
law 5297
subst 5294 5290 42 5296 5298
addS 42 0
law 5300
subst 5266 5291 5288 5299 5301
refl 5263
law 5303
subst 5289 5263 5288 5302 5304
= 5260 167
spec 5275 1 5276
refl 5259
law 5308
subst 5306 25 42 5307 5309
subst 5262 5288 5263 5305 5310
subst 5262 5263 5258 5287 5311
subst 5261 5259 5258 5312 5309
+ 4965 5
= 5314 1
+ 272 117
= 5316 273
refl 5206
law 5318
subst 5317 25 42 5307 5319
= 4966 4939
spec 4975 17 4976
spec 5321 1 5322
subst 5315 5206 5258 5320 5323
= 5250 13
= 195 1
= 1 4680
= 4680 1
= 4986 167
refl 4722
law 5330
subst 5329 4721 17 5023 5331
addS 17 0
law 5333
subst 5328 4722 150 5332 5334
refl 4650
law 5336
subst 5327 4650 150 5335 5337
subst 5326 4650 5196 5277 5338
refl 151
law 5340
subst 5325 150 5196 5339 5341
subst 5257 5205 5258 5324 5342
subst 5257 5258 5259 5313 5343
subst 5251 25 5 5256 5344
mp 152 5249 5345
intro 5346
mp 4747 1877 5347
intro 5348
gen 5349
mp 89 1877 5350
intro 5351
dne 5352
intro 5353
gen 5354
gen 5355
mp 158 5248 5356
intro 5357
spec 112 1 1877
+ 95 5
= 5360 18
= 4658 95
= 4657 94
imp 5362 5363
+ 328 17
+ 5365 1
= 5366 8
= 5365 5
imp 5367 5368
all 5369
spec 40 95 1877
spec 5370 17 5371
spec 5364 5 5372
+ 4657 17
= 5374 1
+ 1 5264
+ 115 5
= 1 5377
= 5377 1
+ 17 109
+ 5380 5
= 5381 1
+ 5 3722
spec 5225 1 5226
spec 32 94 5384
+ 17 4657
= 5386 25
refl 5223
law 5388
subst 5387 95 3722 4944 5389
+ 5380 1
+ 17 110
= 5391 5392
= 141 5222
all 5394
spec 23 5 1877
spec 5395 94 5396
spec 5393 1 5397
subst 5382 5223 5383 5390 5398
subst 5382 5383 5376 5385 5399
= 5377 13
spec 4942 5 4943
refl 141
law 5403
subst 5401 117 5264 5402 5404
subst 5379 5281 5376 5400 5405
subst 5378 141 5376 5406 5404
+ 3722 5
+ 5 109
+ 5409 17
= 5410 1
+ 1 117
+ 5 115
= 5413 8
refl 5412
law 5415
subst 5414 117 5264 5402 5416
+ 5409 1
+ 5 110
= 5418 5419
spec 22 94 5283
spec 5420 5 5421
subst 5411 5412 5376 5417 5422
= 5374 42
refl 5360
law 5425
subst 5424 95 3722 4944 5426
subst 5375 5408 5376 5423 5427
subst 5375 5376 141 5407 5428
subst 5375 141 18 1877 5429
mp 5361 5373 5430
mp 96 5359 5431
intro 5432
mp 114 1877 5433
intro 5434
gen 5435
mp 144 1877 5436
intro 5437
dne 5438
intro 5439
gen 5440
gen 5441
gen 5442
mp 149 5358 5443
intro 5444
* 328 94
+ 5446 1
= 5447 128
imp 5448 76
all 5449
imp 5450 76
* 213 109
+ 5452 1
= 5453 5446
imp 5454 76
all 5455
imp 5456 76
* 5 94
* 109 1
+ 5458 5459
+ 5446 5460
= 5461 128
spec 5455 5460 1877
* 17 109
+ 5464 57
+ 5452 5465
* 1 94
= 5466 5467
+ 328 5
+ 213 17
= 1 5470
refl 5469
law 5472
subst 5471 5469 109 1877 5473
subst 3687 109 5469 5474 3689
* 5470 5
+ 5464 5476
+ 5452 5477
* 5470 1
= 5478 5479
= 1 4657
refl 95
law 5482
subst 5481 95 17 1877 5483
subst 2678 17 95 5484 2841
= 5478 1
* 1 328
* 94 328
+ 5458 5488
+ 5487 5489
+ 57 5490
* 5469 95
* 5470 4657
= 1 5493
= 5493 1
+ 5 328
* 5496 3722
+ 17 213
* 5498 5409
= 5499 1
+ 57 5458
+ 5487 5488
+ 5501 5502
* 5 17
+ 5504 5464
* 5 213
* 109 213
+ 5506 5507
+ 5505 5508
= 5509 1
+ 5458 5502
+ 57 5511
+ 5464 5508
+ 5504 5513
+ 5504 1
= 5514 5515
+ 5506 1
+ 5464 5517
+ 5464 1
+ 5506 5519
= 5518 5520
+ 5488 8
+ 5488 1
+ 5 5523
= 5522 5524
all 5525
spec 34 5458 1877
spec 5526 5487 5527
spec 5521 5488 5528
refl 5512
law 5530
subst 5516 5511 5490 5529 5531
+ 5505 1
+ 5504 5519
= 5533 5534
* 17 94
+ 5536 5
+ 5537 1
+ 5536 8
= 5538 5539
all 5540
spec 23 57 1877
spec 5541 5458 5542
spec 5535 5502 5543
subst 5510 5512 5491 5532 5544
* 5 3722
* 328 3722
+ 5546 5547
* 17 5409
* 213 5409
+ 5549 5550
= 5551 1
+ 5501 5547
+ 5505 5550
= 5554 5533
= 5550 1
* 328 1
+ 5557 5446
* 213 5
+ 5559 5452
= 5560 1
+ 5487 5446
+ 5506 5452
= 5563 5517
* 213 1
* 1 213
= 5565 5566
spec 59 328 1877
spec 5567 94 5568
refl 5562
law 5570
subst 5564 5446 5488 5569 5571
+ 1 5452
= 5560 5573
spec 5567 1 5568
refl 5558
law 5576
subst 5574 5557 5487 5575 5577
subst 5561 5562 5502 5572 5578
* 213 8
+ 5559 5565
= 5580 5581
* 218 8
* 218 5
* 218 1
+ 5584 5585
= 5583 5586
all 5587
spec 67 328 1877
spec 5588 1 5589
spec 5582 94 5590
subst 5556 5558 5502 5579 5591
refl 5553
law 5593
subst 5555 5547 5502 5592 5594
+ 1 5550
= 5551 5596
= 5549 1
+ 52 5458
+ 62 5464
+ 1 5464
= 5600 5601
* 1 17
= 63 5603
spec 59 5 1877
spec 5604 1 5605
refl 5599
law 5607
subst 5602 52 57 5606 5608
* 94 8
* 94 1
+ 130 5611
= 5610 5612
all 5613
spec 67 5 1877
spec 5614 1 5615
spec 65 94 5616
subst 5598 5599 5501 5609 5617
refl 5548
law 5619
subst 5597 5546 5501 5618 5620
subst 5552 5553 5503 5595 5621
* 5498 1
+ 63 5565
= 5623 5624
* 117 1
+ 5611 52
= 5626 5627
all 5628
spec 73 5 1877
spec 5629 328 5630
spec 5625 3722 5631
subst 5500 5548 5503 5622 5632
subst 5500 5503 5491 5545 5633
* 5496 95
* 5498 4657
= 5636 5623
refl 5635
law 5638
subst 5637 95 3722 4944 5639
* 1 4657
= 5493 5641
+ 213 1
+ 1 213
= 5643 5644
spec 15 328 1877
spec 5645 5 5646
refl 5492
law 5648
subst 5642 5469 5496 5647 5649
subst 5495 5635 5497 5640 5650
subst 5495 5497 5491 5634 5651
subst 5494 5492 5491 5652 5649
+ 5487 5458
+ 57 5654
+ 5488 5655
+ 5506 5464
+ 5504 5657
+ 5507 5658
= 5659 1
+ 5488 5654
+ 57 5661
+ 5507 5657
+ 5504 5663
= 5664 5515
= 5663 1
+ 5488 5458
+ 5487 5667
+ 5507 5464
+ 5506 5669
= 5670 5517
+ 5507 1
+ 1 5507
= 5672 5673
spec 15 5488 1877
spec 5674 5458 5675
refl 5668
law 5677
subst 5671 5667 5489 5676 5678
+ 5507 5517
+ 5506 5672
= 5680 5681
* 328 218
+ 5683 8
+ 5683 1
+ 5 5685
= 5684 5686
all 5687
spec 34 5488 1877
spec 5688 5487 5689
spec 5682 5458 5690
subst 5666 5668 5490 5679 5691
refl 5662
law 5693
subst 5665 5661 5490 5692 5694
+ 5507 5515
+ 5504 5672
= 5696 5697
spec 5688 57 5689
spec 5698 5654 5699
subst 5660 5662 5491 5695 5700
* 5469 1
+ 5458 5702
+ 5488 5703
+ 5507 5477
= 5705 5672
= 5477 1
+ 57 5487
+ 5458 5708
+ 5504 5506
+ 5464 5710
= 5711 1
+ 5458 5487
+ 57 5713
+ 5464 5506
+ 5504 5715
= 5716 5515
= 5519 5601
spec 15 5458 1877
spec 5718 5487 5719
refl 5714
law 5721
subst 5717 5713 5654 5720 5722
+ 5464 5515
= 5724 5534
spec 5526 57 5527
spec 5725 5487 5726
subst 5712 5714 5655 5723 5727
= 5477 5519
= 5476 1
* 5496 1
* 5498 5
= 5732 1
+ 52 5557
+ 62 5559
= 5735 1
+ 57 5557
+ 5504 5559
= 5738 5515
refl 5737
law 5740
subst 5739 5557 5487 5575 5741
+ 1 5559
= 5735 5743
refl 5734
law 5745
subst 5744 52 57 5606 5746
subst 5736 5737 5708 5742 5747
spec 5625 1 5631
subst 5733 5734 5708 5748 5749
= 5476 57
refl 5702
law 5752
subst 5751 5469 5496 5647 5753
subst 5730 5731 5708 5750 5754
refl 5703
law 5756
subst 5729 5702 5708 5755 5757
subst 5707 5709 5655 5728 5758
refl 5704
law 5760
subst 5706 5703 5655 5759 5761
+ 1 5477
= 5478 5763
+ 5446 5703
refl 5765
law 5766
subst 5764 5446 5488 5569 5767
subst 5486 5704 5656 5762 5768
subst 5486 5656 5491 5701 5769
subst 5486 5491 5492 5653 5770
subst 5480 95 17 5485 5771
subst 5468 5469 109 5475 5772
mp 5462 5463 5773
intro 5774
mp 5457 1877 5775
intro 5776
gen 5777
mp 98 1877 5778
intro 5779
dne 5780
mp 5451 1877 5781
intro 5782
gen 5783
mp 113 1877 5784
intro 5785
dne 5786
intro 5787
intro 5788
gen 5789
gen 5790
gen 5791
gen 5792
mp 140 5445 5793
intro 5794
+ 328 94
+ 5796 1
= 5797 115
imp 5798 76
all 5799
imp 5800 76
+ 213 109
+ 5802 1
= 5803 5796
imp 5804 76
all 5805
imp 5806 76
+ 5796 8
= 5808 115
spec 5805 8 1877
+ 5802 18
= 5811 3722
+ 5470 1
= 5811 5813
= 5811 1
+ 94 328
+ 5 5816
+ 1 5817
+ 5469 95
+ 5470 4657
= 1 5820
= 5820 1
+ 5496 3722
+ 5498 5409
= 5824 1
+ 1 5816
+ 5 5826
spec 32 5816 5384
+ 328 3722
+ 5 5829
+ 213 5409
+ 17 5831
= 5832 25
= 5831 1
+ 1 5796
+ 5 5802
= 5836 8
spec 5645 94 5646
refl 5835
law 5839
subst 5837 5796 5816 5838 5840
+ 213 8
+ 5 5643
= 5842 5843
+ 218 8
+ 218 1
+ 5 5846
= 5845 5847
all 5848
spec 34 328 1877
spec 5849 1 5850
spec 5844 94 5851
subst 5834 5835 5826 5841 5852
refl 5830
law 5854
subst 5833 5829 5826 5853 5855
+ 5498 1
+ 17 5643
= 5857 5858
spec 5395 328 5396
spec 5859 3722 5860
subst 5825 5830 5827 5856 5861
subst 5825 5827 5818 5828 5862
+ 5496 95
+ 5498 4657
= 5865 5857
refl 5864
law 5867
subst 5866 95 3722 4944 5868
+ 1 4657
= 5820 5870
refl 5819
law 5872
subst 5871 5469 5496 5647 5873
subst 5822 5864 5823 5869 5874
subst 5822 5823 5818 5863 5875
subst 5821 5819 5818 5876 5873
+ 5816 13
+ 109 213
+ 5 17
+ 5879 5880
= 5881 1
+ 1 5496
+ 94 5883
+ 5 5498
+ 109 5885
= 5886 1
+ 94 5496
+ 1 5888
+ 109 5498
+ 5 5890
= 5891 8
+ 109 25
= 5893 5392
spec 4954 5 4955
spec 5894 328 5895
refl 5889
law 5897
subst 5892 5888 5817 5896 5898
+ 109 8
= 5900 5419
spec 4954 1 4955
spec 5901 5496 5902
subst 5887 5889 5818 5899 5903
+ 328 13
+ 94 5905
+ 213 5880
+ 109 5907
= 5908 110
= 5907 1
+ 1 5469
+ 5 5470
= 5912 8
refl 5911
law 5914
subst 5913 5469 5496 5647 5915
spec 5844 5 5851
subst 5910 5911 5883 5916 5917
refl 5906
law 5919
subst 5909 5905 5883 5918 5920
+ 5879 1
+ 109 5643
= 5922 5923
+ 5469 1
= 5925 4951
all 5926
spec 23 94 1877
spec 5927 328 5928
spec 5924 13 5929
subst 5882 5906 5884 5921 5930
subst 5882 5884 5818 5904 5931
+ 5816 8
+ 5879 18
= 5934 5922
refl 5933
law 5936
subst 5935 8 13 5201 5937
+ 1 18
= 5811 5939
refl 5808
law 5941
subst 5940 5796 5816 5838 5942
subst 5815 5933 5878 5938 5943
subst 5815 5878 5818 5932 5944
subst 5815 5818 5819 5877 5945
subst 5814 95 17 5485 5946
subst 5812 5469 109 5475 5947
mp 5809 5810 5948
intro 5949
mp 5807 1877 5950
intro 5951
gen 5952
mp 98 1877 5953
intro 5954
dne 5955
mp 5801 1877 5956
intro 5957
gen 5958
mp 113 1877 5959
intro 5960
dne 5961
intro 5962
intro 5963
gen 5964
gen 5965
gen 5966
gen 5967
mp 127 5795 5968
intro 5969
= 2370 94
imp 5971 76
all 5972
imp 5973 76
= 5900 17
spec 5972 8 1877
+ 328 18
= 5977 1
= 5977 13
= 1 109
= 1 5365
refl 4657
law 5982
subst 5981 4657 94 1877 5983
refl 94
law 5985
subst 5980 94 4657 5984 5986
+ 1 5409
+ 5365 5
= 1 5989
= 5989 1
+ 17 328
+ 5992 5
= 5993 1
+ 5 3721
spec 32 109 5384
+ 17 5469
= 5997 25
= 2370 3726
spec 15 109 1877
spec 5999 1 6000
refl 5419
law 6002
subst 5998 110 3721 6001 6003
+ 5992 1
+ 17 2370
= 6005 6006
spec 5395 109 5396
spec 6007 1 6008
subst 5994 5419 5995 6004 6009
subst 5994 5995 5988 5996 6010
= 5989 13
spec 5999 5 6000
refl 4658
law 6014
subst 6012 4657 5409 6013 6015
subst 5991 5418 5988 6011 6016
subst 5990 4658 5988 6017 6015
+ 109 13
+ 328 5880
= 6020 1
+ 5 5365
= 6022 8
refl 5870
law 6024
subst 6023 4657 5409 6013 6025
all 5844
spec 34 109 1877
spec 6027 1 6028
spec 4953 5 6029
subst 6021 5870 5988 6026 6030
= 5977 2370
refl 5900
law 6033
subst 6032 8 13 5201 6034
subst 5978 6019 5988 6031 6035
subst 5978 5988 4658 6018 6036
subst 5979 4657 94 5987 6037
subst 5978 95 17 5485 6038
mp 5975 5976 6039
intro 6040
mp 5974 1877 6041
intro 6042
gen 6043
mp 98 1877 6044
intro 6045
dne 6046
mp 4666 1877 6047
intro 6048
gen 6049
mp 98 1877 6050
intro 6051
dne 6052
intro 6053
intro 6054
gen 6055
gen 6056
gen 6057
mp 108 5970 6058
intro 6059
= 4719 1
spec 88 0 1877
= 4721 1
subst 6063 5 1 1877 4725
mp 6061 6062 6064
intro 6065
intro 6066
gen 6067
gen 6068
mp 93 6060 6069
intro 6070
spec 82 1 1877
spec 3 1 1877
mp 3 6072 6073
intro 6074
gen 6075
mp 85 6071 6076
intro 6077
= 4777 1
spec 77 0 1877
mp 6079 6080 4781
intro 6081
gen 6082
mp 80 6078 6083
intro 6084
+ 94 17
* 6086 5
= 6087 1
* 1 18
* 5 6086
= 6090 1
+ 5603 57
+ 5458 5504
= 6093 1
+ 63 57
+ 130 5504
+ 130 1
= 6096 6097
spec 59 1 1877
spec 58 5 6099
refl 6095
law 6101
subst 6098 57 52 6100 6102
+ 1 5504
= 6093 6104
spec 58 17 6099
refl 6092
law 6107
subst 6105 5603 63 6106 6108
subst 6094 6095 70 6103 6109
* 5 95
+ 5458 52
= 6111 6112
spec 67 1 1877
spec 66 17 6114
spec 6113 5 6115
subst 6091 6092 70 6110 6116
* 6086 1
* 1 6086
= 6118 6119
spec 59 18 1877
spec 6120 1 6121
subst 6088 6089 70 6117 6122
gen 6123
gen 6124
gen 6125
mp 74 6085 6126
intro 6127
* 17 5171
* 17 167
+ 62 6130
= 6129 6131
imp 65 6132
all 6133
* 5 4777
* 5 0
+ 52 6136
= 6135 6137
ind 65
* 17 4719
= 6140 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 6144 6145
* 17 0
= 1 6147
mul0 5
law 6149
refl 6136
law 6151
subst 6148 6136 0 6150 6152
refl 6143
law 6154
subst 6146 0 6136 6153 6155
= 1 6144
add0 52
law 6158
subst 6157 6143 52 6159 6155
subst 6142 6143 6137 6156 6160
= 6140 63
refl 6135
law 6163
subst 6162 4777 1 4781 6164
subst 6141 52 6137 6161 6165
mp 6138 6139 6166
* 94 5185
= 6168 1
* 17 9
s 18
* 94 6171
= 6172 1
+ 61 17
* 94 18
+ 6175 94
= 6176 1
+ 64 17
* 94 17
+ 6179 130
+ 6180 94
= 6181 1
+ 63 17
+ 62 6183
+ 130 94
+ 6179 6185
+ 6179 1
= 6186 6187
* 94 6
= 1 6189
mulS 17 1
law 6191
refl 6130
law 6193
subst 6190 6130 6183 6192 6194
refl 6184
law 6196
subst 6188 6183 6130 6195 6197
+ 6180 1
+ 6179 6097
= 6199 6200
* 109 94
+ 6202 5
+ 6203 1
+ 6202 8
= 6204 6205
all 6206
spec 23 62 1877
spec 6207 63 6208
spec 6201 17 6209
subst 6182 6184 6131 6198 6210
= 6176 3722
refl 6174
law 6213
subst 6212 61 64 1877 6214
subst 6177 6178 6131 6211 6215
mulS 17 8
law 6217
subst 6173 6174 6131 6216 6218
= 6168 5611
addS 5 1
law 6221
refl 6129
law 6223
subst 6220 5171 9 6222 6224
subst 6169 6170 6131 6219 6225
intro 6226
gen 6227
mp 6134 6167 6228
gen 6229
gen 6230
mp 68 6128 6231
intro 6232
* 5 167
= 6234 4317
imp 58 6235
all 6236
* 1 0
= 6238 48
ind 58
= 6136 1
* 0 5
= 1 6242
spec 49 1 1877
refl 48
law 6245
subst 6243 48 0 6244 6246
mul0 1
law 6248
subst 6241 0 48 6247 6249
mp 6239 6240 6250
* 17 6
= 6252 1
+ 52 5
+ 62 17
= 6255 1
+ 57 5
* 6 17
= 1 6258
spec 55 1 1877
spec 54 5 6260
refl 4317
law 6262
subst 6259 4317 6257 6261 6263
= 6255 42
refl 6254
law 6266
subst 6265 52 57 1877 6267
subst 6256 6257 4317 6264 6268
mulS 5 1
law 6270
subst 6253 6254 4317 6269 6271
intro 6272
gen 6273
mp 6237 6251 6274
gen 6275
mp 60 6233 6276
intro 6277
* 6 167
+ 6234 167
= 6279 6280
imp 54 6281
all 6282
+ 6238 0
= 4458 6284
ind 54
= 4462 1
= 0 1
+ 6136 0
= 1 6289
add0 6238
law 6291
refl 6284
law 6293
subst 6290 6284 6238 6292 6294
= 1 6136
refl 6238
law 6297
subst 6296 6238 0 6249 6298
subst 6288 6238 6284 6295 6299
subst 6287 0 6284 6300 4466
mp 6285 6286 6301
* 150 6
= 6303 1
* 150 5
+ 6305 150
= 6306 1
+ 53 6
+ 62 5
+ 6309 150
= 6310 1
+ 53 5
s 6312
+ 6309 17
s 6314
= 6315 1
+ 6254 1
s 6317
+ 6255 5
s 6319
= 6320 1
+ 6254 167
+ 6255 6
= 6323 5173
= 1 6252
refl 6234
law 6326
subst 6325 6234 6254 6271 6327
refl 6322
law 6329
subst 6324 6254 6234 6328 6330
= 1 6323
addS 6254 1
law 6333
subst 6332 6322 6318 6334 6330
subst 6321 6322 6280 6331 6335
= 6315 167
+ 6309 1
+ 6145 5
= 6338 6339
+ 6179 5
+ 6341 1
+ 6187 5
= 6342 6343
all 6344
spec 29 52 1877
spec 6345 1 6346
spec 6340 5 6347
refl 6313
law 6349
subst 6337 6312 6317 6348 6350
subst 6316 6318 6280 6336 6351
addS 53 5
law 6353
subst 6311 6313 6280 6352 6354
= 6306 5177
subst 6356 51 53 1877 4607
subst 6307 6308 6280 6355 6357
mulS 6 1
law 6359
subst 6304 4605 6280 6358 6360
intro 6361
gen 6362
mp 6283 6302 6363
gen 6364
mp 56 6278 6365
intro 6366
* 0 167
= 6368 0
imp 49 6369
all 6370
* 0 0
= 6372 0
ind 49
mul0 0
law 6375
mp 6373 6374 6376
* 0 6
= 6378 1
+ 48 0
+ 6242 0
= 6381 1
add0 48
law 6383
subst 6382 48 0 1877 6384
mulS 0 1
law 6386
subst 6379 6380 0 6385 6387
intro 6388
gen 6389
mp 6371 6377 6390
mp 50 6367 6391
intro 6392
= 95 25
imp 6394 3718
= 110 8
= 109 5
imp 6396 6397
all 6398
spec 40 17 1877
spec 6399 5 6400
spec 6395 1 6401
= 117 1
= 5264 1
spec 14 5 4771
subst 6404 13 8 6405 1877
subst 6403 42 8 6406 5307
mp 36 6402 6407
intro 6408
gen 6409
gen 6410
gen 6411
mp 47 6393 6412
intro 6413
+ 17 167
= 6415 5171
imp 6416 37
imp 38 6417
all 6418
= 4719 4777
imp 6420 86
ind 38
subst 6063 4777 1 4781 1877
subst 2917 4719 1 6423 5192
intro 6424
mp 6421 6422 6425
= 5259 9
inj 25 8
law 6428
+ 94 6
= 6430 1
subst 6431 5171 9 6222 1877
= 1 6430
addS 17 1
law 6434
refl 6415
law 6436
subst 6433 6415 5259 6435 6437
subst 5262 6415 9 6432 6438
mp 6427 6429 6439
mp 36 1877 6440
intro 6441
intro 6442
gen 6443
mp 6419 6426 6444
gen 6445
gen 6446
mp 41 6414 6447
intro 6448
+ 94 18
= 6450 1
+ 6086 5
= 6452 1
+ 5880 1
+ 17 94
+ 6455 1
+ 17 95
= 6456 6457
spec 5395 17 5396
spec 6458 1 6459
= 6452 13
spec 5275 5 5276
refl 19
law 6463
subst 6461 18 5880 6462 6464
subst 6453 6454 31 6460 6465
= 1 6452
+ 6086 1
+ 94 25
= 6468 6469
= 4658 5900
all 6471
spec 23 17 1877
spec 6472 5 6473
spec 6470 1 6474
subst 6467 19 20 6475 6464
subst 6451 19 31 6466 6476
gen 6477
gen 6478
gen 6479
mp 35 6449 6480
intro 6481
+ 17 13
+ 117 17
= 1 6484
spec 6472 1 6473
spec 5394 5 6486
refl 26
law 6488
subst 6485 26 6483 6487 6489
= 6450 95
refl 20
law 6492
subst 6491 8 13 5201 6493
subst 6451 6483 26 6490 6494
subst 6453 20 26 6495 6475
gen 6496
gen 6497
gen 6498
mp 30 6482 6499
intro 6500
+ 18 167
+ 17 5171
= 6502 6503
imp 21 6504
all 6505
+ 8 0
+ 5 4777
= 6507 6508
ind 21
+ 18 0
= 6511 1
= 18 25
= 1 4719
refl 4777
law 6515
subst 6514 4777 1 4781 6516
refl 8
law 6518
subst 6513 1 4777 6517 6519
add0 8
law 6521
subst 6512 8 6508 6520 6522
mp 6509 6510 6523
+ 6086 6
= 6525 1
s 19
s 6452
= 6528 1
s 20
s 6450
= 6531 1
+ 17 9
+ 94 6171
= 6534 95
= 1 5185
subst 6536 5171 9 6222 5232
refl 6533
law 6538
subst 6535 9 5171 6537 6539
= 1 6534
addS 17 8
law 6542
subst 6541 6533 6530 6543 6539
subst 6532 6533 6503 6540 6544
= 6528 167
refl 6527
law 6547
subst 6546 19 20 1877 6548
subst 6529 6530 6503 6545 6549
addS 18 1
law 6551
subst 6526 6527 6503 6550 6552
intro 6553
gen 6554
mp 6506 6524 6555
gen 6556
gen 6557
mp 24 6501 6558
intro 6559
+ 167 5
= 5171 6561
imp 14 6562
all 6563
= 4777 2
ind 14
+ 0 5
= 1 6567
refl 2
law 6569
subst 6568 2 1 6073 6570
subst 6061 1 2 6571 4781
mp 6565 6566 6572
= 6171 1
s 13
+ 6 17
= 1 6576
spec 11 1 1877
spec 10 5 6578
refl 6561
law 6580
subst 6577 6561 6575 6579 6581
= 6171 167
refl 9
law 6584
subst 6583 8 13 1877 6585
subst 6574 6575 6561 6582 6586
subst 5186 9 6561 6587 6222
intro 6588
gen 6589
mp 6564 6573 6590
gen 6591
mp 16 6560 6592
intro 6593
+ 6 167
s 5171
= 6595 6596
imp 10 6597
all 6598
+ 167 0
= 6600 4778
ind 10
+ 6 0
= 6603 1
subst 5135 1 4777 6517 5160
add0 167
law 6606
subst 6604 167 4778 6605 6607
mp 6601 6602 6608
+ 150 6
= 6610 1
s 7
s 5187
= 6613 1
s 9
s 6171
= 6616 167
refl 6615
law 6618
subst 6617 9 5171 6537 6619
= 6613 167
refl 6612
law 6622
subst 6621 7 9 1877 6623
subst 6614 6615 6596 6620 6624
addS 6 1
law 6626
subst 6611 6612 6596 6625 6627
intro 6628
gen 6629
mp 6599 6609 6630
gen 6631
mp 12 6594 6632
intro 6633
+ 0 167
= 6635 167
imp 3 6636
all 6637
+ 0 0
= 6639 0
ind 3
add0 0
law 6642
mp 6640 6641 6643
+ 0 6
= 6645 1
s 2
s 6567
= 6648 167
refl 6647
law 6650
subst 6649 2 1 1877 6651
addS 0 1
law 6653
subst 6646 6647 167 6652 6654
intro 6655
gen 6656
mp 6638 6644 6657
mp 4 6634 6658"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → ((n8 = ((n0 * n6) + n7)) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n0) → False)) → False) → ((n14 = ((n0 * n13) + n12)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10))))))))))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)))) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → ((n8 = ((n0 * n6) + n7)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)))) ∧ (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ n1))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n0)) ∧ (n14 = ((n0 * n13) + n12))))))))))))))))))))))))))))) :=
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
