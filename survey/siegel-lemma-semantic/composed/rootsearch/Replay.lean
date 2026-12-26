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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 1 3
= 108 13
imp 109 9
all 110
imp 111 9
v n8
= 24 113
imp 114 9
all 115
imp 116 9
* 5 25
s 118
+ 119 3
= 120 55
imp 121 9
all 122
imp 123 9
+ 60 118
= 39 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 124 130
imp 131 9
imp 48 132
imp 117 133
all 134
all 135
s 25
* 137 5
s 138
= 74 139
imp 140 9
all 141
imp 142 9
* 3 139
+ 144 32
= 13 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 143 150
imp 151 9
imp 152 9
imp 136 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
= 74 5
imp 165 9
all 166
imp 167 9
v n11
= 24 169
imp 170 9
all 171
imp 172 9
imp 173 69
all 174
all 175
+ 75 3
v n9
s 178
* 179 5
s 180
= 177 181
imp 182 9
all 183
imp 184 9
* 3 181
+ 186 39
= 13 187
imp 188 9
all 189
imp 190 9
imp 191 9
imp 185 192
imp 193 9
imp 194 9
imp 176 195
imp 196 9
imp 197 9
imp 22 198
imp 199 9
imp 200 9
all 201
imp 202 9
imp 203 9
all 204
imp 205 9
s 49
* 5 207
s 208
+ 209 3
= 210 55
imp 211 9
all 212
imp 213 9
+ 60 208
= 39 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 214 220
imp 221 9
imp 48 222
imp 173 223
all 224
all 225
= 74 181
imp 227 9
all 228
imp 229 9
+ 186 32
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 230 236
imp 237 9
imp 238 9
imp 226 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
+ 13 3
= 251 25
imp 252 9
all 253
imp 254 9
+ 137 3
= 256 5
imp 257 9
all 258
imp 259 9
imp 260 9
imp 255 261
imp 262 9
imp 263 9
imp 250 264
imp 265 9
imp 266 9
imp 206 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 168 278
imp 164 279
all 280
all 281
imp 112 282
all 283
all 284
imp 107 285"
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
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 147 5
imp 161 76
all 162
imp 163 76
imp 91 76
imp 164 165
all 166
all 167
= 1 0
imp 169 76
s 1
= 5 171
imp 172 76
all 173
imp 174 76
imp 170 175
all 176
imp 95 76
= 8 17
imp 179 76
all 180
imp 181 76
imp 178 182
all 183
all 184
imp 165 164
imp 95 186
all 187
all 188
imp 182 91
imp 95 190
all 191
all 192
s 0
+ 194 1
= 195 6
imp 196 76
all 197
imp 198 76
all 199
s 99
= 7 201
imp 202 76
all 203
imp 204 76
* 201 1
+ 206 5
= 207 17
imp 208 76
all 209
imp 210 76
imp 211 76
imp 205 212
imp 213 76
imp 214 76
all 215
imp 216 76
all 217
all 218
* 146 99
s 220
= 7 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 5
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
* 1 221
+ 235 5
= 114 236
imp 237 76
all 238
imp 239 76
imp 240 76
imp 225 241
imp 242 76
imp 234 243
all 244
all 245
all 246
all 247
imp 243 76
all 249
imp 250 76
all 251
all 252
all 253
= 7 17
imp 255 76
all 256
imp 257 76
imp 178 258
all 259
all 260
s 114
+ 262 1
v n5
s 264
= 263 265
imp 266 76
all 267
imp 268 76
* 262 5
+ 270 99
= 271 264
* 262 1
+ 273 17
= 274 264
imp 275 182
imp 272 276
imp 269 277
all 278
all 279
all 280
all 281
all 282
all 283
= 147 201
imp 285 76
all 286
imp 287 76
+ 206 17
= 289 114
imp 290 76
all 291
imp 292 76
imp 293 76
imp 288 294
imp 295 76
= 207 114
imp 297 76
all 298
imp 299 76
imp 300 76
imp 205 301
imp 302 76
imp 303 91
imp 296 304
all 305
all 306
all 307
all 308
imp 243 234
all 310
all 311
all 312
all 313
* 201 114
s 315
= 147 316
imp 317 76
all 318
imp 319 76
* 1 316
+ 321 17
= 264 322
imp 323 76
all 324
imp 325 76
imp 326 76
imp 320 327
imp 328 76
= 7 316
imp 330 76
all 331
imp 332 76
+ 321 5
= 264 334
imp 335 76
all 336
imp 337 76
imp 338 76
imp 333 339
imp 340 76
imp 341 91
imp 329 342
all 343
all 344
all 345
all 346
all 347
s 194
+ 349 1
* 194 5
s 351
= 350 352
imp 353 76
all 354
imp 355 76
* 1 352
+ 357 194
= 17 358
imp 359 76
all 360
imp 361 76
imp 362 76
imp 356 363
imp 364 76
v n6
s 366
= 147 367
imp 368 76
all 369
imp 370 76
v n7
* 5 372
s 373
+ 374 1
s 146
* 376 99
s 377
= 375 378
imp 379 76
all 380
imp 381 76
* 1 378
+ 383 373
= 114 384
imp 385 76
all 386
imp 387 76
imp 388 76
imp 382 389
imp 390 76
imp 243 391
imp 371 392
all 393
all 394
+ 201 1
s 262
* 397 5
s 398
= 396 399
imp 400 76
all 401
imp 402 76
* 1 399
+ 404 99
= 17 405
imp 406 76
all 407
imp 408 76
imp 409 76
imp 403 410
imp 411 76
imp 412 76
imp 395 413
imp 414 76
imp 415 76
imp 365 416
imp 417 76
imp 418 76
all 419
imp 420 76
imp 421 76
all 422
imp 423 76
= 147 372
imp 425 76
all 426
imp 427 76
v n8
* 5 429
s 430
+ 431 1
= 432 378
imp 433 76
all 434
imp 435 76
+ 383 430
= 114 437
imp 438 76
all 439
imp 440 76
imp 441 76
imp 436 442
imp 443 76
imp 243 444
imp 428 445
all 446
all 447
* 265 5
s 449
= 396 450
imp 451 76
all 452
imp 453 76
* 1 450
+ 455 99
= 17 456
imp 457 76
all 458
imp 459 76
imp 460 76
imp 454 461
imp 462 76
imp 463 76
imp 448 464
imp 465 76
imp 466 76
imp 365 467
imp 468 76
imp 469 76
all 470
imp 471 76
imp 472 76
all 473
imp 474 76
* 1 99
= 5 476
imp 477 76
imp 475 478
imp 479 76
imp 480 76
all 481
imp 482 76
imp 424 483
all 484
all 485
all 486
* 5 0
s 488
+ 489 1
= 490 378
imp 491 76
all 492
imp 493 76
+ 383 488
= 114 495
imp 496 76
all 497
imp 498 76
imp 499 76
imp 494 500
imp 501 76
imp 243 502
imp 371 503
all 504
all 505
imp 506 413
imp 507 76
imp 508 76
imp 365 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 514 76
all 515
imp 516 76
imp 517 169
all 518
all 519
= 147 366
imp 521 76
all 522
imp 523 76
imp 524 392
all 525
all 526
s 270
= 396 528
imp 529 76
all 530
imp 531 76
* 1 528
+ 533 99
= 17 534
imp 535 76
all 536
imp 537 76
imp 538 76
imp 532 539
imp 540 76
imp 541 76
imp 527 542
imp 543 76
imp 544 76
imp 365 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
imp 553 76
all 554
imp 555 76
all 556
all 557
imp 558 557
all 559
= 195 17
imp 561 76
all 562
imp 563 76
= 147 429
imp 565 76
all 566
imp 567 76
* 5 366
s 569
+ 570 1
= 571 378
imp 572 76
all 573
imp 574 76
+ 383 569
= 114 576
imp 577 76
all 578
imp 579 76
imp 580 76
imp 575 581
imp 582 76
imp 243 583
imp 568 584
all 585
all 586
* 367 5
s 588
= 396 589
imp 590 76
all 591
imp 592 76
* 1 589
+ 594 99
= 17 595
imp 596 76
all 597
imp 598 76
imp 599 76
imp 593 600
imp 601 76
imp 602 76
imp 587 603
imp 604 76
imp 605 76
imp 365 606
imp 607 76
imp 608 76
all 609
imp 610 76
imp 611 76
all 612
imp 613 76
= 396 5
imp 615 76
all 616
imp 617 76
v n11
= 147 619
imp 620 76
all 621
imp 622 76
imp 623 392
all 624
all 625
v n9
s 627
* 628 5
s 629
= 263 630
imp 631 76
all 632
imp 633 76
* 1 630
+ 635 114
= 17 636
imp 637 76
all 638
imp 639 76
imp 640 76
imp 634 641
imp 642 76
imp 643 76
imp 626 644
imp 645 76
imp 646 76
imp 365 647
imp 648 76
imp 649 76
all 650
imp 651 76
imp 652 76
all 653
imp 654 76
s 372
* 5 656
s 657
+ 658 1
= 659 378
imp 660 76
all 661
imp 662 76
+ 383 657
= 114 664
imp 665 76
all 666
imp 667 76
imp 668 76
imp 663 669
imp 670 76
imp 243 671
imp 623 672
all 673
all 674
= 396 630
imp 676 76
all 677
imp 678 76
+ 635 99
= 17 680
imp 681 76
all 682
imp 683 76
imp 684 76
imp 679 685
imp 686 76
imp 687 76
imp 675 688
imp 689 76
imp 690 76
imp 365 691
imp 692 76
imp 693 76
all 694
imp 695 76
imp 696 76
all 697
imp 698 76
= 25 366
imp 700 76
all 701
imp 702 76
+ 367 1
= 704 5
imp 705 76
all 706
imp 707 76
imp 708 76
imp 703 709
imp 710 76
imp 711 76
imp 699 712
imp 713 76
imp 714 76
imp 655 715
imp 716 76
imp 717 76
all 718
imp 719 76
imp 720 76
all 721
imp 722 76
imp 723 76
all 724
imp 725 76
imp 618 726
imp 614 727
all 728
all 729
imp 564 730
imp 558 731
all 732
all 733
= 195 99
imp 735 76
all 736
imp 737 76
= 147 627
imp 739 76
all 740
imp 741 76
imp 742 584
all 743
all 744
* 656 5
s 746
= 396 747
imp 748 76
all 749
imp 750 76
* 1 747
+ 752 99
= 17 753
imp 754 76
all 755
imp 756 76
imp 757 76
imp 751 758
imp 759 76
imp 760 76
imp 745 761
imp 762 76
imp 763 76
imp 365 764
imp 765 76
imp 766 76
all 767
imp 768 76
imp 769 76
all 770
imp 771 76
v n12
= 147 773
imp 774 76
all 775
imp 776 76
imp 777 392
all 778
all 779
v n10
s 781
* 782 5
s 783
= 263 784
imp 785 76
all 786
imp 787 76
* 1 784
+ 789 114
= 17 790
imp 791 76
all 792
imp 793 76
imp 794 76
imp 788 795
imp 796 76
imp 797 76
imp 780 798
imp 799 76
imp 800 76
imp 365 801
imp 802 76
imp 803 76
all 804
imp 805 76
imp 806 76
all 807
imp 808 76
imp 777 672
all 810
all 811
= 396 784
imp 813 76
all 814
imp 815 76
+ 789 99
= 17 817
imp 818 76
all 819
imp 820 76
imp 821 76
imp 816 822
imp 823 76
imp 824 76
imp 812 825
imp 826 76
imp 827 76
imp 365 828
imp 829 76
imp 830 76
all 831
imp 832 76
imp 833 76
all 834
imp 835 76
imp 836 712
imp 837 76
imp 838 76
imp 809 839
imp 840 76
imp 841 76
all 842
imp 843 76
imp 844 76
all 845
imp 846 76
imp 847 76
all 848
imp 849 76
imp 618 850
imp 772 851
all 852
all 853
imp 738 854
imp 558 855
hyp
spec 733 5 857
spec 856 1 858
mp 558 859 857
gen 860
gen 861
intro 862
intro 863
* 5 367
s 865
+ 866 1
= 867 378
imp 868 76
all 869
imp 870 76
+ 383 865
= 114 872
imp 873 76
all 874
imp 875 76
imp 876 76
imp 871 877
imp 878 76
imp 243 879
imp 568 880
all 881
all 882
imp 883 603
imp 884 76
imp 885 76
imp 365 886
imp 887 76
imp 888 76
all 889
imp 890 76
imp 891 76
all 892
imp 893 76
imp 894 727
all 895
imp 729 896
all 897
imp 428 503
all 899
all 900
imp 901 464
imp 902 76
imp 903 76
imp 365 904
imp 905 76
imp 906 76
all 907
imp 908 76
imp 909 76
all 910
imp 911 76
= 147 781
imp 913 76
all 914
imp 915 76
imp 916 392
all 917
all 918
s 429
* 920 5
s 921
= 263 922
imp 923 76
all 924
imp 925 76
* 1 922
+ 927 114
= 17 928
imp 929 76
all 930
imp 931 76
imp 932 76
imp 926 933
imp 934 76
imp 935 76
imp 919 936
imp 937 76
imp 938 76
imp 365 939
imp 940 76
imp 941 76
all 942
imp 943 76
imp 944 76
all 945
imp 946 76
imp 916 672
all 948
all 949
= 396 922
imp 951 76
all 952
imp 953 76
+ 927 99
= 17 955
imp 956 76
all 957
imp 958 76
imp 959 76
imp 954 960
imp 961 76
imp 962 76
imp 950 963
imp 964 76
imp 965 76
imp 365 966
imp 967 76
imp 968 76
all 969
imp 970 76
imp 971 76
all 972
imp 973 76
= 25 264
imp 975 76
all 976
imp 977 76
+ 265 1
= 979 5
imp 980 76
all 981
imp 982 76
imp 983 76
imp 978 984
imp 985 76
imp 986 76
imp 974 987
imp 988 76
imp 989 76
imp 947 990
imp 991 76
imp 992 76
all 993
imp 994 76
imp 995 76
all 996
imp 997 76
imp 998 76
all 999
imp 1000 76
imp 164 1001
imp 912 1002
all 1003
ind 729
= 99 171
imp 1006 76
all 1007
= 17 0
imp 1009 76
spec 176 17 857
= 0 17
= 195 5
imp 1013 76
all 1014
imp 1015 76
= 0 1
imp 1017 76
imp 1016 1018
spec 167 0 857
spec 1019 17 1020
mp 738 1021 857
= 1 99
refl 17
law 1024
subst 1023 17 0 857 1025
mp 1012 1022 1026
intro 1027
mp 1010 1011 1028
= 5 0
= 396 99
imp 1031 76
all 1032
imp 1033 76
spec 159 17 857
= 25 99
imp 1036 76
all 1037
imp 1038 76
= 396 17
imp 1040 76
all 1041
imp 1042 76
= 263 99
imp 1044 76
all 1045
imp 1046 76
= 263 5
imp 1048 76
all 1049
imp 1050 76
imp 108 1051
imp 1047 1052
= 979 17
imp 1054 76
all 1055
imp 1056 76
imp 95 983
imp 1057 1058
all 1059
spec 112 146 857
spec 1060 5 1061
spec 1053 17 1062
mp 1043 1063 857
= 8 114
imp 1065 76
all 1066
imp 1067 76
= 1 17
refl 5
law 1070
subst 1069 5 0 857 1071
spec 84 17 857
subst 1068 0 5 1072 1073
mp 1039 1064 1074
mp 1034 1035 1075
intro 1076
dne 1077
intro 1078
= 147 265
imp 1080 76
all 1081
imp 1082 76
imp 1083 503
all 1084
all 1085
s 201
* 1087 5
s 1088
= 263 1089
imp 1090 76
all 1091
imp 1092 76
* 1 1089
+ 1094 114
= 17 1095
imp 1096 76
all 1097
imp 1098 76
imp 1099 76
imp 1093 1100
imp 1101 76
imp 1102 76
imp 1086 1103
imp 1104 76
imp 1105 76
imp 365 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
imp 1111 76
all 1112
imp 1113 76
spec 519 1 857
spec 518 5 1115
= 147 264
imp 1117 76
all 1118
imp 1119 76
imp 1120 503
all 1121
all 1122
* 201 5
s 1124
= 979 1125
imp 1126 76
all 1127
imp 1128 76
* 1 1125
+ 1130 264
= 17 1131
imp 1132 76
all 1133
imp 1134 76
imp 1135 76
imp 1129 1136
imp 1137 76
imp 1138 76
imp 1123 1139
imp 1140 76
imp 1141 76
imp 365 1142
imp 1143 76
imp 1144 76
all 1145
imp 1146 76
imp 1147 76
all 1148
imp 1149 76
subst 1150 99 171 857 857
mp 1114 1116 1151
mp 1030 1079 1152
mp 726 857 1153
intro 1154
gen 1155
mp 1008 1029 1156
intro 1157
dne 1158
intro 1159
intro 1160
gen 1161
mp 1004 1005 1162
imp 742 392
all 1164
all 1165
imp 1166 761
imp 1167 76
imp 1168 76
imp 365 1169
imp 1170 76
imp 1171 76
all 1172
imp 1173 76
imp 1174 76
all 1175
imp 1176 76
imp 1177 76
all 1178
imp 524 445
all 1180
all 1181
imp 1182 542
imp 1183 76
imp 1184 76
imp 365 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1193 76
all 1194
imp 1195 76
spec 559 5 857
mp 558 1197 857
spec 1196 99 1198
= 25 372
imp 1200 76
all 1201
imp 1202 76
+ 656 1
= 1204 5
imp 1205 76
all 1206
imp 1207 76
imp 1208 76
imp 1203 1209
imp 1210 76
imp 1211 76
imp 836 1212
imp 1213 76
imp 1214 76
imp 809 1215
imp 1216 76
imp 1217 76
all 1218
imp 1219 76
imp 1220 76
all 1221
imp 1222 76
imp 1223 76
all 1224
imp 1225 76
imp 1068 76
imp 916 445
all 1228
all 1229
imp 1230 963
imp 1231 76
imp 1232 76
imp 365 1233
imp 1234 76
imp 1235 76
all 1236
imp 1237 76
imp 1238 76
all 1239
imp 1240 76
v n13
= 147 1242
imp 1243 76
all 1244
imp 1245 76
imp 1246 392
all 1247
all 1248
s 619
* 1250 5
s 1251
= 263 1252
imp 1253 76
all 1254
imp 1255 76
* 1 1252
+ 1257 114
= 17 1258
imp 1259 76
all 1260
imp 1261 76
imp 1262 76
imp 1256 1263
imp 1264 76
imp 1265 76
imp 1249 1266
imp 1267 76
imp 1268 76
imp 365 1269
imp 1270 76
imp 1271 76
all 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
imp 1246 672
all 1278
all 1279
= 396 1252
imp 1281 76
all 1282
imp 1283 76
+ 1257 99
= 17 1285
imp 1286 76
all 1287
imp 1288 76
imp 1289 76
imp 1284 1290
imp 1291 76
imp 1292 76
imp 1280 1293
imp 1294 76
imp 1295 76
imp 365 1296
imp 1297 76
imp 1298 76
all 1299
imp 1300 76
imp 1301 76
all 1302
imp 1303 76
= 25 429
imp 1305 76
all 1306
imp 1307 76
+ 920 1
= 1309 5
imp 1310 76
all 1311
imp 1312 76
imp 1313 76
imp 1308 1314
imp 1315 76
imp 1316 76
imp 1304 1317
imp 1318 76
imp 1319 76
imp 1277 1320
imp 1321 76
imp 1322 76
all 1323
imp 1324 76
imp 1325 76
all 1326
imp 1327 76
imp 1328 76
all 1329
imp 1330 76
imp 983 1331
imp 1241 1332
spec 1333 1 857
mp 1177 1334 857
mp 1051 1335 857
intro 1336
spec 260 1 857
spec 259 99 1338
mp 1227 1339 857
mp 1051 1337 1340
mp 1226 857 1341
intro 1342
* 5 627
s 1344
+ 1345 1
= 1346 378
imp 1347 76
all 1348
imp 1349 76
+ 383 1344
= 114 1351
imp 1352 76
all 1353
imp 1354 76
imp 1355 76
imp 1350 1356
imp 1357 76
imp 243 1358
imp 623 1359
all 1360
all 1361
imp 1362 644
imp 1363 76
imp 1364 76
imp 365 1365
imp 1366 76
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
all 1371
imp 1372 76
* 5 628
s 1374
+ 1375 1
= 1376 378
imp 1377 76
all 1378
imp 1379 76
+ 383 1374
= 114 1381
imp 1382 76
all 1383
imp 1384 76
imp 1385 76
imp 1380 1386
imp 1387 76
imp 243 1388
imp 623 1389
all 1390
all 1391
imp 1392 688
imp 1393 76
imp 1394 76
imp 365 1395
imp 1396 76
imp 1397 76
all 1398
imp 1399 76
imp 1400 76
all 1401
imp 1402 76
imp 1403 712
imp 1404 76
imp 1405 76
imp 1373 1406
imp 1407 76
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
all 1412
imp 1413 76
spec 1224 17 857
imp 1230 936
imp 1416 76
imp 1417 76
imp 365 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
* 5 920
s 1427
+ 1428 1
= 1429 378
imp 1430 76
all 1431
imp 1432 76
+ 383 1427
= 114 1434
imp 1435 76
all 1436
imp 1437 76
imp 1438 76
imp 1433 1439
imp 1440 76
imp 243 1441
imp 916 1442
all 1443
all 1444
imp 1445 963
imp 1446 76
imp 1447 76
imp 365 1448
imp 1449 76
imp 1450 76
all 1451
imp 1452 76
imp 1453 76
all 1454
imp 1455 76
imp 1456 987
imp 1457 76
imp 1458 76
imp 1426 1459
imp 1460 76
imp 1461 76
all 1462
imp 1463 76
spec 1412 1 857
imp 742 672
all 1466
all 1467
= 263 747
imp 1469 76
all 1470
imp 1471 76
+ 752 114
= 17 1473
imp 1474 76
all 1475
imp 1476 76
imp 1477 76
imp 1472 1478
imp 1479 76
imp 1480 76
imp 1468 1481
imp 1482 76
imp 1483 76
imp 365 1484
imp 1485 76
imp 1486 76
all 1487
imp 1488 76
imp 1489 76
all 1490
imp 1491 76
= 263 17
imp 1493 76
all 1494
imp 1495 76
imp 1496 76
imp 1068 1497
imp 1498 76
imp 1499 76
imp 1492 1500
imp 1501 76
imp 1502 76
imp 1177 1503
imp 1504 76
spec 1462 5 857
mp 1177 857 857
mp 1492 857 857
mp 1068 857 857
mp 1496 1509 857
intro 1510
mp 1499 1508 1511
intro 1512
mp 1502 1507 1513
intro 1514
mp 1505 1506 1515
intro 1516
mp 1464 1465 1517
intro 1518
mp 1414 1415 1519
intro 1520
mp 1226 857 1521
intro 1522
mp 1227 1343 1523
intro 1524
dne 1525
mp 1226 857 1526
intro 1527
gen 1528
mp 1179 1199 1529
intro 1530
dne 1531
intro 1532
intro 1533
gen 1534
intro 1535
gen 1536
mp 898 1163 1537
intro 1538
intro 1539
gen 1540
gen 1541
mp 734 864 1542
intro 1543
spec 557 1 857
intro 1545
gen 1546
mp 560 1544 1547
intro 1548
* 1 0
= 5 1550
imp 1551 76
imp 912 1552
imp 1553 76
imp 1554 76
all 1555
= 147 656
imp 1557 76
all 1558
imp 1559 76
imp 1560 503
all 1561
all 1562
s 265
* 1564 5
s 1565
= 396 1566
imp 1567 76
all 1568
imp 1569 76
* 1 1566
+ 1571 99
= 17 1572
imp 1573 76
all 1574
imp 1575 76
imp 1576 76
imp 1570 1577
imp 1578 76
imp 1579 76
imp 1563 1580
imp 1581 76
imp 1582 76
imp 365 1583
imp 1584 76
imp 1585 76
all 1586
imp 1587 76
imp 1588 76
all 1589
imp 1590 76
imp 568 503
all 1592
all 1593
imp 1594 603
imp 1595 76
imp 1596 76
imp 365 1597
imp 1598 76
imp 1599 76
all 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
imp 1605 1552
imp 1606 76
imp 1607 76
all 1608
imp 1609 76
imp 1591 1610
imp 1556 76
imp 517 1612
all 1613
spec 486 0 857
spec 1614 5 1615
spec 1611 1 1616
mp 517 1617 857
= 17 1
mul0 1
law 1620
subst 1619 1550 0 1621 857
intro 1622
mp 1551 857 857
intro 1624
intro 1625
mp 1553 857 1626
intro 1627
dne 1628
mp 1551 1623 1629
intro 1630
mp 912 857 857
intro 1632
intro 1633
mp 1553 857 1634
intro 1635
dne 1636
mp 912 1631 1637
intro 1638
mp 1554 1639 857
mp 1030 857 1640
intro 1641
gen 1642
mp 1556 1618 1643
intro 1644
dne 1645
intro 1646
gen 1647
gen 1648
mp 520 1549 1649
intro 1650
imp 568 1359
all 1652
all 1653
imp 1654 603
imp 1655 76
imp 1656 76
imp 365 1657
imp 1658 76
imp 1659 76
all 1660
imp 1661 76
imp 1662 76
all 1663
imp 1664 76
* 1 114
= 17 1666
imp 1667 76
imp 1665 1668
imp 1669 76
imp 1670 76
all 1671
imp 1672 76
* 5 781
s 1674
+ 1675 1
= 1676 378
imp 1677 76
all 1678
imp 1679 76
+ 383 1674
= 114 1681
imp 1682 76
all 1683
imp 1684 76
imp 1685 76
imp 1680 1686
imp 1687 76
imp 243 1688
imp 742 1689
all 1690
all 1691
imp 1692 761
imp 1693 76
imp 1694 76
imp 365 1695
imp 1696 76
imp 1697 76
all 1698
imp 1699 76
imp 1700 76
all 1701
imp 1702 76
* 1 264
= 99 1704
imp 1705 76
imp 1703 1706
imp 1707 76
imp 1708 76
all 1709
imp 1710 76
* 265 17
s 1712
= 7 1713
imp 1714 76
all 1715
imp 1716 76
* 1 1713
+ 1718 5
= 99 1719
imp 1720 76
all 1721
imp 1722 76
imp 1723 76
imp 1717 1724
imp 1725 76
imp 1726 76
all 1727
= 264 236
imp 1729 76
all 1730
imp 1731 76
imp 1732 76
imp 225 1733
imp 1734 76
imp 1735 76
all 1736
imp 1737 76
all 1738
spec 253 5 857
spec 1739 1 1740
spec 251 99 1741
* 5 619
s 1743
+ 1744 1
= 1745 378
imp 1746 76
all 1747
imp 1748 76
+ 383 1743
= 114 1750
imp 1751 76
all 1752
imp 1753 76
imp 1754 76
imp 1749 1755
imp 1756 76
imp 243 1757
imp 916 1758
all 1759
all 1760
imp 1761 963
imp 1762 76
imp 1763 76
imp 365 1764
imp 1765 76
imp 1766 76
all 1767
imp 1768 76
imp 1769 76
all 1770
imp 1771 76
* 1 366
= 114 1773
imp 1774 76
imp 1772 1775
imp 1776 76
imp 1777 76
all 1778
imp 1779 76
spec 1778 1 857
= 114 358
imp 1782 76
all 1783
imp 1784 76
imp 1785 76
imp 356 1786
imp 1787 76
= 366 236
imp 1789 76
all 1790
imp 1791 76
imp 1792 76
imp 225 1793
imp 1794 76
= 366 1351
imp 1796 76
all 1797
imp 1798 76
imp 1799 76
imp 1350 1800
imp 1801 76
imp 1795 1802
imp 568 1803
all 1804
all 1805
= 147 589
imp 1807 76
all 1808
imp 1809 76
+ 594 17
= 114 1811
imp 1812 76
all 1813
imp 1814 76
imp 1815 76
imp 1810 1816
imp 1817 76
imp 1818 76
imp 1806 1819
imp 1820 76
imp 1821 76
imp 1788 1822
imp 1823 76
imp 1824 76
all 1825
imp 1826 76
spec 1701 17 857
* 194 17
s 1829
= 350 1830
imp 1831 76
all 1832
imp 1833 76
* 1 1830
+ 1835 194
= 99 1836
imp 1837 76
all 1838
imp 1839 76
imp 1840 76
imp 1834 1841
imp 1842 76
* 146 114
s 1844
= 7 1845
imp 1846 76
all 1847
imp 1848 76
* 1 1845
+ 1850 5
= 264 1851
imp 1852 76
all 1853
imp 1854 76
imp 1855 76
imp 1849 1856
imp 1857 76
* 376 114
s 1859
= 432 1860
imp 1861 76
all 1862
imp 1863 76
* 1 1860
+ 1865 430
= 264 1866
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
imp 1864 1871
imp 1872 76
imp 1858 1873
imp 428 1874
all 1875
all 1876
imp 1877 1727
imp 1878 76
imp 1879 76
imp 1843 1880
imp 1881 76
spec 1825 5 857
mp 1843 857 857
= 396 920
imp 1885 76
all 1886
imp 1887 76
* 201 264
s 1889
= 7 1890
imp 1891 76
all 1892
imp 1893 76
* 1 1890
+ 1895 5
= 366 1896
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
imp 1894 1901
imp 1902 76
* 1087 264
s 1904
= 1346 1905
imp 1906 76
all 1907
imp 1908 76
* 1 1905
+ 1910 1344
= 366 1911
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1909 1916
imp 1917 76
imp 1903 1918
imp 1888 1919
= 147 628
imp 1921 76
all 1922
imp 1923 76
* 146 366
s 1925
= 7 1926
imp 1927 76
all 1928
imp 1929 76
* 1 1926
+ 1931 5
= 372 1932
imp 1933 76
all 1934
imp 1935 76
imp 1936 76
imp 1930 1937
imp 1938 76
* 376 366
s 1940
= 1676 1941
imp 1942 76
all 1943
imp 1944 76
* 1 1941
+ 1946 1674
= 372 1947
imp 1948 76
all 1949
imp 1950 76
imp 1951 76
imp 1945 1952
imp 1953 76
imp 1939 1954
imp 1924 1955
all 1956
spec 1957 5 857
spec 1920 1 1958
+ 372 1
= 1960 656
imp 1961 76
all 1962
imp 1963 76
= 396 429
imp 1965 76
all 1966
imp 1967 76
+ 429 1
= 1969 5
imp 1970 76
all 1971
imp 1972 76
imp 1973 618
imp 1968 1974
imp 95 1051
imp 1496 1976
all 1977
spec 112 6 857
spec 1978 366 1979
spec 1975 367 1980
mp 428 1981 857
spec 89 366 857
mp 1964 1982 1983
mp 1560 1959 1984
mp 1858 1985 857
intro 1986
intro 1987
gen 1988
gen 1989
mp 1877 857 1990
mp 1726 1991 857
intro 1992
mp 1879 1884 1993
intro 1994
mp 1882 1883 1995
intro 1996
mp 1827 1828 1997
intro 1998
mp 1703 857 1999
* 1564 17
s 2001
= 571 2002
imp 2003 76
all 2004
imp 2005 76
* 1 2002
+ 2007 569
= 99 2008
imp 2009 76
all 2010
imp 2011 76
imp 2012 76
imp 2006 2013
imp 2014 76
= 263 2002
imp 2016 76
all 2017
imp 2018 76
+ 2007 114
= 99 2020
imp 2021 76
all 2022
imp 2023 76
imp 2024 76
imp 2019 2025
imp 2026 76
s 367
* 2028 99
s 2029
= 979 2030
imp 2031 76
all 2032
imp 2033 76
* 1 2030
+ 2035 264
= 114 2036
imp 2037 76
all 2038
imp 2039 76
imp 2040 76
imp 2034 2041
imp 2042 76
= 7 2030
imp 2044 76
all 2045
imp 2046 76
+ 2035 5
= 114 2048
imp 2049 76
all 2050
imp 2051 76
imp 2052 76
imp 2047 2053
imp 2054 76
= 114 1
imp 2055 2056
imp 2043 2057
s 656
* 2059 114
s 2060
= 147 2061
imp 2062 76
all 2063
imp 2064 76
* 1 2061
+ 2066 17
= 264 2067
imp 2068 76
all 2069
imp 2070 76
imp 2071 76
imp 2065 2072
imp 2073 76
= 7 2061
imp 2075 76
all 2076
imp 2077 76
+ 2066 5
= 264 2079
imp 2080 76
all 2081
imp 2082 76
imp 2083 76
imp 2078 2084
imp 2085 76
imp 2086 91
imp 2074 2087
all 2088
= 147 1890
imp 2090 76
all 2091
imp 2092 76
+ 1895 17
= 366 2094
imp 2095 76
all 2096
imp 2097 76
imp 2098 76
imp 2093 2099
imp 2100 76
imp 1903 91
imp 2101 2102
all 2103
all 2104
= 372 322
imp 2106 76
all 2107
imp 2108 76
imp 2109 76
imp 320 2110
imp 2111 76
= 372 334
imp 2113 76
all 2114
imp 2115 76
imp 2116 76
imp 333 2117
imp 2118 76
imp 2119 91
imp 2112 2120
all 2121
all 2122
all 2123
spec 347 17 857
spec 2124 5 2125
spec 2105 262 2126
spec 2089 99 2127
spec 2058 1704 2128
mp 2027 2129 857
= 979 265
imp 2131 76
all 2132
imp 2133 76
= 704 367
imp 2135 76
all 2136
imp 2137 76
* 367 99
s 2139
= 7 2140
imp 2141 76
all 2142
imp 2143 76
* 1 2140
+ 2145 5
= 114 2146
imp 2147 76
all 2148
imp 2149 76
imp 2150 76
imp 2144 2151
imp 2152 76
= 375 2030
imp 2154 76
all 2155
imp 2156 76
+ 2035 373
= 114 2158
imp 2159 76
all 2160
imp 2161 76
imp 2162 76
imp 2157 2163
imp 2164 76
imp 2153 2165
imp 2138 2166
imp 1560 1874
all 2168
spec 2169 114 857
spec 2167 1 2170
spec 79 262 857
mp 2134 2171 2172
mp 1726 2173 857
mp 2015 2130 2174
mp 1705 2000 2175
intro 2176
mp 1708 1781 2177
intro 2178
mp 1780 857 2179
intro 2180
gen 2181
mp 1728 1742 2182
intro 2183
dne 2184
intro 2185
mp 412 857 857
intro 2187
intro 2188
mp 414 857 2189
intro 2190
dne 2191
mp 412 2186 2192
intro 2193
mp 395 857 857
intro 2195
intro 2196
mp 414 857 2197
intro 2198
dne 2199
mp 395 2194 2200
intro 2201
mp 415 857 857
intro 2203
intro 2204
mp 417 857 2205
intro 2206
dne 2207
mp 415 2202 2208
intro 2209
mp 365 857 857
intro 2211
intro 2212
mp 417 857 2213
intro 2214
dne 2215
mp 365 2210 2216
intro 2217
mp 418 2218 857
mp 1711 857 2219
intro 2220
gen 2221
mp 420 857 2222
intro 2223
dne 2224
mp 1673 857 2225
intro 2226
gen 2227
mp 423 857 2228
intro 2229
dne 2230
intro 2231
gen 2232
gen 2233
gen 2234
mp 487 1651 2235
intro 2236
* 316 1
+ 2238 5
= 2239 264
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 333 2244
imp 2245 76
+ 2238 17
= 2247 264
imp 2248 76
all 2249
imp 2250 76
imp 2251 76
imp 320 2252
imp 2253 76
* 262 264
s 2255
= 396 2256
imp 2257 76
all 2258
imp 2259 76
* 2256 1
+ 2261 99
= 2262 366
imp 2263 76
all 2264
imp 2265 76
imp 2266 76
imp 2260 2267
imp 2268 76
= 7 2256
imp 2270 76
all 2271
imp 2272 76
+ 2261 5
= 2274 366
imp 2275 76
all 2276
imp 2277 76
imp 2278 76
imp 2273 2279
imp 2280 76
imp 2281 1619
imp 2269 2282
* 265 366
s 2284
= 147 2285
imp 2286 76
all 2287
imp 2288 76
* 2285 1
+ 2290 17
= 2291 372
imp 2292 76
all 2293
imp 2294 76
imp 2295 76
imp 2289 2296
imp 2297 76
= 7 2285
imp 2299 76
all 2300
imp 2301 76
+ 2290 5
= 2303 372
imp 2304 76
all 2305
imp 2306 76
imp 2307 76
imp 2302 2308
imp 2309 76
imp 2310 91
imp 2298 2311
all 2312
= 289 429
imp 2314 76
all 2315
imp 2316 76
imp 2317 76
imp 288 2318
imp 2319 76
= 207 429
imp 2321 76
all 2322
imp 2323 76
imp 2324 76
imp 205 2325
imp 2326 76
imp 2327 91
imp 2320 2328
all 2329
all 2330
spec 308 114 857
spec 2331 220 2332
spec 2313 5 2333
spec 2283 1 2334
* 1 2256
+ 2336 5
= 366 2337
imp 2338 76
all 2339
imp 2340 76
imp 2341 76
imp 2273 2342
imp 2343 76
imp 2344 2281
* 1926 1
+ 2346 5
= 2347 372
imp 2348 76
all 2349
imp 2350 76
imp 2351 76
imp 1930 2352
imp 2353 76
imp 1939 2354
all 2355
= 429 236
imp 2357 76
all 2358
imp 2359 76
imp 2360 76
imp 225 2361
imp 2362 76
= 227 429
imp 2364 76
all 2365
imp 2366 76
imp 2367 76
imp 225 2368
imp 2369 76
imp 2363 2370
all 2371
all 2372
spec 313 114 857
spec 2373 99 2374
spec 2356 17 2375
spec 2345 5 2376
mp 329 2377 857
mp 2254 2335 2378
spec 2345 1 2376
mp 341 2380 857
mp 2246 2379 2381
intro 2382
intro 2383
gen 2384
gen 2385
gen 2386
gen 2387
gen 2388
mp 348 2237 2389
intro 2390
mp 225 857 857
intro 2392
intro 2393
mp 242 857 2394
intro 2395
dne 2396
mp 225 857 2397
mp 240 857 857
intro 2399
intro 2400
mp 242 857 2401
intro 2402
dne 2403
spec 2249 1 857
* 316 5
+ 2406 17
= 2407 1
= 1 264
refl 114
law 2410
subst 2409 114 236 857 2411
= 2407 42
= 2238 321
spec 59 221 857
spec 2414 1 2415
refl 227
law 2417
subst 2413 226 235 2416 2418
subst 2408 236 114 2412 2419
mp 228 2405 2420
intro 2421
mp 2251 857 2422
intro 2423
gen 2424
mp 239 2404 2425
intro 2426
dne 2427
mp 231 2398 2428
intro 2429
intro 2430
gen 2431
gen 2432
gen 2433
gen 2434
mp 314 2391 2435
intro 2436
imp 275 76
all 2438
= 99 17
+ 270 17
= 271 2441
+ 1 114
+ 1 99
= 2443 2444
= 114 99
imp 2445 2446
+ 1 264
= 2448 13
= 264 5
imp 2449 2450
all 2451
spec 46 99 857
spec 2452 17 2453
spec 2447 270 2454
+ 1712 114
= 2456 1
= 366 1
* 265 1
+ 2459 99
+ 1712 99
= 2460 2461
= 1 5
= 8 99
imp 2464 76
all 2465
imp 2466 76
imp 2467 1619
imp 108 2468
spec 192 5 857
spec 2469 1 2470
= 396 265
imp 2472 76
all 2473
imp 2474 76
= 263 367
imp 2476 76
all 2477
imp 2478 76
+ 449 99
= 2480 366
+ 2459 114
= 2482 366
imp 2483 182
imp 2481 2484
imp 2479 2485
= 979 656
imp 2487 76
all 2488
imp 2489 76
+ 588 114
= 2491 372
* 367 1
+ 2493 264
= 2494 372
imp 2495 182
imp 2492 2496
imp 2490 2497
all 2498
= 704 920
imp 2500 76
all 2501
imp 2502 76
+ 746 264
= 2504 429
* 656 1
+ 2506 17
= 2507 429
imp 2508 182
imp 2505 2509
imp 2503 2510
all 2511
all 2512
= 263 628
imp 2514 76
all 2515
imp 2516 76
+ 921 99
= 2518 627
* 920 1
+ 2520 17
= 2521 627
imp 2522 182
imp 2519 2523
imp 2517 2524
all 2525
all 2526
all 2527
= 271 781
= 274 781
imp 2530 182
imp 2529 2531
imp 269 2532
all 2533
all 2534
all 2535
all 2536
spec 283 264 857
spec 2537 114 2538
spec 2528 17 2539
spec 2513 99 2540
spec 2499 1 2541
spec 2486 5 2542
mp 2475 2543 857
mp 275 2544 857
mp 272 2545 857
mp 95 2471 2546
= 979 367
imp 2548 76
all 2549
imp 2550 76
= 2456 366
= 2460 366
imp 2553 2467
imp 2552 2554
imp 2551 2555
= 704 656
imp 2557 76
all 2558
imp 2559 76
+ 588 264
= 2561 372
+ 2493 114
= 2563 372
imp 2564 182
imp 2562 2565
imp 2560 2566
all 2567
= 1204 920
imp 2569 76
all 2570
imp 2571 76
+ 746 366
= 2573 429
imp 2574 2509
imp 2572 2575
all 2576
all 2577
spec 2528 99 2539
spec 2578 17 2579
spec 2568 5 2580
spec 2556 1 2581
mp 269 2582 857
mp 272 2583 857
mp 275 2584 857
mp 182 2547 2585
subst 1069 5 1 2586 1071
refl 1
law 2588
subst 2463 1 5 2587 2589
refl 2441
law 2591
subst 2462 5 1 2590 2592
= 1 2480
refl 274
law 2595
subst 2594 274 264 857 2596
subst 2458 274 2441 2593 2597
subst 2457 264 2441 2598 857
mp 2442 2455 2599
mp 2440 857 2600
intro 2601
gen 2602
mp 2439 857 2603
intro 2604
dne 2605
mp 37 857 2606
intro 2607
gen 2608
mp 292 857 2609
intro 2610
dne 2611
intro 2612
mp 300 857 857
intro 2614
intro 2615
mp 302 857 2616
intro 2617
dne 2618
mp 300 2613 2619
intro 2620
mp 205 857 857
intro 2622
intro 2623
mp 302 857 2624
intro 2625
dne 2626
mp 205 2621 2627
intro 2628
mp 303 2629 857
intro 2630
mp 293 857 857
intro 2632
intro 2633
mp 295 857 2634
intro 2635
dne 2636
mp 293 2631 2637
intro 2638
mp 288 857 857
intro 2640
intro 2641
mp 295 857 2642
intro 2643
dne 2644
mp 288 2639 2645
intro 2646
mp 296 2647 857
intro 2648
intro 2649
gen 2650
gen 2651
gen 2652
gen 2653
mp 309 2437 2654
intro 2655
s 2456
+ 2657 1
= 2658 2456
imp 2659 76
all 2660
imp 2661 76
spec 159 271 857
+ 2480 1
= 2664 2456
imp 2665 76
all 2666
imp 2667 76
= 2658 2480
imp 2669 76
all 2670
imp 2671 76
+ 2139 264
s 2673
+ 2674 1
* 367 17
+ 2676 114
= 2675 2677
imp 2678 76
all 2679
imp 2680 76
+ 2677 1
= 2682 5
imp 2683 76
all 2684
imp 2685 76
= 2675 5
imp 2687 76
all 2688
imp 2689 76
imp 2686 2690
imp 2681 2691
* 656 114
+ 2693 366
s 2694
+ 2695 1
= 2696 17
imp 2697 76
all 2698
imp 2699 76
= 2696 5
imp 2701 76
all 2702
imp 2703 76
imp 95 2704
imp 2700 2705
all 2706
s 271
spec 112 2708 857
spec 2707 274 2709
spec 2692 271 2710
+ 1712 265
+ 2712 1
= 2713 2480
imp 2714 76
all 2715
imp 2716 76
= 2658 2712
imp 2718 76
all 2719
imp 2720 76
+ 2139 367
= 2675 2722
imp 2723 76
all 2724
imp 2725 76
+ 2722 1
= 2727 5
imp 2728 76
all 2729
imp 2730 76
imp 2731 2690
imp 2726 2732
+ 270 262
spec 2707 2734 2709
spec 2733 274 2735
+ 1712 262
+ 2737 1
= 2738 2712
imp 2739 76
all 2740
imp 2741 76
= 2658 2737
imp 2743 76
all 2744
imp 2745 76
+ 2139 265
= 2675 2747
imp 2748 76
all 2749
imp 2750 76
+ 2747 1
= 2752 5
imp 2753 76
all 2754
imp 2755 76
imp 2756 2690
imp 2751 2757
+ 270 201
spec 2707 2759 2709
spec 2758 2734 2760
= 2708 2759
= 2657 1
imp 2763 2690
spec 97 2708 857
spec 2764 2759 2765
= 1 2737
addS 270 99
law 2768
refl 2759
law 2770
subst 2767 2759 2708 2769 2771
mp 2762 2766 2772
mp 2746 2761 2773
+ 1712 1
= 2775 1712
imp 2776 76
all 2777
imp 2778 76
+ 2139 1
= 2780 2139
imp 2781 76
all 2782
imp 2783 76
+ 2139 5
= 2752 2785
imp 2786 76
all 2787
imp 2788 76
imp 983 2789
imp 2784 2790
+ 2693 1
= 2792 2693
imp 2793 76
all 2794
imp 2795 76
+ 2693 17
+ 2797 1
+ 2693 5
= 2798 2799
imp 2800 76
all 2801
imp 2802 76
imp 95 2803
imp 2796 2804
all 2805
* 920 264
+ 2807 1
= 2808 99
imp 2809 76
all 2810
imp 2811 76
+ 2807 17
+ 2813 1
= 2814 122
imp 2815 76
all 2816
imp 2817 76
imp 95 2818
imp 2812 2819
all 2820
all 2821
spec 131 270 857
spec 2822 270 2823
spec 2806 201 2824
spec 2791 262 2825
spec 79 270 857
mp 2779 2826 2827
mp 269 2828 857
mp 2742 2774 2829
mp 2721 2736 2830
+ 449 1
= 2832 2480
imp 2833 76
all 2834
imp 2835 76
= 2713 449
imp 2837 76
all 2838
imp 2839 76
= 2727 2676
imp 2841 76
all 2842
imp 2843 76
+ 2676 1
= 2845 5
imp 2846 76
all 2847
imp 2848 76
imp 2849 2731
imp 2844 2850
+ 2693 656
+ 2852 1
= 2853 17
imp 2854 76
all 2855
imp 2856 76
= 2853 5
imp 2858 76
all 2859
imp 2860 76
imp 95 2861
imp 2857 2862
all 2863
spec 112 2734 857
spec 2864 273 2865
spec 2851 274 2866
* 265 146
+ 2868 1
= 2869 449
imp 2870 76
all 2871
imp 2872 76
= 2713 2868
imp 2874 76
all 2875
imp 2876 76
* 367 201
= 2727 2878
imp 2879 76
all 2880
imp 2881 76
+ 2878 1
= 2883 5
imp 2884 76
all 2885
imp 2886 76
imp 2887 2731
imp 2882 2888
* 262 6
spec 2864 2890 2865
spec 2889 273 2891
= 2734 2890
= 2712 1
imp 2894 2731
spec 97 2734 857
spec 2895 2890 2896
= 1 2868
mulS 262 5
law 2899
refl 2890
law 2901
subst 2898 2890 2734 2900 2902
mp 2893 2897 2903
mp 2877 2892 2904
= 2883 588
imp 2906 76
all 2907
imp 2908 76
imp 618 2909
imp 2138 2910
= 1204 656
imp 2912 76
all 2913
imp 2914 76
* 656 17
+ 2916 1
= 2917 746
imp 2918 76
all 2919
imp 2920 76
imp 95 2921
imp 2915 2922
all 2923
= 1309 99
imp 2925 76
all 2926
imp 2927 76
* 920 17
+ 2929 1
= 2930 135
imp 2931 76
all 2932
imp 2933 76
imp 95 2934
imp 2928 2935
all 2936
all 2937
spec 144 262 857
spec 2938 262 2939
spec 2924 6 2940
spec 2911 1 2941
mp 2134 2942 2172
mp 164 2943 857
mp 2873 2905 2944
mp 2840 2867 2945
= 274 274
spec 2834 17 857
mp 2947 2948 2596
intro 2949
mp 2836 2946 2950
mp 2717 2831 2951
mp 2672 2711 2952
= 274 271
= 2480 1
imp 2955 2686
spec 97 274 857
spec 2956 271 2957
= 1 2456
refl 271
law 2960
subst 2959 271 264 857 2961
subst 2955 264 271 2962 857
mp 2954 2958 2963
mp 2668 2953 2964
mp 2662 2663 2965
intro 2966
imp 182 76
spec 259 5 1338
mp 2968 2969 857
mp 164 2967 2970
intro 2971
dne 2972
intro 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
gen 2979
gen 2980
gen 2981
mp 284 2656 2982
intro 2983
imp 2463 76
spec 188 1 857
spec 187 5 2986
imp 108 76
imp 2988 2467
spec 184 5 857
spec 2989 1 2990
mp 178 2991 857
mp 182 2987 2992
imp 1619 108
spec 97 5 857
spec 2994 1 2995
subst 2463 1 5 857 2589
mp 91 2996 2997
mp 95 857 2998
intro 2999
mp 2985 2993 3000
intro 3001
gen 3002
gen 3003
mp 261 2984 3004
intro 3005
imp 234 76
all 3007
= 2239 17
imp 3009 76
all 3010
imp 3011 76
imp 3012 76
imp 333 3013
imp 3014 76
imp 3015 76
all 3016
imp 3017 76
* 171 5
spec 218 3019 857
spec 3018 17 3020
imp 341 76
all 3022
imp 3023 76
spec 3022 1 857
imp 2246 341
* 146 264
s 3027
= 7 3028
imp 3029 76
all 3030
imp 3031 76
* 3028 1
+ 3033 5
= 3034 366
imp 3035 76
all 3036
imp 3037 76
imp 3038 76
imp 3032 3039
imp 3040 76
* 1 3028
+ 3042 5
= 366 3043
imp 3044 76
all 3045
imp 3046 76
imp 3047 76
imp 3032 3048
imp 3049 76
imp 3041 3050
all 3051
= 227 372
imp 3053 76
all 3054
imp 3055 76
imp 3056 76
imp 225 3057
imp 3058 76
= 372 236
imp 3060 76
all 3061
imp 3062 76
imp 3063 76
imp 225 3064
imp 3065 76
imp 3059 3066
all 3067
all 3068
spec 247 99 857
spec 3069 17 3070
spec 3052 5 3071
spec 3026 1 3072
mp 234 3073 857
mp 243 3025 3074
intro 3075
mp 3024 857 3076
intro 3077
gen 3078
mp 3008 3021 3079
intro 3080
dne 3081
gen 3082
gen 3083
gen 3084
mp 254 3006 3085
intro 3086
mp 233 857 2394
intro 3088
dne 3089
mp 225 857 3090
mp 231 857 857
intro 3092
intro 3093
mp 233 857 3094
intro 3095
dne 3096
spec 324 1 857
= 264 1
= 1 2407
subst 3100 227 114 857 2418
subst 3099 227 236 2419 3101
mp 237 3098 3102
intro 3103
mp 326 857 3104
intro 3105
gen 3106
mp 230 3097 3107
intro 3108
dne 3109
mp 240 3091 3110
intro 3111
intro 3112
gen 3113
gen 3114
gen 3115
gen 3116
mp 248 3087 3117
intro 3118
= 207 146
imp 3120 76
all 3121
imp 3122 76
imp 3123 76
imp 205 3124
imp 3125 76
imp 3126 76
all 3127
imp 3128 76
imp 217 3129
all 3130
= 7 146
imp 3132 76
all 3133
imp 3134 76
* 146 1
+ 3136 5
= 3137 0
imp 3138 76
all 3139
imp 3140 76
imp 3141 76
imp 3135 3142
imp 3143 76
imp 3144 76
all 3145
imp 3146 76
ind 217
+ 51 0
= 3149 0
imp 3150 76
all 3151
imp 3152 76
imp 3153 76
imp 199 3154
imp 3155 76
spec 3145 0 857
spec 199 1 857
mp 199 857 3158
* 171 0
+ 3160 0
= 3161 0
spec 3151 0 857
* 6 0
+ 3164 0
= 3165 1
mul0 171
law 3167
add0 3160
law 3169
subst 3166 3160 0 3168 3170
mp 3162 3163 3171
intro 3172
mp 3153 3159 3173
intro 3174
mp 3156 3157 3175
intro 3176
mp 3147 3148 3177
= 7 262
imp 3179 76
all 3180
imp 3181 76
+ 273 5
= 3183 201
imp 3184 76
all 3185
imp 3186 76
imp 3187 76
imp 3182 3188
imp 3189 76
imp 3190 76
all 3191
imp 3192 76
mp 211 857 857
intro 3194
intro 3195
mp 213 857 3196
intro 3197
dne 3198
= 7 265
imp 3200 76
all 3201
imp 3202 76
+ 2459 5
= 3204 262
imp 3205 76
all 3206
imp 3207 76
imp 3208 76
imp 3203 3209
imp 3210 76
imp 3211 76
all 3212
imp 3213 76
= 6 201
imp 3215 76
+ 376 1
= 3217 262
imp 3218 76
all 3219
imp 3220 76
+ 273 146
= 3222 201
imp 3223 76
all 3224
imp 3225 76
imp 3226 76
imp 3221 3227
imp 3228 76
spec 3212 6 857
= 147 262
imp 3231 76
all 3232
imp 3233 76
= 146 1
imp 3235 76
+ 1087 1
= 3237 5
imp 3238 76
all 3239
imp 3240 76
imp 3236 3241
imp 618 3242
spec 188 6 857
spec 3243 201 3244
mp 3234 3245 857
mp 3216 3246 857
mp 3221 857 3247
+ 206 6
= 3249 146
spec 3224 1 857
+ 270 146
= 3252 1
s 207
s 2441
= 3255 171
refl 3254
law 3257
subst 3256 207 17 857 3258
addS 206 5
law 3260
subst 3253 3254 146 3259 3261
mp 3250 3251 3262
intro 3263
mp 3226 3248 3264
intro 3265
mp 3229 3230 3266
intro 3267
mp 3214 857 3268
intro 3269
= 195 262
imp 3271 76
all 3272
imp 3273 76
+ 273 0
= 3275 201
imp 3276 76
all 3277
imp 3278 76
imp 3279 76
imp 3274 3280
imp 3281 76
spec 3212 0 857
spec 199 99 857
mp 3274 857 3284
* 201 171
+ 3286 0
= 3287 146
spec 3277 171 857
+ 2890 0
= 3290 1
+ 206 201
= 2734 1
+ 57 1
+ 57 146
= 3294 3295
= 1 262
= 1 146
refl 6
law 3299
subst 3298 6 201 857 3300
refl 201
law 3302
subst 3297 201 6 3301 3303
+ 51 6
refl 3305
law 3306
subst 3296 6 201 3304 3307
subst 3293 3249 146 3262 3308
mulS 201 1
law 3310
add0 3286
law 3312
subst 3291 3286 3292 3311 3313
subst 3291 3292 146 3309 3314
mp 3288 3289 3315
intro 3316
mp 3279 3285 3317
intro 3318
mp 3282 3283 3319
intro 3320
mp 3214 857 3321
intro 3322
mp 3216 3270 3323
intro 3324
dne 3325
mp 3214 857 3326
intro 3327
gen 3328
mp 210 3199 3329
intro 3330
dne 3331
intro 3332
mp 213 857 2624
intro 3334
dne 3335
mp 205 3333 3336
mp 3193 857 3337
intro 3338
gen 3339
mp 216 857 3340
intro 3341
dne 3342
intro 3343
gen 3344
mp 3131 3178 3345
gen 3346
mp 219 3119 3347
intro 3348
imp 84 199
spec 153 0 857
spec 3350 1 3351
spec 84 1 857
mp 84 3352 3353
gen 3354
mp 200 3349 3355
intro 3356
= 147 17
imp 3358 76
all 3359
imp 3360 76
spec 159 5 857
imp 95 618
imp 1043 3363
spec 1978 1 1979
spec 3364 5 3365
imp 1619 76
imp 3367 618
imp 108 3368
spec 188 5 857
spec 3369 1 3370
mp 95 3371 857
mp 165 3372 857
mp 164 3366 3373
mp 182 3374 857
mp 3361 3362 3375
intro 3376
dne 3377
intro 3378
intro 3379
gen 3380
gen 3381
mp 193 3357 3382
intro 3383
spec 176 1 857
mp 170 3385 857
spec 1045 1 857
+ 262 5
= 3388 1
= 1 120
refl 122
law 3391
subst 3390 122 17 857 3392
subst 1023 17 122 3393 1025
= 3388 115
subst 1069 5 171 857 1071
+ 194 2444
+ 99 171
+ 114 6
= 1 3399
= 3399 1
+ 99 195
+ 194 5
+ 114 3403
= 3404 1
+ 194 100
+ 114 5
+ 194 3407
= 3408 195
= 115 2443
spec 15 99 857
spec 3410 1 3411
refl 3406
law 3413
subst 3409 100 2444 3412 3414
+ 114 195
+ 194 115
= 3416 3417
+ 264 8
+ 264 1
+ 5 3420
= 3419 3421
all 3422
spec 34 99 857
spec 3423 194 3424
spec 3418 1 3425
subst 3405 3406 3397 3415 3426
= 3399 115
= 6 1
+ 1 194
spec 15 1 857
spec 14 194 3431
+ 5 194
= 1 3433
= 3433 1
+ 1 0
s 3436
+ 5 0
s 3438
= 3439 171
add0 1
law 3441
refl 3437
law 3443
subst 3440 3436 1 3442 3444
addS 1 0
law 3446
subst 3435 3437 171 3445 3447
refl 3430
law 3449
subst 3434 3430 171 3448 3450
subst 3429 3430 195 3432 3451
refl 3398
law 3453
subst 3428 171 195 3452 3454
subst 3401 3402 3397 3427 3455
subst 3400 3398 3397 3456 3454
+ 194 99
+ 3458 1
+ 194 114
+ 3460 5
= 3461 1
+ 3460 1
= 3463 3417
+ 3403 1
+ 194 8
= 3465 3466
all 3467
spec 23 194 857
spec 3468 99 3469
spec 3464 1 3470
subst 3462 3406 3397 3415 3471
= 3388 13
= 262 1
+ 99 194
spec 3410 194 3411
+ 114 194
= 1 3477
= 3477 1
+ 99 0
s 3480
+ 114 0
s 3482
= 3483 171
add0 99
law 3485
refl 3481
law 3487
subst 3484 3480 99 3486 3488
addS 99 0
law 3490
subst 3479 3481 201 3489 3491
refl 3475
law 3493
subst 3478 3475 201 3492 3494
subst 3474 3475 3458 3476 3495
refl 396
law 3497
subst 3473 201 3458 3496 3498
subst 3389 3459 3397 3472 3499
subst 3389 3397 3398 3457 3500
subst 3395 171 5 3396 3501
subst 3389 122 17 3394 3502
mp 1040 3387 3503
intro 3504
mp 1047 857 3505
intro 3506
gen 3507
mp 174 3386 3508
intro 3509
dne 3510
mp 1043 857 3511
intro 3512
= 99 1
= 99 100
subst 2463 1 0 857 2589
= 1 3480
+ 17 0
add0 17
law 3519
refl 3518
law 3521
subst 3517 3518 17 3520 3522
subst 3515 0 1 3516 3523
subst 3514 25 5 857 3524
mp 37 857 3525
intro 3526
dne 3527
mp 1043 857 3528
intro 3529
mp 170 3513 3530
intro 3531
dne 3532
mp 1043 857 3533
intro 3534
gen 3535
mp 94 857 3536
intro 3537
dne 3538
intro 3539
intro 3540
gen 3541
gen 3542
mp 189 3384 3543
intro 3544
imp 164 76
= 8 146
imp 3547 76
all 3548
imp 3549 76
imp 3546 3550
all 3551
imp 184 3552
all 3553
imp 84 76
= 8 0
imp 3556 76
all 3557
imp 3558 76
imp 3555 3559
all 3560
ind 184
mp 84 857 3353
intro 3563
dne 3564
intro 3565
gen 3566
mp 3561 3562 3567
= 25 201
imp 3569 76
all 3570
imp 3571 76
= 8 262
imp 3573 76
all 3574
imp 3575 76
spec 153 1 857
spec 152 17 3577
= 115 5
imp 3579 76
all 3580
imp 3581 76
imp 3582 76
imp 3583 1068
spec 3584 1 857
= 263 6
imp 3586 76
all 3587
imp 3588 76
imp 3582 3589
spec 153 17 857
spec 3590 1 3591
mp 108 3592 857
subst 1051 171 5 3396 3593
mp 1043 857 3594
intro 3595
mp 2988 3585 3596
mp 2467 3578 3597
subst 3576 171 5 3396 3598
mp 3572 857 3599
intro 3600
gen 3601
mp 174 3386 3602
intro 3603
dne 3604
mp 3550 857 3605
intro 3606
= 8 201
imp 3608 76
all 3609
imp 3610 76
spec 84 6 857
subst 3611 0 1 3516 3612
mp 3550 857 3613
intro 3614
mp 170 3607 3615
intro 3616
dne 3617
intro 3618
gen 3619
intro 3620
gen 3621
mp 3554 3568 3622
mp 185 3545 3623
intro 3624
= 171 0
imp 3626 76
= 6 171
imp 3628 76
all 3629
imp 3630 76
imp 3627 3631
imp 176 3632
all 3633
= 0 0
imp 3635 76
= 0 171
imp 3637 76
all 3638
imp 3639 76
imp 3636 3640
ind 176
refl 0
law 3643
mp 3635 857 3644
intro 3645
dne 3646
intro 3647
mp 3641 3642 3648
= 171 171
spec 3629 1 857
refl 171
law 3652
mp 3650 3651 3653
intro 3654
intro 3655
intro 3656
gen 3657
mp 3634 3649 3658
mp 177 3625 3659
intro 3660
mp 164 3366 857
spec 97 1 857
spec 96 5 3663
subst 1069 5 1 857 1071
mp 2463 3664 3665
mp 182 3662 3666
mp 3361 3362 3667
intro 3668
intro 3669
gen 3670
gen 3671
mp 168 3661 3672
intro 3673
nz 1
law 3675
+ 5 171
= 3677 3438
+ 1 6
= 3679 3436
= 6 0
imp 3680 3681
+ 1 146
= 3683 13
= 146 5
imp 3684 3685
all 3686
spec 46 171 857
spec 3687 0 3688
spec 3682 5 3689
+ 17 6
= 3691 1
+ 146 5
= 3693 1
= 1 3518
add0 5
law 3696
refl 3438
law 3698
subst 3695 3438 5 3697 3699
subst 3694 5 3438 3700 857
+ 194 13
= 1 3693
+ 194 17
+ 3704 5
= 3705 1
+ 194 18
= 3707 195
= 25 42
spec 15 5 857
spec 3709 1 3710
refl 3466
law 3712
subst 3708 8 13 3711 3713
+ 3704 1
+ 194 25
= 3715 3716
spec 3468 5 3469
spec 3717 1 3718
subst 3706 3466 3702 3714 3719
= 3693 13
spec 3709 194 3710
+ 17 194
= 1 3723
= 3723 1
s 3518
= 3726 171
refl 3439
law 3728
subst 3727 3438 5 3697 3729
addS 5 0
law 3731
subst 3725 3439 6 3730 3732
refl 3433
law 3734
subst 3724 3433 6 3733 3735
subst 3235 3433 3403 3722 3736
refl 7
law 3738
subst 3721 6 3403 3737 3739
subst 3694 3465 3702 3720 3740
subst 3703 7 3702 3741 3739
+ 5 195
+ 17 3403
= 3744 1
+ 17 195
= 3746 3716
+ 99 8
+ 5 100
= 3748 3749
all 3750
spec 34 5 857
spec 3751 194 3752
spec 3747 1 3753
subst 3745 3466 3702 3714 3754
= 3691 25
refl 3677
law 3757
subst 3756 171 195 3452 3758
subst 3692 3743 3702 3755 3759
subst 3692 3702 7 3742 3760
subst 3692 7 3438 3701 3761
mp 3678 3690 3762
mp 3626 3676 3763
mp 76 857 3764
intro 3765
gen 3766
mp 157 857 3767
intro 3768
dne 3769
intro 3770
gen 3771
mp 160 3674 3772
intro 3773
= 396 146
imp 3775 76
all 3776
imp 3777 76
spec 3776 1 857
+ 201 5
= 3780 171
= 1 122
refl 25
law 3783
subst 3782 25 5 857 3784
subst 1069 5 25 3785 1071
= 3780 1
+ 194 42
s 25
s 122
= 1 3790
= 3790 1
+ 42 194
+ 5 99
+ 3794 194
= 3795 1
+ 1 3704
= 3743 3466
spec 34 1 857
spec 33 194 3799
spec 3798 17 3800
+ 1 3723
+ 5 3475
= 3803 8
= 100 2444
spec 15 17 857
spec 3805 194 3806
refl 3802
law 3808
subst 3804 3723 3704 3807 3809
+ 3794 1
= 3811 3749
spec 23 1 857
spec 22 17 3813
spec 3812 194 3814
subst 3796 3802 3797 3810 3815
subst 3796 3797 3788 3801 3816
s 42
= 1 3795
+ 42 0
s 3820
+ 3794 0
s 3822
= 3823 171
add0 42
law 3825
refl 3821
law 3827
subst 3824 3820 42 3826 3828
addS 42 0
law 3830
subst 3796 3821 3818 3829 3831
refl 3793
law 3833
subst 3819 3793 3818 3832 3834
= 3790 171
spec 3805 1 3806
refl 3789
law 3838
subst 3836 25 42 3837 3839
subst 3792 3818 3793 3835 3840
subst 3792 3793 3788 3817 3841
subst 3791 3789 3788 3842 3839
+ 3458 5
= 3844 1
+ 194 122
= 3846 195
refl 3716
law 3848
subst 3847 25 42 3837 3849
= 3459 3406
spec 3468 17 3469
spec 3851 1 3852
subst 3845 3716 3788 3850 3853
= 3780 13
= 201 1
= 1 3475
= 3475 1
= 3481 171
refl 3726
law 3860
subst 3859 3518 17 3520 3861
addS 17 0
law 3863
subst 3858 3726 146 3862 3864
refl 3723
law 3866
subst 3857 3723 146 3865 3867
subst 3856 3723 3704 3807 3868
refl 147
law 3870
subst 3855 146 3704 3869 3871
subst 3787 3715 3788 3854 3872
subst 3787 3788 3789 3843 3873
subst 3781 25 5 3786 3874
mp 148 3779 3875
intro 3876
mp 3778 857 3877
intro 3878
gen 3879
mp 94 857 3880
intro 3881
dne 3882
intro 3883
gen 3884
gen 3885
mp 154 3774 3886
intro 3887
* 264 99
+ 3889 1
= 3890 133
imp 3891 76
all 3892
imp 3893 76
* 366 114
+ 3895 1
= 3896 3889
imp 3897 76
all 3898
imp 3899 76
* 5 99
* 114 1
+ 3901 3902
+ 3889 3903
= 3904 133
spec 3898 3903 857
* 17 114
+ 3907 57
+ 3895 3908
= 3909 476
+ 264 5
+ 366 17
= 1 3912
refl 3911
law 3914
subst 3913 3911 114 857 3915
subst 2409 114 3911 3916 2411
* 3912 5
+ 3907 3918
+ 3895 3919
* 3912 1
= 3920 3921
= 1 3407
refl 100
law 3924
subst 3923 100 17 857 3925
subst 1023 17 100 3926 1025
= 3920 1
* 99 264
+ 3901 3929
+ 1704 3930
+ 57 3931
* 3911 100
* 3912 3407
= 1 3934
= 3934 1
+ 5 264
* 3937 2444
+ 17 366
+ 5 114
* 3939 3940
= 3941 1
+ 57 3901
+ 1704 3929
+ 3943 3944
* 5 17
+ 3946 3907
* 114 366
+ 569 3948
+ 3947 3949
= 3950 1
+ 3901 3944
+ 57 3952
+ 3907 3949
+ 3946 3954
+ 3946 1
= 3955 3956
+ 569 1
+ 3907 3958
+ 3907 1
+ 569 3960
= 3959 3961
+ 3929 8
+ 3929 1
+ 5 3964
= 3963 3965
all 3966
spec 34 3901 857
spec 3967 1704 3968
spec 3962 3929 3969
refl 3953
law 3971
subst 3957 3952 3931 3970 3972
+ 3947 1
+ 3946 3960
= 3974 3975
* 17 99
+ 3977 5
+ 3978 1
+ 3977 8
= 3979 3980
all 3981
spec 23 57 857
spec 3982 3901 3983
spec 3976 3944 3984
subst 3951 3953 3932 3973 3985
* 5 2444
* 264 2444
+ 3987 3988
* 17 3940
* 366 3940
+ 3990 3991
= 3992 1
+ 3943 3988
+ 3947 3991
= 3995 3974
= 3991 1
* 264 1
+ 3998 3889
* 366 5
+ 4000 3895
= 4001 1
+ 1704 3889
+ 569 3895
= 4004 3958
* 366 1
= 4006 1773
spec 59 264 857
spec 4007 99 4008
refl 4003
law 4010
subst 4005 3889 3929 4009 4011
+ 1 3895
= 4001 4013
spec 4007 1 4008
refl 3999
law 4016
subst 4014 3998 1704 4015 4017
subst 4002 4003 3944 4012 4018
* 366 8
+ 4000 4006
= 4020 4021
* 372 8
* 372 5
* 372 1
+ 4024 4025
= 4023 4026
all 4027
spec 67 264 857
spec 4028 1 4029
spec 4022 99 4030
subst 3997 3999 3944 4019 4031
refl 3994
law 4033
subst 3996 3988 3944 4032 4034
+ 1 3991
= 3992 4036
= 3990 1
+ 52 3901
+ 62 3907
+ 1 3907
= 4040 4041
* 1 17
= 63 4043
spec 59 5 857
spec 4044 1 4045
refl 4039
law 4047
subst 4042 52 57 4046 4048
* 99 8
* 99 1
+ 135 4051
= 4050 4052
all 4053
spec 67 5 857
spec 4054 1 4055
spec 65 99 4056
subst 4038 4039 3943 4049 4057
refl 3989
law 4059
subst 4037 3987 3943 4058 4060
subst 3993 3994 3945 4035 4061
* 3939 1
+ 63 4006
= 4063 4064
* 122 1
+ 4051 52
= 4066 4067
all 4068
spec 73 5 857
spec 4069 264 4070
spec 4065 2444 4071
subst 3942 3989 3945 4062 4072
subst 3942 3945 3932 3986 4073
* 3937 100
* 3939 3407
= 4076 4063
refl 4075
law 4078
subst 4077 100 2444 3412 4079
* 1 3407
= 3934 4081
+ 366 1
+ 1 366
= 4083 4084
spec 15 264 857
spec 4085 5 4086
refl 3933
law 4088
subst 4082 3911 3937 4087 4089
subst 3936 4075 3938 4080 4090
subst 3936 3938 3932 4074 4091
subst 3935 3933 3932 4092 4089
+ 1704 3901
+ 57 4094
+ 3929 4095
+ 569 3907
+ 3946 4097
+ 3948 4098
= 4099 1
+ 3929 4094
+ 57 4101
+ 3948 4097
+ 3946 4103
= 4104 3956
= 4103 1
+ 3929 3901
+ 1704 4107
+ 3948 3907
+ 569 4109
= 4110 3958
+ 3948 1
+ 1 3948
= 4112 4113
spec 15 3929 857
spec 4114 3901 4115
refl 4108
law 4117
subst 4111 4107 3930 4116 4118
+ 3948 3958
+ 569 4112
= 4120 4121
* 264 372
+ 4123 8
+ 4123 1
+ 5 4125
= 4124 4126
all 4127
spec 34 3929 857
spec 4128 1704 4129
spec 4122 3901 4130
subst 4106 4108 3931 4119 4131
refl 4102
law 4133
subst 4105 4101 3931 4132 4134
+ 3948 3956
+ 3946 4112
= 4136 4137
spec 4128 57 4129
spec 4138 4094 4139
subst 4100 4102 3932 4135 4140
* 3911 1
+ 3901 4142
+ 3929 4143
+ 3948 3919
= 4145 4112
= 3919 1
+ 57 1704
+ 3901 4148
+ 3946 569
+ 3907 4150
= 4151 1
+ 3901 1704
+ 57 4153
+ 3907 569
+ 3946 4155
= 4156 3956
= 3960 4041
spec 15 3901 857
spec 4158 1704 4159
refl 4154
law 4161
subst 4157 4153 4094 4160 4162
+ 3907 3956
= 4164 3975
spec 3967 57 3968
spec 4165 1704 4166
subst 4152 4154 4095 4163 4167
= 3919 3960
= 3918 1
* 3937 1
* 3939 5
= 4172 1
+ 52 3998
+ 62 4000
= 4175 1
+ 57 3998
+ 3946 4000
= 4178 3956
refl 4177
law 4180
subst 4179 3998 1704 4015 4181
+ 1 4000
= 4175 4183
refl 4174
law 4185
subst 4184 52 57 4046 4186
subst 4176 4177 4148 4182 4187
spec 4065 1 4071
subst 4173 4174 4148 4188 4189
= 3918 57
refl 4142
law 4192
subst 4191 3911 3937 4087 4193
subst 4170 4171 4148 4190 4194
refl 4143
law 4196
subst 4169 4142 4148 4195 4197
subst 4147 4149 4095 4168 4198
refl 4144
law 4200
subst 4146 4143 4095 4199 4201
+ 1 3919
= 3920 4203
+ 3889 4143
refl 4205
law 4206
subst 4204 3889 3929 4009 4207
subst 3928 4144 4096 4202 4208
subst 3928 4096 3932 4141 4209
subst 3928 3932 3933 4093 4210
subst 3922 100 17 3927 4211
subst 3910 3911 114 3917 4212
mp 3905 3906 4213
intro 4214
mp 3900 857 4215
intro 4216
gen 4217
mp 103 857 4218
intro 4219
dne 4220
mp 3894 857 4221
intro 4222
gen 4223
mp 118 857 4224
intro 4225
dne 4226
intro 4227
intro 4228
gen 4229
gen 4230
gen 4231
gen 4232
mp 145 3888 4233
intro 4234
+ 264 99
+ 4236 1
= 4237 120
imp 4238 76
all 4239
imp 4240 76
+ 366 114
+ 4242 1
= 4243 4236
imp 4244 76
all 4245
imp 4246 76
+ 4236 8
= 4248 120
spec 4245 8 857
+ 4242 18
= 4251 2444
+ 3912 1
= 4251 4253
= 4251 1
+ 99 264
+ 5 4256
+ 1 4257
+ 3911 100
+ 3912 3407
= 1 4260
= 4260 1
+ 3937 2444
+ 3939 3940
= 4264 1
+ 1 4256
+ 5 4266
spec 3751 1 3752
spec 32 4256 4268
+ 264 2444
+ 5 4270
+ 366 3940
+ 17 4272
= 4273 25
= 4272 1
+ 1 4236
+ 5 4242
= 4277 8
spec 4085 99 4086
refl 4276
law 4280
subst 4278 4236 4256 4279 4281
+ 366 8
+ 5 4083
= 4283 4284
+ 372 8
+ 5 1960
= 4286 4287
all 4288
spec 34 264 857
spec 4289 1 4290
spec 4285 99 4291
subst 4275 4276 4266 4282 4292
refl 4271
law 4294
subst 4274 4270 4266 4293 4295
+ 3939 1
+ 17 4083
= 4297 4298
+ 122 1
= 4300 3748
all 4301
spec 23 5 857
spec 4302 264 4303
spec 4299 2444 4304
subst 4265 4271 4267 4296 4305
subst 4265 4267 4258 4269 4306
+ 3937 100
+ 3939 3407
= 4309 4297
refl 4308
law 4311
subst 4310 100 2444 3412 4312
+ 1 3407
= 4260 4314
refl 4259
law 4316
subst 4315 3911 3937 4087 4317
subst 4262 4308 4263 4313 4318
subst 4262 4263 4258 4307 4319
subst 4261 4259 4258 4320 4317
+ 4256 13
+ 114 366
+ 5 17
+ 4323 4324
= 4325 1
+ 1 3937
+ 99 4327
+ 5 3939
+ 114 4329
= 4330 1
+ 99 3937
+ 1 4332
+ 114 3939
+ 5 4334
= 4335 8
+ 114 25
+ 17 115
= 4337 4338
spec 3423 5 3424
spec 4339 264 4340
refl 4333
law 4342
subst 4336 4332 4257 4341 4343
+ 114 8
+ 5 115
= 4345 4346
spec 3423 1 3424
spec 4347 3937 4348
subst 4331 4333 4258 4344 4349
+ 264 13
+ 99 4351
+ 366 4324
+ 114 4353
= 4354 115
= 4353 1
+ 1 3911
+ 5 3912
= 4358 8
refl 4357
law 4360
subst 4359 3911 3937 4087 4361
spec 4285 5 4291
subst 4356 4357 4327 4362 4363
refl 4352
law 4365
subst 4355 4351 4327 4364 4366
+ 4323 1
+ 114 4083
= 4368 4369
+ 3911 1
= 4371 3419
all 4372
spec 23 99 857
spec 4373 264 4374
spec 4370 13 4375
subst 4326 4352 4328 4367 4376
subst 4326 4328 4258 4350 4377
+ 4256 8
+ 4323 18
= 4380 4368
refl 4379
law 4382
subst 4381 8 13 3711 4383
+ 1 18
= 4251 4385
refl 4248
law 4387
subst 4386 4236 4256 4279 4388
subst 4255 4379 4322 4384 4389
subst 4255 4322 4258 4378 4390
subst 4255 4258 4259 4321 4391
subst 4254 100 17 3927 4392
subst 4252 3911 114 3917 4393
mp 4249 4250 4394
intro 4395
mp 4247 857 4396
intro 4397
gen 4398
mp 103 857 4399
intro 4400
dne 4401
mp 4241 857 4402
intro 4403
gen 4404
mp 118 857 4405
intro 4406
dne 4407
intro 4408
intro 4409
gen 4410
gen 4411
gen 4412
gen 4413
mp 132 4235 4414
intro 4415
= 115 17
imp 4417 76
all 4418
imp 4419 76
= 3420 99
imp 4421 76
all 4422
imp 4423 76
= 4345 17
spec 4422 8 857
+ 264 18
= 4427 1
= 4427 13
= 1 114
+ 264 17
= 1 4431
refl 3407
law 4433
subst 4432 3407 99 857 4434
refl 99
law 4436
subst 4430 99 3407 4435 4437
+ 1 3940
+ 3407 1
+ 4431 5
= 1 4441
= 4441 1
+ 3940 1
+ 17 264
+ 4445 5
= 4446 1
+ 5 2443
spec 32 114 4268
+ 17 3911
= 4450 25
= 3420 2448
spec 15 114 857
spec 4452 1 4453
refl 4346
law 4455
subst 4451 115 2443 4454 4456
+ 4445 1
+ 17 3420
= 4458 4459
spec 4302 114 4303
spec 4460 1 4461
subst 4447 4346 4448 4457 4462
subst 4447 4448 4439 4449 4463
= 4441 13
spec 4452 5 4453
refl 4440
law 4467
subst 4465 3407 3940 4466 4468
subst 4443 4444 4439 4464 4469
subst 4442 4440 4439 4470 4468
+ 114 13
+ 264 4324
= 4473 1
+ 5 4431
= 4475 8
refl 4314
law 4477
subst 4476 3407 3940 4466 4478
all 4285
spec 34 114 857
spec 4480 1 4481
spec 3422 5 4482
subst 4474 4314 4439 4479 4483
= 4427 3420
refl 4345
law 4486
subst 4485 8 13 3711 4487
subst 4428 4472 4439 4484 4488
subst 4428 4439 4440 4471 4489
subst 4429 3407 99 4438 4490
subst 4428 100 17 3927 4491
mp 4425 4426 4492
intro 4493
mp 4424 857 4494
intro 4495
gen 4496
mp 103 857 4497
intro 4498
dne 4499
mp 4420 857 4500
intro 4501
gen 4502
mp 103 857 4503
intro 4504
dne 4505
intro 4506
intro 4507
gen 4508
gen 4509
gen 4510
mp 113 4416 4511
intro 4512
= 3438 1
spec 93 0 857
= 3518 1
subst 4516 5 1 857 3697
mp 4514 4515 4517
intro 4518
intro 4519
gen 4520
gen 4521
mp 98 4513 4522
intro 4523
= 3430 171
spec 87 194 857
= 1 6
subst 4527 171 195 3452 3653
subst 3435 195 171 4528 3432
mp 4525 4526 4529
intro 4530
gen 4531
mp 90 4524 4532
intro 4533
spec 82 1 857
spec 3 1 857
mp 3 4535 4536
intro 4537
gen 4538
mp 85 4534 4539
intro 4540
= 3436 1
spec 77 0 857
mp 4542 4543 3442
intro 4544
gen 4545
mp 80 4541 4546
intro 4547
+ 99 17
* 4549 5
= 4550 1
* 1 18
* 5 4549
= 4553 1
+ 4043 57
+ 3901 3946
= 4556 1
+ 63 57
+ 135 3946
+ 135 1
= 4559 4560
spec 59 1 857
spec 58 5 4562
refl 4558
law 4564
subst 4561 57 52 4563 4565
+ 1 3946
= 4556 4567
spec 58 17 4562
refl 4555
law 4570
subst 4568 4043 63 4569 4571
subst 4557 4558 70 4566 4572
* 5 100
+ 3901 52
= 4574 4575
spec 67 1 857
spec 66 17 4577
spec 4576 5 4578
subst 4554 4555 70 4573 4579
* 4549 1
* 1 4549
= 4581 4582
spec 59 18 857
spec 4583 1 4584
subst 4551 4552 70 4580 4585
gen 4586
gen 4587
gen 4588
mp 74 4548 4589
intro 4590
* 17 3677
* 17 171
+ 62 4593
= 4592 4594
imp 65 4595
all 4596
* 5 3436
+ 52 488
= 4598 4599
ind 65
* 17 3438
= 4602 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4606 4607
* 17 0
= 1 4609
mul0 5
law 4611
refl 488
law 4613
subst 4610 488 0 4612 4614
refl 4605
law 4616
subst 4608 0 488 4615 4617
= 1 4606
add0 52
law 4620
subst 4619 4605 52 4621 4617
subst 4604 4605 4599 4618 4622
= 4602 63
refl 4598
law 4625
subst 4624 3436 1 3442 4626
subst 4603 52 4599 4623 4627
mp 4600 4601 4628
* 99 3691
= 4630 1
* 17 9
s 18
* 99 4633
= 4634 1
+ 61 17
* 99 18
+ 4637 99
= 4638 1
+ 64 17
* 99 17
+ 4641 135
+ 4642 99
= 4643 1
+ 63 17
+ 62 4645
+ 135 99
+ 4641 4647
+ 4641 1
= 4648 4649
* 99 6
= 1 4651
mulS 17 1
law 4653
refl 4593
law 4655
subst 4652 4593 4645 4654 4656
refl 4646
law 4658
subst 4650 4645 4593 4657 4659
+ 4642 1
+ 4641 4560
= 4661 4662
* 114 99
+ 4664 5
+ 4665 1
+ 4664 8
= 4666 4667
all 4668
spec 23 62 857
spec 4669 63 4670
spec 4663 17 4671
subst 4644 4646 4594 4660 4672
= 4638 2444
refl 4636
law 4675
subst 4674 61 64 857 4676
subst 4639 4640 4594 4673 4677
mulS 17 8
law 4679
subst 4635 4636 4594 4678 4680
= 4630 4051
addS 5 1
law 4683
refl 4592
law 4685
subst 4682 3677 9 4684 4686
subst 4631 4632 4594 4681 4687
intro 4688
gen 4689
mp 4597 4629 4690
gen 4691
gen 4692
mp 68 4591 4693
intro 4694
* 5 171
= 4696 3019
imp 58 4697
all 4698
= 1550 48
ind 58
= 488 1
* 0 5
= 1 4703
spec 49 1 857
refl 48
law 4706
subst 4704 48 0 4705 4707
subst 4702 0 48 4708 1621
mp 4700 4701 4709
* 17 6
= 4711 1
+ 52 5
+ 62 17
= 4714 1
+ 57 5
* 6 17
= 1 4717
spec 55 1 857
spec 54 5 4719
refl 3019
law 4721
subst 4718 3019 4716 4720 4722
= 4714 42
refl 4713
law 4725
subst 4724 52 57 857 4726
subst 4715 4716 3019 4723 4727
mulS 5 1
law 4729
subst 4712 4713 3019 4728 4730
intro 4731
gen 4732
mp 4699 4710 4733
gen 4734
mp 60 4695 4735
intro 4736
* 6 171
+ 4696 171
= 4738 4739
imp 54 4740
all 4741
+ 1550 0
= 3160 4743
ind 54
= 3164 1
+ 488 0
= 1 4747
add0 1550
law 4749
refl 4743
law 4751
subst 4748 4743 1550 4750 4752
= 1 488
refl 1550
law 4755
subst 4754 1550 0 1621 4756
subst 1017 1550 4743 4753 4757
subst 4746 0 4743 4758 3168
mp 4744 4745 4759
* 146 6
= 4761 1
* 146 5
+ 4763 146
= 4764 1
+ 53 6
+ 62 5
+ 4767 146
= 4768 1
+ 53 5
s 4770
+ 4767 17
s 4772
= 4773 1
+ 4713 1
s 4775
+ 4714 5
s 4777
= 4778 1
+ 4713 171
+ 4714 6
= 4781 3679
= 1 4711
refl 4696
law 4784
subst 4783 4696 4713 4730 4785
refl 4780
law 4787
subst 4782 4713 4696 4786 4788
= 1 4781
addS 4713 1
law 4791
subst 4790 4780 4776 4792 4788
subst 4779 4780 4739 4789 4793
= 4773 171
+ 4767 1
+ 4607 5
= 4796 4797
+ 4641 5
+ 4799 1
+ 4649 5
= 4800 4801
all 4802
spec 29 52 857
spec 4803 1 4804
spec 4798 5 4805
refl 4771
law 4807
subst 4795 4770 4775 4806 4808
subst 4774 4776 4739 4794 4809
addS 53 5
law 4811
subst 4769 4771 4739 4810 4812
= 4764 3683
subst 4814 51 53 857 3307
subst 4765 4766 4739 4813 4815
mulS 6 1
law 4817
subst 4762 3305 4739 4816 4818
intro 4819
gen 4820
mp 4742 4760 4821
gen 4822
mp 56 4737 4823
intro 4824
* 0 171
= 4826 0
imp 49 4827
all 4828
* 0 0
= 4830 0
ind 49
mul0 0
law 4833
mp 4831 4832 4834
* 0 6
= 4836 1
+ 48 0
+ 4703 0
= 4839 1
add0 48
law 4841
subst 4840 48 0 857 4842
mulS 0 1
law 4844
subst 4837 4838 0 4843 4845
intro 4846
gen 4847
mp 4829 4835 4848
mp 50 4825 4849
intro 4850
= 100 25
imp 4852 2440
= 115 8
= 114 5
imp 4854 4855
all 4856
spec 40 17 857
spec 4857 5 4858
spec 4853 1 4859
= 122 1
= 3794 1
spec 14 5 3431
subst 4862 13 8 4863 857
subst 4861 42 8 4864 3837
mp 36 4860 4865
intro 4866
gen 4867
gen 4868
gen 4869
mp 47 4851 4870
intro 4871
+ 17 171
= 4873 3677
imp 4874 37
imp 38 4875
all 4876
= 3438 3436
imp 4878 91
ind 38
subst 4516 3436 1 3442 857
subst 1619 3438 1 4881 3700
intro 4882
mp 4879 4880 4883
= 3789 9
inj 25 8
law 4886
+ 99 6
= 4888 1
subst 4889 3677 9 4684 857
= 1 4888
addS 17 1
law 4892
refl 4873
law 4894
subst 4891 4873 3789 4893 4895
subst 3792 4873 9 4890 4896
mp 4885 4887 4897
mp 36 857 4898
intro 4899
intro 4900
gen 4901
mp 4877 4884 4902
gen 4903
gen 4904
mp 41 4872 4905
intro 4906
+ 99 18
= 4908 1
+ 4549 5
= 4910 1
+ 4324 1
+ 17 99
+ 4913 1
+ 17 100
= 4914 4915
spec 4302 17 4303
spec 4916 1 4917
= 4910 13
spec 3805 5 3806
refl 19
law 4921
subst 4919 18 4324 4920 4922
subst 4911 4912 31 4918 4923
= 1 4910
+ 4549 1
+ 99 25
= 4926 4927
= 4440 4345
all 4929
spec 23 17 857
spec 4930 5 4931
spec 4928 1 4932
subst 4925 19 20 4933 4922
subst 4909 19 31 4924 4934
gen 4935
gen 4936
gen 4937
mp 35 4907 4938
intro 4939
+ 17 13
+ 122 17
= 1 4942
spec 4930 1 4931
spec 4301 5 4944
refl 26
law 4946
subst 4943 26 4941 4945 4947
= 4908 100
refl 20
law 4950
subst 4949 8 13 3711 4951
subst 4909 4941 26 4948 4952
subst 4911 20 26 4953 4933
gen 4954
gen 4955
gen 4956
mp 30 4940 4957
intro 4958
+ 18 171
+ 17 3677
= 4960 4961
imp 21 4962
all 4963
+ 8 0
+ 5 3436
= 4965 4966
ind 21
+ 18 0
= 4969 1
= 18 25
= 1 3438
refl 3436
law 4973
subst 4972 3436 1 3442 4974
refl 8
law 4976
subst 4971 1 3436 4975 4977
add0 8
law 4979
subst 4970 8 4966 4978 4980
mp 4967 4968 4981
+ 4549 6
= 4983 1
s 19
s 4910
= 4986 1
s 20
s 4908
= 4989 1
+ 17 9
+ 99 4633
= 4992 100
= 1 3691
subst 4994 3677 9 4684 3758
refl 4991
law 4996
subst 4993 9 3677 4995 4997
= 1 4992
addS 17 8
law 5000
subst 4999 4991 4988 5001 4997
subst 4990 4991 4961 4998 5002
= 4986 171
refl 4985
law 5005
subst 5004 19 20 857 5006
subst 4987 4988 4961 5003 5007
addS 18 1
law 5009
subst 4984 4985 4961 5008 5010
intro 5011
gen 5012
mp 4964 4982 5013
gen 5014
gen 5015
mp 24 4959 5016
intro 5017
+ 171 5
= 3677 5019
imp 14 5020
all 5021
= 3436 2
ind 14
+ 0 5
= 1 5025
refl 2
law 5027
subst 5026 2 1 4536 5028
subst 4514 1 2 5029 3442
mp 5023 5024 5030
= 4633 1
s 13
+ 6 17
= 1 5034
spec 11 1 857
spec 10 5 5036
refl 5019
law 5038
subst 5035 5019 5033 5037 5039
= 4633 171
refl 9
law 5042
subst 5041 8 13 857 5043
subst 5032 5033 5019 5040 5044
subst 3692 9 5019 5045 4684
intro 5046
gen 5047
mp 5022 5031 5048
gen 5049
mp 16 5018 5050
intro 5051
+ 6 171
s 3677
= 5053 5054
imp 10 5055
all 5056
+ 171 0
= 5058 3437
ind 10
+ 6 0
= 5061 1
subst 3628 1 3436 4975 3653
add0 171
law 5064
subst 5062 171 3437 5063 5065
mp 5059 5060 5066
+ 146 6
= 5068 1
s 7
s 3693
= 5071 1
s 9
s 4633
= 5074 171
refl 5073
law 5076
subst 5075 9 3677 4995 5077
= 5071 171
refl 5070
law 5080
subst 5079 7 9 857 5081
subst 5072 5073 5054 5078 5082
addS 6 1
law 5084
subst 5069 5070 5054 5083 5085
intro 5086
gen 5087
mp 5057 5067 5088
gen 5089
mp 12 5052 5090
intro 5091
+ 0 171
= 5093 171
imp 3 5094
all 5095
+ 0 0
= 5097 0
ind 3
add0 0
law 5100
mp 5098 5099 5101
+ 0 6
= 5103 1
s 2
s 5025
= 5106 171
refl 5105
law 5108
subst 5107 2 1 857 5109
addS 0 1
law 5111
subst 5104 5105 171 5110 5112
intro 5113
gen 5114
mp 5096 5102 5115
mp 4 5092 5116"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ n4))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n4)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n5 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ n4))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n4)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n5 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)))))))))))))))) :=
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
