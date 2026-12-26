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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n10
v n11
* 4 5
v n6
+ 6 7
s 8
v n14
* 9 10
s 11
= 3 12
bot
imp 13 14
all 15
imp 16 14
v n15
* 2 12
+ 19 0
= 18 20
imp 21 14
all 22
imp 23 14
imp 24 14
imp 17 25
imp 26 14
v n3
s 28
+ 29 2
v n12
* 9 31
s 32
= 30 33
imp 34 14
all 35
imp 36 14
v n13
* 2 33
+ 39 28
= 38 40
imp 41 14
all 42
imp 43 14
imp 44 14
imp 37 45
imp 46 14
v n2
s 48
+ 49 2
s 7
v n8
* 51 52
s 53
= 50 54
imp 55 14
all 56
imp 57 14
v n9
* 2 54
+ 60 48
= 59 61
imp 62 14
all 63
imp 64 14
imp 65 14
imp 58 66
imp 67 14
+ 48 2
v n7
= 69 70
imp 71 14
all 72
imp 73 14
v n1
+ 75 2
= 76 7
imp 74 77
+ 70 2
= 79 48
imp 80 14
all 81
imp 82 14
z
= 2 84
imp 83 85
imp 86 14
imp 78 87
imp 88 14
* 28 75
* 48 2
+ 90 91
= 0 92
imp 93 14
imp 89 94
imp 95 14
imp 96 14
imp 68 97
imp 98 14
imp 99 14
imp 47 100
imp 101 14
imp 102 14
imp 27 103
imp 104 14
imp 105 14
all 106
imp 107 14
imp 108 14
all 109
imp 110 14
imp 111 14
all 112
imp 113 14
imp 114 14
all 115
imp 116 14
imp 117 14
all 118
imp 119 14
all 120
all 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
* 1 75
s 131
= 30 132
imp 133 14
all 134
imp 135 14
* 2 132
+ 137 28
= 48 138
imp 139 14
all 140
imp 141 14
imp 142 14
imp 136 143
imp 144 14
= 50 7
imp 146 14
all 147
imp 148 14
s 75
+ 150 2
* 49 70
s 152
= 151 153
imp 154 14
all 155
imp 156 14
* 2 153
+ 158 75
= 52 159
imp 160 14
all 161
imp 162 14
imp 163 14
imp 157 164
imp 165 14
* 49 28
s 167
= 151 168
imp 169 14
all 170
imp 171 14
* 2 168
+ 173 75
= 0 174
imp 175 14
all 176
imp 177 14
imp 178 14
imp 172 179
imp 180 14
imp 166 181
imp 149 182
all 183
all 184
imp 185 14
imp 145 186
imp 187 14
imp 188 14
all 189
imp 190 14
imp 191 14
all 192
imp 193 14
all 194
all 195
all 196
all 197
s 84
+ 199 2
* 199 75
s 201
= 200 202
imp 203 14
all 204
imp 205 14
* 2 202
+ 207 84
= 48 208
imp 209 14
all 210
imp 211 14
imp 212 14
imp 206 213
imp 214 14
v n5
= 151 216
imp 217 14
all 218
imp 219 14
* 29 0
s 221
= 50 222
imp 223 14
all 224
imp 225 14
* 2 222
+ 227 48
= 216 228
imp 229 14
all 230
imp 231 14
imp 232 14
imp 226 233
imp 234 14
v n16
* 18 236
+ 237 70
s 238
v n19
* 239 240
s 241
= 3 242
imp 243 14
all 244
imp 245 14
v n20
* 2 242
+ 248 0
= 247 249
imp 250 14
all 251
imp 252 14
imp 253 14
imp 246 254
imp 255 14
v n17
* 239 257
s 258
= 30 259
imp 260 14
all 261
imp 262 14
v n18
* 2 259
+ 265 28
= 264 266
imp 267 14
all 268
imp 269 14
imp 270 14
imp 263 271
imp 272 14
s 70
* 274 38
s 275
= 50 276
imp 277 14
all 278
imp 279 14
* 2 276
+ 281 48
= 10 282
imp 283 14
all 284
imp 285 14
imp 286 14
imp 280 287
imp 288 14
= 69 31
imp 290 14
all 291
imp 292 14
= 76 5
imp 293 294
+ 31 2
= 296 48
imp 297 14
all 298
imp 299 14
imp 300 85
imp 301 14
imp 295 302
imp 303 14
imp 304 94
imp 305 14
imp 306 14
imp 289 307
imp 308 14
imp 309 14
imp 273 310
imp 311 14
imp 312 14
imp 256 313
imp 314 14
imp 315 14
all 316
imp 317 14
imp 318 14
all 319
imp 320 14
imp 321 14
all 322
imp 323 14
imp 324 14
all 325
imp 326 14
+ 48 75
s 328
+ 329 2
s 29
* 331 0
s 332
= 330 333
imp 334 14
all 335
imp 336 14
* 2 333
+ 338 328
= 216 339
imp 340 14
all 341
imp 342 14
imp 343 14
imp 337 344
imp 345 14
imp 346 14
imp 327 347
imp 348 14
imp 349 14
imp 235 350
imp 351 14
imp 352 14
all 353
imp 354 14
imp 355 14
all 356
imp 357 14
imp 220 358
all 359
imp 360 14
imp 145 361
imp 362 14
imp 363 14
imp 215 364
imp 365 14
imp 366 14
all 367
imp 368 14
imp 369 14
all 370
imp 371 14
imp 372 14
all 373
imp 374 14
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
imp 198 385
imp 130 386"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
= 8 5
bot
imp 46 47
all 48
imp 49 47
all 50
= 2 5
imp 52 47
all 53
imp 54 47
all 55
= 5 1
= 25 5
imp 58 47
all 59
imp 60 47
imp 57 61
all 62
all 63
v n3
+ 65 1
= 66 17
imp 67 47
all 68
imp 69 47
= 66 5
imp 71 47
all 72
imp 73 47
imp 61 74
imp 70 75
all 76
all 77
all 78
+ 65 5
+ 80 1
= 81 18
imp 82 47
all 83
imp 84 47
imp 85 70
all 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 47
all 93
imp 94 47
imp 61 95
all 96
all 97
= 7 5
imp 99 47
all 100
imp 101 47
imp 102 47
all 103
= 1 0
imp 105 47
s 1
= 5 107
imp 108 47
all 109
imp 110 47
imp 106 111
all 112
imp 57 47
= 91 5
imp 115 47
all 116
imp 117 47
imp 114 118
imp 61 119
all 120
all 121
s 0
+ 123 1
= 124 6
imp 125 47
all 126
imp 127 47
all 128
* 123 5
s 130
= 124 131
imp 132 47
all 133
imp 134 47
* 1 131
+ 136 0
= 17 137
imp 138 47
all 139
imp 140 47
imp 141 47
imp 135 142
imp 143 47
= 7 0
imp 145 47
all 146
imp 147 47
s 65
v n4
* 149 150
s 151
= 91 152
imp 153 47
all 154
imp 155 47
v n5
* 1 152
+ 158 17
= 157 159
imp 160 47
all 161
imp 162 47
imp 163 47
imp 156 164
imp 165 47
s 150
+ 167 1
v n13
v n14
* 169 170
v n7
+ 171 172
s 173
v n17
* 174 175
s 176
= 168 177
imp 178 47
all 179
imp 180 47
v n18
* 1 177
+ 183 150
= 182 184
imp 185 47
all 186
imp 187 47
imp 188 47
imp 181 189
imp 190 47
+ 149 1
v n15
* 174 193
s 194
= 192 195
imp 196 47
all 197
imp 198 47
v n16
* 1 195
+ 201 65
= 200 202
imp 203 47
all 204
imp 205 47
imp 206 47
imp 199 207
imp 208 47
s 172
v n11
* 210 211
s 212
= 91 213
imp 214 47
all 215
imp 216 47
v n12
* 1 213
+ 219 17
= 218 220
imp 221 47
all 222
imp 223 47
imp 224 47
imp 217 225
imp 226 47
v n10
= 25 228
imp 229 47
all 230
imp 231 47
v n9
= 8 233
imp 232 234
+ 228 1
= 236 17
imp 237 47
all 238
imp 239 47
imp 240 105
imp 241 47
imp 235 242
imp 243 47
* 65 5
* 17 1
+ 245 246
= 150 247
imp 248 47
imp 244 249
imp 250 47
imp 251 47
imp 227 252
imp 253 47
imp 254 47
imp 209 255
imp 256 47
imp 257 47
imp 191 258
imp 259 47
imp 260 47
all 261
imp 262 47
imp 263 47
all 264
imp 265 47
imp 266 47
all 267
imp 268 47
imp 269 47
all 270
imp 271 47
s 18
+ 273 1
s 149
* 275 150
s 276
= 274 277
imp 278 47
all 279
imp 280 47
* 1 277
+ 282 18
= 157 283
imp 284 47
all 285
imp 286 47
imp 287 47
imp 281 288
imp 289 47
imp 290 47
imp 272 291
imp 292 47
imp 293 47
imp 166 294
imp 295 47
imp 296 47
all 297
imp 298 47
imp 299 47
all 300
imp 301 47
imp 148 302
all 303
imp 304 47
imp 144 305
imp 306 47
imp 307 47
imp 144 308
imp 309 47
imp 310 47
all 311
imp 312 47
imp 313 47
all 314
imp 315 47
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
* 228 211
v n6
+ 326 327
s 328
* 329 170
s 330
= 168 331
imp 332 47
all 333
imp 334 47
* 1 331
+ 336 150
= 193 337
imp 338 47
all 339
imp 340 47
imp 341 47
imp 335 342
imp 343 47
* 329 218
s 345
= 192 346
imp 347 47
all 348
imp 349 47
* 1 346
+ 351 65
= 169 352
imp 353 47
all 354
imp 355 47
imp 356 47
imp 350 357
imp 358 47
s 327
v n8
* 360 361
s 362
= 91 363
imp 364 47
all 365
imp 366 47
* 1 363
+ 368 17
= 233 369
imp 370 47
all 371
imp 372 47
imp 373 47
imp 367 374
imp 375 47
= 25 172
imp 377 47
all 378
imp 379 47
= 8 327
imp 380 381
+ 172 1
= 383 17
imp 384 47
all 385
imp 386 47
imp 387 105
imp 388 47
imp 382 389
imp 390 47
imp 391 249
imp 392 47
imp 393 47
imp 376 394
imp 395 47
imp 396 47
imp 359 397
imp 398 47
imp 399 47
imp 344 400
imp 401 47
imp 402 47
all 403
imp 404 47
imp 405 47
all 406
imp 407 47
imp 408 47
all 409
imp 410 47
imp 411 47
all 412
imp 413 47
imp 414 47
all 415
imp 416 47
all 417
all 418
all 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426
imp 427 417
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
* 167 5
s 439
= 192 440
imp 441 47
all 442
imp 443 47
* 1 440
+ 445 65
= 17 446
imp 447 47
all 448
imp 449 47
imp 450 47
imp 444 451
imp 452 47
= 91 327
imp 454 47
all 455
imp 456 47
* 90 172
s 458
= 7 459
imp 460 47
all 461
imp 462 47
* 1 459
+ 464 5
= 361 465
imp 466 47
all 467
imp 468 47
imp 469 47
imp 463 470
imp 471 47
* 90 65
s 473
= 7 474
imp 475 47
all 476
imp 477 47
* 1 474
+ 479 5
= 150 480
imp 481 47
all 482
imp 483 47
imp 484 47
imp 478 485
imp 486 47
imp 472 487
imp 457 488
all 489
all 490
imp 491 47
imp 453 492
imp 493 47
imp 494 47
all 495
imp 496 47
imp 497 47
all 498
imp 499 47
all 500
all 501
all 502
all 503
imp 504 500
all 505
all 506
all 507
all 508
imp 95 61
all 510
all 511
s 157
* 513 5
s 514
= 168 515
imp 516 47
all 517
imp 518 47
* 1 515
+ 520 150
= 17 521
imp 522 47
all 523
imp 524 47
imp 525 47
imp 519 526
imp 527 47
= 7 327
imp 529 47
all 530
imp 531 47
* 200 175
+ 533 172
s 534
v n20
* 535 536
s 537
= 168 538
imp 539 47
all 540
imp 541 47
v n21
* 1 538
+ 544 150
= 543 545
imp 546 47
all 547
imp 548 47
imp 549 47
imp 542 550
imp 551 47
* 535 182
s 553
= 192 554
imp 555 47
all 556
imp 557 47
v n19
* 1 554
+ 560 65
= 559 561
imp 562 47
all 563
imp 564 47
imp 565 47
imp 558 566
imp 567 47
* 210 170
s 569
= 91 570
imp 571 47
all 572
imp 573 47
* 1 570
+ 575 17
= 193 576
imp 577 47
all 578
imp 579 47
imp 580 47
imp 574 581
imp 582 47
= 25 169
imp 584 47
all 585
imp 586 47
= 8 218
imp 587 588
+ 169 1
= 590 17
imp 591 47
all 592
imp 593 47
imp 594 105
imp 595 47
imp 589 596
imp 597 47
imp 598 249
imp 599 47
imp 600 47
imp 583 601
imp 602 47
imp 603 47
imp 568 604
imp 605 47
imp 606 47
imp 552 607
imp 608 47
imp 609 47
all 610
imp 611 47
imp 612 47
all 613
imp 614 47
imp 615 47
all 616
imp 617 47
imp 618 47
all 619
imp 620 47
imp 621 291
imp 622 47
imp 623 47
imp 166 624
imp 625 47
imp 626 47
all 627
imp 628 47
imp 629 47
all 630
imp 631 47
imp 532 632
all 633
imp 634 47
imp 528 635
imp 636 47
imp 637 47
imp 144 638
imp 639 47
imp 640 47
all 641
imp 642 47
imp 643 47
all 644
imp 645 47
* 211 218
+ 647 172
s 648
* 649 193
s 650
= 168 651
imp 652 47
all 653
imp 654 47
* 1 651
+ 656 150
= 200 657
imp 658 47
all 659
imp 660 47
imp 661 47
imp 655 662
imp 663 47
* 649 169
s 665
= 192 666
imp 667 47
all 668
imp 669 47
* 1 666
+ 671 65
= 170 672
imp 673 47
all 674
imp 675 47
imp 676 47
imp 670 677
imp 678 47
* 210 233
s 680
= 91 681
imp 682 47
all 683
imp 684 47
* 1 681
+ 686 17
= 228 687
imp 688 47
all 689
imp 690 47
imp 691 47
imp 685 692
imp 693 47
= 25 361
imp 695 47
all 696
imp 697 47
= 8 172
imp 698 699
+ 361 1
= 701 17
imp 702 47
all 703
imp 704 47
imp 705 105
imp 706 47
imp 700 707
imp 708 47
imp 709 249
imp 710 47
imp 711 47
imp 694 712
imp 713 47
imp 714 47
imp 679 715
imp 716 47
imp 717 47
imp 664 718
imp 719 47
imp 720 47
all 721
imp 722 47
imp 723 47
all 724
imp 725 47
imp 726 47
all 727
imp 728 47
imp 729 47
all 730
imp 731 47
+ 150 65
s 733
+ 734 1
s 513
* 736 5
s 737
= 735 738
imp 739 47
all 740
imp 741 47
* 1 738
+ 743 733
= 17 744
imp 745 47
all 746
imp 747 47
imp 748 47
imp 742 749
imp 750 47
= 7 360
imp 752 47
all 753
imp 754 47
imp 755 632
all 756
imp 757 47
imp 751 758
imp 759 47
imp 760 47
imp 144 761
imp 762 47
imp 763 47
all 764
imp 765 47
imp 766 47
all 767
imp 768 47
imp 732 769
imp 646 770
imp 504 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
= 7 157
imp 785 47
all 786
imp 787 47
* 193 200
+ 789 172
s 790
* 791 559
s 792
= 168 793
imp 794 47
all 795
imp 796 47
* 1 793
+ 798 150
= 536 799
imp 800 47
all 801
imp 802 47
imp 803 47
imp 797 804
imp 805 47
* 791 175
s 807
= 192 808
imp 809 47
all 810
imp 811 47
* 1 808
+ 813 65
= 182 814
imp 815 47
all 816
imp 817 47
imp 818 47
imp 812 819
imp 820 47
* 210 169
s 822
= 91 823
imp 824 47
all 825
imp 826 47
* 1 823
+ 828 17
= 170 829
imp 830 47
all 831
imp 832 47
imp 833 47
imp 827 834
imp 835 47
= 25 218
imp 837 47
all 838
imp 839 47
= 8 211
imp 840 841
+ 218 1
= 843 17
imp 844 47
all 845
imp 846 47
imp 847 105
imp 848 47
imp 842 849
imp 850 47
imp 851 249
imp 852 47
imp 853 47
imp 836 854
imp 855 47
imp 856 47
imp 821 857
imp 858 47
imp 859 47
imp 806 860
imp 861 47
imp 862 47
all 863
imp 864 47
imp 865 47
all 866
imp 867 47
imp 868 47
all 869
imp 870 47
imp 871 47
all 872
imp 873 47
imp 874 291
imp 875 47
imp 876 47
imp 166 877
imp 878 47
imp 879 47
all 880
imp 881 47
imp 882 47
all 883
imp 884 47
imp 788 885
all 886
imp 887 47
imp 453 888
imp 889 47
imp 890 47
imp 144 891
imp 892 47
imp 893 47
all 894
imp 895 47
imp 896 47
all 897
imp 898 47
imp 899 47
all 900
imp 901 47
all 902
imp 504 903
imp 427 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 583 854
imp 915 47
imp 916 47
imp 568 917
imp 918 47
imp 919 47
imp 552 920
imp 921 47
imp 922 47
all 923
imp 924 47
imp 925 47
all 926
imp 927 47
imp 928 47
all 929
imp 930 47
imp 931 47
all 932
imp 933 47
imp 934 291
imp 935 47
imp 936 47
imp 166 937
imp 938 47
imp 939 47
all 940
imp 941 47
imp 942 47
all 943
imp 944 47
imp 788 945
all 946
imp 947 47
imp 453 948
imp 949 47
imp 950 47
imp 144 951
imp 952 47
imp 953 47
all 954
imp 955 47
imp 956 47
all 957
imp 958 47
imp 959 47
all 960
imp 961 47
all 962
imp 504 963
imp 427 964
* 175 182
+ 966 172
s 967
* 968 543
s 969
= 168 970
imp 971 47
all 972
imp 973 47
v n22
* 1 970
+ 976 150
= 975 977
imp 978 47
all 979
imp 980 47
imp 981 47
imp 974 982
imp 983 47
* 968 559
s 985
= 192 986
imp 987 47
all 988
imp 989 47
* 1 986
+ 991 65
= 536 992
imp 993 47
all 994
imp 995 47
imp 996 47
imp 990 997
imp 998 47
= 200 829
imp 1000 47
all 1001
imp 1002 47
imp 1003 47
imp 827 1004
imp 1005 47
imp 1006 854
imp 1007 47
imp 1008 47
imp 999 1009
imp 1010 47
imp 1011 47
imp 984 1012
imp 1013 47
imp 1014 47
all 1015
imp 1016 47
imp 1017 47
all 1018
imp 1019 47
imp 1020 47
all 1021
imp 1022 47
imp 1023 47
all 1024
imp 1025 47
imp 1026 291
imp 1027 47
imp 1028 47
imp 166 1029
imp 1030 47
imp 1031 47
all 1032
imp 1033 47
imp 1034 47
all 1035
imp 1036 47
imp 788 1037
all 1038
imp 1039 47
imp 453 1040
imp 1041 47
imp 1042 47
imp 144 1043
imp 1044 47
imp 1045 47
all 1046
imp 1047 47
imp 1048 47
all 1049
imp 1050 47
imp 1051 47
all 1052
imp 1053 47
all 1054
imp 504 1055
imp 427 1056
all 1057
* 182 559
+ 1059 172
s 1060
* 1061 975
s 1062
= 168 1063
imp 1064 47
all 1065
imp 1066 47
v n23
* 1 1063
+ 1069 150
= 1068 1070
imp 1071 47
all 1072
imp 1073 47
imp 1074 47
imp 1067 1075
imp 1076 47
* 1061 536
s 1078
= 192 1079
imp 1080 47
all 1081
imp 1082 47
* 1 1079
+ 1084 65
= 543 1085
imp 1086 47
all 1087
imp 1088 47
imp 1089 47
imp 1083 1090
imp 1091 47
imp 1092 857
imp 1093 47
imp 1094 47
imp 1077 1095
imp 1096 47
imp 1097 47
all 1098
imp 1099 47
imp 1100 47
all 1101
imp 1102 47
imp 1103 47
all 1104
imp 1105 47
imp 1106 47
all 1107
imp 1108 47
imp 1109 291
imp 1110 47
imp 1111 47
imp 166 1112
imp 1113 47
imp 1114 47
all 1115
imp 1116 47
imp 1117 47
all 1118
imp 1119 47
imp 788 1120
all 1121
imp 1122 47
imp 453 1123
imp 1124 47
imp 1125 47
imp 144 1126
imp 1127 47
imp 1128 47
all 1129
imp 1130 47
imp 1131 47
all 1132
imp 1133 47
imp 1134 47
all 1135
imp 1136 47
all 1137
imp 504 1138
imp 427 1139
all 1140
all 1141
* 193 536
+ 1143 172
s 1144
* 1145 1068
s 1146
= 168 1147
imp 1148 47
all 1149
imp 1150 47
v n24
* 1 1147
+ 1153 150
= 1152 1154
imp 1155 47
all 1156
imp 1157 47
imp 1158 47
imp 1151 1159
imp 1160 47
* 1145 543
s 1162
= 192 1163
imp 1164 47
all 1165
imp 1166 47
* 1 1163
+ 1168 65
= 975 1169
imp 1170 47
all 1171
imp 1172 47
imp 1173 47
imp 1167 1174
imp 1175 47
imp 1176 857
imp 1177 47
imp 1178 47
imp 1161 1179
imp 1180 47
imp 1181 47
all 1182
imp 1183 47
imp 1184 47
all 1185
imp 1186 47
imp 1187 47
all 1188
imp 1189 47
imp 1190 47
all 1191
imp 1192 47
imp 1193 291
imp 1194 47
imp 1195 47
imp 166 1196
imp 1197 47
imp 1198 47
all 1199
imp 1200 47
imp 1201 47
all 1202
imp 1203 47
imp 788 1204
all 1205
imp 1206 47
imp 453 1207
imp 1208 47
imp 1209 47
imp 144 1210
imp 1211 47
imp 1212 47
all 1213
imp 1214 47
imp 1215 47
all 1216
imp 1217 47
imp 1218 47
all 1219
imp 1220 47
all 1221
imp 504 1222
imp 427 1223
all 1224
all 1225
all 1226
* 791 1152
s 1228
= 168 1229
imp 1230 47
all 1231
imp 1232 47
v n25
* 1 1229
+ 1235 150
= 1234 1236
imp 1237 47
all 1238
imp 1239 47
imp 1240 47
imp 1233 1241
imp 1242 47
* 791 975
s 1244
= 192 1245
imp 1246 47
all 1247
imp 1248 47
* 1 1245
+ 1250 65
= 1068 1251
imp 1252 47
all 1253
imp 1254 47
imp 1255 47
imp 1249 1256
imp 1257 47
imp 1258 857
imp 1259 47
imp 1260 47
imp 1243 1261
imp 1262 47
imp 1263 47
all 1264
imp 1265 47
imp 1266 47
all 1267
imp 1268 47
imp 1269 47
all 1270
imp 1271 47
imp 1272 47
all 1273
imp 1274 47
imp 1275 291
imp 1276 47
imp 1277 47
imp 166 1278
imp 1279 47
imp 1280 47
all 1281
imp 1282 47
imp 1283 47
all 1284
imp 1285 47
imp 788 1286
all 1287
imp 1288 47
imp 453 1289
imp 1290 47
imp 1291 47
imp 144 1292
imp 1293 47
imp 1294 47
all 1295
imp 1296 47
imp 1297 47
all 1298
imp 1299 47
imp 1300 47
all 1301
imp 1302 47
all 1303
imp 504 1304
imp 427 1305
all 1306
all 1307
all 1308
all 1309
* 791 1234
s 1311
= 168 1312
imp 1313 47
all 1314
imp 1315 47
v n26
* 1 1312
+ 1318 150
= 1317 1319
imp 1320 47
all 1321
imp 1322 47
imp 1323 47
imp 1316 1324
imp 1325 47
= 1152 814
imp 1327 47
all 1328
imp 1329 47
imp 1330 47
imp 812 1331
imp 1332 47
imp 1333 857
imp 1334 47
imp 1335 47
imp 1326 1336
imp 1337 47
imp 1338 47
all 1339
imp 1340 47
imp 1341 47
all 1342
imp 1343 47
imp 1344 47
all 1345
imp 1346 47
imp 1347 47
all 1348
imp 1349 47
imp 1350 291
imp 1351 47
imp 1352 47
imp 166 1353
imp 1354 47
imp 1355 47
all 1356
imp 1357 47
imp 1358 47
all 1359
imp 1360 47
imp 788 1361
all 1362
imp 1363 47
imp 453 1364
imp 1365 47
imp 1366 47
imp 144 1367
imp 1368 47
imp 1369 47
all 1370
imp 1371 47
imp 1372 47
all 1373
imp 1374 47
imp 1375 47
all 1376
imp 1377 47
all 1378
imp 504 1379
imp 427 1380
all 1381
all 1382
all 1383
all 1384
all 1385
* 791 1317
s 1387
= 168 1388
imp 1389 47
all 1390
imp 1391 47
v n27
* 1 1388
+ 1394 150
= 1393 1395
imp 1396 47
all 1397
imp 1398 47
imp 1399 47
imp 1392 1400
imp 1401 47
imp 1402 860
imp 1403 47
imp 1404 47
all 1405
imp 1406 47
imp 1407 47
all 1408
imp 1409 47
imp 1410 47
all 1411
imp 1412 47
imp 1413 47
all 1414
imp 1415 47
imp 1416 291
imp 1417 47
imp 1418 47
imp 166 1419
imp 1420 47
imp 1421 47
all 1422
imp 1423 47
imp 1424 47
all 1425
imp 1426 47
imp 788 1427
all 1428
imp 1429 47
imp 453 1430
imp 1431 47
imp 1432 47
imp 144 1433
imp 1434 47
imp 1435 47
all 1436
imp 1437 47
imp 1438 47
all 1439
imp 1440 47
imp 1441 47
all 1442
imp 1443 47
all 1444
imp 504 1445
imp 427 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
v n28
= 1454 799
imp 1455 47
all 1456
imp 1457 47
imp 1458 47
imp 797 1459
imp 1460 47
imp 1461 860
imp 1462 47
imp 1463 47
all 1464
imp 1465 47
imp 1466 47
all 1467
imp 1468 47
imp 1469 47
all 1470
imp 1471 47
imp 1472 47
all 1473
imp 1474 47
imp 1475 291
imp 1476 47
imp 1477 47
imp 166 1478
imp 1479 47
imp 1480 47
all 1481
imp 1482 47
imp 1483 47
all 1484
imp 1485 47
imp 788 1486
all 1487
imp 1488 47
imp 453 1489
imp 1490 47
imp 1491 47
imp 144 1492
imp 1493 47
imp 1494 47
all 1495
imp 1496 47
imp 1497 47
all 1498
imp 1499 47
imp 1500 47
all 1501
imp 1502 47
all 1503
imp 504 1504
imp 427 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
hyp
spec 913 361 1514
spec 1513 172 1515
spec 1453 327 1516
spec 1386 157 1517
spec 1310 150 1518
spec 1227 65 1519
spec 1142 17 1520
spec 1058 5 1521
spec 965 1 1522
mp 427 1523 1514
mp 504 1524 1514
gen 1525
gen 1526
gen 1527
gen 1528
gen 1529
gen 1530
gen 1531
gen 1532
gen 1533
intro 1534
intro 1535
intro 1536
s 167
* 1538 5
s 1539
= 192 1540
imp 1541 47
all 1542
imp 1543 47
* 1 1540
+ 1545 65
= 17 1546
imp 1547 47
all 1548
imp 1549 47
imp 1550 47
imp 1544 1551
imp 1552 47
= 7 513
imp 1554 47
all 1555
imp 1556 47
imp 1557 885
all 1558
imp 1559 47
imp 1553 1560
imp 1561 47
imp 1562 47
imp 144 1563
imp 1564 47
imp 1565 47
all 1566
imp 1567 47
imp 1568 47
all 1569
imp 1570 47
imp 1571 47
all 1572
imp 1573 47
imp 902 1574
all 1575
= 192 131
imp 1577 47
all 1578
imp 1579 47
+ 136 65
= 17 1581
imp 1582 47
all 1583
imp 1584 47
imp 1585 47
imp 1580 1586
imp 1587 47
* 170 193
+ 1589 172
s 1590
* 1591 182
s 1592
= 168 1593
imp 1594 47
all 1595
imp 1596 47
* 1 1593
+ 1598 150
= 559 1599
imp 1600 47
all 1601
imp 1602 47
imp 1603 47
imp 1597 1604
imp 1605 47
* 1591 200
s 1607
= 192 1608
imp 1609 47
all 1610
imp 1611 47
* 1 1608
+ 1613 65
= 175 1614
imp 1615 47
all 1616
imp 1617 47
imp 1618 47
imp 1612 1619
imp 1620 47
* 210 218
s 1622
= 91 1623
imp 1624 47
all 1625
imp 1626 47
* 1 1623
+ 1628 17
= 169 1629
imp 1630 47
all 1631
imp 1632 47
imp 1633 47
imp 1627 1634
imp 1635 47
= 25 211
imp 1637 47
all 1638
imp 1639 47
= 8 228
imp 1640 1641
+ 211 1
= 1643 17
imp 1644 47
all 1645
imp 1646 47
imp 1647 105
imp 1648 47
imp 1642 1649
imp 1650 47
imp 1651 249
imp 1652 47
imp 1653 47
imp 1636 1654
imp 1655 47
imp 1656 47
imp 1621 1657
imp 1658 47
imp 1659 47
imp 1606 1660
imp 1661 47
imp 1662 47
all 1663
imp 1664 47
imp 1665 47
all 1666
imp 1667 47
imp 1668 47
all 1669
imp 1670 47
imp 1671 47
all 1672
imp 1673 47
imp 1674 291
imp 1675 47
imp 1676 47
imp 166 1677
imp 1678 47
imp 1679 47
all 1680
imp 1681 47
imp 1682 47
all 1683
imp 1684 47
imp 148 1685
all 1686
imp 1687 47
imp 1588 1688
imp 1689 47
imp 1690 47
imp 144 1691
imp 1692 47
imp 1693 47
all 1694
imp 1695 47
imp 1696 47
all 1697
imp 1698 47
imp 1699 47
all 1700
imp 1701 47
ind 902
spec 1700 0 1514
imp 1636 252
imp 1705 47
imp 1706 47
imp 1621 1707
imp 1708 47
imp 1709 47
imp 1606 1710
imp 1711 47
imp 1712 47
all 1713
imp 1714 47
imp 1715 47
all 1716
imp 1717 47
imp 1718 47
all 1719
imp 1720 47
imp 1721 47
all 1722
imp 1723 47
imp 1724 291
imp 1725 47
imp 1726 47
imp 166 1727
imp 1728 47
imp 1729 47
all 1730
imp 1731 47
imp 1732 47
all 1733
imp 1734 47
imp 148 1735
all 1736
imp 1737 47
imp 144 1738
imp 1739 47
imp 1740 47
imp 144 1741
imp 1742 47
imp 1743 47
all 1744
imp 1745 47
imp 1746 47
all 1747
imp 1748 47
= 170 220
imp 1750 47
all 1751
imp 1752 47
imp 1753 47
imp 217 1754
imp 1755 47
imp 1756 252
imp 1757 47
imp 1758 47
imp 821 1759
imp 1760 47
imp 1761 47
imp 806 1762
imp 1763 47
imp 1764 47
all 1765
imp 1766 47
imp 1767 47
all 1768
imp 1769 47
imp 1770 47
all 1771
imp 1772 47
imp 1773 47
all 1774
imp 1775 47
imp 1776 291
imp 1777 47
imp 1778 47
imp 166 1779
imp 1780 47
imp 1781 47
all 1782
imp 1783 47
imp 1784 47
all 1785
imp 1786 47
imp 148 1787
all 1788
imp 1789 47
imp 144 1790
imp 1791 47
imp 1792 47
imp 144 1793
imp 1794 47
imp 1795 47
all 1796
imp 1797 47
imp 1798 47
all 1799
imp 1800 47
all 1801
imp 568 255
imp 1803 47
imp 1804 47
imp 552 1805
imp 1806 47
imp 1807 47
all 1808
imp 1809 47
imp 1810 47
all 1811
imp 1812 47
imp 1813 47
all 1814
imp 1815 47
imp 1816 47
all 1817
imp 1818 47
imp 1819 291
imp 1820 47
imp 1821 47
imp 166 1822
imp 1823 47
imp 1824 47
all 1825
imp 1826 47
imp 1827 47
all 1828
imp 1829 47
imp 148 1830
all 1831
imp 1832 47
imp 144 1833
imp 1834 47
imp 1835 47
imp 144 1836
imp 1837 47
imp 1838 47
all 1839
imp 1840 47
imp 1841 47
all 1842
imp 1843 47
all 1844
all 1845
* 169 182
+ 1847 172
s 1848
* 1849 543
s 1850
= 168 1851
imp 1852 47
all 1853
imp 1854 47
* 1 1851
+ 1856 150
= 975 1857
imp 1858 47
all 1859
imp 1860 47
imp 1861 47
imp 1855 1862
imp 1863 47
* 1849 559
s 1865
= 192 1866
imp 1867 47
all 1868
imp 1869 47
* 1 1866
+ 1871 65
= 536 1872
imp 1873 47
all 1874
imp 1875 47
imp 1876 47
imp 1870 1877
imp 1878 47
imp 1879 255
imp 1880 47
imp 1881 47
imp 1864 1882
imp 1883 47
imp 1884 47
all 1885
imp 1886 47
imp 1887 47
all 1888
imp 1889 47
imp 1890 47
all 1891
imp 1892 47
imp 1893 47
all 1894
imp 1895 47
imp 1896 291
imp 1897 47
imp 1898 47
imp 166 1899
imp 1900 47
imp 1901 47
all 1902
imp 1903 47
imp 1904 47
all 1905
imp 1906 47
imp 148 1907
all 1908
imp 1909 47
imp 144 1910
imp 1911 47
imp 1912 47
imp 144 1913
imp 1914 47
imp 1915 47
all 1916
imp 1917 47
imp 1918 47
all 1919
imp 1920 47
all 1921
all 1922
all 1923
* 174 975
s 1925
= 168 1926
imp 1927 47
all 1928
imp 1929 47
* 1 1926
+ 1931 150
= 1068 1932
imp 1933 47
all 1934
imp 1935 47
imp 1936 47
imp 1930 1937
imp 1938 47
* 174 536
s 1940
= 192 1941
imp 1942 47
all 1943
imp 1944 47
* 1 1941
+ 1946 65
= 543 1947
imp 1948 47
all 1949
imp 1950 47
imp 1951 47
imp 1945 1952
imp 1953 47
imp 1954 255
imp 1955 47
imp 1956 47
imp 1939 1957
imp 1958 47
imp 1959 47
all 1960
imp 1961 47
imp 1962 47
all 1963
imp 1964 47
imp 1965 47
all 1966
imp 1967 47
imp 1968 47
all 1969
imp 1970 47
imp 1971 291
imp 1972 47
imp 1973 47
imp 166 1974
imp 1975 47
imp 1976 47
all 1977
imp 1978 47
imp 1979 47
all 1980
imp 1981 47
imp 148 1982
all 1983
imp 1984 47
imp 144 1985
imp 1986 47
imp 1987 47
imp 144 1988
imp 1989 47
imp 1990 47
all 1991
imp 1992 47
imp 1993 47
all 1994
imp 1995 47
all 1996
all 1997
all 1998
all 1999
* 174 1068
s 2001
= 168 2002
imp 2003 47
all 2004
imp 2005 47
* 1 2002
+ 2007 150
= 1152 2008
imp 2009 47
all 2010
imp 2011 47
imp 2012 47
imp 2006 2013
imp 2014 47
= 975 202
imp 2016 47
all 2017
imp 2018 47
imp 2019 47
imp 199 2020
imp 2021 47
imp 2022 255
imp 2023 47
imp 2024 47
imp 2015 2025
imp 2026 47
imp 2027 47
all 2028
imp 2029 47
imp 2030 47
all 2031
imp 2032 47
imp 2033 47
all 2034
imp 2035 47
imp 2036 47
all 2037
imp 2038 47
imp 2039 291
imp 2040 47
imp 2041 47
imp 166 2042
imp 2043 47
imp 2044 47
all 2045
imp 2046 47
imp 2047 47
all 2048
imp 2049 47
imp 148 2050
all 2051
imp 2052 47
imp 144 2053
imp 2054 47
imp 2055 47
imp 144 2056
imp 2057 47
imp 2058 47
all 2059
imp 2060 47
imp 2061 47
all 2062
imp 2063 47
all 2064
all 2065
all 2066
all 2067
all 2068
* 174 1152
s 2070
= 168 2071
imp 2072 47
all 2073
imp 2074 47
* 1 2071
+ 2076 150
= 1234 2077
imp 2078 47
all 2079
imp 2080 47
imp 2081 47
imp 2075 2082
imp 2083 47
imp 2084 258
imp 2085 47
imp 2086 47
all 2087
imp 2088 47
imp 2089 47
all 2090
imp 2091 47
imp 2092 47
all 2093
imp 2094 47
imp 2095 47
all 2096
imp 2097 47
imp 2098 291
imp 2099 47
imp 2100 47
imp 166 2101
imp 2102 47
imp 2103 47
all 2104
imp 2105 47
imp 2106 47
all 2107
imp 2108 47
imp 148 2109
all 2110
imp 2111 47
imp 144 2112
imp 2113 47
imp 2114 47
imp 144 2115
imp 2116 47
imp 2117 47
all 2118
imp 2119 47
imp 2120 47
all 2121
imp 2122 47
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
= 1317 184
imp 2130 47
all 2131
imp 2132 47
imp 2133 47
imp 181 2134
imp 2135 47
imp 2136 258
imp 2137 47
imp 2138 47
all 2139
imp 2140 47
imp 2141 47
all 2142
imp 2143 47
imp 2144 47
all 2145
imp 2146 47
imp 2147 47
all 2148
imp 2149 47
imp 2150 291
imp 2151 47
imp 2152 47
imp 166 2153
imp 2154 47
imp 2155 47
all 2156
imp 2157 47
imp 2158 47
all 2159
imp 2160 47
imp 148 2161
all 2162
imp 2163 47
imp 144 2164
imp 2165 47
imp 2166 47
imp 144 2167
imp 2168 47
imp 2169 47
all 2170
imp 2171 47
imp 2172 47
all 2173
imp 2174 47
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
spec 324 361 1514
spec 2182 172 2183
spec 2129 327 2184
spec 2069 157 2185
spec 2000 150 2186
spec 1924 65 2187
spec 1846 17 2188
spec 1802 5 2189
spec 1749 1 2190
mp 316 1704 2191
intro 2192
mp 1702 1703 2193
= 192 738
imp 2195 47
all 2196
imp 2197 47
+ 743 65
= 17 2199
imp 2200 47
all 2201
imp 2202 47
imp 2203 47
imp 2198 2204
imp 2205 47
imp 2206 758
imp 2207 47
imp 2208 47
imp 144 2209
imp 2210 47
imp 2211 47
all 2212
imp 2213 47
imp 2214 47
all 2215
imp 2216 47
imp 2217 47
all 2218
imp 2219 47
imp 732 47
all 2221
* 218 169
+ 2223 327
s 2224
* 2225 200
s 2226
= 168 2227
imp 2228 47
all 2229
imp 2230 47
* 1 2227
+ 2232 150
= 175 2233
imp 2234 47
all 2235
imp 2236 47
imp 2237 47
imp 2231 2238
imp 2239 47
* 2225 170
s 2241
= 192 2242
imp 2243 47
all 2244
imp 2245 47
* 1 2242
+ 2247 65
= 193 2248
imp 2249 47
all 2250
imp 2251 47
imp 2252 47
imp 2246 2253
imp 2254 47
* 360 228
s 2256
= 91 2257
imp 2258 47
all 2259
imp 2260 47
* 1 2257
+ 2262 17
= 211 2263
imp 2264 47
all 2265
imp 2266 47
imp 2267 47
imp 2261 2268
imp 2269 47
= 25 233
imp 2271 47
all 2272
imp 2273 47
= 8 361
imp 2274 2275
+ 233 1
= 2277 17
imp 2278 47
all 2279
imp 2280 47
imp 2281 105
imp 2282 47
imp 2276 2283
imp 2284 47
imp 2285 249
imp 2286 47
imp 2287 47
imp 2270 2288
imp 2289 47
imp 2290 47
imp 2255 2291
imp 2292 47
imp 2293 47
imp 2240 2294
imp 2295 47
imp 2296 47
all 2297
imp 2298 47
imp 2299 47
all 2300
imp 2301 47
imp 2302 47
all 2303
imp 2304 47
imp 2305 47
all 2306
imp 2307 47
imp 2308 47
all 2309
imp 2310 47
imp 427 2311
+ 171 327
s 2313
* 2314 175
s 2315
= 168 2316
imp 2317 47
all 2318
imp 2319 47
* 1 2316
+ 2321 150
= 182 2322
imp 2323 47
all 2324
imp 2325 47
imp 2326 47
imp 2320 2327
imp 2328 47
* 2314 193
s 2330
= 192 2331
imp 2332 47
all 2333
imp 2334 47
* 1 2331
+ 2336 65
= 200 2337
imp 2338 47
all 2339
imp 2340 47
imp 2341 47
imp 2335 2342
imp 2343 47
* 360 211
s 2345
= 91 2346
imp 2347 47
all 2348
imp 2349 47
* 1 2346
+ 2351 17
= 218 2352
imp 2353 47
all 2354
imp 2355 47
imp 2356 47
imp 2350 2357
imp 2358 47
imp 2359 394
imp 2360 47
imp 2361 47
imp 2344 2362
imp 2363 47
imp 2364 47
imp 2329 2365
imp 2366 47
imp 2367 47
all 2368
imp 2369 47
imp 2370 47
all 2371
imp 2372 47
imp 2373 47
all 2374
imp 2375 47
imp 2376 47
all 2377
imp 2378 47
imp 2379 47
all 2380
imp 2381 47
imp 427 2382
all 2383
+ 1589 327
s 2385
* 2386 182
s 2387
= 168 2388
imp 2389 47
all 2390
imp 2391 47
* 1 2388
+ 2393 150
= 559 2394
imp 2395 47
all 2396
imp 2397 47
imp 2398 47
imp 2392 2399
imp 2400 47
* 2386 200
s 2402
= 192 2403
imp 2404 47
all 2405
imp 2406 47
* 1 2403
+ 2408 65
= 175 2409
imp 2410 47
all 2411
imp 2412 47
imp 2413 47
imp 2407 2414
imp 2415 47
= 169 369
imp 2417 47
all 2418
imp 2419 47
imp 2420 47
imp 367 2421
imp 2422 47
imp 2423 394
imp 2424 47
imp 2425 47
imp 2416 2426
imp 2427 47
imp 2428 47
imp 2401 2429
imp 2430 47
imp 2431 47
all 2432
imp 2433 47
imp 2434 47
all 2435
imp 2436 47
imp 2437 47
all 2438
imp 2439 47
imp 2440 47
all 2441
imp 2442 47
imp 2443 47
all 2444
imp 2445 47
imp 427 2446
all 2447
all 2448
+ 789 327
s 2450
* 2451 559
s 2452
= 168 2453
imp 2454 47
all 2455
imp 2456 47
* 1 2453
+ 2458 150
= 536 2459
imp 2460 47
all 2461
imp 2462 47
imp 2463 47
imp 2457 2464
imp 2465 47
* 2451 175
s 2467
= 192 2468
imp 2469 47
all 2470
imp 2471 47
* 1 2468
+ 2473 65
= 182 2474
imp 2475 47
all 2476
imp 2477 47
imp 2478 47
imp 2472 2479
imp 2480 47
imp 2481 397
imp 2482 47
imp 2483 47
imp 2466 2484
imp 2485 47
imp 2486 47
all 2487
imp 2488 47
imp 2489 47
all 2490
imp 2491 47
imp 2492 47
all 2493
imp 2494 47
imp 2495 47
all 2496
imp 2497 47
imp 2498 47
all 2499
imp 2500 47
imp 427 2501
all 2502
all 2503
all 2504
* 228 175
+ 2506 327
s 2507
* 2508 536
s 2509
= 168 2510
imp 2511 47
all 2512
imp 2513 47
* 1 2510
+ 2515 150
= 543 2516
imp 2517 47
all 2518
imp 2519 47
imp 2520 47
imp 2514 2521
imp 2522 47
* 2508 182
s 2524
= 192 2525
imp 2526 47
all 2527
imp 2528 47
* 1 2525
+ 2530 65
= 559 2531
imp 2532 47
all 2533
imp 2534 47
imp 2535 47
imp 2529 2536
imp 2537 47
imp 2538 397
imp 2539 47
imp 2540 47
imp 2523 2541
imp 2542 47
imp 2543 47
all 2544
imp 2545 47
imp 2546 47
all 2547
imp 2548 47
imp 2549 47
all 2550
imp 2551 47
imp 2552 47
all 2553
imp 2554 47
imp 2555 47
all 2556
imp 2557 47
imp 427 2558
all 2559
all 2560
all 2561
all 2562
* 329 543
s 2564
= 168 2565
imp 2566 47
all 2567
imp 2568 47
* 1 2565
+ 2570 150
= 975 2571
imp 2572 47
all 2573
imp 2574 47
imp 2575 47
imp 2569 2576
imp 2577 47
* 329 559
s 2579
= 192 2580
imp 2581 47
all 2582
imp 2583 47
* 1 2580
+ 2585 65
= 536 2586
imp 2587 47
all 2588
imp 2589 47
imp 2590 47
imp 2584 2591
imp 2592 47
imp 2593 397
imp 2594 47
imp 2595 47
imp 2578 2596
imp 2597 47
imp 2598 47
all 2599
imp 2600 47
imp 2601 47
all 2602
imp 2603 47
imp 2604 47
all 2605
imp 2606 47
imp 2607 47
all 2608
imp 2609 47
imp 2610 47
all 2611
imp 2612 47
imp 427 2613
all 2614
all 2615
all 2616
all 2617
all 2618
* 329 975
s 2620
= 168 2621
imp 2622 47
all 2623
imp 2624 47
* 1 2621
+ 2626 150
= 1068 2627
imp 2628 47
all 2629
imp 2630 47
imp 2631 47
imp 2625 2632
imp 2633 47
= 543 352
imp 2635 47
all 2636
imp 2637 47
imp 2638 47
imp 350 2639
imp 2640 47
imp 2641 397
imp 2642 47
imp 2643 47
imp 2634 2644
imp 2645 47
imp 2646 47
all 2647
imp 2648 47
imp 2649 47
all 2650
imp 2651 47
imp 2652 47
all 2653
imp 2654 47
imp 2655 47
all 2656
imp 2657 47
imp 2658 47
all 2659
imp 2660 47
imp 427 2661
all 2662
all 2663
all 2664
all 2665
all 2666
all 2667
* 329 1068
s 2669
= 168 2670
imp 2671 47
all 2672
imp 2673 47
* 1 2670
+ 2675 150
= 1152 2676
imp 2677 47
all 2678
imp 2679 47
imp 2680 47
imp 2674 2681
imp 2682 47
imp 2683 400
imp 2684 47
imp 2685 47
all 2686
imp 2687 47
imp 2688 47
all 2689
imp 2690 47
imp 2691 47
all 2692
imp 2693 47
imp 2694 47
all 2695
imp 2696 47
imp 2697 47
all 2698
imp 2699 47
imp 427 2700
all 2701
all 2702
all 2703
all 2704
all 2705
all 2706
all 2707
= 1234 337
imp 2709 47
all 2710
imp 2711 47
imp 2712 47
imp 335 2713
imp 2714 47
imp 2715 400
imp 2716 47
imp 2717 47
all 2718
imp 2719 47
imp 2720 47
all 2721
imp 2722 47
imp 2723 47
all 2724
imp 2725 47
imp 2726 47
all 2727
imp 2728 47
imp 2729 47
all 2730
imp 2731 47
imp 427 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
all 2740
spec 437 228 1514
spec 2741 233 2742
spec 2708 361 2743
spec 2668 172 2744
spec 2619 327 2745
spec 2563 157 2746
spec 2505 150 2747
spec 2449 65 2748
spec 2384 17 2749
spec 2312 5 2750
mp 427 2751 1514
s 360
* 2753 5
s 2754
= 192 2755
imp 2756 47
all 2757
imp 2758 47
* 1 2755
+ 2760 65
= 17 2761
imp 2762 47
all 2763
imp 2764 47
imp 2765 47
imp 2759 2766
imp 2767 47
= 7 210
imp 2769 47
all 2770
imp 2771 47
* 210 193
s 2773
= 91 2774
imp 2775 47
all 2776
imp 2777 47
* 1 2774
+ 2779 17
= 200 2780
imp 2781 47
all 2782
imp 2783 47
imp 2784 47
imp 2778 2785
imp 2786 47
= 25 170
imp 2788 47
all 2789
imp 2790 47
= 8 169
imp 2791 2792
+ 170 1
= 2794 17
imp 2795 47
all 2796
imp 2797 47
imp 2798 105
imp 2799 47
imp 2793 2800
imp 2801 47
imp 2802 249
imp 2803 47
imp 2804 47
imp 2787 2805
imp 2806 47
imp 2807 47
imp 999 2808
imp 2809 47
imp 2810 47
imp 984 2811
imp 2812 47
imp 2813 47
all 2814
imp 2815 47
imp 2816 47
all 2817
imp 2818 47
imp 2819 47
all 2820
imp 2821 47
imp 2822 47
all 2823
imp 2824 47
imp 2825 291
imp 2826 47
imp 2827 47
imp 166 2828
imp 2829 47
imp 2830 47
all 2831
imp 2832 47
imp 2833 47
all 2834
imp 2835 47
imp 2772 2836
all 2837
imp 2838 47
imp 2768 2839
imp 2840 47
imp 2841 47
imp 144 2842
imp 2843 47
imp 2844 47
all 2845
imp 2846 47
imp 2847 47
all 2848
imp 2849 47
imp 2850 47
all 2851
imp 2852 47
spec 2851 8 1514
+ 513 1
* 360 5
s 2856
= 2855 2857
imp 2858 47
all 2859
imp 2860 47
* 1 2857
+ 2862 157
= 17 2863
imp 2864 47
all 2865
imp 2866 47
imp 2867 47
imp 2861 2868
imp 2869 47
= 7 172
imp 2871 47
all 2872
imp 2873 47
imp 2874 2836
all 2875
imp 2876 47
imp 2870 2877
imp 2878 47
imp 2879 47
imp 144 2880
imp 2881 47
imp 2882 47
all 2883
imp 2884 47
imp 2885 47
all 2886
imp 2887 47
+ 2223 361
s 2889
* 2890 200
s 2891
= 168 2892
imp 2893 47
all 2894
imp 2895 47
* 1 2892
+ 2897 150
= 175 2898
imp 2899 47
all 2900
imp 2901 47
imp 2902 47
imp 2896 2903
imp 2904 47
* 2890 170
s 2906
= 192 2907
imp 2908 47
all 2909
imp 2910 47
* 1 2907
+ 2912 65
= 193 2913
imp 2914 47
all 2915
imp 2916 47
imp 2917 47
imp 2911 2918
imp 2919 47
s 361
* 2921 228
s 2922
= 91 2923
imp 2924 47
all 2925
imp 2926 47
* 1 2923
+ 2928 17
= 211 2929
imp 2930 47
all 2931
imp 2932 47
imp 2933 47
imp 2927 2934
imp 2935 47
imp 2936 2288
imp 2937 47
imp 2938 47
imp 2920 2939
imp 2940 47
imp 2941 47
imp 2905 2942
imp 2943 47
imp 2944 47
all 2945
imp 2946 47
imp 2947 47
all 2948
imp 2949 47
imp 2950 47
all 2951
imp 2952 47
imp 2953 47
all 2954
imp 2955 47
+ 157 65
s 2957
+ 2958 1
= 2959 2755
imp 2960 47
all 2961
imp 2962 47
+ 2760 2957
= 17 2964
imp 2965 47
all 2966
imp 2967 47
imp 2968 47
imp 2963 2969
imp 2970 47
imp 2971 2839
imp 2972 47
imp 2973 47
imp 144 2974
imp 2975 47
imp 2976 47
all 2977
imp 2978 47
imp 2979 47
all 2980
imp 2981 47
imp 2956 2982
imp 2888 2983
imp 504 2984
* 210 5
s 2986
= 168 2987
imp 2988 47
all 2989
imp 2990 47
* 1 2987
+ 2992 150
= 17 2993
imp 2994 47
all 2995
imp 2996 47
imp 2997 47
imp 2991 2998
imp 2999 47
= 7 361
imp 3001 47
all 3002
imp 3003 47
* 210 200
s 3005
= 91 3006
imp 3007 47
all 3008
imp 3009 47
* 1 3006
+ 3011 17
= 175 3012
imp 3013 47
all 3014
imp 3015 47
imp 3016 47
imp 3010 3017
imp 3018 47
= 25 193
imp 3020 47
all 3021
imp 3022 47
= 8 170
imp 3023 3024
+ 193 1
= 3026 17
imp 3027 47
all 3028
imp 3029 47
imp 3030 105
imp 3031 47
imp 3025 3032
imp 3033 47
imp 3034 249
imp 3035 47
imp 3036 47
imp 3019 3037
imp 3038 47
imp 3039 47
imp 1092 3040
imp 3041 47
imp 3042 47
imp 1077 3043
imp 3044 47
imp 3045 47
all 3046
imp 3047 47
imp 3048 47
all 3049
imp 3050 47
imp 3051 47
all 3052
imp 3053 47
imp 3054 47
all 3055
imp 3056 47
imp 3057 291
imp 3058 47
imp 3059 47
imp 166 3060
imp 3061 47
imp 3062 47
all 3063
imp 3064 47
imp 3065 47
all 3066
imp 3067 47
imp 3004 3068
all 3069
imp 3070 47
imp 3000 3071
imp 3072 47
imp 3073 47
imp 144 3074
imp 3075 47
imp 3076 47
all 3077
imp 3078 47
imp 3079 47
all 3080
imp 3081 47
+ 171 233
s 3083
* 3084 175
s 3085
= 168 3086
imp 3087 47
all 3088
imp 3089 47
* 1 3086
+ 3091 150
= 182 3092
imp 3093 47
all 3094
imp 3095 47
imp 3096 47
imp 3090 3097
imp 3098 47
* 3084 193
s 3100
= 192 3101
imp 3102 47
all 3103
imp 3104 47
* 1 3101
+ 3106 65
= 200 3107
imp 3108 47
all 3109
imp 3110 47
imp 3111 47
imp 3105 3112
imp 3113 47
s 233
* 3115 211
s 3116
= 91 3117
imp 3118 47
all 3119
imp 3120 47
* 1 3117
+ 3122 17
= 218 3123
imp 3124 47
all 3125
imp 3126 47
imp 3127 47
imp 3121 3128
imp 3129 47
imp 3130 252
imp 3131 47
imp 3132 47
imp 3114 3133
imp 3134 47
imp 3135 47
imp 3099 3136
imp 3137 47
imp 3138 47
all 3139
imp 3140 47
imp 3141 47
all 3142
imp 3143 47
imp 3144 47
all 3145
imp 3146 47
imp 3147 47
all 3148
imp 3149 47
s 210
* 3151 5
s 3152
= 735 3153
imp 3154 47
all 3155
imp 3156 47
* 1 3153
+ 3158 733
= 17 3159
imp 3160 47
all 3161
imp 3162 47
imp 3163 47
imp 3157 3164
imp 3165 47
= 7 2921
imp 3167 47
all 3168
imp 3169 47
imp 3170 3068
all 3171
imp 3172 47
imp 3166 3173
imp 3174 47
imp 3175 47
imp 144 3176
imp 3177 47
imp 3178 47
all 3179
imp 3180 47
imp 3181 47
all 3182
imp 3183 47
imp 3150 3184
imp 3082 3185
imp 504 3186
all 3187
* 559 536
+ 3189 172
s 3190
* 3191 1068
s 3192
= 168 3193
imp 3194 47
all 3195
imp 3196 47
* 1 3193
+ 3198 150
= 1152 3199
imp 3200 47
all 3201
imp 3202 47
imp 3203 47
imp 3197 3204
imp 3205 47
* 3191 543
s 3207
= 192 3208
imp 3209 47
all 3210
imp 3211 47
* 1 3208
+ 3213 65
= 975 3214
imp 3215 47
all 3216
imp 3217 47
imp 3218 47
imp 3212 3219
imp 3220 47
* 210 175
s 3222
= 91 3223
imp 3224 47
all 3225
imp 3226 47
* 1 3223
+ 3228 17
= 182 3229
imp 3230 47
all 3231
imp 3232 47
imp 3233 47
imp 3227 3234
imp 3235 47
= 25 200
imp 3237 47
all 3238
imp 3239 47
= 8 193
imp 3240 3241
+ 200 1
= 3243 17
imp 3244 47
all 3245
imp 3246 47
imp 3247 105
imp 3248 47
imp 3242 3249
imp 3250 47
imp 3251 249
imp 3252 47
imp 3253 47
imp 3236 3254
imp 3255 47
imp 3256 47
imp 3221 3257
imp 3258 47
imp 3259 47
imp 3206 3260
imp 3261 47
imp 3262 47
all 3263
imp 3264 47
imp 3265 47
all 3266
imp 3267 47
imp 3268 47
all 3269
imp 3270 47
imp 3271 47
all 3272
imp 3273 47
imp 3274 291
imp 3275 47
imp 3276 47
imp 166 3277
imp 3278 47
imp 3279 47
all 3280
imp 3281 47
imp 3282 47
all 3283
imp 3284 47
imp 532 3285
all 3286
imp 3287 47
imp 528 3288
imp 3289 47
imp 3290 47
imp 144 3291
imp 3292 47
imp 3293 47
all 3294
imp 3295 47
imp 3296 47
all 3297
imp 3298 47
imp 755 3285
all 3300
imp 3301 47
imp 751 3302
imp 3303 47
imp 3304 47
imp 144 3305
imp 3306 47
imp 3307 47
all 3308
imp 3309 47
imp 3310 47
all 3311
imp 3312 47
imp 1674 3313
imp 3299 3314
imp 504 3315
all 3316
all 3317
* 536 543
+ 3319 172
s 3320
* 3321 1152
s 3322
= 168 3323
imp 3324 47
all 3325
imp 3326 47
* 1 3323
+ 3328 150
= 1234 3329
imp 3330 47
all 3331
imp 3332 47
imp 3333 47
imp 3327 3334
imp 3335 47
* 3321 975
s 3337
= 192 3338
imp 3339 47
all 3340
imp 3341 47
* 1 3338
+ 3343 65
= 1068 3344
imp 3345 47
all 3346
imp 3347 47
imp 3348 47
imp 3342 3349
imp 3350 47
* 210 182
s 3352
= 91 3353
imp 3354 47
all 3355
imp 3356 47
* 1 3353
+ 3358 17
= 559 3359
imp 3360 47
all 3361
imp 3362 47
imp 3363 47
imp 3357 3364
imp 3365 47
imp 3366 601
imp 3367 47
imp 3368 47
imp 3351 3369
imp 3370 47
imp 3371 47
imp 3336 3372
imp 3373 47
imp 3374 47
all 3375
imp 3376 47
imp 3377 47
all 3378
imp 3379 47
imp 3380 47
all 3381
imp 3382 47
imp 3383 47
all 3384
imp 3385 47
imp 3386 291
imp 3387 47
imp 3388 47
imp 166 3389
imp 3390 47
imp 3391 47
all 3392
imp 3393 47
imp 3394 47
all 3395
imp 3396 47
imp 532 3397
all 3398
imp 3399 47
imp 528 3400
imp 3401 47
imp 3402 47
imp 144 3403
imp 3404 47
imp 3405 47
all 3406
imp 3407 47
imp 3408 47
all 3409
imp 3410 47
imp 836 712
imp 3412 47
imp 3413 47
imp 821 3414
imp 3415 47
imp 3416 47
imp 806 3417
imp 3418 47
imp 3419 47
all 3420
imp 3421 47
imp 3422 47
all 3423
imp 3424 47
imp 3425 47
all 3426
imp 3427 47
imp 3428 47
all 3429
imp 3430 47
imp 755 3397
all 3432
imp 3433 47
imp 751 3434
imp 3435 47
imp 3436 47
imp 144 3437
imp 3438 47
imp 3439 47
all 3440
imp 3441 47
imp 3442 47
all 3443
imp 3444 47
imp 3431 3445
imp 3411 3446
imp 504 3447
all 3448
all 3449
all 3450
* 543 975
+ 3452 172
s 3453
* 3454 1234
s 3455
= 168 3456
imp 3457 47
all 3458
imp 3459 47
* 1 3456
+ 3461 150
= 1317 3462
imp 3463 47
all 3464
imp 3465 47
imp 3466 47
imp 3460 3467
imp 3468 47
* 3454 1068
s 3470
= 192 3471
imp 3472 47
all 3473
imp 3474 47
* 1 3471
+ 3476 65
= 1152 3477
imp 3478 47
all 3479
imp 3480 47
imp 3481 47
imp 3475 3482
imp 3483 47
= 536 576
imp 3485 47
all 3486
imp 3487 47
imp 3488 47
imp 574 3489
imp 3490 47
imp 3491 601
imp 3492 47
imp 3493 47
imp 3484 3494
imp 3495 47
imp 3496 47
imp 3469 3497
imp 3498 47
imp 3499 47
all 3500
imp 3501 47
imp 3502 47
all 3503
imp 3504 47
imp 3505 47
all 3506
imp 3507 47
imp 3508 47
all 3509
imp 3510 47
imp 3511 291
imp 3512 47
imp 3513 47
imp 166 3514
imp 3515 47
imp 3516 47
all 3517
imp 3518 47
imp 3519 47
all 3520
imp 3521 47
imp 532 3522
all 3523
imp 3524 47
imp 528 3525
imp 3526 47
imp 3527 47
imp 144 3528
imp 3529 47
imp 3530 47
all 3531
imp 3532 47
imp 3533 47
all 3534
imp 3535 47
= 193 687
imp 3537 47
all 3538
imp 3539 47
imp 3540 47
imp 685 3541
imp 3542 47
imp 3543 712
imp 3544 47
imp 3545 47
imp 568 3546
imp 3547 47
imp 3548 47
imp 552 3549
imp 3550 47
imp 3551 47
all 3552
imp 3553 47
imp 3554 47
all 3555
imp 3556 47
imp 3557 47
all 3558
imp 3559 47
imp 3560 47
all 3561
imp 3562 47
imp 755 3522
all 3564
imp 3565 47
imp 751 3566
imp 3567 47
imp 3568 47
imp 144 3569
imp 3570 47
imp 3571 47
all 3572
imp 3573 47
imp 3574 47
all 3575
imp 3576 47
imp 3563 3577
imp 3536 3578
imp 504 3579
all 3580
all 3581
all 3582
all 3583
* 975 1068
+ 3585 172
s 3586
* 3587 1317
s 3588
= 168 3589
imp 3590 47
all 3591
imp 3592 47
* 1 3589
+ 3594 150
= 1393 3595
imp 3596 47
all 3597
imp 3598 47
imp 3599 47
imp 3593 3600
imp 3601 47
* 3587 1152
s 3603
= 192 3604
imp 3605 47
all 3606
imp 3607 47
* 1 3604
+ 3609 65
= 1234 3610
imp 3611 47
all 3612
imp 3613 47
imp 3614 47
imp 3608 3615
imp 3616 47
imp 3617 604
imp 3618 47
imp 3619 47
imp 3602 3620
imp 3621 47
imp 3622 47
all 3623
imp 3624 47
imp 3625 47
all 3626
imp 3627 47
imp 3628 47
all 3629
imp 3630 47
imp 3631 47
all 3632
imp 3633 47
imp 3634 291
imp 3635 47
imp 3636 47
imp 166 3637
imp 3638 47
imp 3639 47
all 3640
imp 3641 47
imp 3642 47
all 3643
imp 3644 47
imp 532 3645
all 3646
imp 3647 47
imp 528 3648
imp 3649 47
imp 3650 47
imp 144 3651
imp 3652 47
imp 3653 47
all 3654
imp 3655 47
imp 3656 47
all 3657
imp 3658 47
imp 999 715
imp 3660 47
imp 3661 47
imp 984 3662
imp 3663 47
imp 3664 47
all 3665
imp 3666 47
imp 3667 47
all 3668
imp 3669 47
imp 3670 47
all 3671
imp 3672 47
imp 3673 47
all 3674
imp 3675 47
imp 755 3645
all 3677
imp 3678 47
imp 751 3679
imp 3680 47
imp 3681 47
imp 144 3682
imp 3683 47
imp 3684 47
all 3685
imp 3686 47
imp 3687 47
all 3688
imp 3689 47
imp 3676 3690
imp 3659 3691
imp 504 3692
all 3693
all 3694
all 3695
all 3696
all 3697
* 200 1152
+ 3699 172
s 3700
* 3701 1393
s 3702
= 168 3703
imp 3704 47
all 3705
imp 3706 47
* 1 3703
+ 3708 150
= 1454 3709
imp 3710 47
all 3711
imp 3712 47
imp 3713 47
imp 3707 3714
imp 3715 47
* 3701 1234
s 3717
= 192 3718
imp 3719 47
all 3720
imp 3721 47
* 1 3718
+ 3723 65
= 1317 3724
imp 3725 47
all 3726
imp 3727 47
imp 3728 47
imp 3722 3729
imp 3730 47
imp 3731 604
imp 3732 47
imp 3733 47
imp 3716 3734
imp 3735 47
imp 3736 47
all 3737
imp 3738 47
imp 3739 47
all 3740
imp 3741 47
imp 3742 47
all 3743
imp 3744 47
imp 3745 47
all 3746
imp 3747 47
imp 3748 291
imp 3749 47
imp 3750 47
imp 166 3751
imp 3752 47
imp 3753 47
all 3754
imp 3755 47
imp 3756 47
all 3757
imp 3758 47
imp 532 3759
all 3760
imp 3761 47
imp 528 3762
imp 3763 47
imp 3764 47
imp 144 3765
imp 3766 47
imp 3767 47
all 3768
imp 3769 47
imp 3770 47
all 3771
imp 3772 47
* 211 559
+ 3774 172
s 3775
* 3776 975
s 3777
= 168 3778
imp 3779 47
all 3780
imp 3781 47
* 1 3778
+ 3783 150
= 1068 3784
imp 3785 47
all 3786
imp 3787 47
imp 3788 47
imp 3782 3789
imp 3790 47
* 3776 536
s 3792
= 192 3793
imp 3794 47
all 3795
imp 3796 47
* 1 3793
+ 3798 65
= 543 3799
imp 3800 47
all 3801
imp 3802 47
imp 3803 47
imp 3797 3804
imp 3805 47
imp 3806 715
imp 3807 47
imp 3808 47
imp 3791 3809
imp 3810 47
imp 3811 47
all 3812
imp 3813 47
imp 3814 47
all 3815
imp 3816 47
imp 3817 47
all 3818
imp 3819 47
imp 3820 47
all 3821
imp 3822 47
imp 755 3759
all 3824
imp 3825 47
imp 751 3826
imp 3827 47
imp 3828 47
imp 144 3829
imp 3830 47
imp 3831 47
all 3832
imp 3833 47
imp 3834 47
all 3835
imp 3836 47
imp 3823 3837
imp 3773 3838
imp 504 3839
all 3840
all 3841
all 3842
all 3843
all 3844
all 3845
* 535 1454
s 3847
= 168 3848
imp 3849 47
all 3850
imp 3851 47
v n29
* 1 3848
+ 3854 150
= 3853 3855
imp 3856 47
all 3857
imp 3858 47
imp 3859 47
imp 3852 3860
imp 3861 47
* 535 1317
s 3863
= 192 3864
imp 3865 47
all 3866
imp 3867 47
* 1 3864
+ 3869 65
= 1393 3870
imp 3871 47
all 3872
imp 3873 47
imp 3874 47
imp 3868 3875
imp 3876 47
imp 3877 604
imp 3878 47
imp 3879 47
imp 3862 3880
imp 3881 47
imp 3882 47
all 3883
imp 3884 47
imp 3885 47
all 3886
imp 3887 47
imp 3888 47
all 3889
imp 3890 47
imp 3891 47
all 3892
imp 3893 47
imp 3894 291
imp 3895 47
imp 3896 47
imp 166 3897
imp 3898 47
imp 3899 47
all 3900
imp 3901 47
imp 3902 47
all 3903
imp 3904 47
imp 532 3905
all 3906
imp 3907 47
imp 528 3908
imp 3909 47
imp 3910 47
imp 144 3911
imp 3912 47
imp 3913 47
all 3914
imp 3915 47
imp 3916 47
all 3917
imp 3918 47
* 649 1068
s 3920
= 168 3921
imp 3922 47
all 3923
imp 3924 47
* 1 3921
+ 3926 150
= 1152 3927
imp 3928 47
all 3929
imp 3930 47
imp 3931 47
imp 3925 3932
imp 3933 47
* 649 543
s 3935
= 192 3936
imp 3937 47
all 3938
imp 3939 47
* 1 3936
+ 3941 65
= 975 3942
imp 3943 47
all 3944
imp 3945 47
imp 3946 47
imp 3940 3947
imp 3948 47
imp 3949 715
imp 3950 47
imp 3951 47
imp 3934 3952
imp 3953 47
imp 3954 47
all 3955
imp 3956 47
imp 3957 47
all 3958
imp 3959 47
imp 3960 47
all 3961
imp 3962 47
imp 3963 47
all 3964
imp 3965 47
imp 755 3905
all 3967
imp 3968 47
imp 751 3969
imp 3970 47
imp 3971 47
imp 144 3972
imp 3973 47
imp 3974 47
all 3975
imp 3976 47
imp 3977 47
all 3978
imp 3979 47
imp 3966 3980
imp 3919 3981
imp 504 3982
all 3983
all 3984
all 3985
all 3986
all 3987
all 3988
all 3989
* 535 3853
s 3991
= 168 3992
imp 3993 47
all 3994
imp 3995 47
v n30
* 1 3992
+ 3998 150
= 3997 3999
imp 4000 47
all 4001
imp 4002 47
imp 4003 47
imp 3996 4004
imp 4005 47
= 1454 561
imp 4007 47
all 4008
imp 4009 47
imp 4010 47
imp 558 4011
imp 4012 47
imp 4013 604
imp 4014 47
imp 4015 47
imp 4006 4016
imp 4017 47
imp 4018 47
all 4019
imp 4020 47
imp 4021 47
all 4022
imp 4023 47
imp 4024 47
all 4025
imp 4026 47
imp 4027 47
all 4028
imp 4029 47
imp 4030 291
imp 4031 47
imp 4032 47
imp 166 4033
imp 4034 47
imp 4035 47
all 4036
imp 4037 47
imp 4038 47
all 4039
imp 4040 47
imp 532 4041
all 4042
imp 4043 47
imp 528 4044
imp 4045 47
imp 4046 47
imp 144 4047
imp 4048 47
imp 4049 47
all 4050
imp 4051 47
imp 4052 47
all 4053
imp 4054 47
* 649 1152
s 4056
= 168 4057
imp 4058 47
all 4059
imp 4060 47
* 1 4057
+ 4062 150
= 1234 4063
imp 4064 47
all 4065
imp 4066 47
imp 4067 47
imp 4061 4068
imp 4069 47
= 1068 672
imp 4071 47
all 4072
imp 4073 47
imp 4074 47
imp 670 4075
imp 4076 47
imp 4077 715
imp 4078 47
imp 4079 47
imp 4070 4080
imp 4081 47
imp 4082 47
all 4083
imp 4084 47
imp 4085 47
all 4086
imp 4087 47
imp 4088 47
all 4089
imp 4090 47
imp 4091 47
all 4092
imp 4093 47
imp 755 4041
all 4095
imp 4096 47
imp 751 4097
imp 4098 47
imp 4099 47
imp 144 4100
imp 4101 47
imp 4102 47
all 4103
imp 4104 47
imp 4105 47
all 4106
imp 4107 47
imp 4094 4108
imp 4055 4109
imp 504 4110
all 4111
all 4112
all 4113
all 4114
all 4115
all 4116
all 4117
all 4118
* 535 3997
s 4120
= 168 4121
imp 4122 47
all 4123
imp 4124 47
v n31
* 1 4121
+ 4127 150
= 4126 4128
imp 4129 47
all 4130
imp 4131 47
imp 4132 47
imp 4125 4133
imp 4134 47
imp 4135 607
imp 4136 47
imp 4137 47
all 4138
imp 4139 47
imp 4140 47
all 4141
imp 4142 47
imp 4143 47
all 4144
imp 4145 47
imp 4146 47
all 4147
imp 4148 47
imp 4149 291
imp 4150 47
imp 4151 47
imp 166 4152
imp 4153 47
imp 4154 47
all 4155
imp 4156 47
imp 4157 47
all 4158
imp 4159 47
imp 532 4160
all 4161
imp 4162 47
imp 528 4163
imp 4164 47
imp 4165 47
imp 144 4166
imp 4167 47
imp 4168 47
all 4169
imp 4170 47
imp 4171 47
all 4172
imp 4173 47
* 649 1234
s 4175
= 168 4176
imp 4177 47
all 4178
imp 4179 47
* 1 4176
+ 4181 150
= 1317 4182
imp 4183 47
all 4184
imp 4185 47
imp 4186 47
imp 4180 4187
imp 4188 47
imp 4189 718
imp 4190 47
imp 4191 47
all 4192
imp 4193 47
imp 4194 47
all 4195
imp 4196 47
imp 4197 47
all 4198
imp 4199 47
imp 4200 47
all 4201
imp 4202 47
imp 755 4160
all 4204
imp 4205 47
imp 751 4206
imp 4207 47
imp 4208 47
imp 144 4209
imp 4210 47
imp 4211 47
all 4212
imp 4213 47
imp 4214 47
all 4215
imp 4216 47
imp 4203 4217
imp 4174 4218
imp 504 4219
all 4220
all 4221
all 4222
all 4223
all 4224
all 4225
all 4226
all 4227
all 4228
v n32
= 4230 545
imp 4231 47
all 4232
imp 4233 47
imp 4234 47
imp 542 4235
imp 4236 47
imp 4237 607
imp 4238 47
imp 4239 47
all 4240
imp 4241 47
imp 4242 47
all 4243
imp 4244 47
imp 4245 47
all 4246
imp 4247 47
imp 4248 47
all 4249
imp 4250 47
imp 4251 291
imp 4252 47
imp 4253 47
imp 166 4254
imp 4255 47
imp 4256 47
all 4257
imp 4258 47
imp 4259 47
all 4260
imp 4261 47
imp 532 4262
all 4263
imp 4264 47
imp 528 4265
imp 4266 47
imp 4267 47
imp 144 4268
imp 4269 47
imp 4270 47
all 4271
imp 4272 47
imp 4273 47
all 4274
imp 4275 47
= 1393 657
imp 4277 47
all 4278
imp 4279 47
imp 4280 47
imp 655 4281
imp 4282 47
imp 4283 718
imp 4284 47
imp 4285 47
all 4286
imp 4287 47
imp 4288 47
all 4289
imp 4290 47
imp 4291 47
all 4292
imp 4293 47
imp 4294 47
all 4295
imp 4296 47
imp 755 4262
all 4298
imp 4299 47
imp 751 4300
imp 4301 47
imp 4302 47
imp 144 4303
imp 4304 47
imp 4305 47
all 4306
imp 4307 47
imp 4308 47
all 4309
imp 4310 47
imp 4297 4311
imp 4276 4312
imp 504 4313
all 4314
all 4315
all 4316
all 4317
all 4318
all 4319
all 4320
all 4321
all 4322
all 4323
spec 783 211 1514
spec 4324 228 4325
spec 4229 233 4326
spec 4119 361 4327
spec 3990 172 4328
spec 3846 327 4329
spec 3698 157 4330
spec 3584 150 4331
spec 3451 65 4332
spec 3318 17 4333
spec 3188 5 4334
spec 2985 1 4335
mp 504 4336 1514
mp 646 4337 1514
mp 732 4338 1514
mp 769 2854 4339
intro 4340
mp 2853 1514 4341
intro 4342
gen 4343
mp 2222 2752 4344
intro 4345
dne 4346
mp 2220 1514 4347
intro 4348
gen 4349
mp 901 1514 4350
intro 4351
dne 4352
intro 4353
gen 4354
mp 1576 2194 4355
intro 4356
intro 4357
gen 4358
gen 4359
gen 4360
gen 4361
gen 4362
gen 4363
gen 4364
gen 4365
gen 4366
mp 914 1537 4367
intro 4368
+ 157 150
s 4370
+ 4371 1
= 4372 2755
imp 4373 47
all 4374
imp 4375 47
+ 2760 4370
= 17 4377
imp 4378 47
all 4379
imp 4380 47
imp 4381 47
imp 4376 4382
imp 4383 47
imp 4384 2839
imp 4385 47
imp 4386 47
imp 144 4387
imp 4388 47
imp 4389 47
all 4390
imp 4391 47
imp 4392 47
all 4393
imp 4394 47
+ 327 157
s 4396
+ 4397 1
= 4398 3153
imp 4399 47
all 4400
imp 4401 47
+ 3158 4396
= 17 4403
imp 4404 47
all 4405
imp 4406 47
imp 4407 47
imp 4402 4408
imp 4409 47
imp 4410 3173
imp 4411 47
imp 4412 47
imp 144 4413
imp 4414 47
imp 4415 47
all 4416
imp 4417 47
imp 4418 47
all 4419
imp 4420 47
= 91 3115
imp 4422 47
all 4423
imp 4424 47
* 90 157
s 4426
= 7 4427
imp 4428 47
all 4429
imp 4430 47
* 1 4427
+ 4432 5
= 327 4433
imp 4434 47
all 4435
imp 4436 47
imp 4437 47
imp 4431 4438
imp 4439 47
imp 4440 487
imp 4425 4441
all 4442
all 4443
imp 4444 47
imp 4410 4445
imp 4446 47
imp 4447 47
all 4448
imp 4449 47
imp 4450 47
all 4451
s 2921
* 4453 5
s 4454
= 192 4455
imp 4456 47
all 4457
imp 4458 47
* 1 4455
+ 4460 65
= 17 4461
imp 4462 47
all 4463
imp 4464 47
imp 4465 47
imp 4459 4466
imp 4467 47
s 228
= 91 4469
imp 4470 47
all 4471
imp 4472 47
* 90 327
s 4474
= 7 4475
imp 4476 47
all 4477
imp 4478 47
* 1 4475
+ 4480 5
= 172 4481
imp 4482 47
all 4483
imp 4484 47
imp 4485 47
imp 4479 4486
imp 4487 47
imp 4488 487
imp 4473 4489
all 4490
all 4491
imp 4492 47
imp 4468 4493
imp 4494 47
imp 4495 47
all 4496
imp 4497 47
imp 4498 47
all 4499
imp 4500 47
imp 504 4501
+ 65 17
= 233 465
imp 4504 47
all 4505
imp 4506 47
imp 4507 47
imp 463 4508
imp 4509 47
imp 4510 487
imp 457 4511
all 4512
all 4513
imp 4514 47
imp 453 4515
imp 4516 47
imp 4517 47
all 4518
imp 4519 47
imp 4520 47
all 4521
imp 4522 47
imp 504 4523
all 4524
all 4525
spec 508 5 1514
spec 4526 1 4527
spec 506 167 4528
spec 4502 4503 4529
mp 504 4530 1514
+ 172 327
s 4532
+ 4533 1
= 4534 4455
imp 4535 47
all 4536
imp 4537 47
+ 4460 4532
= 17 4539
imp 4540 47
all 4541
imp 4542 47
imp 4543 47
imp 4538 4544
imp 4545 47
= 7 3115
imp 4547 47
all 4548
imp 4549 47
imp 4550 3285
all 4551
imp 4552 47
imp 4546 4553
imp 4554 47
imp 4555 47
imp 144 4556
imp 4557 47
imp 4558 47
all 4559
imp 4560 47
imp 4561 47
all 4562
imp 4563 47
+ 361 172
s 4565
+ 4566 1
s 3115
* 4568 5
s 4569
= 4567 4570
imp 4571 47
all 4572
imp 4573 47
* 1 4570
+ 4575 4565
= 17 4576
imp 4577 47
all 4578
imp 4579 47
imp 4580 47
imp 4574 4581
imp 4582 47
= 7 4469
imp 4584 47
all 4585
imp 4586 47
= 25 175
imp 4588 47
all 4589
imp 4590 47
= 8 200
imp 4591 4592
+ 175 1
= 4594 17
imp 4595 47
all 4596
imp 4597 47
imp 4598 105
imp 4599 47
imp 4593 4600
imp 4601 47
imp 4602 249
imp 4603 47
imp 4604 47
imp 3366 4605
imp 4606 47
imp 4607 47
imp 3351 4608
imp 4609 47
imp 4610 47
imp 3336 4611
imp 4612 47
imp 4613 47
all 4614
imp 4615 47
imp 4616 47
all 4617
imp 4618 47
imp 4619 47
all 4620
imp 4621 47
imp 4622 47
all 4623
imp 4624 47
imp 4625 291
imp 4626 47
imp 4627 47
imp 166 4628
imp 4629 47
imp 4630 47
all 4631
imp 4632 47
imp 4633 47
all 4634
imp 4635 47
imp 4587 4636
all 4637
imp 4638 47
imp 4583 4639
imp 4640 47
imp 4641 47
imp 144 4642
imp 4643 47
imp 4644 47
all 4645
imp 4646 47
imp 4647 47
all 4648
imp 4649 47
= 65 137
imp 4651 47
all 4652
imp 4653 47
imp 4654 47
imp 135 4655
imp 4656 47
= 65 4539
imp 4658 47
all 4659
imp 4660 47
imp 4661 47
imp 4538 4662
imp 4663 47
= 327 159
imp 4665 47
all 4666
imp 4667 47
imp 4668 47
imp 156 4669
imp 4670 47
= 327 283
imp 4672 47
all 4673
imp 4674 47
imp 4675 47
imp 281 4676
imp 4677 47
imp 4678 47
imp 3274 4679
imp 4680 47
imp 4681 47
imp 4671 4682
imp 4683 47
imp 4684 47
all 4685
imp 4686 47
imp 4687 47
all 4688
imp 4689 47
imp 4550 4690
all 4691
imp 4692 47
imp 4664 4693
imp 4694 47
imp 4695 47
imp 4657 4696
imp 4697 47
imp 4698 47
all 4699
imp 4700 47
spec 4648 5 1514
spec 4699 1 1514
* 123 65
s 4704
= 124 4705
imp 4706 47
all 4707
imp 4708 47
* 1 4705
+ 4710 0
= 150 4711
imp 4712 47
all 4713
imp 4714 47
imp 4715 47
imp 4709 4716
imp 4717 47
= 124 210
imp 4719 47
all 4720
imp 4721 47
= 124 2921
imp 4723 47
all 4724
imp 4725 47
* 123 150
s 4727
= 7 4728
imp 4729 47
all 4730
imp 4731 47
* 1 4728
+ 4733 5
= 157 4734
imp 4735 47
all 4736
imp 4737 47
imp 4738 47
imp 4732 4739
imp 4740 47
* 123 17
s 4742
= 7 4743
imp 4744 47
all 4745
imp 4746 47
* 1 4743
+ 4748 5
= 65 4749
imp 4750 47
all 4751
imp 4752 47
imp 4753 47
imp 4747 4754
imp 4755 47
imp 4741 4756
imp 4726 4757
spec 4443 0 1514
spec 4758 0 4759
spec 128 327 1514
mp 4722 4760 4761
mp 4718 4762 1514
mp 144 1514 4763
mp 4410 1514 1514
= 1 172
imp 4766 47
* 149 327
s 4768
= 91 4769
imp 4770 47
all 4771
imp 4772 47
* 1 4769
+ 4774 17
= 172 4775
imp 4776 47
all 4777
imp 4778 47
imp 4779 47
imp 4773 4780
imp 4781 47
* 275 327
s 4783
= 274 4784
imp 4785 47
all 4786
imp 4787 47
* 1 4784
+ 4789 18
= 172 4790
imp 4791 47
all 4792
imp 4793 47
imp 4794 47
imp 4788 4795
imp 4796 47
imp 4797 47
imp 3057 4798
imp 4799 47
imp 4800 47
imp 4782 4801
imp 4802 47
imp 4803 47
all 4804
imp 4805 47
imp 4806 47
all 4807
= 7 233
imp 4809 47
all 4810
imp 4811 47
* 149 172
s 4813
= 91 4814
imp 4815 47
all 4816
imp 4817 47
* 1 4814
+ 4819 17
= 361 4820
imp 4821 47
all 4822
imp 4823 47
imp 4824 47
imp 4818 4825
imp 4826 47
* 275 172
s 4828
= 274 4829
imp 4830 47
all 4831
imp 4832 47
* 1 4829
+ 4834 18
= 361 4835
imp 4836 47
all 4837
imp 4838 47
imp 4839 47
imp 4833 4840
imp 4841 47
imp 4842 47
imp 3274 4843
imp 4844 47
imp 4845 47
imp 4827 4846
imp 4847 47
imp 4848 47
all 4849
imp 4850 47
imp 4851 47
all 4852
imp 4853 47
imp 4812 4854
spec 4855 1 1514
mp 3004 4856 1514
* 167 157
s 4858
= 91 4859
imp 4860 47
all 4861
imp 4862 47
* 1 4859
+ 4864 17
= 327 4865
imp 4866 47
all 4867
imp 4868 47
imp 4869 47
imp 4863 4870
imp 4871 47
+ 3189 361
s 4873
* 4874 1068
s 4875
= 168 4876
imp 4877 47
all 4878
imp 4879 47
* 1 4876
+ 4881 150
= 1152 4882
imp 4883 47
all 4884
imp 4885 47
imp 4886 47
imp 4880 4887
imp 4888 47
* 4874 543
s 4890
= 192 4891
imp 4892 47
all 4893
imp 4894 47
* 1 4891
+ 4896 65
= 975 4897
imp 4898 47
all 4899
imp 4900 47
imp 4901 47
imp 4895 4902
imp 4903 47
* 2921 175
s 4905
= 91 4906
imp 4907 47
all 4908
imp 4909 47
* 1 4906
+ 4911 17
= 182 4912
imp 4913 47
all 4914
imp 4915 47
imp 4916 47
imp 4910 4917
imp 4918 47
imp 4919 3254
imp 4920 47
imp 4921 47
imp 4904 4922
imp 4923 47
imp 4924 47
imp 4889 4925
imp 4926 47
imp 4927 47
all 4928
imp 4929 47
imp 4930 47
all 4931
imp 4932 47
imp 4933 47
all 4934
imp 4935 47
imp 4936 47
all 4937
imp 4938 47
* 1538 157
s 4940
= 274 4941
imp 4942 47
all 4943
imp 4944 47
* 1 4941
+ 4946 18
= 327 4947
imp 4948 47
all 4949
imp 4950 47
imp 4951 47
imp 4945 4952
imp 4953 47
imp 4954 47
imp 4939 4955
imp 4956 47
imp 4957 47
imp 4872 4958
imp 4959 47
imp 4960 47
all 4961
imp 4962 47
imp 4963 47
all 4964
imp 4965 47
* 513 327
s 4967
= 91 4968
imp 4969 47
all 4970
imp 4971 47
* 1 4968
+ 4973 17
= 172 4974
imp 4975 47
all 4976
imp 4977 47
imp 4978 47
imp 4972 4979
imp 4980 47
+ 3319 233
s 4982
* 4983 1152
s 4984
= 168 4985
imp 4986 47
all 4987
imp 4988 47
* 1 4985
+ 4990 150
= 1234 4991
imp 4992 47
all 4993
imp 4994 47
imp 4995 47
imp 4989 4996
imp 4997 47
* 4983 975
s 4999
= 192 5000
imp 5001 47
all 5002
imp 5003 47
* 1 5000
+ 5005 65
= 1068 5006
imp 5007 47
all 5008
imp 5009 47
imp 5010 47
imp 5004 5011
imp 5012 47
* 3115 182
s 5014
= 91 5015
imp 5016 47
all 5017
imp 5018 47
* 1 5015
+ 5020 17
= 559 5021
imp 5022 47
all 5023
imp 5024 47
imp 5025 47
imp 5019 5026
imp 5027 47
imp 5028 4605
imp 5029 47
imp 5030 47
imp 5013 5031
imp 5032 47
imp 5033 47
imp 4998 5034
imp 5035 47
imp 5036 47
all 5037
imp 5038 47
imp 5039 47
all 5040
imp 5041 47
imp 5042 47
all 5043
imp 5044 47
imp 5045 47
all 5046
imp 5047 47
* 736 327
s 5049
= 274 5050
imp 5051 47
all 5052
imp 5053 47
* 1 5050
+ 5055 18
= 172 5056
imp 5057 47
all 5058
imp 5059 47
imp 5060 47
imp 5054 5061
imp 5062 47
imp 5063 47
imp 5048 5064
imp 5065 47
imp 5066 47
imp 4981 5067
imp 5068 47
imp 5069 47
all 5070
imp 5071 47
imp 5072 47
all 5073
imp 5074 47
= 192 4859
imp 5076 47
all 5077
imp 5078 47
+ 4864 65
= 327 5080
imp 5081 47
all 5082
imp 5083 47
imp 5084 47
imp 5079 5085
imp 5086 47
s 80
+ 5088 1
= 5089 4941
imp 5090 47
all 5091
imp 5092 47
+ 4946 80
= 327 5094
imp 5095 47
all 5096
imp 5097 47
imp 5098 47
imp 5093 5099
imp 5100 47
imp 5101 47
imp 4939 5102
imp 5103 47
imp 5104 47
imp 5087 5105
imp 5106 47
imp 5107 47
all 5108
imp 5109 47
spec 5073 5 1514
spec 5108 1 1514
= 192 4469
imp 5113 47
all 5114
imp 5115 47
s 211
= 168 5117
imp 5118 47
all 5119
imp 5120 47
* 167 172
s 5122
= 7 5123
imp 5124 47
all 5125
imp 5126 47
* 1 5123
+ 5128 5
= 361 5129
imp 5130 47
all 5131
imp 5132 47
imp 5133 47
imp 5127 5134
imp 5135 47
= 7 4859
imp 5137 47
all 5138
imp 5139 47
+ 4864 5
= 327 5141
imp 5142 47
all 5143
imp 5144 47
imp 5145 47
imp 5140 5146
imp 5147 47
imp 5136 5148
imp 5121 5149
s 218
= 91 5151
imp 5152 47
all 5153
imp 5154 47
* 90 361
s 5156
= 7 5157
imp 5158 47
all 5159
imp 5160 47
* 1 5157
+ 5162 5
= 233 5163
imp 5164 47
all 5165
imp 5166 47
imp 5167 47
imp 5161 5168
imp 5169 47
imp 5170 4488
imp 5155 5171
all 5172
spec 5173 17 1514
spec 5150 5 5174
mp 5116 5175 1514
mp 4782 5176 1514
mp 166 1514 5177
mp 3057 1514 1514
+ 275 1
= 5180 4469
imp 5181 47
all 5182
imp 5183 47
+ 1538 1
= 5185 5117
imp 5186 47
all 5187
imp 5188 47
* 1538 172
s 5190
= 7 5191
imp 5192 47
all 5193
imp 5194 47
* 1 5191
+ 5196 5
= 361 5197
imp 5198 47
all 5199
imp 5200 47
imp 5201 47
imp 5195 5202
imp 5203 47
= 7 4941
imp 5205 47
all 5206
imp 5207 47
+ 4946 5
= 327 5209
imp 5210 47
all 5211
imp 5212 47
imp 5213 47
imp 5208 5214
imp 5215 47
imp 5204 5216
imp 5189 5217
spec 5173 90 1514
spec 5218 8 5219
= 192 228
imp 5221 47
all 5222
imp 5223 47
= 168 5
imp 5225 47
all 5226
imp 5227 47
= 5185 6
imp 5229 47
all 5230
imp 5231 47
imp 5228 5232
spec 97 90 1514
spec 5233 233 5234
mp 5224 5235 1514
mp 5184 5220 5236
mp 4797 5237 1514
mp 290 5179 5238
intro 5239
mp 3059 5178 5240
intro 5241
mp 3062 5112 5242
intro 5243
mp 5110 5111 5244
intro 5245
intro 5246
mp 4797 1514 1514
intro 5248
intro 5249
mp 4799 1514 5250
intro 5251
dne 5252
mp 4797 5247 5253
intro 5254
intro 5179
intro 5256
mp 4799 1514 5257
intro 5258
dne 5259
mp 3057 5255 5260
intro 5261
mp 4800 1514 1514
intro 5263
intro 5264
mp 4802 1514 5265
intro 5266
dne 5267
mp 4800 5262 5268
intro 5269
mp 4782 1514 1514
intro 5271
intro 5272
mp 4802 1514 5273
intro 5274
dne 5275
mp 4782 5270 5276
intro 5277
mp 4803 5278 1514
mp 5075 1514 5279
intro 5280
gen 5281
mp 4805 1514 5282
intro 5283
dne 5284
mp 4966 1514 5285
intro 5286
gen 5287
mp 4808 4857 5288
intro 5289
dne 5290
intro 5291
imp 2275 47
all 5293
imp 5294 47
spec 121 1 1514
spec 120 172 5296
spec 511 1 1514
spec 510 172 5298
mp 3170 5299 1514
mp 5295 5297 5300
mp 4767 5301 1514
mp 3004 5292 5302
mp 3068 1514 5303
intro 5304
* 149 157
s 5306
= 91 5307
imp 5308 47
all 5309
imp 5310 47
* 1 5307
+ 5312 17
= 327 5313
imp 5314 47
all 5315
imp 5316 47
imp 5317 47
imp 5311 5318
imp 5319 47
* 275 157
s 5321
= 274 5322
imp 5323 47
all 5324
imp 5325 47
* 1 5322
+ 5327 18
= 327 5328
imp 5329 47
all 5330
imp 5331 47
imp 5332 47
imp 5326 5333
imp 5334 47
imp 5335 47
imp 3274 5336
imp 5337 47
imp 5338 47
imp 5320 5339
imp 5340 47
imp 5341 47
all 5342
imp 5343 47
imp 5344 47
all 5345
imp 5346 47
= 1 5
refl 1
law 5349
subst 5348 1 172 1514 5350
+ 2921 1
* 3115 65
s 5353
= 5352 5354
imp 5355 47
all 5356
imp 5357 47
* 1 5354
+ 5359 361
= 150 5360
imp 5361 47
all 5362
imp 5363 47
imp 5364 47
imp 5358 5365
imp 5366 47
+ 966 169
s 5368
* 5369 543
s 5370
= 168 5371
imp 5372 47
all 5373
imp 5374 47
* 1 5371
+ 5376 150
= 975 5377
imp 5378 47
all 5379
imp 5380 47
imp 5381 47
imp 5375 5382
imp 5383 47
* 5369 559
s 5385
= 192 5386
imp 5387 47
all 5388
imp 5389 47
* 1 5386
+ 5391 65
= 536 5392
imp 5393 47
all 5394
imp 5395 47
imp 5396 47
imp 5390 5397
imp 5398 47
s 169
* 5400 193
s 5401
= 91 5402
imp 5403 47
all 5404
imp 5405 47
* 1 5402
+ 5407 17
= 200 5408
imp 5409 47
all 5410
imp 5411 47
imp 5412 47
imp 5406 5413
imp 5414 47
imp 5415 2805
imp 5416 47
imp 5417 47
imp 5399 5418
imp 5419 47
imp 5420 47
imp 5384 5421
imp 5422 47
imp 5423 47
all 5424
imp 5425 47
imp 5426 47
all 5427
imp 5428 47
imp 5429 47
all 5430
imp 5431 47
imp 5432 47
all 5433
imp 5434 47
+ 361 5
s 5436
+ 5437 1
* 4568 65
s 5439
= 5438 5440
imp 5441 47
all 5442
imp 5443 47
* 1 5440
+ 5445 5436
= 150 5446
imp 5447 47
all 5448
imp 5449 47
imp 5450 47
imp 5444 5451
imp 5452 47
imp 5453 47
imp 5435 5454
imp 5455 47
imp 5456 47
imp 5367 5457
imp 5458 47
imp 5459 47
all 5460
imp 5461 47
* 4469 150
s 5463
= 91 5464
imp 5465 47
all 5466
imp 5467 47
* 1 5464
+ 5469 17
= 157 5470
imp 5471 47
all 5472
imp 5473 47
imp 5474 47
imp 5468 5475
imp 5476 47
+ 1059 170
s 5478
* 5479 975
s 5480
= 168 5481
imp 5482 47
all 5483
imp 5484 47
* 1 5481
+ 5486 150
= 1068 5487
imp 5488 47
all 5489
imp 5490 47
imp 5491 47
imp 5485 5492
imp 5493 47
* 5479 536
s 5495
= 192 5496
imp 5497 47
all 5498
imp 5499 47
* 1 5496
+ 5501 65
= 543 5502
imp 5503 47
all 5504
imp 5505 47
imp 5506 47
imp 5500 5507
imp 5508 47
s 170
* 5510 200
s 5511
= 91 5512
imp 5513 47
all 5514
imp 5515 47
* 1 5512
+ 5517 17
= 175 5518
imp 5519 47
all 5520
imp 5521 47
imp 5522 47
imp 5516 5523
imp 5524 47
imp 5525 3037
imp 5526 47
imp 5527 47
imp 5509 5528
imp 5529 47
imp 5530 47
imp 5494 5531
imp 5532 47
imp 5533 47
all 5534
imp 5535 47
imp 5536 47
all 5537
imp 5538 47
imp 5539 47
all 5540
imp 5541 47
imp 5542 47
all 5543
imp 5544 47
s 4469
* 5546 150
s 5547
= 274 5548
imp 5549 47
all 5550
imp 5551 47
* 1 5548
+ 5553 18
= 157 5554
imp 5555 47
all 5556
imp 5557 47
imp 5558 47
imp 5552 5559
imp 5560 47
imp 5561 47
imp 5545 5562
imp 5563 47
imp 5564 47
imp 5477 5565
imp 5566 47
imp 5567 47
all 5568
imp 5569 47
imp 5570 47
spec 5571 327 1514
+ 210 1
* 2921 17
s 5574
= 5573 5575
imp 5576 47
all 5577
imp 5578 47
* 1 5575
+ 5580 172
= 65 5581
imp 5582 47
all 5583
imp 5584 47
imp 5585 47
imp 5579 5586
imp 5587 47
+ 533 218
s 5589
* 5590 536
s 5591
= 168 5592
imp 5593 47
all 5594
imp 5595 47
* 1 5592
+ 5597 150
= 543 5598
imp 5599 47
all 5600
imp 5601 47
imp 5602 47
imp 5596 5603
imp 5604 47
* 5590 182
s 5606
= 192 5607
imp 5608 47
all 5609
imp 5610 47
* 1 5607
+ 5612 65
= 559 5613
imp 5614 47
all 5615
imp 5616 47
imp 5617 47
imp 5611 5618
imp 5619 47
* 5151 170
s 5621
= 91 5622
imp 5623 47
all 5624
imp 5625 47
* 1 5622
+ 5627 17
= 193 5628
imp 5629 47
all 5630
imp 5631 47
imp 5632 47
imp 5626 5633
imp 5634 47
= 233 247
imp 5636 47
imp 598 5637
imp 5638 47
imp 5639 47
imp 5635 5640
imp 5641 47
imp 5642 47
imp 5620 5643
imp 5644 47
imp 5645 47
imp 5605 5646
imp 5647 47
imp 5648 47
all 5649
imp 5650 47
imp 5651 47
all 5652
imp 5653 47
imp 5654 47
all 5655
imp 5656 47
imp 5657 47
all 5658
imp 5659 47
* 4453 17
s 5661
= 4534 5662
imp 5663 47
all 5664
imp 5665 47
* 1 5662
+ 5667 4532
= 65 5668
imp 5669 47
all 5670
imp 5671 47
imp 5672 47
imp 5666 5673
imp 5674 47
imp 5675 47
imp 5660 5676
imp 5677 47
imp 5678 47
imp 5588 5679
imp 5680 47
spec 5460 157 1514
* 2921 150
s 5683
= 5573 5684
imp 5685 47
all 5686
imp 5687 47
* 1 5684
+ 5689 172
= 157 5690
imp 5691 47
all 5692
imp 5693 47
imp 5694 47
imp 5688 5695
imp 5696 47
= 5352 2921
imp 5698 47
all 5699
imp 5700 47
+ 3115 1
= 5702 3115
imp 5703 47
all 5704
imp 5705 47
* 3115 157
s 5707
= 7 5708
imp 5709 47
all 5710
imp 5711 47
* 1 5708
+ 5713 5
= 327 5714
imp 5715 47
all 5716
imp 5717 47
imp 5718 47
imp 5712 5719
imp 5720 47
= 7 5354
imp 5722 47
all 5723
imp 5724 47
+ 5359 5
= 150 5726
imp 5727 47
all 5728
imp 5729 47
imp 5730 47
imp 5725 5731
imp 5732 47
imp 5721 5733
imp 5706 5734
* 90 150
s 5736
= 7 5737
imp 5738 47
all 5739
imp 5740 47
* 1 5737
+ 5742 5
= 157 5743
imp 5744 47
all 5745
imp 5746 47
imp 5747 47
imp 5741 5748
imp 5749 47
imp 4488 5750
imp 4473 5751
all 5752
spec 5753 172 1514
spec 5735 327 5754
spec 50 210 1514
mp 5701 5755 5756
mp 5697 5757 1514
mp 5588 1514 5758
mp 5660 1514 1514
mp 5675 5760 1514
intro 5761
mp 5678 5759 5762
intro 5763
mp 5681 5682 5764
intro 5765
mp 5462 5572 5766
intro 5767
subst 5347 172 1 5351 5768
mp 3068 1514 5769
intro 5770
mp 4767 5305 5771
intro 5772
dne 5773
intro 5774
gen 5775
mp 3172 4765 5776
intro 5777
mp 4412 4764 5778
intro 5779
mp 4415 4703 5780
intro 5781
mp 4701 4702 5782
intro 5783
intro 5784
mp 4444 1514 1514
intro 5786
intro 5787
mp 4446 1514 5788
intro 5789
dne 5790
mp 4444 5785 5791
intro 5792
intro 4765
intro 5794
mp 4446 1514 5795
intro 5796
dne 5797
mp 4410 5793 5798
intro 5799
mp 4447 5800 1514
mp 4650 1514 5801
intro 5802
gen 5803
mp 4449 1514 5804
intro 5805
dne 5806
mp 4564 1514 5807
intro 5808
gen 5809
mp 4452 4531 5810
intro 5811
dne 5812
intro 5813
mp 634 1514 1514
intro 5815
intro 5816
mp 636 1514 5817
intro 5818
dne 5819
mp 634 5814 5820
intro 5821
mp 528 1514 1514
intro 5823
intro 5824
mp 636 1514 5825
intro 5826
dne 5827
mp 528 5822 5828
intro 5829
mp 637 1514 1514
intro 5831
intro 5832
mp 639 1514 5833
intro 5834
dne 5835
mp 637 5830 5836
intro 5837
mp 144 1514 1514
intro 5839
intro 5840
mp 639 1514 5841
intro 5842
dne 5843
mp 144 5838 5844
intro 5845
mp 640 5846 1514
mp 4421 1514 5847
intro 5848
gen 5849
mp 642 1514 5850
intro 5851
dne 5852
mp 4395 1514 5853
intro 5854
gen 5855
mp 645 1514 5856
intro 5857
dne 5858
intro 5859
intro 5860
intro 5861
gen 5862
gen 5863
gen 5864
gen 5865
gen 5866
gen 5867
gen 5868
gen 5869
gen 5870
gen 5871
gen 5872
gen 5873
mp 784 4369 5874
intro 5875
+ 17 123
+ 5877 1
+ 5 123
= 5878 5879
imp 5880 47
all 5881
imp 5882 47
+ 150 5
+ 5884 1
= 5885 18
imp 5886 47
all 5887
imp 5888 47
+ 150 1
= 5890 17
imp 5891 47
all 5892
imp 5893 47
imp 5889 5894
all 5895
spec 88 5 1514
spec 5896 1 5897
spec 86 123 5898
= 91 5879
imp 5900 47
all 5901
imp 5902 47
= 5878 90
imp 5904 47
all 5905
imp 5906 47
+ 65 123
+ 5908 1
= 5909 149
imp 5910 47
all 5911
imp 5912 47
= 192 5
imp 5914 47
all 5915
imp 5916 47
= 5909 5
imp 5918 47
all 5919
imp 5920 47
imp 5917 5921
imp 5913 5922
+ 1 123
+ 150 123
+ 5925 1
= 5926 17
imp 5927 47
all 5928
imp 5929 47
= 5926 5
imp 5931 47
all 5932
imp 5933 47
imp 61 5934
imp 5930 5935
all 5936
spec 78 5879 1514
spec 5937 6 5938
spec 5923 5924 5939
= 5879 6
= 5877 1
imp 5942 5921
spec 63 5879 1514
spec 5943 6 5944
+ 123 5
= 1 90
= 90 1
= 25 37
spec 15 5 1514
spec 5949 123 5950
= 1 5877
+ 5 0
s 5953
+ 17 0
s 5955
= 5956 107
add0 5
law 5958
refl 5954
law 5960
subst 5957 5953 5 5959 5961
addS 5 0
law 5963
subst 5942 5954 6 5962 5964
refl 5879
law 5966
subst 5952 5879 6 5965 5967
subst 5948 5879 5946 5951 5968
refl 6
law 5970
subst 5947 6 5946 5969 5971
subst 5942 5946 6 5972 5951
mp 5941 5945 5973
mp 5907 5940 5974
= 7 5879
imp 5976 47
all 5977
imp 5978 47
= 192 90
imp 5980 47
all 5981
imp 5982 47
imp 118 5917
imp 5983 5984
= 168 17
imp 5986 47
all 5987
imp 5988 47
imp 61 5228
imp 5989 5990
all 5991
spec 78 6 1514
spec 5992 107 5993
spec 5985 5924 5994
mp 95 5995 1514
= 107 5924
= 6 1
imp 5998 118
spec 63 107 1514
spec 5999 5924 6000
= 1 5879
spec 15 1 1514
spec 14 123 6003
refl 5924
law 6005
subst 6002 5924 124 6004 6006
= 5879 1
+ 1 0
s 6009
= 5954 107
add0 1
law 6012
refl 6010
law 6014
subst 6011 6009 1 6013 6015
addS 1 0
law 6017
subst 6008 6010 107 6016 6018
subst 6002 5924 107 6019 6006
subst 5998 5924 124 6004 6020
subst 5998 124 5924 6007 6021
mp 5997 6001 6022
mp 5979 5996 6023
mp 5903 5975 6024
mp 5883 5899 6025
intro 6026
gen 6027
gen 6028
mp 512 5876 6029
intro 6030
= 192 515
imp 6032 47
all 6033
imp 6034 47
+ 520 65
= 17 6036
imp 6037 47
all 6038
imp 6039 47
imp 6040 47
imp 6035 6041
imp 6042 47
= 91 172
imp 6044 47
all 6045
imp 6046 47
imp 5170 487
imp 6047 6048
all 6049
all 6050
imp 6051 47
imp 6043 6052
imp 6053 47
imp 6054 47
all 6055
imp 6056 47
imp 6057 47
all 6058
imp 6059 47
* 90 233
s 6061
= 7 6062
imp 6063 47
all 6064
imp 6065 47
* 1 6062
+ 6067 5
= 228 6068
imp 6069 47
all 6070
imp 6071 47
imp 6072 47
imp 6066 6073
imp 6074 47
imp 6075 487
imp 457 6076
all 6077
all 6078
imp 6079 47
imp 453 6080
imp 6081 47
imp 6082 47
all 6083
imp 6084 47
imp 6085 47
all 6086
imp 6087 47
all 6088
= 211 465
imp 6090 47
all 6091
imp 6092 47
imp 6093 47
imp 463 6094
imp 6095 47
imp 6096 487
imp 457 6097
all 6098
all 6099
imp 6100 47
imp 453 6101
imp 6102 47
imp 6103 47
all 6104
imp 6105 47
imp 6106 47
all 6107
imp 6108 47
all 6109
all 6110
spec 503 65 1514
spec 6111 17 6112
spec 6089 5 6113
spec 6060 1 6114
intro 6115
gen 6116
gen 6117
gen 6118
gen 6119
mp 509 6031 6120
intro 6121
+ 647 327
s 6123
* 6124 193
s 6125
= 168 6126
imp 6127 47
all 6128
imp 6129 47
* 1 6126
+ 6131 150
= 200 6132
imp 6133 47
all 6134
imp 6135 47
imp 6136 47
imp 6130 6137
imp 6138 47
* 6124 169
s 6140
= 192 6141
imp 6142 47
all 6143
imp 6144 47
* 1 6141
+ 6146 65
= 170 6147
imp 6148 47
all 6149
imp 6150 47
imp 6151 47
imp 6145 6152
imp 6153 47
* 360 233
s 6155
= 91 6156
imp 6157 47
all 6158
imp 6159 47
* 1 6156
+ 6161 17
= 228 6162
imp 6163 47
all 6164
imp 6165 47
imp 6166 47
imp 6160 6167
imp 6168 47
imp 6169 712
imp 6170 47
imp 6171 47
imp 6154 6172
imp 6173 47
imp 6174 47
imp 6139 6175
imp 6176 47
imp 6177 47
all 6178
imp 6179 47
imp 6180 47
all 6181
imp 6182 47
imp 6183 47
all 6184
imp 6185 47
imp 6186 47
all 6187
imp 6188 47
imp 6189 47
all 6190
imp 6191 47
imp 2270 394
imp 6193 47
imp 6194 47
imp 2255 6195
imp 6196 47
imp 6197 47
imp 2240 6198
imp 6199 47
imp 6200 47
all 6201
imp 6202 47
imp 6203 47
all 6204
imp 6205 47
imp 6206 47
all 6207
imp 6208 47
imp 6209 47
all 6210
imp 6211 47
imp 6212 47
all 6213
imp 6214 47
all 6215
= 218 369
imp 6217 47
all 6218
imp 6219 47
imp 6220 47
imp 367 6221
imp 6222 47
imp 6223 394
imp 6224 47
imp 6225 47
imp 2344 6226
imp 6227 47
imp 6228 47
imp 2329 6229
imp 6230 47
imp 6231 47
all 6232
imp 6233 47
imp 6234 47
all 6235
imp 6236 47
imp 6237 47
all 6238
imp 6239 47
imp 6240 47
all 6241
imp 6242 47
imp 6243 47
all 6244
imp 6245 47
all 6246
all 6247
imp 2416 397
imp 6249 47
imp 6250 47
imp 2401 6251
imp 6252 47
imp 6253 47
all 6254
imp 6255 47
imp 6256 47
all 6257
imp 6258 47
imp 6259 47
all 6260
imp 6261 47
imp 6262 47
all 6263
imp 6264 47
imp 6265 47
all 6266
imp 6267 47
all 6268
all 6269
all 6270
* 228 200
+ 6272 327
s 6273
* 6274 559
s 6275
= 168 6276
imp 6277 47
all 6278
imp 6279 47
* 1 6276
+ 6281 150
= 536 6282
imp 6283 47
all 6284
imp 6285 47
imp 6286 47
imp 6280 6287
imp 6288 47
* 6274 175
s 6290
= 192 6291
imp 6292 47
all 6293
imp 6294 47
* 1 6291
+ 6296 65
= 182 6297
imp 6298 47
all 6299
imp 6300 47
imp 6301 47
imp 6295 6302
imp 6303 47
imp 6304 397
imp 6305 47
imp 6306 47
imp 6289 6307
imp 6308 47
imp 6309 47
all 6310
imp 6311 47
imp 6312 47
all 6313
imp 6314 47
imp 6315 47
all 6316
imp 6317 47
imp 6318 47
all 6319
imp 6320 47
imp 6321 47
all 6322
imp 6323 47
all 6324
all 6325
all 6326
all 6327
* 329 536
s 6329
= 168 6330
imp 6331 47
all 6332
imp 6333 47
* 1 6330
+ 6335 150
= 543 6336
imp 6337 47
all 6338
imp 6339 47
imp 6340 47
imp 6334 6341
imp 6342 47
* 329 182
s 6344
= 192 6345
imp 6346 47
all 6347
imp 6348 47
* 1 6345
+ 6350 65
= 559 6351
imp 6352 47
all 6353
imp 6354 47
imp 6355 47
imp 6349 6356
imp 6357 47
imp 6358 397
imp 6359 47
imp 6360 47
imp 6343 6361
imp 6362 47
imp 6363 47
all 6364
imp 6365 47
imp 6366 47
all 6367
imp 6368 47
imp 6369 47
all 6370
imp 6371 47
imp 6372 47
all 6373
imp 6374 47
imp 6375 47
all 6376
imp 6377 47
all 6378
all 6379
all 6380
all 6381
all 6382
= 536 352
imp 6384 47
all 6385
imp 6386 47
imp 6387 47
imp 350 6388
imp 6389 47
imp 6390 397
imp 6391 47
imp 6392 47
imp 2578 6393
imp 6394 47
imp 6395 47
all 6396
imp 6397 47
imp 6398 47
all 6399
imp 6400 47
imp 6401 47
all 6402
imp 6403 47
imp 6404 47
all 6405
imp 6406 47
imp 6407 47
all 6408
imp 6409 47
all 6410
all 6411
all 6412
all 6413
all 6414
all 6415
imp 2634 400
imp 6417 47
imp 6418 47
all 6419
imp 6420 47
imp 6421 47
all 6422
imp 6423 47
imp 6424 47
all 6425
imp 6426 47
imp 6427 47
all 6428
imp 6429 47
imp 6430 47
all 6431
imp 6432 47
all 6433
all 6434
all 6435
all 6436
all 6437
all 6438
all 6439
= 1152 337
imp 6441 47
all 6442
imp 6443 47
imp 6444 47
imp 335 6445
imp 6446 47
imp 6447 400
imp 6448 47
imp 6449 47
all 6450
imp 6451 47
imp 6452 47
all 6453
imp 6454 47
imp 6455 47
all 6456
imp 6457 47
imp 6458 47
all 6459
imp 6460 47
imp 6461 47
all 6462
imp 6463 47
all 6464
all 6465
all 6466
all 6467
all 6468
all 6469
all 6470
all 6471
spec 426 233 1514
spec 6472 361 6473
spec 6440 172 6474
spec 6416 327 6475
spec 6383 157 6476
spec 6328 150 6477
spec 6271 65 6478
spec 6248 17 6479
spec 6216 5 6480
spec 6192 1 6481
intro 6482
gen 6483
gen 6484
gen 6485
gen 6486
gen 6487
gen 6488
gen 6489
gen 6490
gen 6491
gen 6492
mp 438 6122 6493
intro 6494
= 0 137
imp 6496 47
all 6497
imp 6498 47
imp 6499 47
imp 135 6500
imp 6501 47
= 0 159
imp 6503 47
all 6504
imp 6505 47
imp 6506 47
imp 156 6507
imp 6508 47
+ 2223 172
s 6510
* 6511 200
s 6512
= 168 6513
imp 6514 47
all 6515
imp 6516 47
* 1 6513
+ 6518 150
= 175 6519
imp 6520 47
all 6521
imp 6522 47
imp 6523 47
imp 6517 6524
imp 6525 47
* 6511 170
s 6527
= 192 6528
imp 6529 47
all 6530
imp 6531 47
* 1 6528
+ 6533 65
= 193 6534
imp 6535 47
all 6536
imp 6537 47
imp 6538 47
imp 6532 6539
imp 6540 47
* 210 228
s 6542
= 91 6543
imp 6544 47
all 6545
imp 6546 47
* 1 6543
+ 6548 17
= 211 6549
imp 6550 47
all 6551
imp 6552 47
imp 6553 47
imp 6547 6554
imp 6555 47
imp 6556 2288
imp 6557 47
imp 6558 47
imp 6541 6559
imp 6560 47
imp 6561 47
imp 6526 6562
imp 6563 47
imp 6564 47
all 6565
imp 6566 47
imp 6567 47
all 6568
imp 6569 47
imp 6570 47
all 6571
imp 6572 47
imp 6573 47
all 6574
imp 6575 47
= 0 283
imp 6577 47
all 6578
imp 6579 47
imp 6580 47
imp 281 6581
imp 6582 47
imp 6583 47
imp 6576 6584
imp 6585 47
imp 6586 47
imp 6509 6587
imp 6588 47
imp 6589 47
all 6590
imp 6591 47
imp 6592 47
all 6593
imp 6594 47
imp 148 6595
all 6596
imp 6597 47
imp 6502 6598
imp 6599 47
imp 6600 47
imp 6502 6601
imp 6602 47
imp 6603 47
all 6604
imp 6605 47
spec 314 0 1514
* 123 0
s 6608
= 124 6609
imp 6610 47
all 6611
imp 6612 47
* 1 6609
+ 6614 0
= 0 6615
imp 6616 47
all 6617
imp 6618 47
imp 6619 47
imp 6613 6620
imp 6621 47
* 149 0
s 6623
= 91 6624
imp 6625 47
all 6626
imp 6627 47
* 1 6624
+ 6629 17
= 0 6630
imp 6631 47
all 6632
imp 6633 47
imp 6634 47
imp 6628 6635
imp 6636 47
* 275 0
s 6638
= 274 6639
imp 6640 47
all 6641
imp 6642 47
* 1 6639
+ 6644 18
= 0 6645
imp 6646 47
all 6647
imp 6648 47
imp 6649 47
imp 6643 6650
imp 6651 47
imp 6652 47
imp 732 6653
imp 6654 47
imp 6655 47
imp 6637 6656
imp 6657 47
imp 6658 47
all 6659
imp 6660 47
imp 6661 47
all 6662
imp 6663 47
imp 148 6664
all 6665
imp 6666 47
imp 6622 6667
imp 6668 47
imp 6669 47
imp 6622 6670
imp 6671 47
spec 6604 0 1514
spec 128 6608 1514
mp 6613 1514 6674
* 0 6609
+ 6676 0
= 0 6677
spec 6617 0 1514
= 1 6677
= 6677 1
+ 0 0
add0 0
law 6683
= 6677 6009
= 6676 1
* 0 123
spec 44 123 1514
= 6676 43
= 6609 107
mul0 123
law 6691
refl 6609
law 6693
subst 6690 6608 0 6692 6694
refl 6676
law 6696
subst 6689 6609 123 6695 6697
subst 6686 6687 0 6688 6698
refl 6677
law 6700
subst 6685 6676 0 6699 6701
subst 6681 6682 0 6684 6702
subst 6680 6677 0 6703 6701
mp 6678 6679 6704
intro 6705
mp 6619 6675 6706
intro 6707
mp 6622 1514 6708
spec 103 1 1514
= 91 0
imp 6711 47
all 6712
imp 6713 47
imp 55 118
imp 6714 6715
= 192 17
imp 6717 47
all 6718
imp 6719 47
imp 61 5917
imp 6720 6721
all 6722
spec 78 107 1514
spec 6723 0 6724
spec 6716 1 6725
mp 148 6726 1514
spec 55 1 1514
mp 55 6727 6728
mp 102 6710 6729
intro 6730
dne 6731
intro 6732
gen 6733
mp 6666 6709 6734
intro 6735
mp 6669 6709 6736
intro 6737
mp 6672 6673 6738
intro 6739
mp 6606 6607 6740
intro 6741
gen 6742
gen 6743
gen 6744
gen 6745
gen 6746
gen 6747
gen 6748
gen 6749
gen 6750
mp 325 6495 6751
intro 6752
imp 55 128
spec 97 0 1514
spec 6754 1 6755
mp 55 6756 6728
gen 6757
mp 129 6753 6758
intro 6759
spec 112 1 1514
mp 106 6761 1514
= 168 65
imp 6763 47
all 6764
imp 6765 47
spec 6764 1 1514
+ 167 5
= 6768 1
= 1 65
+ 150 17
= 1 6771
refl 80
law 6773
subst 6772 80 17 1514 6774
refl 17
law 6776
subst 6770 17 80 6775 6777
= 6768 5890
= 1 17
refl 5
law 6781
subst 6780 5 107 1514 6782
+ 1 65
+ 123 6784
+ 65 107
+ 150 6
= 1 6787
= 6787 1
+ 65 124
+ 150 5946
= 6791 1
+ 123 66
+ 123 5884
= 6794 124
+ 1 150
= 5890 6796
spec 15 65 1514
spec 6797 1 6798
refl 6793
law 6800
subst 6795 66 6784 6799 6801
+ 150 124
+ 123 5890
= 6803 6804
+ 157 8
+ 157 1
+ 5 6807
= 6806 6808
all 6809
spec 29 65 1514
spec 6810 123 6811
spec 6805 1 6812
subst 6792 6793 6785 6802 6813
= 6787 5890
refl 6786
law 6816
subst 6815 107 124 6021 6817
subst 6789 6790 6785 6814 6818
subst 6788 6786 6785 6819 6817
+ 123 65
+ 6821 1
+ 123 150
+ 6823 5
= 6824 1
+ 6823 1
= 6826 6804
+ 5946 1
+ 123 8
= 6828 6829
all 6830
spec 23 123 1514
spec 6831 65 6832
spec 6827 1 6833
subst 6825 6793 6785 6802 6834
= 6768 13
= 167 1
spec 6797 123 6798
= 1 5925
= 5925 1
+ 65 0
s 6841
+ 150 0
s 6843
= 6844 107
add0 65
law 6846
refl 6842
law 6848
subst 6845 6841 65 6847 6849
addS 65 0
law 6851
subst 6840 6842 149 6850 6852
refl 5908
law 6854
subst 6839 5908 149 6853 6855
subst 6837 5908 6821 6838 6856
refl 192
law 6858
subst 6836 149 6821 6857 6859
subst 6769 6822 6785 6835 6860
subst 6769 6785 6786 6820 6861
subst 6779 107 5 6783 6862
subst 6769 80 17 6778 6863
mp 6717 6767 6864
intro 6865
mp 6766 1514 6866
intro 6867
gen 6868
mp 110 6762 6869
intro 6870
dne 6871
mp 6720 1514 6872
intro 6873
= 65 1
= 65 66
subst 5348 1 0 1514 5350
= 1 6841
add0 17
law 6879
refl 5955
law 6881
subst 6878 5955 17 6880 6882
subst 6876 0 1 6877 6883
subst 6875 25 5 1514 6884
mp 32 1514 6885
intro 6886
dne 6887
mp 6720 1514 6888
intro 6889
mp 106 6874 6890
intro 6891
dne 6892
mp 6720 1514 6893
intro 6894
gen 6895
mp 60 1514 6896
intro 6897
dne 6898
intro 6899
intro 6900
gen 6901
gen 6902
mp 122 6760 6903
intro 6904
= 107 0
imp 6906 47
= 6 107
imp 6908 47
all 6909
imp 6910 47
imp 6907 6911
imp 112 6912
all 6913
= 0 0
imp 6915 47
= 0 107
imp 6917 47
all 6918
imp 6919 47
imp 6916 6920
ind 112
refl 0
law 6923
mp 6915 1514 6924
intro 6925
dne 6926
intro 6927
mp 6921 6922 6928
= 107 107
spec 6909 1 1514
refl 107
law 6932
mp 6930 6931 6933
intro 6934
intro 6935
intro 6936
gen 6937
mp 6914 6929 6938
mp 113 6905 6939
intro 6940
nz 1
law 6942
+ 5 107
= 6944 5953
+ 1 6
= 6946 6009
= 6 0
imp 6947 6948
+ 1 90
= 6950 13
= 90 5
imp 6951 6952
all 6953
spec 41 107 1514
spec 6954 0 6955
spec 6949 5 6956
+ 17 6
= 6958 1
+ 90 5
= 6960 1
= 1 5955
refl 5953
law 6963
subst 6962 5953 5 5959 6964
subst 6961 5 5953 6965 1514
+ 123 13
= 1 6960
+ 123 17
+ 6969 5
= 6970 1
+ 123 18
= 6972 124
spec 5949 1 5950
refl 6829
law 6975
subst 6973 8 13 6974 6976
+ 6969 1
+ 123 25
= 6978 6979
spec 6831 5 6832
spec 6980 1 6981
subst 6971 6829 6967 6977 6982
= 6960 13
refl 7
law 6985
subst 6984 6 5946 5969 6986
subst 6961 6828 6967 6983 6987
subst 6968 7 6967 6988 6986
+ 5 124
+ 17 5946
= 6991 1
+ 17 124
= 6993 6979
+ 65 8
+ 5 66
= 6995 6996
all 6997
spec 29 5 1514
spec 6998 123 6999
spec 6994 1 7000
subst 6992 6829 6967 6977 7001
= 6958 25
refl 6944
law 7004
subst 7003 107 124 6021 7005
subst 6959 6990 6967 7002 7006
subst 6959 6967 7 6989 7007
subst 6959 7 5953 6966 7008
mp 6945 6957 7009
mp 6906 6943 7010
mp 47 1514 7011
intro 7012
gen 7013
mp 101 1514 7014
intro 7015
dne 7016
intro 7017
gen 7018
mp 104 6941 7019
intro 7020
spec 5981 1 1514
+ 149 5
= 7023 107
= 1 80
refl 25
law 7026
subst 7025 25 5 1514 7027
subst 6780 5 25 7028 6782
= 7023 1
+ 123 37
s 25
= 1 5088
= 5088 1
+ 37 123
+ 5 65
+ 7036 123
= 7037 1
+ 1 6969
= 6990 6829
spec 29 1 1514
spec 28 123 7041
spec 7040 17 7042
+ 1 5877
+ 5 5908
= 7045 8
= 66 6784
spec 15 17 1514
spec 7047 123 7048
refl 7044
law 7050
subst 7046 5877 6969 7049 7051
+ 7036 1
= 7053 6996
spec 23 1 1514
spec 22 17 7055
spec 7054 123 7056
subst 7038 7044 7039 7052 7057
subst 7038 7039 7031 7043 7058
s 37
= 1 7037
+ 37 0
s 7062
+ 7036 0
s 7064
= 7065 107
add0 37
law 7067
refl 7063
law 7069
subst 7066 7062 37 7068 7070
addS 37 0
law 7072
subst 7038 7063 7060 7071 7073
refl 7035
law 7075
subst 7061 7035 7060 7074 7076
= 5088 107
spec 7047 1 7048
refl 7032
law 7080
subst 7078 25 37 7079 7081
subst 7034 7060 7035 7077 7082
subst 7034 7035 7031 7059 7083
subst 7033 7032 7031 7084 7081
+ 6821 5
= 7086 1
+ 123 80
= 7088 124
refl 6979
law 7090
subst 7089 25 37 7079 7091
= 6822 6793
spec 6831 17 6832
spec 7093 1 7094
subst 7087 6979 7031 7092 7095
= 7023 13
= 149 1
= 1 5908
= 5908 1
= 6842 107
refl 5956
law 7102
subst 7101 5955 17 6880 7103
addS 17 0
law 7105
subst 7100 5956 90 7104 7106
refl 5877
law 7108
subst 7099 5877 90 7107 7109
subst 7098 5877 6969 7049 7110
refl 91
law 7112
subst 7097 90 6969 7111 7113
subst 7030 6978 7031 7096 7114
subst 7030 7031 7032 7085 7115
subst 7024 25 5 7029 7116
mp 92 7022 7117
intro 7118
mp 5983 1514 7119
intro 7120
gen 7121
mp 60 1514 7122
intro 7123
dne 7124
intro 7125
gen 7126
gen 7127
mp 98 7021 7128
intro 7129
= 5890 65
imp 7131 47
all 7132
imp 7133 47
spec 7132 1 1514
+ 66 5
= 7136 18
= 5885 66
= 5884 65
imp 7138 7139
+ 157 17
+ 7141 1
= 7142 8
= 7141 5
imp 7143 7144
all 7145
spec 35 66 1514
spec 7146 17 7147
spec 7140 5 7148
+ 5884 17
= 7150 1
+ 1 7036
+ 6771 5
= 1 7153
= 7153 1
+ 17 150
+ 7156 5
= 7157 1
+ 5 6784
spec 6998 1 6999
spec 27 65 7160
+ 17 5884
= 7162 25
refl 6996
law 7164
subst 7163 66 6784 6799 7165
+ 7156 1
+ 17 5890
= 7167 7168
= 81 6995
all 7170
spec 23 5 1514
spec 7171 65 7172
spec 7169 1 7173
subst 7158 6996 7159 7166 7174
subst 7158 7159 7152 7161 7175
= 7153 13
spec 6797 5 6798
refl 81
law 7179
subst 7177 80 7036 7178 7180
subst 7155 7053 7152 7176 7181
subst 7154 81 7152 7182 7180
+ 6784 5
+ 5 150
+ 7185 17
= 7186 1
+ 1 80
+ 5 6771
= 7189 8
refl 7188
law 7191
subst 7190 80 7036 7178 7192
+ 7185 1
+ 5 5890
= 7194 7195
spec 22 65 7055
spec 7196 5 7197
subst 7187 7188 7152 7193 7198
= 7150 37
refl 7136
law 7201
subst 7200 66 6784 6799 7202
subst 7151 7184 7152 7199 7203
subst 7151 7152 81 7183 7204
subst 7151 81 18 1514 7205
mp 7137 7149 7206
mp 67 7135 7207
intro 7208
mp 7134 1514 7209
intro 7210
gen 7211
mp 84 1514 7212
intro 7213
dne 7214
intro 7215
gen 7216
gen 7217
gen 7218
mp 89 7130 7219
intro 7220
= 6807 65
imp 7222 47
all 7223
imp 7224 47
+ 150 8
= 7226 17
spec 7223 8 1514
+ 157 18
= 7229 1
= 1 5884
refl 66
law 7232
subst 7231 66 17 1514 7233
subst 6770 17 66 7234 6777
= 7229 13
= 1 150
= 1 7141
refl 5884
law 7239
subst 7238 5884 65 1514 7240
refl 65
law 7242
subst 7237 65 5884 7241 7243
+ 1 7185
+ 7141 5
= 1 7246
= 7246 1
+ 17 157
+ 7249 5
= 7250 1
+ 5 6796
spec 27 150 7160
+ 157 5
+ 17 7254
= 7255 25
+ 1 157
= 6807 7257
spec 15 150 1514
spec 7258 1 7259
refl 7195
law 7261
subst 7256 5890 6796 7260 7262
+ 7249 1
+ 17 6807
= 7264 7265
spec 7171 150 7172
spec 7266 1 7267
subst 7251 7195 7252 7263 7268
subst 7251 7252 7245 7253 7269
= 7246 13
spec 7258 5 7259
refl 5885
law 7273
subst 7271 5884 7185 7272 7274
subst 7248 7194 7245 7270 7275
subst 7247 5885 7245 7276 7274
+ 150 13
+ 5 17
+ 157 7279
= 7280 1
+ 1 5884
+ 5 7141
= 7283 8
refl 7282
law 7285
subst 7284 5884 7185 7272 7286
+ 327 8
+ 327 1
+ 5 7289
= 7288 7290
all 7291
spec 29 150 1514
spec 7292 1 7293
spec 6809 5 7294
subst 7281 7282 7245 7287 7295
= 7229 6807
refl 7226
law 7298
subst 7297 8 13 6974 7299
subst 7230 7278 7245 7296 7300
subst 7230 7245 5885 7277 7301
subst 7236 5884 65 7244 7302
subst 7230 66 17 7235 7303
mp 7227 7228 7304
intro 7305
mp 7225 1514 7306
intro 7307
gen 7308
mp 69 1514 7309
intro 7310
dne 7311
mp 5894 1514 7312
intro 7313
gen 7314
mp 69 1514 7315
intro 7316
dne 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
mp 79 7221 7323
intro 7324
= 5953 1
spec 59 0 1514
= 5955 1
subst 7328 5 1 1514 5959
mp 7326 7327 7329
intro 7330
intro 7331
gen 7332
gen 7333
mp 64 7325 7334
intro 7335
spec 53 1 1514
spec 3 1 1514
mp 3 7337 7338
intro 7339
gen 7340
mp 56 7336 7341
intro 7342
= 6009 1
spec 48 0 1514
mp 7344 7345 6013
intro 7346
gen 7347
mp 51 7343 7348
intro 7349
* 0 107
= 7351 0
imp 44 7352
all 7353
* 0 0
= 7355 0
ind 44
mul0 0
law 7358
mp 7356 7357 7359
* 0 6
= 7361 1
+ 43 0
* 0 5
+ 7364 0
= 7365 1
add0 43
law 7367
subst 7366 43 0 1514 7368
mulS 0 1
law 7370
subst 7362 7363 0 7369 7371
intro 7372
gen 7373
mp 7354 7360 7374
mp 45 7350 7375
intro 7376
= 66 25
= 65 17
imp 7378 7379
= 5890 8
= 150 5
imp 7381 7382
all 7383
spec 35 17 1514
spec 7384 5 7385
spec 7380 1 7386
= 80 1
= 7036 1
spec 14 5 6003
subst 7389 13 8 7390 1514
subst 7388 37 8 7391 7079
mp 31 7387 7392
intro 7393
gen 7394
gen 7395
gen 7396
mp 42 7377 7397
intro 7398
+ 17 107
= 7400 6944
imp 7401 32
imp 33 7402
all 7403
= 5953 6009
imp 7405 57
ind 33
= 17 1
subst 7328 6009 1 6013 1514
subst 7408 5953 1 7409 6965
intro 7410
mp 7406 7407 7411
= 7032 9
inj 25 8
law 7414
+ 65 6
= 7416 1
addS 5 1
law 7418
subst 7417 6944 9 7419 1514
= 1 7416
addS 17 1
law 7422
refl 7400
law 7424
subst 7421 7400 7032 7423 7425
subst 7034 7400 9 7420 7426
mp 7413 7415 7427
mp 31 1514 7428
intro 7429
intro 7430
gen 7431
mp 7404 7412 7432
gen 7433
gen 7434
mp 36 7399 7435
intro 7436
+ 65 18
= 7438 1
+ 4503 5
= 7440 1
+ 7279 1
+ 17 65
+ 7443 1
+ 17 66
= 7444 7445
spec 7171 17 7172
spec 7446 1 7447
= 7440 13
spec 7047 5 7048
refl 19
law 7451
subst 7449 18 7279 7450 7452
subst 7441 7442 26 7448 7453
= 1 7440
+ 4503 1
+ 65 25
= 7456 7457
= 5885 7226
all 7459
spec 23 17 1514
spec 7460 5 7461
spec 7458 1 7462
subst 7455 19 20 7463 7452
subst 7439 19 26 7454 7464
gen 7465
gen 7466
gen 7467
mp 30 7437 7468
intro 7469
+ 18 107
+ 17 6944
= 7471 7472
imp 21 7473
all 7474
+ 8 0
+ 5 6009
= 7476 7477
ind 21
+ 18 0
= 7480 1
= 18 25
= 1 5953
refl 6009
law 7484
subst 7483 6009 1 6013 7485
refl 8
law 7487
subst 7482 1 6009 7486 7488
add0 8
law 7490
subst 7481 8 7477 7489 7491
mp 7478 7479 7492
+ 4503 6
= 7494 1
s 19
s 7440
= 7497 1
s 20
s 7438
= 7500 1
+ 17 9
+ 65 273
= 7503 66
= 1 6958
subst 7505 6944 9 7419 7005
refl 7502
law 7507
subst 7504 9 6944 7506 7508
= 1 7503
addS 17 8
law 7511
subst 7510 7502 7499 7512 7508
subst 7501 7502 7472 7509 7513
= 7497 107
refl 7496
law 7516
subst 7515 19 20 1514 7517
subst 7498 7499 7472 7514 7518
addS 18 1
law 7520
subst 7495 7496 7472 7519 7521
intro 7522
gen 7523
mp 7475 7493 7524
gen 7525
gen 7526
mp 24 7470 7527
intro 7528
+ 107 5
= 6944 7530
imp 14 7531
all 7532
= 6009 2
ind 14
+ 0 5
= 1 7536
refl 2
law 7538
subst 7537 2 1 7338 7539
subst 7326 1 2 7540 6013
mp 7534 7535 7541
= 273 1
s 13
+ 6 17
= 1 7545
spec 11 1 1514
spec 10 5 7547
refl 7530
law 7549
subst 7546 7530 7544 7548 7550
= 273 107
refl 9
law 7553
subst 7552 8 13 1514 7554
subst 7543 7544 7530 7551 7555
subst 6959 9 7530 7556 7419
intro 7557
gen 7558
mp 7533 7542 7559
gen 7560
mp 16 7529 7561
intro 7562
+ 6 107
s 6944
= 7564 7565
imp 10 7566
all 7567
+ 107 0
= 7569 6010
ind 10
+ 6 0
= 7572 1
subst 6908 1 6009 7486 6933
add0 107
law 7575
subst 7573 107 6010 7574 7576
mp 7570 7571 7577
+ 90 6
= 7579 1
s 7
s 6960
= 7582 1
s 9
s 273
= 7585 107
refl 7584
law 7587
subst 7586 9 6944 7506 7588
= 7582 107
refl 7581
law 7591
subst 7590 7 9 1514 7592
subst 7583 7584 7565 7589 7593
addS 6 1
law 7595
subst 7580 7581 7565 7594 7596
intro 7597
gen 7598
mp 7568 7578 7599
gen 7600
mp 12 7563 7601
intro 7602
+ 0 107
= 7604 107
imp 3 7605
all 7606
= 6682 0
ind 3
mp 7608 7609 6684
+ 0 6
= 7611 1
s 2
s 7536
= 7614 107
refl 7613
law 7616
subst 7615 2 1 1514 7617
addS 0 1
law 7619
subst 7612 7613 107 7618 7620
intro 7621
gen 7622
mp 7607 7610 7623
mp 4 7603 7624"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n9) * n7))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, (((n13 + n15) = n8) → False)) → False) → ((n13 + n14) = n8)) → ((((∀ n15 : Nat, (((n8 + n15) = n13) → False)) → False) → (n14 = 0)) → False)) → False) → ((n10 = ((n11 * n13) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) + n17)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, (((n18 + n20) = n8) → False)) → False) → ((n18 + n19) = n8)) → ((((∀ n20 : Nat, (((n8 + n20) = n18) → False)) → False) → (n19 = 0)) → False)) → False) → ((n15 = ((n16 * n18) + (n17 * n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) + n11)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) + n12)))) ∧ (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n9) * n7))) + n13)))) ∧ ((((∃ n15 : Nat, ((n13 + n15) = n8)) → ((n13 + n14) = n8)) ∧ ((∃ n15 : Nat, ((n8 + n15) = n13)) → (n14 = 0))) ∧ (n10 = ((n11 * n13) + (n12 * n14)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) + n16)))) ∧ (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) + n17)))) ∧ (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n18)))) ∧ ((((∃ n20 : Nat, ((n18 + n20) = n8)) → ((n18 + n19) = n8)) ∧ ((∃ n20 : Nat, ((n8 + n20) = n18)) → (n19 = 0))) ∧ (n15 = ((n16 * n18) + (n17 * n19))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15)))))))))))))))))))))))))))) :=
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
