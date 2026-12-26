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
v n2
* 0 1
z
= 2 3
s 3
s 5
v n4
* 6 7
+ 0 8
v n5
+ 1 10
= 9 11
bot
imp 12 13
imp 4 14
imp 15 13
v n1
v n0
* 17 18
= 19 3
+ 17 8
+ 18 10
= 21 22
imp 23 13
imp 20 24
imp 25 13
= 0 17
= 1 18
imp 28 13
imp 27 29
imp 30 13
imp 26 31
imp 16 32
all 33
all 34
all 35
all 36
all 37
all 38"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 11 1
imp 118 101
all 119
all 120
v n3
+ 122 0
= 123 20
imp 124 83
all 125
imp 126 83
* 20 103
* 8 103
= 128 129
imp 130 40
imp 127 131
all 132
all 133
all 134
all 131
all 136
all 137
= 59 1
= 8 1
imp 102 140
imp 139 141
all 142
all 143
* 122 20
= 145 1
= 123 21
= 122 8
= 20 0
imp 149 83
imp 148 150
imp 151 83
imp 147 152
imp 139 153
imp 146 154
all 155
all 156
all 157
all 158
v n5
+ 160 20
v n4
+ 162 122
= 161 163
+ 160 0
+ 162 8
= 165 166
imp 147 167
imp 164 168
all 169
all 170
all 171
all 172
all 173
all 174
+ 8 20
+ 0 122
= 176 177
imp 147 178
all 179
all 180
all 181
all 182
* 162 122
= 184 1
= 70 1
+ 162 0
+ 122 20
= 187 188
= 162 20
= 122 0
imp 191 83
imp 190 192
imp 193 83
imp 189 194
imp 186 195
imp 185 196
* 160 162
= 198 1
= 160 8
= 162 0
imp 201 83
imp 200 202
imp 203 83
imp 167 204
imp 139 205
imp 199 206
all 207
v n6
* 209 20
= 210 1
+ 209 0
= 212 21
= 209 8
imp 214 150
imp 215 83
imp 213 216
imp 139 217
imp 211 218
all 219
all 220
hyp
spec 158 122 222
spec 221 20 223
spec 208 8 224
spec 197 0 225
s 54
* 227 162
+ 122 228
+ 20 160
= 229 230
imp 231 83
imp 146 232
mp 146 222 222
intro 234
intro 235
mp 233 222 236
intro 237
dne 238
mp 146 226 239
+ 8 228
+ 0 160
= 241 242
imp 243 83
imp 139 244
mp 139 222 222
intro 246
intro 247
mp 245 222 248
intro 249
dne 250
mp 139 240 251
+ 228 8
= 165 253
* 227 160
+ 162 255
+ 122 209
= 256 257
+ 255 20
= 212 259
imp 260 189
imp 258 261
* 227 209
+ 160 263
v n7
+ 162 265
= 264 266
+ 265 0
+ 263 8
= 268 269
imp 270 167
imp 267 271
all 272
+ 209 20
v n8
+ 160 275
= 274 276
+ 275 0
= 278 21
+ 160 8
= 212 280
imp 279 281
imp 277 282
all 283
all 284
+ 265 20
+ 209 122
= 286 287
+ 209 8
= 268 289
imp 147 290
imp 288 291
all 292
all 293
all 294
+ 275 20
= 296 163
= 278 166
imp 147 298
imp 297 299
all 300
all 301
all 302
all 303
spec 174 122 222
spec 304 20 305
spec 295 160 306
spec 285 228 307
spec 273 8 308
spec 262 0 309
mp 231 222 222
intro 311
intro 312
mp 233 222 313
intro 314
dne 315
mp 231 310 316
+ 8 209
= 28 318
= 289 45
imp 319 320
= 187 21
+ 0 162
= 176 323
imp 322 324
all 325
all 326
spec 182 8 222
spec 327 0 328
spec 180 160 329
spec 321 228 330
mp 243 222 222
intro 332
intro 333
mp 245 222 334
intro 335
dne 336
mp 243 331 337
mp 254 317 338
mp 147 252 339
intro 340
intro 341
gen 342
gen 343
gen 344
gen 345
gen 346
gen 347
intro 348
+ 20 122
= 350 0
= 188 0
= 187 323
spec 18 122 222
spec 353 0 354
= 0 166
refl 123
law 357
subst 356 123 21 222 358
subst 352 123 177 355 359
= 0 188
= 123 177
spec 18 20 222
spec 362 8 363
refl 21
law 365
subst 361 21 176 364 366
subst 351 21 177 360 367
intro 368
gen 369
gen 370
gen 371
gen 372
mp 183 349 373
intro 374
+ 165 188
+ 166 188
= 376 377
+ 289 0
+ 161 0
= 379 380
= 289 161
imp 381 382
+ 286 0
= 384 11
= 286 8
imp 385 386
all 387
spec 43 165 222
spec 388 166 389
spec 383 188 390
mp 378 391 222
intro 392
+ 289 163
= 394 0
+ 161 123
+ 287 166
= 397 0
+ 163 21
+ 160 162
+ 400 188
= 401 0
+ 122 162
+ 20 403
+ 8 404
+ 161 163
= 0 406
= 406 0
+ 8 162
+ 409 350
+ 230 403
= 411 0
+ 162 350
+ 8 413
+ 160 403
+ 20 415
= 416 28
= 415 0
+ 20 163
+ 122 400
= 420 123
= 165 242
spec 18 162 222
spec 422 122 423
refl 419
law 425
subst 421 163 403 424 426
+ 160 123
+ 122 165
= 428 429
+ 209 11
+ 8 212
= 431 432
all 433
spec 37 162 222
spec 434 20 435
spec 430 122 436
subst 418 419 404 427 437
refl 414
law 439
subst 417 413 404 438 440
+ 230 0
+ 20 165
= 442 443
+ 122 8
+ 445 0
+ 122 11
= 446 447
all 448
spec 26 8 222
spec 449 162 450
spec 444 350 451
subst 412 414 405 441 452
+ 409 188
+ 230 163
= 455 442
spec 353 20 354
refl 454
law 458
subst 456 188 350 457 459
+ 0 163
= 406 461
spec 422 8 423
refl 377
law 464
subst 462 166 409 463 465
subst 408 454 410 460 466
subst 408 410 405 453 467
subst 407 377 405 468 465
+ 403 176
+ 162 160
+ 471 350
= 472 0
+ 20 162
+ 8 474
+ 122 475
+ 122 160
+ 20 477
+ 162 478
= 479 0
+ 122 474
+ 8 481
+ 162 477
+ 20 483
= 484 28
+ 162 123
+ 122 187
= 486 487
+ 160 11
+ 8 165
= 489 490
all 491
spec 37 122 222
spec 492 20 493
spec 488 162 494
refl 482
law 496
subst 485 481 404 495 497
+ 162 28
+ 20 187
= 499 500
spec 492 8 493
spec 501 474 502
subst 480 482 405 498 503
+ 162 176
+ 122 505
+ 160 350
+ 162 507
= 508 187
= 507 0
+ 162 20
+ 8 511
+ 160 122
+ 20 513
= 514 28
spec 422 20 423
refl 512
law 517
subst 515 511 474 516 518
+ 160 28
= 520 443
spec 434 8 435
spec 521 20 522
subst 510 512 475 519 523
refl 506
law 525
subst 509 505 475 524 526
+ 471 0
+ 162 165
= 528 529
+ 280 0
= 531 489
all 532
spec 26 122 222
spec 533 162 534
spec 530 176 535
subst 473 506 476 527 536
subst 473 476 405 504 537
+ 403 21
+ 471 188
= 540 528
refl 539
law 542
subst 541 21 176 364 543
+ 0 188
= 401 545
refl 399
law 547
subst 546 163 403 424 548
subst 402 539 470 544 549
subst 402 470 405 538 550
subst 402 405 377 469 551
+ 0 166
= 553 401
= 0 287
refl 161
law 556
subst 555 161 163 222 557
+ 400 0
= 559 401
subst 560 21 123 359 548
subst 554 163 161 558 561
subst 398 399 377 552 562
+ 0 478
= 0 397
+ 230 177
+ 257 409
= 567 0
+ 0 477
+ 20 569
+ 8 123
= 447 571
+ 162 11
+ 8 187
= 573 574
all 575
spec 37 20 222
spec 576 0 577
spec 572 477 578
+ 160 177
+ 20 580
+ 209 409
+ 122 582
= 583 123
= 582 0
+ 0 513
+ 209 162
+ 8 587
= 588 11
+ 0 209
= 212 590
spec 18 160 222
spec 591 122 592
refl 586
law 594
subst 589 513 477 593 595
+ 265 11
+ 8 268
= 597 598
all 599
spec 37 160 222
spec 600 0 601
spec 433 122 602
subst 585 586 569 596 603
refl 581
law 605
subst 584 580 569 604 606
+ 257 0
+ 122 212
= 608 609
+ 166 0
= 611 573
all 612
spec 26 20 222
spec 613 160 614
spec 610 177 615
subst 568 581 570 607 616
subst 568 570 564 579 617
+ 230 123
+ 257 166
= 620 608
refl 619
law 622
subst 621 123 177 355 623
= 397 553
spec 591 20 592
refl 396
law 627
subst 625 161 230 626 628
subst 398 619 566 624 629
subst 398 566 564 618 630
subst 565 396 564 631 628
+ 242 350
+ 318 403
= 634 0
+ 0 507
+ 209 403
+ 8 637
= 638 11
= 637 0
+ 122 587
= 641 123
refl 514
law 643
subst 642 513 477 593 644
+ 209 123
= 646 609
spec 600 20 601
spec 647 122 648
subst 640 514 478 645 649
refl 636
law 651
subst 639 507 478 650 652
+ 318 0
= 654 432
spec 26 0 222
spec 25 160 656
spec 655 350 657
subst 635 636 564 653 658
+ 242 188
+ 318 163
= 661 654
refl 660
law 663
subst 662 188 350 457 664
= 394 461
spec 591 0 592
refl 376
law 668
subst 666 165 242 667 669
subst 395 660 633 665 670
subst 395 633 564 659 671
subst 395 564 396 632 672
subst 395 396 377 563 673
mp 378 393 674
intro 675
intro 676
gen 677
gen 678
gen 679
gen 680
gen 681
gen 682
mp 175 375 683
intro 684
= 122 1
imp 686 83
imp 140 83
= 20 1
= 166 0
= 45 20
= 0 122
refl 20
law 693
subst 692 20 1 222 694
spec 6 8 222
subst 691 1 20 695 696
subst 690 21 8 697 222
= 162 187
= 0 8
refl 0
law 701
subst 700 0 1 222 702
+ 162 1
= 0 704
+ 122 1
spec 3 122 222
refl 706
law 708
subst 705 706 122 707 709
subst 699 1 0 703 710
subst 201 123 8 698 711
mp 148 222 712
subst 191 1 0 703 222
mp 149 713 714
intro 715
intro 716
= 64 1
spec 143 0 222
spec 142 8 719
mp 718 720 222
mp 688 721 222
intro 722
* 8 20
= 724 0
spec 66 0 222
spec 65 8 726
subst 725 59 1 222 727
mp 718 723 728
mp 101 717 729
intro 730
* 20 122
= 732 1
* 122 0
= 734 1
imp 102 686
imp 735 736
spec 143 20 222
spec 737 122 738
mp 733 739 222
mp 687 740 222
intro 741
* 122 162
= 743 0
* 0 122
= 734 745
spec 66 20 222
spec 746 122 747
subst 744 145 1 222 748
mp 733 742 749
mp 689 731 750
mp 152 222 751
intro 752
= 177 1
spec 120 0 222
spec 119 122 755
mp 754 756 222
mp 686 222 757
intro 758
dne 759
intro 760
= 409 0
= 45 1
= 5 1
= 0 20
refl 8
law 766
subst 765 8 1 222 767
spec 3 1 222
subst 764 1 8 768 769
subst 763 1 20 695 770
subst 690 21 1 771 222
spec 18 0 222
spec 17 122 773
subst 762 123 1 772 774
mp 754 761 775
intro 776
mp 689 777 750
mp 152 222 778
intro 779
mp 688 753 780
intro 781
dne 782
mp 152 222 783
intro 784
= 21 1
= 123 1
imp 787 101
spec 120 20 222
spec 788 8 789
mp 786 790 222
mp 140 222 791
intro 792
dne 793
intro 794
= 16 1
= 0 162
refl 122
law 798
subst 797 122 1 222 799
subst 764 1 0 703 769
subst 796 1 122 800 801
subst 352 123 1 802 359
mp 786 795 803
intro 804
mp 101 805 729
mp 152 222 806
intro 807
subst 201 1 8 768 222
mp 148 222 809
= 16 8
spec 6 0 222
subst 811 1 122 800 812
subst 352 123 0 813 359
= 122 123
= 0 706
+ 20 1
spec 3 20 222
refl 817
law 819
subst 816 817 20 818 820
subst 815 1 8 768 821
subst 191 21 0 814 822
mp 149 810 823
intro 824
mp 152 222 825
intro 826
mp 688 808 827
intro 828
dne 829
mp 152 222 830
intro 831
mp 687 785 832
intro 833
dne 834
intro 835
intro 836
intro 837
gen 838
gen 839
gen 840
gen 841
mp 159 685 842
intro 843
spec 108 0 222
mp 102 845 222
* 1 103
= 128 847
* 122 103
= 849 847
imp 850 686
* 162 103
= 852 129
= 162 8
imp 853 854
all 855
spec 137 20 222
spec 856 1 857
spec 851 0 858
mp 848 859 222
intro 860
* 122 9
= 862 0
= 145 0
* 1 9
= 0 865
spec 52 103 222
refl 847
law 868
subst 866 847 1 867 869
subst 864 1 847 870 222
= 862 734
subst 765 8 103 222 767
refl 128
law 874
subst 872 103 8 873 875
subst 863 69 847 871 876
mp 848 861 877
mp 689 222 878
intro 879
gen 880
mp 106 846 881
intro 882
dne 883
intro 884
intro 885
gen 886
gen 887
mp 144 844 888
intro 889
imp 127 83
= 129 128
= 28 122
imp 893 83
all 894
imp 895 83
= 123 162
imp 897 83
all 898
imp 899 83
= 128 849
= 20 122
imp 901 902
imp 900 903
= 187 20
imp 905 83
all 906
imp 907 83
= 849 129
imp 909 148
imp 908 910
all 911
spec 134 8 222
spec 912 20 913
spec 904 0 914
= 187 8
imp 916 83
all 917
imp 918 83
imp 919 83
= 11 162
imp 921 83
all 922
imp 923 83
imp 920 924
spec 116 20 222
spec 925 8 926
mp 891 927 222
mp 896 915 928
= 0 862
subst 930 128 129 222 875
mp 892 929 931
subst 765 8 20 932 767
mp 40 222 933
intro 934
= 187 122
imp 936 83
all 937
imp 938 83
= 849 128
= 122 20
imp 940 941
imp 939 942
= 165 20
imp 944 83
all 945
imp 946 83
imp 947 855
all 948
spec 134 20 222
spec 949 8 950
spec 943 0 951
mp 127 952 222
mp 130 953 222
mp 40 222 954
intro 955
mp 891 935 956
intro 957
dne 958
intro 959
gen 960
gen 961
gen 962
mp 138 890 963
intro 964
* 0 9
= 966 1
add0 122
law 968
subst 705 706 122 969 709
subst 699 1 0 703 970
subst 201 123 20 222 971
intro 972
+ 64 0
= 974 1
+ 724 0
= 976 1
imp 977 101
spec 120 64 222
spec 978 0 979
+ 724 8
= 981 0
* 8 92
= 0 983
mulS 0 8
law 985
refl 966
law 987
subst 984 966 974 986 988
subst 982 966 1 222 989
mp 975 980 990
mp 101 973 991
intro 992
+ 862 966
+ 862 1
= 994 995
+ 0 983
= 997 2
= 983 1
imp 998 999
s 122
* 20 1001
+ 0 1002
= 1003 16
= 1002 8
imp 1004 1005
all 1006
spec 49 966 222
spec 1007 1 1008
spec 1000 862 1009
* 162 92
+ 1011 983
= 1012 0
* 123 9
* 166 92
= 1015 0
* 20 9
* 122 92
= 1018 0
+ 1011 1
= 0 1020
add0 862
law 1022
refl 995
law 1024
subst 1021 995 862 1023 1025
= 0 1011
refl 862
law 1028
subst 1027 862 1017 222 1029
subst 1019 862 995 1026 1030
* 0 92
= 1015 1032
refl 1014
law 1034
subst 1033 123 20 222 1035
subst 1016 1017 995 1031 1036
* 8 122
+ 1038 122
+ 64 1039
+ 0 1040
= 0 1015
+ 54 8
* 177 1043
+ 54 20
* 409 1045
= 1046 0
+ 0 64
+ 1048 1039
+ 8 724
+ 1050 0
+ 8 976
= 1051 1052
spec 25 64 656
spec 1053 1039 1054
* 0 1043
* 122 1043
+ 1056 1057
* 8 1045
* 162 1045
+ 1059 1060
= 1061 0
+ 1048 1057
+ 1050 1060
= 1064 1051
= 1060 0
+ 122 1038
spec 353 1038 354
* 122 54
* 122 8
+ 1069 1070
* 162 54
* 162 20
+ 1072 1073
= 1074 0
+ 122 1070
+ 162 1073
= 1077 187
* 162 0
* 0 162
= 1079 1080
spec 66 122 222
spec 1081 8 1082
refl 1076
law 1084
subst 1078 1070 1038 1083 1085
+ 0 1073
= 1074 1087
spec 56 122 222
refl 1071
law 1090
subst 1088 1069 122 1089 1091
subst 1075 1076 1067 1086 1092
+ 54 0
* 162 1094
+ 1072 1079
= 1095 1096
* 160 11
* 160 8
* 160 0
+ 1099 1100
= 1098 1101
all 1102
spec 74 122 222
spec 1103 54 1104
spec 1097 8 1105
subst 1066 1071 1067 1093 1106
subst 1066 1067 1039 1068 1107
refl 1063
law 1109
subst 1065 1057 1039 1108 1110
+ 0 1060
= 1061 1112
= 1059 0
+ 55 64
* 8 54
+ 1116 724
+ 0 724
= 1117 1118
spec 56 0 222
refl 1115
law 1121
subst 1119 55 0 1120 1122
* 8 1094
+ 1116 59
= 1124 1125
spec 74 0 222
spec 73 54 1127
spec 1126 8 1128
subst 1114 1115 1048 1123 1129
refl 1058
law 1131
subst 1113 1056 1048 1130 1132
subst 1062 1063 1049 1111 1133
* 409 0
+ 59 1079
= 1135 1136
spec 80 0 222
spec 79 122 1138
spec 1137 1043 1139
subst 1047 1058 1049 1134 1140
subst 1047 1049 1041 1055 1141
* 177 9
* 409 92
= 1144 1135
= 92 0
+ 8 54
= 28 45
spec 18 8 222
spec 1148 54 1149
+ 20 54
= 0 1151
= 1151 0
+ 8 1
s 1154
s 817
= 1156 103
add0 8
law 1158
refl 1155
law 1160
subst 1157 1154 8 1159 1161
addS 8 1
law 1163
subst 1153 1155 9 1162 1164
refl 1147
law 1166
subst 1152 1147 9 1165 1167
subst 1146 1147 1043 1150 1168
refl 1143
law 1170
subst 1145 9 1043 1169 1171
subst 1033 123 177 355 1035
subst 1016 1143 1044 1172 1173
subst 1016 1044 1041 1142 1174
subst 1042 1014 1041 1175 1035
+ 1039 1048
* 20 162
+ 1178 162
+ 1179 1050
= 1180 0
+ 64 122
+ 0 1182
+ 1038 1183
+ 724 162
+ 8 1185
+ 1178 1186
= 1187 0
+ 1038 1182
+ 0 1189
+ 1178 1185
+ 8 1191
= 1192 11
+ 1178 976
+ 1178 0
+ 724 1195
= 1194 1196
* 122 160
+ 1198 11
+ 1198 0
+ 8 1200
= 1199 1201
all 1202
spec 37 1038 222
spec 1203 64 1204
spec 1197 122 1205
refl 1190
law 1207
subst 1193 1189 1040 1206 1208
+ 1178 11
+ 8 1195
= 1210 1211
spec 1203 0 1204
spec 1212 1182 1213
subst 1188 1190 1041 1209 1214
+ 122 1048
+ 1038 1216
+ 162 1050
+ 1178 1218
= 1219 1195
= 1218 0
+ 122 64
+ 0 1222
+ 162 724
+ 8 1224
= 1225 11
spec 353 64 354
refl 1223
law 1228
subst 1226 1222 1182 1227 1229
spec 492 0 493
spec 575 64 1231
subst 1221 1223 1183 1230 1232
refl 1217
law 1234
subst 1220 1216 1183 1233 1235
+ 1179 0
+ 1178 187
= 1237 1238
+ 1198 8
+ 1240 0
= 1241 1199
all 1242
spec 26 1038 222
spec 1243 122 1244
spec 1239 1048 1245
subst 1181 1217 1184 1236 1246
subst 1181 1184 1041 1215 1247
+ 1039 966
+ 1179 983
= 1250 1237
= 983 0
= 983 59
subst 1253 9 1043 1169 988
subst 1252 1056 1048 1130 1254
refl 1249
law 1256
subst 1251 966 1048 1255 1257
= 1012 997
= 1011 0
= 1011 1079
subst 1261 9 1043 1169 1029
subst 1260 1057 1039 1108 1262
refl 994
law 1264
subst 1259 862 1039 1263 1265
subst 1013 1249 1177 1258 1266
subst 1013 1177 1041 1248 1267
subst 1013 1041 1014 1176 1268
subst 1013 1014 995 1037 1269
mp 996 1010 1270
mp 967 993 1271
mp 941 222 1272
intro 1273
gen 1274
mp 126 222 1275
intro 1276
dne 1277
intro 1278
intro 1279
gen 1280
gen 1281
gen 1282
mp 135 965 1283
intro 1284
+ 8 103
= 1286 1
= 103 1
imp 1287 1288
imp 119 1289
all 1290
= 2 1
= 1 1
imp 1292 1293
ind 119
refl 1
law 1296
intro 1297
mp 1294 1295 1298
= 12 1
nz 11
law 1301
s 21
= 1303 0
+ 20 9
= 0 1305
addS 8 0
law 1307
refl 1286
law 1309
subst 1306 1286 12 1308 1310
subst 1304 1286 1 222 1311
mp 1300 1302 1312
intro 1313
dne 1314
intro 1315
intro 1316
gen 1317
mp 1291 1299 1318
gen 1319
mp 121 1285 1320
intro 1321
= 93 8
imp 1323 83
all 1324
imp 1325 83
imp 1326 83
= 11 92
imp 1328 83
all 1329
imp 1330 83
imp 1327 1331
all 1332
imp 116 1333
all 1334
imp 86 83
imp 118 83
all 1337
imp 1338 83
imp 1336 1339
all 1340
ind 116
spec 86 0 222
mp 86 222 1343
intro 1344
dne 1345
intro 1346
gen 1347
mp 1341 1342 1348
= 28 1001
imp 1350 83
all 1351
imp 1352 83
s 162
= 11 1354
imp 1355 83
all 1356
imp 1357 83
= 11 122
imp 1359 83
all 1360
imp 1361 83
spec 99 0 222
spec 98 20 1363
= 123 8
imp 1365 83
all 1366
imp 1367 83
imp 1368 83
spec 925 0 222
+ 1001 0
= 1371 20
imp 1372 83
all 1373
imp 1374 83
+ 1354 0
= 1376 8
imp 1377 83
all 1378
imp 1379 83
= 1376 9
imp 1381 83
all 1382
imp 1383 83
imp 919 1384
spec 99 20 222
spec 1385 0 1386
mp 1368 1387 222
subst 1380 103 8 873 1388
mp 1375 222 1389
intro 1390
mp 1369 1370 1391
mp 1362 1364 1392
subst 1358 103 8 873 1393
mp 1353 222 1394
intro 1395
gen 1396
mp 106 846 1397
intro 1398
dne 1399
mp 1331 222 1400
intro 1401
= 11 1001
imp 1403 83
all 1404
imp 1405 83
spec 86 9 222
subst 1406 1 0 703 1407
mp 1331 222 1408
intro 1409
mp 102 1402 1410
intro 1411
dne 1412
intro 1413
gen 1414
intro 1415
gen 1416
mp 1335 1349 1417
mp 117 1322 1418
intro 1419
imp 1288 83
= 9 103
imp 1422 83
all 1423
imp 1424 83
imp 1421 1425
imp 108 1426
all 1427
imp 1293 83
= 1 103
imp 1430 83
all 1431
imp 1432 83
imp 1429 1433
ind 108
mp 1293 222 1297
intro 1436
dne 1437
intro 1438
mp 1434 1435 1439
= 103 103
spec 1423 0 222
refl 103
law 1443
mp 1441 1442 1444
intro 1445
intro 1446
intro 1447
gen 1448
mp 1428 1440 1449
mp 109 1420 1450
intro 1451
= 1371 92
imp 1453 83
all 1454
imp 1455 83
spec 1454 0 222
+ 1001 8
= 1458 103
= 0 445
refl 28
law 1461
subst 1460 28 8 222 1462
subst 765 8 28 1463 767
= 1458 0
+ 54 45
s 28
s 445
= 0 1468
= 1468 0
+ 45 54
+ 8 122
+ 1472 54
= 1473 0
+ 0 1045
+ 8 1094
+ 54 11
= 1476 1477
spec 37 0 222
spec 36 54 1479
spec 1478 20 1480
+ 0 1151
+ 122 54
+ 8 1483
= 1484 11
spec 362 54 363
refl 1482
law 1487
subst 1485 1151 1045 1486 1488
+ 1472 0
= 1490 571
spec 25 20 656
spec 1491 54 1492
subst 1474 1482 1475 1489 1493
subst 1474 1475 1466 1481 1494
s 45
= 0 1473
+ 45 1
s 1498
+ 1472 1
s 1500
= 1501 103
add0 45
law 1503
refl 1499
law 1505
subst 1502 1498 45 1504 1506
addS 45 1
law 1508
subst 1474 1499 1496 1507 1509
refl 1471
law 1511
subst 1497 1471 1496 1510 1512
= 1468 103
spec 362 0 363
refl 1467
law 1516
subst 1514 28 45 1515 1517
subst 1470 1496 1471 1513 1518
subst 1470 1471 1466 1495 1519
subst 1469 1467 1466 1520 1517
+ 1045 0
+ 54 122
+ 1523 8
= 1524 0
+ 54 28
+ 54 445
= 1527 1094
refl 1526
law 1529
subst 1528 28 45 1515 1530
+ 1523 0
+ 54 123
= 1532 1533
+ 1043 0
= 1535 1477
all 1536
spec 26 54 222
spec 1537 20 1538
spec 1534 0 1539
subst 1525 1526 1466 1531 1540
= 1458 16
= 1001 0
= 0 1483
= 1483 0
s 706
= 1546 103
add0 20
law 1548
refl 1156
law 1550
subst 1547 817 20 1549 1551
addS 20 1
law 1553
subst 1545 1156 92 1552 1554
refl 1151
law 1556
subst 1544 1151 92 1555 1557
subst 1543 1151 1045 1486 1558
refl 93
law 1560
subst 1542 92 1045 1559 1561
subst 1465 1522 1466 1541 1562
subst 1465 1466 1467 1521 1563
subst 1459 28 8 1464 1564
mp 94 1457 1565
intro 1566
mp 1456 222 1567
intro 1568
gen 1569
mp 90 222 1570
intro 1571
dne 1572
intro 1573
gen 1574
gen 1575
mp 100 1452 1576
intro 1577
spec 84 0 222
mp 6 1579 812
intro 1580
gen 1581
mp 87 1578 1582
intro 1583
* 188 8
= 1585 0
* 0 21
* 8 188
= 1588 0
* 0 20
+ 1590 64
+ 1038 724
= 1592 0
+ 70 64
+ 1070 724
+ 1070 0
= 1595 1596
refl 1594
law 1598
subst 1597 64 59 727 1599
= 1592 1118
spec 65 20 726
refl 1591
law 1603
subst 1601 1590 70 1602 1604
subst 1593 1594 77 1600 1605
* 8 123
+ 1038 59
= 1607 1608
spec 73 20 1127
spec 1609 8 1610
subst 1589 1591 77 1606 1611
* 188 0
* 0 188
= 1613 1614
spec 66 21 222
spec 1615 0 1616
subst 1586 1587 77 1612 1617
gen 1618
gen 1619
gen 1620
mp 81 1584 1621
intro 1622
* 20 1286
+ 69 128
= 1624 1625
imp 72 1626
all 1627
* 8 2
* 8 1
+ 59 1630
= 1629 1631
ind 72
* 20 1154
= 1634 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1638 1639
* 20 1
= 0 1641
mul0 8
law 1643
refl 1630
law 1645
subst 1642 1630 1 1644 1646
refl 1637
law 1648
subst 1640 1 1630 1647 1649
= 0 1638
add0 59
law 1652
subst 1651 1637 59 1653 1649
subst 1636 1637 1631 1650 1654
= 1634 70
add0 0
law 1657
refl 1629
law 1659
subst 1656 2 0 1658 1660
subst 1635 59 1631 1655 1661
mp 1632 1633 1662
* 122 1305
= 1664 0
* 20 12
* 122 1303
= 1667 0
+ 68 20
* 122 21
+ 1670 122
= 1671 0
+ 71 20
+ 145 1070
+ 1674 122
= 1675 0
+ 70 20
+ 69 1677
+ 1070 122
+ 145 1679
+ 145 0
= 1680 1681
mulS 20 0
law 1683
subst 930 128 1677 1684 875
refl 1678
law 1686
subst 1682 1677 128 1685 1687
+ 1674 0
+ 145 1596
= 1689 1690
+ 184 8
+ 1692 0
+ 184 11
= 1693 1694
all 1695
spec 26 69 222
spec 1696 70 1697
spec 1691 20 1698
subst 1676 1678 1625 1688 1699
= 1671 177
refl 1669
law 1702
subst 1701 68 71 222 1703
subst 1672 1673 1625 1700 1704
mulS 20 11
law 1706
subst 1668 1669 1625 1705 1707
= 1664 734
refl 1624
law 1710
subst 1709 1286 12 1308 1711
subst 1665 1666 1625 1708 1712
intro 1713
gen 1714
mp 1628 1663 1715
gen 1716
gen 1717
mp 75 1623 1718
intro 1719
* 103 8
= 129 1721
imp 65 1722
all 1723
* 0 1
= 1725 51
ind 65
= 1630 0
* 1 8
= 0 1729
spec 52 0 222
refl 51
law 1732
subst 1730 51 1 1731 1733
mul0 0
law 1735
subst 1728 1 51 1734 1736
mp 1726 1727 1737
= 1017 0
+ 59 8
+ 69 20
= 1741 0
+ 64 8
* 9 20
= 0 1744
spec 62 0 222
spec 61 8 1746
refl 1721
law 1748
subst 1745 1721 1743 1747 1749
= 1741 45
refl 1740
law 1752
subst 1751 59 64 222 1753
subst 1742 1743 1721 1750 1754
mulS 8 0
law 1756
subst 1739 1740 1721 1755 1757
intro 1758
gen 1759
mp 1724 1738 1760
gen 1761
mp 67 1720 1762
intro 1763
* 9 103
+ 129 103
= 1765 1766
imp 61 1767
all 1768
* 103 1
+ 1725 1
= 1770 1771
ind 61
* 9 1
= 1774 0
= 1 0
+ 1630 1
= 0 1777
add0 1725
law 1779
refl 1771
law 1781
subst 1778 1771 1725 1780 1782
= 0 1630
refl 1725
law 1785
subst 1784 1725 1 1736 1786
subst 1776 1725 1771 1783 1787
mul0 103
law 1789
subst 1775 1 1771 1788 1790
mp 1772 1773 1791
* 92 9
= 1793 0
+ 58 9
* 92 8
+ 1796 92
= 1797 0
+ 60 9
+ 69 8
+ 1800 92
= 1801 0
+ 60 8
s 1803
+ 1800 20
s 1805
= 1806 0
+ 1740 0
s 1808
+ 1741 8
s 1810
= 1811 0
+ 1740 103
+ 1741 9
+ 0 9
= 1814 1815
= 0 1017
refl 129
law 1818
subst 1817 129 1740 1757 1819
refl 1813
law 1821
subst 1816 1740 129 1820 1822
= 0 1814
addS 1740 0
law 1825
subst 1824 1813 1809 1826 1822
subst 1812 1813 1766 1823 1827
= 1806 103
+ 1800 0
+ 1639 8
= 1830 1831
+ 145 8
+ 1833 0
+ 1681 8
= 1834 1835
all 1836
spec 32 59 222
spec 1837 0 1838
spec 1832 8 1839
refl 1804
law 1841
subst 1829 1803 1808 1840 1842
subst 1807 1809 1766 1828 1843
addS 60 8
law 1845
subst 1802 1804 1766 1844 1846
+ 0 92
= 1797 1848
refl 1795
law 1850
subst 1849 58 60 222 1851
subst 1798 1799 1766 1847 1852
mulS 9 0
law 1854
subst 1794 1795 1766 1853 1855
intro 1856
gen 1857
mp 1769 1792 1858
gen 1859
mp 63 1764 1860
intro 1861
= 1116 0
+ 1725 0
+ 1630 8
= 1865 0
= 1865 16
refl 1864
law 1868
subst 1867 1725 1 1736 1869
subst 1866 5 0 812 1870
mulS 0 1
law 1872
subst 1863 1864 0 1871 1873
gen 1874
mp 57 1862 1875
intro 1876
= 847 1
imp 52 1878
all 1879
* 1 1
= 1881 1
ind 52
mul0 1
law 1884
mp 1882 1883 1885
= 865 0
+ 51 1
+ 1729 1
= 1889 0
add0 51
law 1891
subst 1890 51 1 222 1892
mulS 1 0
law 1894
subst 1887 1888 1 1893 1895
intro 1896
gen 1897
mp 1880 1886 1898
mp 53 1877 1899
intro 1900
= 123 28
imp 1902 941
= 187 11
imp 1904 854
all 1905
spec 43 20 222
spec 1906 8 1907
spec 1903 0 1908
= 445 0
= 1472 0
spec 17 8 773
subst 1911 16 11 1912 222
subst 1910 45 11 1913 1515
mp 39 1909 1914
intro 1915
gen 1916
gen 1917
gen 1918
mp 50 1901 1919
intro 1920
+ 20 103
= 1922 1286
imp 1923 40
imp 41 1924
all 1925
= 1154 2
= 8 0
imp 1927 1928
ind 41
= 817 0
subst 1931 2 0 1658 222
= 0 817
refl 1154
law 1934
subst 1933 1154 8 1159 1935
subst 149 1154 0 1932 1936
intro 1937
mp 1929 1930 1938
= 1467 12
inj 28 11
law 1941
+ 122 9
= 1943 0
subst 1944 1286 12 1308 222
= 0 1943
addS 20 0
law 1947
refl 1922
law 1949
subst 1946 1922 1467 1948 1950
subst 1470 1922 12 1945 1951
mp 1940 1942 1952
mp 39 222 1953
intro 1954
intro 1955
gen 1956
mp 1926 1939 1957
gen 1958
gen 1959
mp 44 1921 1960
intro 1961
+ 122 21
= 1963 0
+ 188 8
= 1965 0
+ 176 0
+ 350 0
+ 20 123
= 1968 1969
spec 449 20 450
spec 1970 0 1971
= 1965 16
refl 22
law 1974
subst 1973 21 176 364 1975
subst 1966 1967 34 1972 1976
= 0 1965
+ 188 0
+ 122 28
= 1979 1980
spec 613 8 614
spec 1981 0 1982
subst 1978 22 23 1983 1975
subst 1964 22 34 1977 1984
gen 1985
gen 1986
gen 1987
mp 38 1962 1988
intro 1989
+ 20 16
+ 445 20
= 0 1992
spec 613 0 614
spec 448 8 1994
refl 29
law 1996
subst 1993 29 1991 1995 1997
= 1963 123
spec 1148 0 1149
refl 23
law 2001
subst 1999 11 16 2000 2002
subst 1964 1991 29 1998 2003
subst 1966 23 29 2004 1983
gen 2005
gen 2006
gen 2007
mp 33 1990 2008
intro 2009
+ 21 103
+ 20 1286
= 2011 2012
imp 24 2013
all 2014
+ 11 1
+ 8 2
= 2016 2017
ind 24
+ 21 1
= 2020 0
= 21 28
= 0 1154
refl 2
law 2024
subst 2023 2 0 1658 2025
refl 11
law 2027
subst 2022 0 2 2026 2028
add0 11
law 2030
subst 2021 11 2017 2029 2031
mp 2018 2019 2032
+ 188 9
= 2034 0
s 22
s 1965
= 2037 0
s 23
s 1963
= 2040 0
+ 20 12
+ 122 1303
= 2043 123
refl 2042
law 2045
subst 2044 12 1286 1311 2046
= 0 2043
addS 20 11
law 2049
subst 2048 2042 2039 2050 2046
subst 2041 2042 2012 2047 2051
= 2037 103
refl 2036
law 2054
subst 2053 22 23 222 2055
subst 2038 2039 2012 2052 2056
addS 21 0
law 2058
subst 2035 2036 2012 2057 2059
intro 2060
gen 2061
mp 2015 2033 2062
gen 2063
gen 2064
mp 27 2010 2065
intro 2066
+ 103 8
= 1286 2068
imp 17 2069
all 2070
= 2 5
ind 17
= 1154 0
+ 1 8
= 0 2075
refl 5
law 2077
subst 2076 5 0 812 2078
subst 2074 0 5 2079 1658
mp 2072 2073 2080
= 1305 0
s 16
+ 9 20
= 0 2084
spec 14 0 222
spec 13 8 2086
refl 2068
law 2088
subst 2085 2068 2083 2087 2089
= 1303 103
refl 12
law 2092
subst 2091 11 16 222 2093
subst 1304 2083 2068 2090 2094
subst 2082 12 2068 2095 1308
intro 2096
gen 2097
mp 2071 2081 2098
gen 2099
mp 19 2067 2100
intro 2101
+ 9 103
s 1286
= 2103 2104
imp 13 2105
all 2106
+ 103 1
s 2
= 2108 2109
ind 13
+ 9 1
= 2112 0
subst 1422 0 2 2026 1444
add0 103
law 2115
subst 2113 103 2109 2114 2116
mp 2110 2111 2117
+ 92 9
= 2119 0
s 10
+ 92 8
s 2122
= 2123 0
s 12
s 1303
= 2126 103
refl 2125
law 2128
subst 2127 12 1286 1311 2129
= 2123 103
refl 2121
law 2132
subst 2131 10 12 222 2133
subst 2124 2125 2104 2130 2134
addS 9 0
law 2136
subst 2120 2121 2104 2135 2137
intro 2138
gen 2139
mp 2107 2118 2140
gen 2141
mp 15 2102 2142
intro 2143
+ 1 103
= 2145 103
imp 6 2146
all 2147
+ 1 1
= 2149 1
ind 6
add0 1
law 2152
mp 2150 2151 2153
+ 1 9
= 2155 0
s 5
s 2075
= 2158 103
refl 2157
law 2160
subst 2159 5 0 222 2161
addS 1 0
law 2163
subst 2156 2157 103 2162 2164
intro 2165
gen 2166
mp 2148 2154 2167
mp 7 2144 2168
intro 2169
gen 1658
mp 4 2170 2171"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 * n3) = 0) → (((n2 + ((Nat.succ (Nat.succ 0)) * n1)) = (n3 + n0)) → False)) → False) → (((((n4 * n5) = 0) → (((n4 + ((Nat.succ (Nat.succ 0)) * n1)) = (n5 + n0)) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 * n3) = 0) ∧ ((n2 + ((Nat.succ (Nat.succ 0)) * n1)) = (n3 + n0))) → ((((n4 * n5) = 0) ∧ ((n4 + ((Nat.succ (Nat.succ 0)) * n1)) = (n5 + n0))) → ((n2 = n4) ∧ (n3 = n5)))))))))) :=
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
