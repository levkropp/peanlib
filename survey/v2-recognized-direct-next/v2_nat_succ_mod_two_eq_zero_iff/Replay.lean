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
= 2 0
v n0
v n1
+ 5 1
= 4 6
imp 3 7
+ 1 4
= 9 2
bot
imp 10 11
all 12
imp 13 11
s 5
+ 15 4
= 16 2
imp 17 11
all 18
imp 19 11
* 2 4
+ 21 5
v n2
+ 23 1
= 22 24
imp 25 11
all 26
imp 27 11
imp 28 11
imp 20 29
imp 30 11
imp 14 31
imp 32 11
imp 8 33
imp 34 11
= 4 0
imp 35 36
all 37
= 4 5
imp 3 39
= 22 23
imp 41 11
all 42
imp 43 11
imp 44 11
imp 20 45
imp 46 11
imp 14 47
imp 48 11
imp 40 49
imp 50 11
= 4 1
imp 51 52
all 53
imp 38 54
imp 54 38
imp 56 11
imp 55 57
imp 58 11
all 59"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
= 111 5
= 17 1
+ 111 17
= 319 8
imp 318 320
imp 317 321
all 322
all 323
all 324
all 325
imp 172 107
all 327
all 328
s 51
= 330 0
= 1 5
imp 331 332
= 215 330
imp 334 83
all 335
imp 336 83
= 7 330
imp 338 83
all 339
imp 340 83
* 330 1
+ 342 5
= 343 17
imp 344 83
all 345
imp 346 83
imp 347 83
imp 341 348
imp 349 83
imp 337 350
imp 351 83
imp 333 352
imp 353 83
= 1 51
imp 191 355
imp 354 356
all 357
all 358
+ 1 1
= 5 360
imp 361 83
all 362
imp 363 83
= 342 5
imp 365 83
all 366
imp 367 83
imp 364 368
imp 368 364
imp 370 83
imp 369 371
imp 372 83
all 373
= 8 0
imp 375 83
all 376
imp 377 83
imp 378 190
all 379
= 271 17
imp 381 83
all 382
imp 383 83
= 271 18
imp 385 83
all 386
imp 387 83
= 271 5
imp 389 83
all 390
imp 391 83
imp 388 392
imp 384 393
all 394
all 395
all 396
imp 388 384
imp 392 398
all 399
all 400
all 401
+ 17 147
+ 0 271
= 403 404
imp 405 83
all 406
imp 407 83
imp 408 83
all 409
imp 410 83
= 70 5
imp 412 83
all 413
imp 414 83
imp 411 415
all 416
all 417
* 126 5
+ 111 419
* 126 1
+ 17 421
= 420 422
imp 423 83
all 424
imp 425 83
imp 426 83
all 427
imp 428 83
+ 17 419
+ 111 421
= 430 431
imp 432 83
all 433
imp 434 83
imp 435 83
all 436
imp 437 83
imp 429 438
all 439
all 440
all 441
imp 264 289
= 7 126
imp 444 83
all 445
imp 446 83
* 111 17
+ 448 1
= 449 126
imp 450 83
imp 447 451
imp 452 83
imp 453 83
all 454
imp 455 83
imp 270 456
imp 457 83
imp 443 458
imp 459 83
imp 254 460
all 461
all 462
all 463
all 464
imp 289 190
imp 295 257
imp 467 83
imp 466 468
imp 469 83
imp 470 83
all 471
imp 472 83
all 473
all 474
imp 199 299
all 476
all 477
s 126
+ 479 1
v n5
s 481
= 480 482
imp 483 83
all 484
imp 485 83
* 479 5
+ 487 111
= 488 481
* 479 1
+ 490 17
= 491 481
imp 492 203
imp 489 493
imp 486 494
all 495
all 496
all 497
all 498
all 499
all 500
+ 227 1
= 502 481
imp 503 83
all 504
imp 505 83
* 126 111
+ 507 17
= 508 481
imp 509 83
imp 506 510
imp 511 83
= 7 481
imp 513 83
all 514
imp 515 83
+ 419 1
= 517 481
imp 518 83
imp 516 519
imp 520 83
imp 318 83
imp 317 522
imp 523 83
imp 521 524
imp 512 525
all 526
all 527
all 528
all 529
all 530
all 531
imp 283 254
imp 460 533
imp 270 534
all 535
all 536
all 537
all 538
imp 283 251
imp 460 540
all 541
all 542
all 543
all 544
+ 126 271
= 403 546
imp 547 83
all 548
imp 549 83
imp 550 83
all 551
imp 552 83
imp 311 553
all 554
all 555
all 556
= 25 69
imp 558 83
all 559
imp 560 83
imp 219 561
all 562
all 563
imp 191 107
imp 415 565
all 566
all 567
+ 17 126
* 481 5
+ 569 570
+ 17 111
* 481 1
+ 572 573
= 571 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
+ 126 570
+ 111 573
= 582 583
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 581 590
all 591
all 592
all 593
all 594
imp 590 581
all 596
all 597
all 598
all 599
imp 415 411
all 601
all 602
+ 319 421
= 420 604
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 611 392
imp 392 611
imp 613 83
imp 612 614
imp 615 83
all 616
all 617
all 618
+ 572 1
= 620 5
imp 621 83
all 622
imp 623 83
imp 185 624
imp 429 625
all 626
all 627
all 628
+ 5 111
= 168 630
imp 631 83
all 632
imp 633 83
imp 634 107
imp 429 635
all 636
all 637
all 638
= 168 111
imp 640 83
all 641
imp 642 83
imp 249 103
imp 643 644
imp 429 645
all 646
all 647
all 648
+ 111 570
+ 17 573
= 650 651
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
= 582 651
imp 659 83
all 660
imp 661 83
imp 662 83
all 663
imp 664 83
imp 658 665
imp 590 666
all 667
all 668
all 669
all 670
+ 17 271
= 403 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
all 679
all 680
* 0 5
+ 111 682
+ 17 48
= 683 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
imp 691 103
imp 103 691
imp 693 83
imp 692 694
imp 695 83
all 696
all 697
= 126 0
= 5 111
imp 699 700
= 215 481
imp 702 83
all 703
imp 704 83
= 168 481
imp 706 83
all 707
imp 708 83
+ 573 17
= 710 126
imp 711 83
all 712
imp 713 83
imp 714 83
imp 709 715
imp 716 83
imp 705 717
imp 718 83
imp 701 719
imp 720 83
imp 699 290
+ 573 5
= 723 111
imp 724 83
all 725
imp 726 83
imp 727 83
imp 516 728
imp 729 83
imp 705 730
imp 731 83
imp 722 732
imp 733 83
v n6
* 735 5
+ 481 736
* 735 1
+ 126 738
= 737 739
imp 740 83
all 741
imp 742 83
imp 743 83
all 744
imp 745 83
imp 746 103
imp 103 746
imp 748 83
imp 747 749
imp 750 83
imp 734 751
imp 721 752
all 753
all 754
all 755
all 756
all 757
imp 264 700
+ 271 17
= 760 126
imp 761 83
all 762
imp 763 83
imp 764 83
imp 643 765
imp 766 83
imp 270 767
imp 768 83
imp 759 769
imp 770 83
imp 283 103
imp 771 772
all 773
all 774
all 775
all 776
= 300 0
imp 778 83
all 779
imp 780 83
imp 781 83
imp 299 782
imp 783 83
imp 295 784
imp 785 83
imp 466 786
imp 787 83
imp 788 190
all 789
all 790
= 70 111
imp 792 83
all 793
imp 794 83
imp 190 795
imp 795 190
imp 797 83
imp 796 798
imp 799 83
imp 311 800
all 801
all 802
all 803
+ 126 69
+ 111 70
= 805 806
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
imp 289 265
= 300 126
imp 815 83
all 816
imp 817 83
imp 818 83
imp 299 819
imp 820 83
imp 295 821
imp 822 83
imp 814 823
imp 824 83
imp 825 290
all 826
imp 185 827
imp 813 828
all 829
all 830
all 831
imp 354 190
all 833
imp 364 834
imp 834 364
imp 836 83
imp 835 837
imp 838 83
all 839
imp 364 83
imp 354 355
all 842
imp 841 843
imp 843 841
imp 845 83
imp 844 846
imp 847 83
all 848
= 51 360
imp 850 83
all 851
imp 852 83
imp 853 83
* 330 5
+ 111 855
+ 17 342
= 856 857
imp 858 83
all 859
imp 860 83
imp 861 83
all 862
imp 863 83
= 17 360
imp 865 83
all 866
imp 867 83
imp 868 364
imp 364 868
imp 870 83
imp 869 871
imp 872 83
imp 864 873
imp 873 864
imp 875 83
imp 874 876
imp 877 83
all 878
all 879
+ 132 570
+ 319 573
= 881 882
imp 883 83
all 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 889 590
all 890
all 891
all 892
all 893
imp 590 889
all 895
all 896
all 897
all 898
= 18 360
imp 900 83
all 901
imp 902 83
imp 903 873
imp 873 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 5 51
= 911 360
imp 912 83
all 913
imp 914 83
imp 915 841
imp 841 915
imp 917 83
imp 916 918
imp 919 83
all 920
= 5 17
imp 331 922
= 168 330
imp 924 83
all 925
imp 926 83
+ 342 17
= 928 111
imp 929 83
all 930
imp 931 83
imp 932 83
imp 927 933
imp 934 83
imp 337 935
imp 936 83
imp 923 937
imp 938 83
+ 17 51
= 1 940
imp 331 941
+ 111 51
= 343 943
imp 944 83
all 945
imp 946 83
imp 947 83
imp 341 948
imp 949 83
imp 337 950
imp 951 83
imp 942 952
imp 953 83
= 8 51
imp 954 955
imp 939 956
all 957
all 958
all 959
= 1 911
imp 331 961
= 343 940
imp 963 83
all 964
imp 965 83
imp 966 83
imp 341 967
imp 968 83
imp 337 969
imp 970 83
imp 962 971
imp 972 83
imp 973 190
all 974
imp 843 975
imp 975 843
hyp
imp 954 83
all 979
= 1 943
imp 289 981
+ 126 51
= 300 983
imp 984 83
all 985
imp 986 83
imp 987 83
imp 299 988
imp 989 83
imp 295 990
imp 991 83
imp 982 992
imp 993 83
imp 994 83
all 995
imp 996 83
spec 315 911 978
spec 997 330 998
= 5 51
+ 5 0
+ 51 0
= 1001 1002
= 25 215
= 17 51
imp 1004 1005
= 112 8
imp 1007 317
all 1008
spec 40 5 978
spec 1009 51 1010
spec 1006 0 1011
+ 17 0
= 1013 1
= 18 1
= 1 1002
add0 51
law 1017
refl 1002
law 1019
subst 1016 1002 51 1018 1020
= 17 111
imp 331 1022
= 502 330
imp 1024 83
all 1025
imp 1026 83
+ 342 111
= 1028 126
imp 1029 83
all 1030
imp 1031 83
imp 1032 83
imp 1027 1033
imp 1034 83
imp 337 1035
imp 1036 83
imp 1023 1037
imp 1038 83
imp 331 981
= 343 983
imp 1041 83
all 1042
imp 1043 83
imp 1044 83
imp 341 1045
imp 1046 83
imp 337 1047
imp 1048 83
imp 1040 1049
imp 1050 83
= 25 51
imp 1051 1052
imp 1039 1053
= 5 126
imp 331 1055
= 928 481
imp 1057 83
all 1058
imp 1059 83
imp 1060 83
imp 927 1061
imp 1062 83
imp 337 1063
imp 1064 83
imp 1056 1065
imp 1066 83
= 1 983
imp 331 1068
+ 481 51
= 343 1070
imp 1071 83
all 1072
imp 1073 83
imp 1074 83
imp 341 1075
imp 1076 83
imp 337 1077
imp 1078 83
imp 1069 1079
imp 1080 83
imp 1081 955
imp 1067 1082
all 1083
spec 959 17 978
spec 1084 5 1085
spec 1054 1 1086
mp 939 1087 978
mp 954 1088 978
subst 1015 51 1002 1021 1089
= 25 18
imp 1051 190
spec 1092 1 978
mp 954 1093 978
refl 1
law 1095
subst 332 1 0 1094 1096
refl 0
law 1098
subst 190 0 1 1097 1099
refl 8
law 1101
subst 1091 1 0 1100 1102
subst 1014 8 1002 1090 1103
mp 1003 1012 1104
mp 1000 978 1105
intro 1106
gen 1107
mp 980 999 1108
intro 1109
dne 1110
intro 1111
gen 1112
intro 1113
mp 977 978 1114
imp 331 290
= 343 111
imp 1117 83
all 1118
imp 1119 83
imp 1120 83
imp 341 1121
imp 1122 83
imp 337 1123
imp 1124 83
imp 1116 1125
imp 1126 83
imp 1127 83
all 1128
imp 825 83
all 1130
imp 1131 83
spec 315 5 978
spec 1132 330 1133
+ 51 5
= 1135 1002
+ 1 0
= 42 1137
imp 1138 264
+ 1 111
= 1140 13
imp 1141 317
all 1142
spec 46 5 978
spec 1143 0 1144
spec 1139 51 1145
+ 51 17
= 1147 1
+ 5 17
= 1149 1
= 5 940
imp 331 1151
= 928 943
imp 1153 83
all 1154
imp 1155 83
imp 1156 83
imp 927 1157
imp 1158 83
imp 337 1159
imp 1160 83
imp 1152 1161
imp 1162 83
imp 331 700
= 928 126
imp 1165 83
all 1166
imp 1167 83
imp 1168 83
imp 927 1169
imp 1170 83
imp 337 1171
imp 1172 83
imp 1164 1173
imp 1174 83
imp 1051 955
imp 1175 1176
spec 1084 1 1085
spec 1177 5 1178
mp 1127 1179 978
mp 1163 1180 978
subst 1150 51 1002 1021 1181
= 42 1149
imp 331 265
= 343 126
imp 1185 83
all 1186
imp 1187 83
imp 1188 83
imp 341 1189
imp 1190 83
imp 337 1191
imp 1192 83
imp 1184 1193
imp 1194 83
imp 1195 355
spec 1196 1 978
mp 1127 1197 978
subst 332 1 51 1198 1096
refl 51
law 1200
subst 355 51 1 1199 1201
refl 13
law 1203
subst 1183 1 51 1202 1204
subst 1148 13 1002 1182 1205
mp 1136 1146 1206
mp 289 978 1207
intro 1208
gen 1209
mp 1129 1134 1210
intro 1211
dne 1212
intro 1213
gen 1214
intro 1215
mp 976 1115 1216
intro 1217
gen 1218
intro 1219
= 111 360
imp 1221 83
all 1222
imp 1223 83
imp 1224 83
= 18 215
imp 103 1226
imp 1005 1227
= 126 5
= 132 8
imp 318 1230
imp 1229 1231
all 1232
all 1233
spec 325 5 978
spec 1234 1 1235
spec 323 51 1236
spec 1228 0 1237
all 1196
imp 1225 1239
imp 1239 1225
imp 1241 83
imp 1240 1242
spec 848 17 978
mp 1240 978 978
intro 1245
intro 1246
mp 1243 1244 1247
intro 1248
dne 1249
mp 1225 1250 978
spec 1196 5 1251
mp 939 1252 978
mp 1000 1238 1253
= 943 360
imp 1255 83
all 1256
imp 1257 83
all 1092
imp 1258 1259
imp 1259 1258
imp 1261 83
imp 1260 1262
spec 839 940 978
mp 1260 978 978
intro 1265
intro 1266
mp 1263 1264 1267
intro 1268
dne 1269
imp 1258 1225
imp 1225 1258
imp 1272 83
imp 1271 1273
spec 920 17 978
mp 1272 978 978
intro 1276
intro 1277
mp 1274 1275 1278
intro 1279
dne 1280
mp 1225 1281 978
mp 1258 1270 1282
spec 1092 1 1283
mp 954 1284 978
mp 190 1254 1285
subst 1015 1002 51 1018 1286
mp 955 978 1287
intro 1288
+ 0 51
spec 3 51 978
= 18 2
imp 103 1292
imp 264 1293
spec 323 0 1236
spec 1294 51 1295
imp 1195 190
all 1297
imp 1224 1298
imp 1298 1224
imp 1300 83
imp 1299 1301
spec 839 17 978
mp 1299 978 978
intro 1304
intro 1305
mp 1302 1303 1306
intro 1307
dne 1308
mp 1224 1309 978
spec 1297 5 1310
mp 939 1311 978
mp 289 1296 1312
imp 1051 355
imp 1258 83
all 1314
imp 1315 1316
imp 1316 1315
imp 1318 83
imp 1317 1319
spec 848 940 978
mp 1317 978 978
intro 1322
intro 1323
mp 1320 1321 1324
intro 1325
dne 1326
mp 1271 978 978
intro 1328
intro 1329
mp 1274 1275 1330
intro 1331
dne 1332
mp 1258 1333 978
mp 1224 1334 978
intro 1335
mp 1315 1327 1336
spec 1314 1 1337
mp 954 1338 978
mp 355 1313 1339
subst 1015 1290 51 1291 1340
mp 955 978 1341
intro 1342
mp 1225 1289 1343
intro 1344
dne 1345
intro 1346
intro 1347
gen 1348
gen 1349
gen 1350
mp 960 1220 1351
intro 1352
imp 364 853
imp 853 364
imp 1355 83
imp 1354 1356
imp 1357 83
imp 915 1358
imp 1358 915
imp 1360 83
imp 1359 1361
spec 909 1 978
spec 908 51 1363
mp 1359 978 978
intro 1365
intro 1366
mp 1362 1364 1367
intro 1368
dne 1369
mp 915 1370 978
mp 1354 978 978
intro 1372
intro 1373
mp 1357 1371 1374
intro 1375
dne 1376
mp 364 1377 978
mp 853 978 1378
intro 1379
intro 1380
mp 916 978 1381
mp 1360 978 978
intro 1383
intro 1384
mp 1362 1364 1385
intro 1386
dne 1387
mp 364 978 978
intro 1389
dne 1390
intro 1391
mp 1354 978 1392
mp 853 978 978
intro 1394
dne 1395
intro 1396
mp 1355 1393 1397
intro 1398
mp 1358 1388 1399
intro 1400
mp 917 1382 1401
intro 1402
gen 1403
mp 921 1353 1404
intro 1405
+ 126 855
= 1407 857
imp 1408 83
all 1409
imp 1410 83
imp 1411 83
all 1412
imp 1413 83
imp 1224 364
imp 364 1224
imp 1416 83
imp 1415 1417
imp 1418 83
imp 1414 1419
imp 1419 1414
imp 1421 83
imp 1420 1422
imp 1423 83
spec 879 5 978
spec 1424 1 1425
mp 874 978 978
intro 1427
intro 1428
mp 877 1426 1429
intro 1430
dne 1431
+ 319 855
+ 17 17
+ 1434 342
= 1433 1435
imp 1436 83
all 1437
imp 1438 83
imp 1439 83
all 1440
imp 1441 83
+ 132 855
+ 319 342
= 1443 1444
imp 1445 83
all 1446
imp 1447 83
imp 1448 83
all 1449
imp 1450 83
+ 111 342
= 1407 1452
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
all 1457
imp 1458 83
imp 1451 1459
+ 481 17
+ 1461 855
= 1462 1444
imp 1463 83
all 1464
imp 1465 83
imp 1466 83
all 1467
imp 1468 83
+ 481 855
= 1470 1452
imp 1471 83
all 1472
imp 1473 83
imp 1474 83
all 1475
imp 1476 83
imp 1469 1477
all 1478
all 1460
all 1480
spec 893 330 978
spec 1481 5 1482
spec 1479 1 1483
spec 1460 1 1484
+ 0 855
= 1486 1435
imp 1487 83
all 1488
imp 1489 83
imp 1490 83
all 1491
imp 1492 83
+ 0 342
= 1433 1494
imp 1495 83
all 1496
imp 1497 83
imp 1498 83
all 1499
imp 1500 83
+ 126 111
+ 1502 855
= 1503 1494
imp 1504 83
all 1505
imp 1506 83
imp 1507 83
all 1508
imp 1509 83
= 1486 857
imp 1511 83
all 1512
imp 1513 83
imp 1514 83
all 1515
imp 1516 83
= 1503 857
imp 1518 83
all 1519
imp 1520 83
imp 1521 83
all 1522
imp 1523 83
imp 1517 1524
imp 1510 1525
+ 481 126
+ 1527 855
= 1528 1452
imp 1529 83
all 1530
imp 1531 83
imp 1532 83
all 1533
imp 1534 83
= 1528 857
imp 1536 83
all 1537
imp 1538 83
imp 1539 83
all 1540
imp 1541 83
imp 864 1542
imp 1535 1543
all 1544
imp 864 1414
imp 1459 1546
all 1547
all 1548
spec 670 330 978
spec 1549 8 1550
spec 1545 0 1551
spec 1526 360 1552
= 342 18
imp 1554 83
all 1555
imp 1556 83
+ 17 855
= 1558 1494
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
all 1563
imp 1564 83
imp 368 1565
spec 602 330 978
spec 1566 8 1567
imp 903 1557
imp 1557 903
imp 1570 83
imp 1569 1571
spec 373 8 978
mp 1569 978 978
intro 1574
intro 1575
mp 1572 1573 1576
intro 1577
dne 1578
mp 903 1579 978
mp 1557 1568 1580
mp 1501 1553 1581
+ 1434 855
= 1583 1494
imp 1584 83
all 1585
imp 1586 83
imp 1587 83
all 1588
imp 1589 83
+ 111 111
+ 1591 855
= 1592 857
imp 1593 83
all 1594
imp 1595 83
imp 1596 83
all 1597
imp 1598 83
+ 1591 342
= 1558 1600
imp 1601 83
all 1602
imp 1603 83
imp 1604 83
all 1605
imp 1606 83
imp 1599 1607
= 1558 1452
imp 1609 83
all 1610
imp 1611 83
imp 1612 83
all 1613
imp 1614 83
imp 864 1615
all 1616
spec 441 330 978
spec 1617 360 1618
spec 1608 0 1619
+ 5 5
= 342 1621
imp 1622 83
all 1623
imp 1624 83
spec 1566 360 1567
= 1621 360
imp 1627 83
all 1628
imp 1629 83
imp 1630 1625
imp 1625 1630
imp 1632 83
imp 1631 1633
spec 373 360 978
mp 1631 978 978
intro 1636
intro 1637
mp 1634 1635 1638
intro 1639
dne 1640
= 360 360
spec 1628 1 978
refl 360
law 1644
mp 1642 1643 1645
intro 1646
mp 1630 1641 1647
mp 1625 1626 1648
mp 1590 1620 1649
mp 1493 1582 1650
mp 1442 1485 1651
mp 864 1432 1652
intro 1653
mp 904 978 1654
mp 1570 978 978
intro 1656
intro 1657
mp 1572 1573 1658
intro 1659
dne 1660
imp 1565 368
spec 417 330 978
spec 1662 8 1663
= 1503 1600
imp 1665 83
all 1666
imp 1667 83
imp 1668 83
all 1669
imp 1670 83
imp 1599 1524
imp 1671 1672
spec 1545 360 1551
spec 1673 0 1674
imp 1459 1451
imp 1477 1469
all 1677
all 1676
all 1679
spec 898 330 978
spec 1680 5 1681
spec 1678 1 1682
spec 1676 1 1683
mp 875 978 978
intro 1685
intro 1686
mp 877 1426 1687
intro 1688
dne 1689
mp 873 1690 978
mp 864 1684 1691
mp 1442 1675 1692
mp 1590 1693 1649
mp 1501 1664 1694
mp 1557 1661 1695
intro 1696
mp 905 1655 1697
intro 1698
gen 1699
gen 1700
mp 910 1406 1701
intro 1702
+ 481 111
+ 1704 736
+ 1502 738
= 1705 1706
imp 1707 83
all 1708
imp 1709 83
imp 1710 83
all 1711
imp 1712 83
+ 735 126
v n7
* 1715 5
+ 1714 1716
* 1715 1
+ 1527 1718
= 1717 1719
imp 1720 83
all 1721
imp 1722 83
imp 1723 83
all 1724
imp 1725 83
* 735 17
+ 1704 1727
= 1728 1706
imp 1729 83
all 1730
imp 1731 83
spec 1724 5 978
spec 1730 1 978
= 1728 1
+ 582 17
+ 481 1727
+ 1737 111
= 1738 1
+ 583 17
+ 126 736
+ 1741 111
= 1742 1
* 1 481
+ 1744 572
+ 1502 736
= 1 1746
= 1746 1
+ 572 1744
+ 111 126
* 5 735
+ 1750 1751
= 1752 1
+ 1744 111
+ 17 1754
+ 1751 1
+ 111 1756
+ 1751 112
= 1757 1758
+ 126 8
+ 5 127
= 1760 1761
all 1762
spec 34 17 978
spec 1763 1744 1764
spec 1759 111 1765
+ 111 1744
+ 17 1767
+ 126 1751
+ 111 1769
= 1770 112
+ 1 126
= 127 1772
spec 15 111 978
spec 1773 1744 1774
refl 1768
law 1776
subst 1771 1767 1754 1775 1777
+ 1750 1
+ 111 127
= 1779 1780
+ 126 5
+ 1782 1
= 1783 1760
all 1784
spec 23 17 978
spec 1785 111 1786
spec 1781 1744 1787
subst 1753 1768 1755 1778 1788
subst 1753 1755 1745 1766 1789
+ 1750 736
= 1791 1779
* 1 735
= 738 1793
spec 66 481 978
spec 1794 1 1795
refl 574
law 1797
subst 1792 573 1744 1796 1798
+ 1 736
= 1746 1800
spec 1773 17 1774
refl 882
law 1803
subst 1801 319 572 1802 1804
subst 1748 574 1749 1799 1805
subst 1748 1749 1745 1790 1806
subst 1747 882 1745 1807 1804
+ 1754 17
+ 1751 126
+ 1810 111
= 1811 1
+ 1744 319
+ 1751 1502
= 1814 1756
refl 1813
law 1816
subst 1815 319 572 1802 1817
+ 1810 1
+ 1751 127
= 1819 1820
* 17 1715
+ 1822 5
+ 1823 1
+ 1822 8
= 1824 1825
all 1826
spec 23 1744 978
spec 1827 111 1828
spec 1821 17 1829
subst 1812 1813 1745 1818 1830
= 1742 1140
= 1741 1
= 1741 127
refl 583
law 1835
subst 1834 573 1744 1796 1836
subst 1833 1767 1754 1775 1837
refl 1740
law 1839
subst 1832 583 1754 1838 1840
subst 1743 1809 1745 1831 1841
subst 1743 1745 882 1808 1842
= 1738 1140
refl 1736
law 1845
subst 1844 582 583 978 1846
subst 1739 1740 882 1843 1847
* 5 481
+ 1849 569
= 1 1738
+ 1849 126
+ 1852 17
* 17 735
+ 1854 481
+ 1855 111
= 1856 1
+ 1849 132
+ 1854 1704
+ 1854 1
= 1859 1860
+ 481 1
+ 1 481
= 1862 1863
spec 15 126 978
spec 1864 17 1865
refl 1858
law 1867
subst 1861 132 569 1866 1868
+ 1855 1
+ 1854 1862
= 1870 1871
* 111 1715
+ 1873 5
+ 1874 1
+ 1873 8
= 1875 1876
all 1877
spec 23 1849 978
spec 1878 126 1879
spec 1872 17 1880
subst 1857 1858 1850 1869 1881
= 1737 1
+ 126 1849
spec 1864 1849 1865
= 1737 1862
spec 1794 5 1795
refl 582
law 1888
subst 1886 570 1849 1887 1889
subst 1883 1884 1852 1885 1890
subst 1844 582 1852 1891 1846
subst 1739 1853 1850 1882 1892
subst 1851 1736 1850 1893 1846
+ 569 1849
+ 111 481
+ 1896 1854
= 1897 1
+ 17 1852
+ 111 1860
+ 1854 112
= 1900 1901
spec 1763 1849 1764
spec 1902 126 1903
+ 17 1884
+ 481 1854
+ 111 1906
= 1907 112
refl 1905
law 1909
subst 1908 1884 1852 1885 1910
+ 1896 1
+ 111 1862
= 1912 1913
spec 1785 126 1786
spec 1914 1849 1915
subst 1898 1905 1899 1911 1916
subst 1898 1899 1850 1904 1917
+ 1896 1727
= 1919 1912
refl 571
law 1921
subst 1920 570 1849 1887 1922
+ 1 1727
= 1728 1924
refl 881
law 1926
subst 1925 132 569 1866 1927
subst 1735 571 1895 1923 1928
subst 1735 1895 1850 1918 1929
subst 1735 1850 1736 1894 1930
subst 1735 1736 882 1848 1931
mp 883 1734 1932
intro 1933
mp 1732 1733 1934
intro 1935
mp 1726 978 1936
intro 1937
gen 1938
mp 586 978 1939
intro 1940
dne 1941
mp 1713 978 1942
intro 1943
gen 1944
mp 589 978 1945
intro 1946
dne 1947
intro 1948
gen 1949
gen 1950
gen 1951
gen 1952
mp 899 1703 1953
intro 1954
+ 735 1716
+ 481 1718
= 1956 1957
imp 1958 83
all 1959
imp 1960 83
imp 1961 83
all 1962
imp 1963 83
= 1737 739
imp 1965 83
all 1966
imp 1967 83
spec 1962 5 978
spec 1966 1 978
+ 17 582
+ 17 583
= 1971 1972
+ 1 1737
+ 1 1741
= 1974 1975
= 1737 1741
imp 1976 1977
* 1715 111
+ 735 1979
+ 1 1980
= 1981 13
= 1980 5
imp 1982 1983
all 1984
spec 46 582 978
spec 1985 583 1986
spec 1978 17 1987
+ 111 1737
= 1989 1
+ 111 1741
= 1 1991
= 1991 1
= 1991 112
refl 1972
law 1995
subst 1994 583 1754 1838 1996
subst 1993 1755 1745 1766 1997
subst 1992 1972 1745 1998 1996
subst 1748 1745 1972 1999 1807
subst 1735 882 1972 2000 978
= 1 1728
subst 2002 881 1850 1930 1927
= 1989 112
refl 1971
law 2005
subst 2004 582 1852 1891 2006
subst 1990 1899 1850 1904 2007
subst 1990 1850 881 2003 2008
subst 1990 881 1972 2001 2009
mp 1973 1988 2010
mp 584 1970 2011
intro 2012
mp 1968 1969 2013
intro 2014
mp 1964 978 2015
intro 2016
gen 2017
mp 885 978 2018
intro 2019
dne 2020
mp 746 978 2021
intro 2022
gen 2023
mp 888 978 2024
intro 2025
dne 2026
intro 2027
gen 2028
gen 2029
gen 2030
gen 2031
mp 894 1955 2032
intro 2033
spec 373 1 978
mp 370 978 978
intro 2036
intro 2037
mp 372 2035 2038
intro 2039
dne 2040
spec 1662 1 1663
= 856 1494
imp 2043 83
all 2044
imp 2045 83
imp 2046 83
all 2047
imp 2048 83
+ 126 342
= 856 2050
imp 2051 83
all 2052
imp 2053 83
imp 2054 83
all 2055
imp 2056 83
imp 1414 864
imp 2057 2058
spec 1549 1 1550
spec 1548 5 2060
spec 2059 0 2061
= 1558 2050
imp 2063 83
all 2064
imp 2065 83
imp 2066 83
all 2067
imp 2068 83
imp 1414 2069
spec 1617 5 1618
spec 2070 1 2071
mp 864 2072 978
mp 1615 2062 2073
= 342 17
imp 2075 83
all 2076
imp 2077 83
spec 1566 5 1567
imp 868 2078
imp 2078 868
imp 2081 83
imp 2080 2082
spec 373 5 978
mp 2080 978 978
intro 2085
intro 2086
mp 2083 2084 2087
intro 2088
dne 2089
mp 868 2090 978
mp 2078 2079 2091
mp 2049 2074 2092
mp 1565 2042 2093
mp 368 2041 2094
intro 2095
mp 869 978 2096
mp 2081 978 978
intro 2098
intro 2099
mp 2083 2084 2100
intro 2101
dne 2102
spec 1662 5 1663
= 1470 857
imp 2105 83
all 2106
imp 2107 83
imp 2108 83
all 2109
imp 2110 83
imp 864 2111
imp 1477 2112
all 2113
spec 1549 5 1550
spec 2114 1 2115
spec 1547 0 2116
spec 1617 1 1618
spec 1616 5 2118
mp 1615 2119 2073
mp 864 2117 2120
spec 1566 1 1567
mp 369 978 978
intro 2123
intro 2124
mp 372 2035 2125
intro 2126
dne 2127
mp 364 2128 978
mp 368 2122 2129
mp 1565 2121 2130
mp 2049 2104 2131
mp 2078 2103 2132
intro 2133
mp 870 2097 2134
intro 2135
intro 2136
mp 874 978 2137
imp 868 83
+ 51 855
= 2140 857
imp 2141 83
all 2142
imp 2143 83
imp 2144 83
all 2145
imp 2146 83
+ 51 342
= 856 2148
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
= 1407 2148
imp 2156 83
all 2157
imp 2158 83
imp 2159 83
all 2160
imp 2161 83
imp 2147 1414
imp 2162 2163
spec 2114 51 2115
spec 2164 1 2165
spec 1196 1 1251
mp 1127 2167 978
spec 1616 17 2118
+ 481 342
= 1558 2170
imp 2171 83
all 2172
imp 2173 83
imp 2174 83
all 2175
imp 2176 83
imp 1195 2177
= 1 126
imp 289 2179
= 300 481
imp 2181 83
all 2182
imp 2183 83
imp 2184 83
imp 299 2185
imp 2186 83
imp 295 2187
imp 2188 83
imp 2180 2189
imp 2190 83
+ 735 271
= 403 2192
imp 2193 83
all 2194
imp 2195 83
imp 2196 83
all 2197
imp 2198 83
imp 2191 2199
all 2200
spec 556 17 978
spec 2201 330 2202
spec 2178 1 2203
mp 1127 2204 978
mp 2069 2169 2205
subst 2111 1 51 2168 2206
mp 2162 978 2207
intro 2208
gen 2209
mp 1129 1134 2210
intro 2211
dne 2212
mp 2155 2166 2213
= 1558 2148
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
all 2219
imp 2220 83
spec 1616 51 2118
imp 354 83
all 2223
spec 315 1 978
spec 314 330 2225
imp 1127 355
all 2227
imp 2139 2228
imp 2228 2139
imp 2230 83
imp 2229 2231
spec 848 5 978
mp 2229 978 978
intro 2234
intro 2235
mp 2232 2233 2236
intro 2237
dne 2238
imp 1224 868
imp 868 1224
imp 2241 83
imp 2240 2242
mp 2241 978 978
intro 2244
intro 2245
mp 2243 978 2246
intro 2247
dne 2248
mp 868 2249 978
mp 1224 978 2250
intro 2251
mp 2139 2239 2252
spec 2227 1 2253
mp 354 2254 978
imp 1127 2069
+ 481 271
= 403 2257
imp 2258 83
all 2259
imp 2260 83
imp 2261 83
all 2262
imp 2263 83
imp 825 2264
all 2265
spec 556 5 978
spec 2266 330 2267
spec 2256 1 2268
mp 354 2269 978
mp 1615 2119 2270
subst 1414 1 51 2255 2271
mp 2155 978 2272
intro 2273
gen 2274
mp 2224 2226 2275
intro 2276
dne 2277
mp 2221 2222 2278
mp 2147 2214 2279
mp 864 978 2280
intro 2281
= 1407 1494
imp 2283 83
all 2284
imp 2285 83
imp 2286 83
all 2287
imp 2288 83
imp 1517 1414
imp 2289 2290
spec 2114 0 2115
spec 2291 1 2292
mp 2049 2293 2092
spec 1616 0 2118
mp 869 978 978
intro 2296
intro 2297
mp 872 978 2298
intro 2299
dne 2300
mp 868 2301 978
mp 364 2128 2302
mp 368 2122 2303
mp 1565 2295 2304
mp 1517 2294 2305
mp 864 978 2306
intro 2307
mp 2139 2282 2308
intro 2309
dne 2310
intro 2311
mp 875 2138 2312
intro 2313
gen 2314
gen 2315
mp 880 2034 2316
intro 2317
imp 331 355
= 343 51
imp 2320 83
all 2321
imp 2322 83
imp 2323 83
imp 341 2324
imp 2325 83
imp 337 2326
imp 2327 83
imp 2319 2328
imp 2329 83
imp 2330 355
all 2331
imp 854 2332
imp 2332 854
imp 2334 83
imp 2333 2335
spec 848 51 978
mp 2334 978 978
intro 2338
intro 2339
mp 2336 2337 2340
intro 2341
dne 2342
+ 330 1
= 2344 330
imp 2345 83
all 2346
imp 2347 83
= 2140 2148
imp 2349 83
all 2350
imp 2351 83
imp 2352 83
all 2353
imp 2354 83
+ 51 69
+ 51 70
= 2356 2357
imp 2358 83
all 2359
imp 2360 83
imp 2361 83
all 2362
imp 2363 83
= 2344 5
imp 2365 83
all 2366
imp 2367 83
imp 289 355
= 300 51
imp 2370 83
all 2371
imp 2372 83
imp 2373 83
imp 299 2374
imp 2375 83
imp 295 2376
imp 2377 83
imp 2369 2378
imp 2379 83
imp 2380 355
all 2381
imp 2368 2382
imp 2364 2383
= 2356 806
imp 2385 83
all 2386
imp 2387 83
imp 2388 83
all 2389
imp 2390 83
imp 2380 290
all 2392
imp 185 2393
imp 2391 2394
all 2395
spec 831 51 978
spec 2396 51 2397
spec 2384 330 2398
= 1558 857
imp 2400 83
all 2401
imp 2402 83
imp 2403 83
all 2404
imp 2405 83
spec 680 330 978
spec 2406 51 2407
mp 2355 2399 2408
+ 330 0
= 2410 330
spec 2346 0 978
= 2410 1
+ 51 51
= 1 330
= 1 2414
= 2414 1
s 1002
= 2418 192
refl 2418
law 2420
subst 2419 1002 51 1018 2421
addS 51 0
law 2423
subst 2417 2418 330 2422 2424
refl 2414
law 2426
subst 2416 2414 330 2425 2427
refl 330
law 2429
subst 2415 330 2414 2428 2430
+ 2414 0
add0 2414
law 2433
= 2410 1137
refl 2410
law 2436
subst 2435 330 2414 2428 2437
subst 2413 2432 2414 2434 2438
subst 2413 2414 330 2431 2439
mp 2411 2412 2440
intro 2441
mp 2348 2409 2442
mp 2332 2343 2443
mp 854 2318 2444
intro 2445
imp 1127 356
spec 358 5 978
spec 2447 1 2448
mp 354 2449 978
imp 190 2078
imp 2078 190
imp 2452 83
imp 2451 2453
= 342 111
imp 2455 83
all 2456
imp 2457 83
imp 190 2458
imp 2458 190
imp 2460 83
imp 2459 2461
imp 2462 83
imp 1127 2463
= 70 126
imp 2465 83
all 2466
imp 2467 83
imp 190 2468
imp 2468 190
imp 2470 83
imp 2469 2471
imp 2472 83
imp 825 2473
all 2474
spec 803 5 978
spec 2475 330 2476
spec 2464 1 2477
mp 354 2478 978
mp 2451 978 978
intro 2480
intro 2481
mp 2454 2479 2482
intro 2483
dne 2484
mp 190 2485 978
mp 2078 2103 2486
mp 868 978 2487
intro 2488
mp 191 2450 2489
intro 2490
gen 2491
intro 2492
mp 844 978 2493
= 0 51
= 215 51
imp 2496 83
all 2497
imp 2498 83
= 0 1
imp 2500 83
imp 219 2501
spec 188 0 978
spec 2502 51 2503
spec 225 0 978
mp 2499 2504 2505
spec 2227 1 978
mp 354 2507 978
imp 1127 190
all 2509
imp 868 2510
imp 2510 868
imp 2512 83
imp 2511 2513
spec 839 5 978
mp 2511 978 978
intro 2516
intro 2517
mp 2514 2515 2518
intro 2519
dne 2520
mp 868 2521 978
spec 2509 1 2522
mp 354 2523 978
subst 332 1 0 2524 1096
subst 2500 1 51 2508 2525
mp 2495 2506 2526
mp 83 978 2527
intro 2528
gen 2529
mp 2224 2226 2530
intro 2531
dne 2532
intro 2533
intro 2534
mp 845 2494 2535
intro 2536
gen 2537
mp 849 2446 2538
intro 2539
+ 111 69
+ 0 70
= 2541 2542
imp 2543 83
all 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
imp 311 190
all 2550
imp 219 2551
imp 2549 2552
spec 831 1 978
spec 830 0 2554
spec 2553 330 2555
mp 1565 2556 2130
= 2414 330
spec 335 51 978
mp 2558 2559 2431
intro 2560
mp 337 2557 2561
intro 2562
mp 835 978 2563
spec 2509 1 978
mp 354 2565 978
subst 1414 1 0 2566 2271
mp 2049 978 2567
intro 2568
gen 2569
mp 2224 2226 2570
intro 2571
dne 2572
mp 1565 2042 2573
mp 368 2041 2574
intro 2575
mp 836 2564 2576
intro 2577
gen 2578
mp 840 2540 2579
intro 2580
= 502 17
imp 2582 83
all 2583
imp 2584 83
= 168 126
imp 2586 83
all 2587
imp 2588 83
imp 447 103
imp 2589 2590
imp 658 2591
all 2592
spec 648 5 978
spec 2593 1 2594
spec 646 17 2595
+ 481 147
= 2597 546
imp 2598 83
all 2599
imp 2600 83
imp 2601 83
all 2602
imp 2603 83
+ 735 421
= 420 2605
imp 2606 83
all 2607
imp 2608 83
imp 2609 83
all 2610
imp 2611 83
+ 735 419
= 2613 422
imp 2614 83
all 2615
imp 2616 83
imp 2617 83
all 2618
imp 2619 83
imp 2620 429
imp 2612 2621
+ 111 738
= 1741 2623
imp 2624 83
all 2625
imp 2626 83
imp 2627 83
all 2628
imp 2629 83
+ 111 736
+ 17 738
= 2631 2632
imp 2633 83
all 2634
imp 2635 83
imp 2636 83
all 2637
imp 2638 83
= 1741 2632
imp 2640 83
all 2641
imp 2642 83
imp 2643 83
all 2644
imp 2645 83
imp 2639 2646
imp 2630 2647
all 2648
all 2649
spec 670 5 978
spec 2650 1 2651
spec 668 111 2652
spec 2622 17 2653
imp 264 2179
= 272 481
imp 2656 83
all 2657
imp 2658 83
imp 2659 83
imp 249 2660
imp 2661 83
imp 270 2662
imp 2663 83
imp 2655 2664
imp 2665 83
= 430 2605
imp 2667 83
all 2668
imp 2669 83
imp 2670 83
all 2671
imp 2672 83
imp 2666 2673
= 1 481
imp 289 2675
= 300 735
imp 2677 83
all 2678
imp 2679 83
imp 2680 83
imp 299 2681
imp 2682 83
imp 295 2683
imp 2684 83
imp 2676 2685
imp 2686 83
+ 1715 271
= 403 2688
imp 2689 83
all 2690
imp 2691 83
imp 2692 83
all 2693
imp 2694 83
imp 2687 2695
all 2696
spec 556 111 978
spec 2697 5 2698
spec 2674 1 2699
mp 825 2700 978
mp 2264 2654 2701
mp 2604 2702 978
mp 553 2596 2703
mp 822 978 978
intro 2705
intro 2706
mp 824 978 2707
intro 2708
dne 2709
= 215 227
imp 2711 83
all 2712
imp 2713 83
= 215 479
imp 2715 83
all 2716
imp 2717 83
= 480 5
imp 2719 83
all 2720
imp 2721 83
imp 2722 219
imp 2718 2723
imp 107 219
imp 295 2725
all 2726
spec 124 51 978
spec 2727 167 2728
spec 2724 5 2729
= 2 111
imp 2731 83
all 2732
imp 2733 83
imp 96 225
spec 174 0 978
spec 2735 17 2736
spec 96 17 978
mp 2734 2737 2738
mp 2714 2730 2739
mp 2585 2740 978
mp 295 2710 2741
mp 299 978 978
intro 2743
intro 2744
mp 820 2742 2745
intro 2746
dne 2747
mp 299 2704 2748
mp 2585 2749 978
intro 2750
gen 2751
intro 2752
intro 2753
gen 2754
gen 2755
gen 2756
mp 832 2581 2757
intro 2758
+ 126 147
= 2760 404
imp 2761 83
all 2762
imp 2763 83
imp 2764 83
all 2765
imp 2766 83
+ 0 421
= 430 2768
imp 2769 83
all 2770
imp 2771 83
imp 2772 83
all 2773
imp 2774 83
imp 2775 392
spec 417 5 978
spec 2776 17 2777
+ 481 419
= 2779 422
imp 2780 83
all 2781
imp 2782 83
imp 2783 83
all 2784
imp 2785 83
+ 17 570
= 2787 583
imp 2788 83
all 2789
imp 2790 83
imp 2791 83
all 2792
imp 2793 83
imp 658 2794
all 2795
spec 441 5 978
spec 2796 1 2797
spec 439 17 2798
+ 481 421
= 430 2800
imp 2801 83
all 2802
imp 2803 83
imp 2804 83
all 2805
imp 2806 83
imp 283 2807
spec 2201 5 2202
spec 2808 1 2809
mp 311 2810 978
mp 553 2799 2811
subst 2786 1 0 978 2812
mp 2767 2778 2813
intro 2814
mp 796 978 2815
imp 264 190
= 272 0
imp 2818 83
all 2819
imp 2820 83
imp 2821 83
imp 249 2822
imp 2823 83
imp 270 2824
imp 2825 83
imp 2817 2826
imp 2827 83
imp 2828 83
all 2829
imp 788 83
all 2831
imp 2832 83
spec 315 0 978
spec 2833 5 2834
= 111 0
imp 2836 190
= 215 126
imp 2838 83
all 2839
imp 2840 83
+ 421 5
= 2842 0
imp 2843 83
all 2844
imp 2845 83
imp 2846 83
imp 447 2847
imp 2848 83
imp 2841 2849
imp 2850 83
imp 2837 2851
imp 2852 83
imp 2853 190
spec 790 17 978
spec 2854 1 2855
mp 2828 2856 978
= 2779 2768
imp 2858 83
all 2859
imp 2860 83
imp 2861 83
all 2862
imp 2863 83
imp 2864 103
imp 103 2864
imp 2866 83
imp 2865 2867
= 17 126
imp 2836 2869
= 502 126
imp 2871 83
all 2872
imp 2873 83
+ 421 111
= 2875 481
imp 2876 83
all 2877
imp 2878 83
imp 2879 83
imp 2874 2880
imp 2881 83
imp 2841 2882
imp 2883 83
imp 2870 2884
imp 2885 83
+ 735 570
+ 0 573
= 2887 2888
imp 2889 83
all 2890
imp 2891 83
imp 2892 83
all 2893
imp 2894 83
imp 2895 318
imp 318 2895
imp 2897 83
imp 2896 2898
imp 2899 83
imp 2853 2900
imp 2886 2901
= 5 481
imp 699 2903
= 710 735
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
imp 709 2909
imp 2910 83
imp 705 2911
imp 2912 83
imp 2904 2913
imp 2914 83
imp 699 190
= 723 0
imp 2917 83
all 2918
imp 2919 83
imp 2920 83
imp 516 2921
imp 2922 83
imp 705 2923
imp 2924 83
imp 2916 2925
imp 2926 83
+ 1715 736
+ 0 738
= 2928 2929
imp 2930 83
all 2931
imp 2932 83
imp 2933 83
all 2934
imp 2935 83
imp 2936 103
imp 103 2936
imp 2938 83
imp 2937 2939
imp 2940 83
imp 2927 2941
imp 2915 2942
all 2943
= 481 0
= 5 735
imp 2945 2946
= 215 735
imp 2948 83
all 2949
imp 2950 83
= 168 735
imp 2952 83
all 2953
imp 2954 83
+ 738 17
= 2956 1715
imp 2957 83
all 2958
imp 2959 83
imp 2960 83
imp 2955 2961
imp 2962 83
imp 2951 2963
imp 2964 83
imp 2947 2965
imp 2966 83
imp 2945 290
= 7 735
imp 2969 83
all 2970
imp 2971 83
+ 738 5
= 2973 111
imp 2974 83
all 2975
imp 2976 83
imp 2977 83
imp 2972 2978
imp 2979 83
imp 2951 2980
imp 2981 83
imp 2968 2982
imp 2983 83
v n8
+ 2985 1716
+ 126 1718
= 2986 2987
imp 2988 83
all 2989
imp 2990 83
imp 2991 83
all 2992
imp 2993 83
imp 2994 103
imp 103 2994
imp 2996 83
imp 2995 2997
imp 2998 83
imp 2984 2999
imp 2967 3000
all 3001
all 3002
= 735 0
imp 3004 700
= 215 1715
imp 3006 83
all 3007
imp 3008 83
= 168 1715
imp 3010 83
all 3011
imp 3012 83
+ 1718 17
= 3014 126
imp 3015 83
all 3016
imp 3017 83
imp 3018 83
imp 3013 3019
imp 3020 83
imp 3009 3021
imp 3022 83
imp 3005 3023
imp 3024 83
imp 3004 290
= 7 1715
imp 3027 83
all 3028
imp 3029 83
+ 1718 5
= 3031 111
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
imp 3030 3036
imp 3037 83
imp 3009 3038
imp 3039 83
imp 3026 3040
imp 3041 83
* 2985 5
+ 481 3043
* 2985 1
+ 126 3045
= 3044 3046
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
all 3051
imp 3052 83
imp 3053 103
imp 103 3053
imp 3055 83
imp 3054 3056
imp 3057 83
imp 3042 3058
imp 3025 3059
all 3060
all 3061
all 3062
spec 757 17 978
spec 3063 111 3064
spec 3003 0 3065
spec 2944 5 3066
spec 2902 1 3067
mp 771 3068 978
mp 2828 3069 978
mp 2865 978 978
intro 3071
intro 3072
mp 2868 3070 3073
intro 3074
dne 3075
= 271 126
imp 3077 83
all 3078
imp 3079 83
= 421 5
imp 3081 83
all 3082
imp 3083 83
= 2787 2888
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
imp 3084 3091
spec 602 17 978
spec 3092 111 3093
mp 3080 3094 978
mp 2864 3076 3095
subst 318 1 0 2857 3096
mp 289 978 3097
intro 3098
gen 3099
mp 2830 2835 3100
intro 3101
dne 3102
intro 3103
mp 797 2816 3104
intro 3105
intro 3106
gen 3107
gen 3108
gen 3109
mp 804 2759 3110
intro 3111
= 0 0
imp 289 3113
+ 70 0
= 3115 0
imp 3116 83
all 3117
imp 3118 83
imp 3119 83
imp 295 3120
imp 3121 83
imp 295 3122
imp 3123 83
imp 3114 3124
imp 3125 83
= 760 0
imp 3127 83
all 3128
imp 3129 83
imp 3130 83
imp 643 3131
imp 3132 83
imp 270 3133
imp 3134 83
imp 443 3135
imp 3136 83
imp 2828 103
imp 3137 3138
imp 2836 289
+ 421 17
= 3141 0
imp 3142 83
all 3143
imp 3144 83
imp 3145 83
imp 2589 3146
imp 3147 83
imp 2841 3148
imp 3149 83
imp 3140 3150
imp 3151 83
imp 2853 103
imp 3152 3153
all 3154
all 3139
all 3156
spec 776 0 978
spec 3157 5 3158
spec 3155 1 3159
spec 3139 0 3160
mp 788 3161 978
intro 1099
mp 3114 978 3163
mp 295 978 978
* 5 0
+ 3166 0
= 3167 0
spec 3117 0 978
* 17 0
+ 3170 0
= 3171 1
+ 0 0
add0 0
law 3174
= 3171 1137
mul0 5
law 3177
refl 3167
law 3179
subst 3176 3166 0 3178 3180
subst 3172 3173 0 3175 3181
mp 3168 3169 3182
intro 3183
mp 3119 3165 3184
intro 3185
intro 3186
mp 3123 3164 3187
intro 3188
mp 3126 3162 3189
intro 3190
gen 3191
gen 3192
mp 791 3112 3193
intro 3194
imp 264 83
imp 2874 762
imp 3197 83
= 3141 481
imp 3199 83
all 3200
imp 3201 83
imp 3202 83
imp 2589 3203
imp 3204 83
= 111 17
imp 506 3200
imp 3207 83
imp 3206 83
imp 103 3209
= 480 481
imp 3211 83
all 3212
imp 3213 83
+ 419 111
= 3215 481
imp 3216 83
imp 3214 3217
imp 3218 83
+ 482 1
= 3220 735
imp 3221 83
all 3222
imp 3223 83
* 481 17
+ 3225 126
= 3226 735
imp 3227 83
imp 3224 3228
imp 3229 83
+ 570 1
= 3231 735
imp 3232 83
imp 2972 3233
imp 3234 83
= 126 1
imp 3236 83
imp 37 3237
imp 3238 83
imp 3235 3239
imp 3230 3240
s 735
+ 3242 1
= 3243 1715
imp 3244 83
all 3245
imp 3246 83
* 735 111
+ 3248 481
= 3249 1715
imp 3250 83
imp 3247 3251
imp 3252 83
+ 736 1
= 3254 1715
imp 3255 83
imp 3030 3256
imp 3257 83
= 481 1
imp 3259 83
imp 317 3260
imp 3261 83
imp 3258 3262
imp 3253 3263
all 3264
= 502 2985
imp 3266 83
all 3267
imp 3268 83
* 1715 126
+ 3270 17
= 3271 2985
imp 3272 83
imp 3269 3273
imp 3274 83
= 7 2985
imp 3276 83
all 3277
imp 3278 83
+ 1716 1
= 3280 2985
imp 3281 83
imp 3279 3282
imp 3283 83
imp 1229 522
imp 3285 83
imp 3284 3286
imp 3275 3287
all 3288
all 3289
v n9
= 502 3291
imp 3292 83
all 3293
imp 3294 83
* 2985 111
+ 3296 17
= 3297 3291
imp 3298 83
imp 3295 3299
imp 3300 83
= 7 3291
imp 3302 83
all 3303
imp 3304 83
+ 3043 1
= 3306 3291
imp 3307 83
imp 3305 3308
imp 3309 83
imp 3310 524
imp 3301 3311
all 3312
all 3313
all 3314
v n10
= 508 3316
imp 3317 83
imp 506 3318
imp 3319 83
= 517 3316
imp 3321 83
imp 516 3322
imp 3323 83
imp 3324 524
imp 3320 3325
all 3326
all 3327
all 3328
all 3329
spec 531 481 978
spec 3330 126 3331
spec 3315 5 3332
spec 3290 111 3333
spec 3265 1 3334
spec 3241 17 3335
mp 3219 3336 978
mp 3208 3337 978
mp 3206 978 978
intro 3339
intro 3340
mp 3210 3338 3341
intro 3342
dne 3343
intro 3344
mp 506 978 978
mp 3199 3346 978
intro 3347
mp 3208 3345 3348
mp 3206 978 3349
intro 3350
gen 3351
mp 3201 978 3352
intro 3353
dne 3354
intro 3355
mp 3202 978 978
intro 3357
intro 3358
mp 3204 978 3359
intro 3360
dne 3361
mp 3202 3356 3362
intro 3363
mp 2589 978 978
intro 3365
intro 3366
mp 3204 978 3367
intro 3368
dne 3369
mp 2589 3364 3370
intro 3371
imp 2836 1055
imp 2841 3205
imp 3374 83
imp 3373 3375
mp 3374 978 978
intro 3377
intro 3378
mp 3376 978 3379
intro 3380
dne 3381
= 0 111
imp 3383 83
= 2 126
imp 3385 83
all 3386
imp 3387 83
imp 2501 219
imp 96 3389
spec 209 0 978
spec 3390 111 3391
spec 96 111 978
mp 3388 3392 3393
subst 190 0 111 978 1099
mp 2836 978 3395
intro 3396
mp 3384 3394 3397
mp 2841 3382 3398
mp 3205 3372 3399
intro 3400
mp 2874 978 978
mp 761 3402 978
intro 3403
mp 3198 3401 3404
mp 37 978 3405
intro 3406
gen 3407
mp 763 978 3408
intro 3409
dne 3410
intro 3411
mp 764 978 978
intro 3413
intro 3414
mp 766 978 3415
intro 3416
dne 3417
mp 764 3412 3418
intro 3419
mp 643 978 978
intro 3421
intro 3422
mp 766 978 3423
intro 3424
dne 3425
mp 643 3420 3426
intro 3427
mp 768 978 978
intro 3429
intro 3430
mp 770 978 3431
intro 3432
dne 3433
= 0 17
imp 3435 83
spec 3390 17 3391
mp 2734 3437 2738
subst 190 0 17 978 1099
mp 264 978 3439
intro 3440
mp 3436 3438 3441
mp 270 3434 3442
mp 767 3428 3443
mp 103 978 3444
intro 3445
mp 266 978 978
intro 3447
intro 3448
mp 282 978 3449
intro 3450
dne 3451
mp 264 3452 978
subst 332 1 111 3453 1096
mp 759 978 978
intro 3455
intro 3456
mp 770 978 3457
intro 3458
dne 3459
mp 264 3460 978
subst 318 111 1 3454 3461
mp 103 978 3462
intro 3463
mp 3196 3446 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
gen 3470
gen 3471
gen 3472
mp 777 3195 3473
intro 3474
imp 699 83
+ 126 1716
+ 17 1718
= 3477 3478
imp 3479 83
all 3480
imp 3481 83
imp 3482 83
all 3483
imp 3484 83
= 502 735
imp 3486 83
all 3487
imp 3488 83
imp 2972 318
imp 3489 3490
imp 3485 3491
+ 111 3043
+ 17 3045
= 3493 3494
imp 3495 83
all 3496
imp 3497 83
imp 3498 83
all 3499
imp 3500 83
imp 3030 103
imp 3013 3502
imp 3501 3503
all 3504
spec 648 126 978
spec 3505 5 3506
spec 3492 1 3507
= 737 2632
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
all 3513
imp 3514 83
+ 481 738
= 2631 3516
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
all 3521
imp 3522 83
+ 735 1718
= 3477 3524
imp 3525 83
all 3526
imp 3527 83
imp 3528 83
all 3529
imp 3530 83
= 1956 3478
imp 3532 83
all 3533
imp 3534 83
imp 3535 83
all 3536
imp 3537 83
imp 3538 3485
imp 3531 3539
+ 111 3045
= 3044 3541
imp 3542 83
all 3543
imp 3544 83
imp 3545 83
all 3546
imp 3547 83
= 3044 3494
imp 3549 83
all 3550
imp 3551 83
imp 3552 83
all 3553
imp 3554 83
imp 3501 3555
imp 3548 3556
all 3557
* 3291 5
+ 126 3559
* 3291 1
+ 111 3561
= 3560 3562
imp 3563 83
all 3564
imp 3565 83
imp 3566 83
all 3567
imp 3568 83
+ 111 3559
+ 17 3561
= 3570 3571
imp 3572 83
all 3573
imp 3574 83
imp 3575 83
all 3576
imp 3577 83
= 3560 3571
imp 3579 83
all 3580
imp 3581 83
imp 3582 83
all 3583
imp 3584 83
imp 3578 3585
imp 3569 3586
all 3587
all 3588
spec 670 126 978
spec 3589 5 3590
spec 3558 111 3591
spec 3540 1 3592
imp 2945 2179
= 2973 481
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
imp 2972 3599
imp 3600 83
imp 2951 3601
imp 3602 83
imp 3594 3603
imp 3604 83
+ 17 1716
= 3606 3524
imp 3607 83
all 3608
imp 3609 83
imp 3610 83
all 3611
imp 3612 83
imp 3605 3613
spec 2697 126 2698
spec 3614 5 3615
mp 721 3616 978
mp 3523 3593 3617
+ 481 1716
= 3619 3478
imp 3620 83
all 3621
imp 3622 83
imp 3623 83
all 3624
imp 3625 83
imp 3626 3538
imp 1964 3627
+ 1715 3043
= 3629 3541
imp 3630 83
all 3631
imp 3632 83
imp 3633 83
all 3634
imp 3635 83
= 3629 3494
imp 3637 83
all 3638
imp 3639 83
imp 3640 83
all 3641
imp 3642 83
imp 3501 3643
imp 3636 3644
all 3645
spec 3589 111 3590
spec 3646 17 3647
spec 3628 1 3648
mp 746 3649 978
+ 17 736
= 3651 739
imp 3652 83
all 3653
imp 3654 83
imp 3655 83
all 3656
imp 3657 83
+ 111 1716
= 3659 3478
imp 3660 83
all 3661
imp 3662 83
imp 3663 83
all 3664
imp 3665 83
+ 111 1718
= 3606 3667
imp 3668 83
all 3669
imp 3670 83
imp 3671 83
all 3672
imp 3673 83
imp 3666 3674
+ 17 3043
= 3676 3541
imp 3677 83
all 3678
imp 3679 83
imp 3680 83
all 3681
imp 3682 83
imp 3501 3683
all 3684
spec 441 126 978
spec 3685 1 3686
spec 3675 17 3687
imp 2945 265
= 2973 126
imp 3690 83
all 3691
imp 3692 83
imp 3693 83
imp 2972 3694
imp 3695 83
imp 2951 3696
imp 3697 83
imp 3689 3698
imp 3699 83
= 3606 1957
imp 3701 83
all 3702
imp 3703 83
imp 3704 83
all 3705
imp 3706 83
imp 3700 3707
spec 2201 126 2202
spec 3708 1 3709
mp 734 3710 978
mp 3658 3688 3711
mp 2646 3650 3712
mp 3515 3618 3713
mp 2639 3508 3714
mp 718 978 978
intro 3716
intro 3717
mp 720 978 3718
intro 3719
dne 3720
= 0 126
imp 3722 83
= 2 481
imp 3724 83
all 3725
imp 3726 83
spec 3390 126 3391
spec 96 126 978
mp 3727 3728 3729
subst 190 0 126 978 1099
mp 699 978 3731
intro 3732
mp 3723 3730 3733
mp 705 3721 3734
mp 709 978 978
intro 3736
intro 3737
mp 716 3735 3738
intro 3739
dne 3740
mp 709 3715 3741
mp 731 978 978
intro 3743
intro 3744
mp 733 978 3745
intro 3746
dne 3747
mp 705 3748 3734
mp 516 978 978
intro 3750
intro 3751
mp 729 3749 3752
intro 3753
dne 3754
mp 516 3742 3755
mp 103 978 3756
intro 3757
mp 722 978 978
intro 3759
intro 3760
mp 733 978 3761
intro 3762
dne 3763
mp 699 3764 978
subst 332 1 17 3765 1096
+ 481 682
+ 126 48
= 3767 3768
imp 3769 83
all 3770
imp 3771 83
imp 3772 83
all 3773
imp 3774 83
imp 3775 3206
imp 3206 3775
imp 3777 83
imp 3776 3778
+ 735 682
= 3780 684
imp 3781 83
all 3782
imp 3783 83
imp 3784 83
all 3785
imp 3786 83
imp 3787 3236
imp 3236 3787
imp 3789 83
imp 3788 3790
imp 3791 83
spec 697 111 978
spec 3792 17 3793
mp 3776 978 978
intro 3795
intro 3796
mp 3779 3794 3797
intro 3798
dne 3799
+ 735 69
+ 481 70
= 3801 3802
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
all 3807
imp 3808 83
subst 3809 126 0 978 978
mp 3775 3800 3810
subst 3236 17 1 3766 3811
mp 701 978 978
intro 3813
intro 3814
mp 720 978 3815
intro 3816
dne 3817
mp 699 3818 978
subst 318 111 1 3812 3819
mp 103 978 3820
intro 3821
mp 3476 3758 3822
intro 3823
dne 3824
intro 3825
mp 747 978 3826
= 2631 739
imp 3828 83
all 3829
imp 3830 83
imp 3831 83
all 3832
imp 3833 83
= 737 2623
imp 3835 83
all 3836
imp 3837 83
imp 3838 83
all 3839
imp 3840 83
= 1956 2987
imp 3842 83
all 3843
imp 3844 83
imp 3845 83
all 3846
imp 3847 83
imp 3485 3538
imp 3848 3849
spec 3646 5 3647
spec 3850 17 3851
= 3606 2987
imp 3853 83
all 3854
imp 3855 83
imp 3856 83
all 3857
imp 3858 83
imp 3485 3859
spec 3685 5 3686
spec 3860 111 3861
mp 3523 3862 3617
mp 3841 3852 3863
refl 5
law 3865
subst 290 5 1 978 3866
subst 3707 1 5 3867 3711
mp 3834 3864 3868
intro 3869
mp 748 3827 3870
intro 3871
intro 3872
intro 3873
gen 3874
gen 3875
gen 3876
gen 3877
gen 3878
mp 758 3475 3879
intro 3880
* 0 17
+ 126 3882
= 3883 1
= 683 1
add0 17
law 3886
= 683 112
spec 49 1 978
refl 684
law 3890
subst 3888 48 0 3889 3891
subst 3885 1013 17 3887 3892
subst 3884 684 17 3893 978
= 1 3883
+ 111 0
add0 111
law 3897
= 3883 127
spec 49 5 978
refl 683
law 3901
subst 3899 682 0 3900 3902
subst 3884 3896 111 3898 3903
subst 3895 683 111 3904 3902
subst 3236 683 17 3894 3905
mp 3206 978 3906
intro 3907
gen 3908
mp 687 978 3909
intro 3910
dne 3911
mp 37 978 3912
intro 3913
gen 3914
mp 690 978 3915
intro 3916
dne 3917
intro 3918
mp 692 978 3919
+ 126 682
= 3921 684
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
+ 17 682
= 3929 684
imp 3930 83
all 3931
imp 3932 83
imp 3933 83
all 3934
imp 3935 83
spec 680 0 978
spec 3936 5 3937
subst 3928 5 1 978 3938
intro 3939
mp 693 3920 3940
intro 3941
gen 3942
gen 3943
mp 698 3881 3944
intro 3945
+ 5 3170
+ 5 70
= 3947 3948
imp 3949 83
all 3950
imp 3951 83
spec 677 0 978
+ 1 3166
= 3954 3954
spec 3950 0 978
refl 3954
law 3957
mp 3955 3956 3958
intro 3959
mp 3952 3953 3960
intro 3961
gen 3962
gen 3963
mp 681 3946 3964
intro 3965
= 3619 2987
imp 3967 83
all 3968
imp 3969 83
imp 3970 83
all 3971
+ 481 3045
= 3629 3973
imp 3974 83
all 3975
imp 3976 83
imp 3977 83
all 3978
imp 3979 83
+ 2985 3559
+ 735 3561
= 3981 3982
imp 3983 83
all 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
* 2985 132
+ 1715 3990
= 3991 3973
imp 3992 83
all 3993
imp 3994 83
spec 3987 134 978
* 1715 134
+ 735 3997
* 1715 25
+ 126 3999
= 3998 4000
spec 3993 25 978
= 3991 1
+ 1980 1716
* 2985 126
+ 1715 4005
* 2985 17
+ 4006 4007
= 4008 1
* 1715 17
+ 481 4010
+ 4011 1716
+ 735 3296
+ 4013 4007
= 4014 1
+ 3619 4010
+ 735 4007
+ 4017 3296
= 4018 1
+ 2987 4010
+ 3044 3296
= 4021 1
* 1 1715
+ 1822 126
+ 4023 4024
* 2985 134
+ 481 4026
= 1 4027
= 4027 1
+ 4023 1822
+ 126 4030
* 5 2985
* 111 2985
+ 4032 4033
+ 481 4034
= 4035 1
+ 126 1822
+ 4023 4037
+ 481 4033
+ 4032 4039
+ 4032 1
= 4040 4041
spec 1864 1822 1865
refl 4038
law 4044
subst 4042 4037 4024 4043 4045
+ 481 4041
+ 4032 1862
= 4047 4048
+ 735 8
+ 735 1
+ 5 4051
= 4050 4052
all 4053
spec 34 126 978
spec 4054 4023 4055
spec 4049 1822 4056
subst 4036 4038 4025 4046 4057
= 4027 1862
= 4026 1
* 1715 42
* 2985 630
= 4062 1
+ 1718 4010
+ 3043 3296
= 4065 1
+ 4023 4010
+ 4032 3296
= 4068 4041
* 1 2985
= 3045 4070
spec 66 1715 978
spec 4071 17 4072
refl 4067
law 4074
subst 4069 4010 1822 4073 4075
+ 1 3296
= 4065 4077
spec 4071 1 4072
refl 4064
law 4080
subst 4078 1718 4023 4079 4081
subst 4066 4067 4030 4076 4082
* 2985 8
+ 3043 3045
= 4084 4085
* 3291 8
+ 3559 3561
= 4087 4088
all 4089
spec 74 1715 978
spec 4090 1 4091
spec 4086 17 4092
subst 4063 4064 4030 4083 4093
= 4026 3045
= 112 1140
spec 15 17 978
spec 4096 1 4097
refl 3999
law 4099
subst 4095 25 42 4098 4100
subst 4060 4061 4030 4094 4101
refl 4000
law 4103
subst 4059 3999 4030 4102 4104
subst 4029 4031 4025 4058 4105
subst 4028 4000 4025 4106 4104
+ 4023 126
+ 4108 1822
+ 4032 481
+ 4110 4033
= 4111 1
+ 4110 1
= 4113 4048
* 17 3291
+ 4115 5
+ 4116 1
+ 4115 8
= 4117 4118
all 4119
spec 23 4023 978
spec 4120 126 4121
spec 4114 1822 4122
subst 4112 4038 4025 4046 4123
+ 4108 4010
+ 4110 3296
= 4126 4113
refl 4125
law 4128
subst 4127 4010 1822 4073 4129
= 4021 4077
= 3044 1
+ 126 4023
spec 1864 4023 1865
= 3044 1862
refl 2987
law 4136
subst 4135 1718 4023 4079 4137
subst 4132 4133 4108 4134 4138
refl 4020
law 4140
subst 4131 2987 4108 4139 4141
subst 4022 4125 4109 4130 4142
subst 4022 4109 4025 4124 4143
subst 4022 4025 4000 4107 4144
= 4018 4077
refl 4016
law 4147
subst 4146 3619 2987 978 4148
subst 4019 4020 4000 4145 4149
* 5 1715
+ 1822 481
+ 4151 4152
= 1 4018
+ 4151 481
+ 4155 1822
* 17 2985
+ 4157 735
+ 4158 4033
= 4159 1
+ 481 1822
+ 4151 4161
+ 735 4033
+ 4157 4163
+ 4157 1
= 4164 4165
+ 1 735
= 4051 4167
spec 15 481 978
spec 4168 1822 4169
refl 4162
law 4171
subst 4166 4161 4152 4170 4172
+ 4158 1
+ 4157 4051
= 4174 4175
* 111 3291
+ 4177 5
+ 4178 1
+ 4177 8
= 4179 4180
all 4181
spec 23 4151 978
spec 4182 481 4183
spec 4176 1822 4184
subst 4160 4162 4153 4173 4185
+ 4155 4010
+ 4158 3296
= 4188 4174
refl 4187
law 4190
subst 4189 4010 1822 4073 4191
= 4017 1
+ 481 4151
spec 4168 4151 4169
= 4017 4051
spec 4071 5 4072
refl 3619
law 4198
subst 4196 1716 4151 4197 4199
subst 4193 4194 4155 4195 4200
subst 4146 3619 4155 4201 4148
subst 4019 4187 4156 4192 4202
subst 4019 4156 4153 4186 4203
subst 4154 4016 4153 4204 4148
+ 4152 4151
+ 4033 735
+ 4207 4157
= 4208 1
+ 1822 4155
+ 4033 4165
+ 4033 1
+ 4157 4212
= 4211 4213
* 126 3291
+ 4215 8
+ 4215 1
+ 5 4217
= 4216 4218
all 4219
spec 34 1822 978
spec 4220 4151 4221
spec 4214 481 4222
+ 1822 4194
+ 735 4157
+ 4033 4225
= 4226 4212
refl 4224
law 4228
subst 4227 4194 4155 4195 4229
+ 4207 1
+ 4033 4051
= 4231 4232
+ 4215 5
+ 4234 1
= 4235 4216
all 4236
spec 23 1822 978
spec 4237 481 4238
spec 4233 4151 4239
subst 4209 4224 4210 4230 4240
subst 4209 4210 4153 4223 4241
+ 4152 1716
+ 4207 4007
= 4244 4231
refl 4243
law 4246
subst 4245 1716 4151 4197 4247
+ 1 4007
= 4014 4249
= 4013 1
= 4013 4051
refl 4011
law 4253
subst 4252 4010 1822 4073 4254
subst 4251 4161 4152 4170 4255
refl 4012
law 4257
subst 4250 4011 4152 4256 4258
subst 4015 4243 4206 4248 4259
subst 4015 4206 4153 4242 4260
subst 4015 4153 4016 4205 4261
subst 4015 4016 4000 4150 4262
= 4008 4249
refl 4004
law 4265
subst 4264 1980 4011 978 4266
subst 4009 4012 4000 4263 4267
+ 1873 735
+ 4151 4269
= 1 4008
+ 4269 4151
* 126 2985
+ 4273 1715
+ 4274 4157
= 4275 1
+ 4151 735
+ 1873 4277
+ 4273 4165
+ 4273 1
+ 4157 4280
= 4279 4281
* 481 3291
+ 4283 8
+ 4283 1
+ 5 4285
= 4284 4286
all 4287
spec 34 1873 978
spec 4288 4151 4289
spec 4282 735 4290
+ 735 4151
+ 1873 4292
+ 1715 4157
+ 4273 4294
= 4295 4280
+ 1715 1
+ 1 1715
= 4297 4298
spec 15 735 978
spec 4299 4151 4300
refl 4293
law 4302
subst 4296 4292 4277 4301 4303
+ 4274 1
+ 4273 4297
= 4305 4306
+ 4283 5
+ 4308 1
= 4309 4284
all 4310
spec 23 1873 978
spec 4311 735 4312
spec 4307 4151 4313
subst 4276 4293 4278 4304 4314
subst 4276 4278 4270 4291 4315
+ 4269 1716
+ 4274 4007
= 4318 4305
refl 4317
law 4320
subst 4319 1716 4151 4197 4321
= 4006 1
+ 735 1873
spec 4299 1873 4300
= 4006 4297
spec 4071 111 4072
refl 1980
law 4328
subst 4326 1979 1873 4327 4329
subst 4323 4324 4269 4325 4330
subst 4264 1980 4269 4331 4266
subst 4009 4317 4272 4322 4332
subst 4009 4272 4270 4316 4333
subst 4271 4004 4270 4334 4266
+ 4151 1873
+ 735 4336
+ 4157 4273
+ 1715 4338
= 4339 1
+ 4151 4324
+ 1715 4273
+ 4157 4342
= 4343 4165
refl 4341
law 4345
subst 4344 4324 4269 4325 4346
+ 1715 4165
+ 4157 4297
= 4348 4349
+ 2985 8
+ 2985 1
+ 5 4352
= 4351 4353
all 4354
spec 34 735 978
spec 4355 4151 4356
spec 4350 1873 4357
subst 4340 4341 4270 4347 4358
= 3991 4297
= 3990 1
* 1715 630
* 2985 569
= 4363 1
+ 1716 1979
+ 4007 4005
= 4366 1
+ 4151 1979
+ 4157 4005
= 4369 4165
refl 4368
law 4371
subst 4370 1979 1873 4327 4372
+ 1 4005
= 4366 4374
refl 4365
law 4376
subst 4375 1716 4151 4197 4377
subst 4367 4368 4336 4373 4378
* 2985 25
+ 4007 3045
= 4380 4381
spec 4090 5 4091
spec 4382 111 4383
subst 4364 4365 4336 4379 4384
= 3990 3045
spec 1773 5 1774
refl 3997
law 4388
subst 4386 134 630 4387 4389
subst 4361 4362 4336 4385 4390
refl 3998
law 4392
subst 4360 3997 4336 4391 4393
subst 4003 4337 4270 4359 4394
subst 4003 4270 4004 4335 4395
subst 4003 4004 4000 4268 4396
mp 4001 4002 4397
intro 4398
mp 3995 3996 4399
intro 4400
mp 3989 978 4401
intro 4402
gen 4403
mp 3969 978 4404
intro 4405
dne 4406
mp 3980 978 4407
intro 4408
gen 4409
mp 3972 978 4410
intro 4411
dne 4412
mp 3848 978 4413
intro 4414
gen 4415
mp 586 978 4416
intro 4417
dne 4418
mp 3841 978 4419
intro 4420
gen 4421
mp 589 978 4422
intro 4423
dne 4424
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
gen 4430
mp 671 3966 4431
intro 4432
= 8 111
imp 4434 83
all 4435
imp 4436 83
imp 4437 318
imp 120 4438
spec 213 5 978
spec 4439 1 4440
+ 5 126
= 502 4442
imp 4443 83
all 4444
imp 4445 83
imp 4446 120
imp 665 4447
+ 5 481
= 168 4449
imp 4450 83
all 4451
imp 4452 83
imp 4453 107
imp 2639 4454
all 4455
spec 638 17 978
spec 4456 5 4457
spec 4448 1 4458
mp 429 4459 978
= 112 630
imp 4461 83
all 4462
imp 4463 83
= 127 5
imp 4465 83
all 4466
imp 4467 83
= 502 5
imp 4469 83
all 4470
imp 4471 83
imp 4468 4472
imp 2874 4473
= 480 17
imp 4475 83
all 4476
imp 4477 83
imp 107 2722
imp 4478 4479
all 4480
spec 124 6 978
spec 4481 17 4482
spec 4474 42 4483
mp 643 4484 978
= 25 42
spec 4462 1 978
mp 4486 4487 4098
intro 4488
mp 4464 4485 4489
mp 634 4460 4490
mp 107 4441 4491
= 7 572
imp 4493 83
all 4494
imp 4495 83
= 168 4442
imp 4497 83
all 4498
imp 4499 83
imp 4500 107
imp 658 4501
spec 4456 1 4457
spec 4502 5 4503
+ 126 573
= 2787 4505
imp 4506 83
all 4507
imp 4508 83
imp 4509 83
all 4510
imp 4511 83
imp 665 4512
= 3651 2623
imp 4514 83
all 4515
imp 4516 83
imp 4517 83
all 4518
imp 4519 83
imp 2639 4520
all 4521
spec 441 17 978
spec 4522 5 4523
spec 4513 1 4524
mp 429 4525 978
mp 438 4504 4526
= 112 572
imp 4528 83
all 4529
imp 4530 83
imp 4468 185
imp 2589 4532
imp 107 4472
imp 2585 4534
all 4535
spec 124 192 978
spec 4536 17 4537
spec 4533 1149 4538
mp 249 4539 978
= 18 1149
spec 4529 5 978
spec 4096 5 4097
mp 4541 4542 4543
intro 4544
mp 4531 4540 4545
mp 4496 4527 4546
mp 203 4492 4547
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
mp 649 4433 4554
intro 4555
= 168 17
imp 4557 83
all 4558
imp 4559 83
spec 180 5 978
+ 630 1
= 4562 17
imp 4563 83
all 4564
imp 4565 83
= 502 569
imp 4567 83
all 4568
imp 4569 83
+ 569 1
= 4571 5
imp 4572 83
all 4573
imp 4574 83
imp 4575 4472
imp 4570 4576
spec 4481 42 4482
spec 4577 5 4578
mp 634 4579 978
imp 185 4575
imp 658 4581
+ 17 481
+ 4583 1
= 4584 5
imp 4585 83
all 4586
imp 4587 83
imp 185 4588
imp 2639 4589
all 4590
spec 628 17 978
spec 4591 1 4592
spec 4582 5 4593
mp 438 4594 4526
imp 120 83
imp 4596 249
spec 477 5 978
spec 4597 1 4598
mp 199 4599 978
mp 299 4595 4600
mp 4566 4580 4601
mp 4560 4561 4602
intro 4603
dne 4604
intro 4605
intro 4606
gen 4607
gen 4608
gen 4609
mp 639 4556 4610
intro 4611
= 25 167
imp 4613 83
all 4614
imp 4615 83
= 112 227
imp 4617 83
all 4618
imp 4619 83
imp 4472 120
imp 4620 4621
= 127 17
imp 4623 83
all 4624
imp 4625 83
imp 107 4468
imp 4626 4627
all 4628
spec 124 5 978
spec 4629 6 4630
spec 4622 1 4631
spec 101 5 978
mp 4616 4632 4633
mp 185 4634 978
= 1779 17
imp 4636 83
all 4637
imp 4638 83
= 158 17
imp 4640 83
all 4641
imp 4642 83
= 1779 134
imp 4644 83
all 4645
imp 4646 83
+ 126 481
+ 4648 1
= 4649 132
imp 4650 83
all 4651
imp 4652 83
= 133 5
imp 4654 83
all 4655
imp 4656 83
= 4649 5
imp 4658 83
all 4659
imp 4660 83
imp 4657 4661
imp 4653 4662
+ 481 735
+ 4664 1
= 4665 17
imp 4666 83
all 4667
imp 4668 83
= 4665 5
imp 4670 83
all 4671
imp 4672 83
imp 107 4673
imp 4669 4674
all 4675
spec 124 572 978
spec 4676 25 4677
spec 4663 5 4678
= 112 111
imp 4680 83
all 4681
imp 4682 83
= 127 126
imp 4684 83
all 4685
imp 4686 83
= 1862 5
imp 4688 83
all 4689
imp 4690 83
= 4649 1782
imp 4692 83
all 4693
imp 4694 83
imp 4691 4695
imp 4687 4696
= 1862 481
imp 4698 83
all 4699
imp 4700 83
+ 1461 1
+ 481 5
= 4702 4703
imp 4704 83
all 4705
imp 4706 83
imp 107 4707
imp 4701 4708
all 4709
= 4051 111
imp 4711 83
all 4712
imp 4713 83
+ 735 17
+ 4715 1
= 4716 134
imp 4717 83
all 4718
imp 4719 83
imp 107 4720
imp 4714 4721
all 4722
all 4723
spec 143 17 978
spec 4724 17 4725
spec 4710 111 4726
spec 4697 1 4727
spec 91 17 978
mp 4683 4728 4729
= 573 5
imp 4731 83
all 4732
imp 4733 83
imp 191 4691
imp 4734 4735
spec 567 111 978
spec 4736 1 4737
+ 132 573
= 582 4739
imp 4740 83
all 4741
imp 4742 83
imp 4743 83
all 4744
imp 4745 83
imp 4746 3084
imp 3084 4746
imp 4748 83
imp 4747 4749
+ 1461 738
= 737 4751
imp 4752 83
all 4753
imp 4754 83
imp 4755 83
all 4756
imp 4757 83
imp 4758 4734
imp 4734 4758
imp 4760 83
imp 4759 4761
imp 4762 83
+ 319 1718
= 3659 4764
imp 4765 83
all 4766
imp 4767 83
imp 4768 83
all 4769
imp 4770 83
= 738 5
imp 4772 83
all 4773
imp 4774 83
imp 4771 4775
imp 4775 4771
imp 4777 83
imp 4776 4778
imp 4779 83
all 4780
spec 618 111 978
spec 4781 17 4782
spec 4763 1 4783
mp 4747 978 978
intro 4785
intro 4786
mp 4750 4784 4787
intro 4788
dne 4789
= 1 134
refl 25
law 4792
subst 4791 25 5 978 4793
subst 3515 5 25 4794 978
mp 4746 4790 4795
mp 3084 4738 4796
mp 191 4797 978
mp 4468 4730 4798
mp 4647 4679 4799
= 134 1
imp 4801 4657
spec 109 25 978
spec 4802 5 4803
mp 104 4804 978
mp 4643 4800 4805
intro 4806
= 111 1
imp 4808 83
imp 2722 4809
spec 188 17 978
spec 4810 5 4811
mp 2585 4812 978
= 3896 1
= 3896 112
subst 332 1 0 978 1096
refl 1013
law 4817
subst 4815 0 1 4816 4818
subst 4814 25 5 978 4819
= 1 3896
subst 4821 1013 17 3887 4818
subst 4808 1013 5 4820 4822
mp 37 4813 4823
intro 4824
mp 191 4807 4825
mp 4639 978 4826
intro 4827
gen 4828
mp 106 4635 4829
intro 4830
dne 4831
intro 4832
intro 4833
gen 4834
gen 4835
gen 4836
mp 629 4612 4837
intro 4838
imp 3091 3084
spec 417 17 978
spec 4840 1 4841
+ 319 419
+ 3896 421
= 4843 4844
imp 4845 83
all 4846
imp 4847 83
imp 4848 83
all 4849
imp 4850 83
+ 572 570
+ 1013 573
= 4852 4853
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
all 4858
imp 4859 83
= 650 2888
imp 4861 83
all 4862
imp 4863 83
imp 4864 83
all 4865
imp 4866 83
imp 4860 4867
+ 569 736
+ 572 738
= 4869 4870
imp 4871 83
all 4872
imp 4873 83
imp 4874 83
all 4875
imp 4876 83
imp 4877 2630
all 4878
+ 569 1716
+ 572 1718
= 4880 4881
imp 4882 83
all 4883
imp 4884 83
imp 4885 83
all 4886
imp 4887 83
= 3477 3667
imp 4889 83
all 4890
imp 4891 83
imp 4892 83
all 4893
imp 4894 83
imp 4888 4895
all 4896
all 4897
spec 594 17 978
spec 4898 1 4899
spec 4879 0 4900
spec 4868 5 4901
+ 1502 570
= 4903 651
imp 4904 83
all 4905
imp 4906 83
imp 4907 83
all 4908
imp 4909 83
= 1 1013
add0 5
law 4912
refl 1001
law 4914
subst 4911 1001 5 4913 4915
spec 4513 8 4524
mp 611 4917 978
subst 4512 8 8 1102 4918
subst 4910 5 1001 4916 4919
mp 4851 4902 4920
mp 2775 4842 4921
intro 4922
mp 612 978 4923
= 4843 431
imp 4925 83
all 4926
imp 4927 83
imp 4928 83
all 4929
imp 4930 83
+ 1502 573
= 2787 4932
imp 4933 83
all 4934
imp 4935 83
imp 4936 83
all 4937
imp 4938 83
imp 4910 4939
spec 4522 8 4523
spec 4940 5 4941
+ 126 0
+ 4943 573
= 2787 4944
imp 4945 83
all 4946
imp 4947 83
imp 4948 83
all 4949
imp 4950 83
imp 4867 4860
imp 2630 4877
all 4953
imp 4895 4888
all 4955
all 4956
spec 599 17 978
spec 4957 1 4958
spec 4954 0 4959
spec 4952 5 4960
spec 3092 1 3093
mp 392 4962 978
mp 2775 4961 4963
subst 4951 8 8 1102 4964
subst 4910 1001 5 4913 4965
mp 4931 4942 4966
intro 4967
mp 613 4924 4968
intro 4969
gen 4970
gen 4971
gen 4972
mp 619 4839 4973
intro 4974
= 420 2768
imp 4976 83
all 4977
imp 4978 83
imp 4979 83
all 4980
imp 4981 83
* 111 0
+ 17 4983
= 4984 404
imp 4985 83
all 4986
imp 4987 83
spec 4980 0 978
= 3947 2542
spec 4986 1 978
= 4984 1
= 147 1
* 1 17
+ 0 147
= 1 4995
= 4995 1
+ 0 4994
spec 3 4994 978
= 4995 2
* 1 111
= 271 5001
spec 66 17 978
spec 5002 1 5003
refl 2542
law 5005
subst 5000 70 4994 5004 5006
subst 4997 4998 4994 4999 5007
subst 4996 2542 4994 5008 5006
subst 4993 4994 2542 5009 5004
= 1 147
refl 70
law 5012
subst 5011 70 5 978 5013
subst 318 70 2542 5010 5014
= 4984 25
mul0 17
law 5017
refl 3947
law 5019
subst 5016 3170 0 5018 5020
subst 4992 1001 5 4913 5021
subst 4992 5 2542 5015 5022
mp 4990 4991 5023
intro 5024
mp 4988 4989 5025
intro 5026
mp 4982 978 5027
intro 5028
gen 5029
mp 414 978 5030
intro 5031
dne 5032
intro 5033
gen 5034
gen 5035
mp 603 4975 5036
intro 5037
+ 1896 736
+ 1750 738
= 5039 5040
imp 5041 83
all 5042
imp 5043 83
imp 5044 83
all 5045
imp 5046 83
+ 126 735
+ 5048 1716
+ 4648 1718
= 5049 5050
imp 5051 83
all 5052
imp 5053 83
imp 5054 83
all 5055
imp 5056 83
= 1919 5040
imp 5058 83
all 5059
imp 5060 83
spec 5055 5 978
spec 5059 1 978
= 1919 1
= 1 1791
= 1791 1
subst 5066 1749 1745 1790 1799
subst 5065 574 1745 5067 1798
subst 1993 1745 574 5068 1998
subst 2004 582 583 978 2006
subst 1990 1972 574 5069 5070
= 1 1989
subst 5072 1971 1850 2008 2006
subst 5064 1895 1850 1918 1923
subst 5064 1850 1971 5073 5074
subst 5064 1971 574 5071 5075
mp 575 5063 5076
intro 5077
mp 5061 5062 5078
intro 5079
mp 5057 978 5080
intro 5081
gen 5082
mp 586 978 5083
intro 5084
dne 5085
mp 5047 978 5086
intro 5087
gen 5088
mp 589 978 5089
intro 5090
dne 5091
intro 5092
gen 5093
gen 5094
gen 5095
gen 5096
mp 600 5038 5097
intro 5098
subst 5066 1745 1972 1999 5067
subst 5064 574 1972 5100 978
= 1 1919
subst 5102 571 1850 5074 1922
subst 1990 1850 571 5103 2008
subst 1990 571 1972 5101 5104
mp 1973 1988 5105
mp 584 1970 5106
intro 5107
mp 1968 1969 5108
intro 5109
mp 1964 978 5110
intro 5111
gen 5112
mp 577 978 5113
intro 5114
dne 5115
mp 746 978 5116
intro 5117
gen 5118
mp 580 978 5119
intro 5120
dne 5121
intro 5122
gen 5123
gen 5124
gen 5125
gen 5126
mp 595 5099 5127
intro 5128
+ 147 1
= 5130 17
imp 5131 83
all 5132
imp 5133 83
= 112 147
imp 5135 83
all 5136
imp 5137 83
= 127 145
imp 5139 83
all 5140
imp 5141 83
= 146 5
imp 5143 83
all 5144
imp 5145 83
imp 5146 4468
imp 5142 5147
= 1862 17
imp 5149 83
all 5150
imp 5151 83
imp 107 4691
imp 5152 5153
all 5154
spec 124 17 978
spec 5155 70 5156
spec 5148 5 5157
= 127 419
imp 5159 83
all 5160
imp 5161 83
imp 219 5162
spec 563 17 978
spec 5163 1 5164
spec 3390 1 3391
spec 96 1 978
mp 96 5166 5167
subst 190 0 1 978 1099
mp 190 978 5169
intro 5170
mp 2501 5168 5171
mp 219 5165 5172
mp 5138 5158 5173
imp 4993 5146
spec 109 70 978
spec 5175 5 5176
mp 412 5177 978
mp 5134 5174 5178
intro 5179
= 147 271
subst 5181 1 0 978 5013
subst 4993 3170 0 5018 5182
subst 318 70 0 5183 5014
mp 289 978 5184
intro 5185
mp 191 5180 5186
mp 116 978 5187
intro 5188
gen 5189
mp 414 978 5190
intro 5191
dne 5192
intro 5193
intro 5194
gen 5195
gen 5196
mp 568 5129 5197
intro 5198
* 17 51
+ 5200 1
= 5201 69
imp 5202 83
all 5203
imp 5204 83
= 25 5200
imp 5206 83
all 5207
imp 5208 83
* 111 51
= 112 5210
imp 5211 83
all 5212
imp 5213 83
+ 5210 1
= 5215 5
imp 5216 83
all 5217
imp 5218 83
imp 5219 120
imp 5214 5220
* 5 51
spec 4629 5222 4630
spec 5221 59 5223
= 5 5222
imp 318 120
spec 109 5 978
spec 5226 5222 5227
= 1 5200
spec 53 5 978
refl 5222
law 5231
subst 5229 5222 5 5230 5232
mp 5225 5228 5233
mp 5209 5224 5234
= 25 17
imp 5236 83
all 5237
imp 5238 83
= 5215 147
imp 5240 83
all 5241
imp 5242 83
imp 219 5243
imp 4683 5244
= 146 419
imp 5246 83
all 5247
imp 5248 83
imp 107 5249
imp 4687 5250
all 5251
= 1862 111
imp 5253 83
all 5254
imp 5255 83
+ 3225 1
= 5257 147
imp 5258 83
all 5259
imp 5260 83
imp 107 5261
imp 5256 5262
all 5263
all 5264
spec 156 5 978
spec 5265 5 5266
spec 5252 51 5267
spec 5245 1 5268
spec 91 5 978
mp 5239 5269 5270
mp 219 5271 978
mp 5205 5235 5272
intro 5273
gen 5274
gen 5275
mp 564 5199 5276
intro 5277
= 5130 126
imp 5279 83
imp 447 5280
imp 5281 83
imp 5282 83
all 5283
imp 5284 83
imp 270 5285
imp 5286 83
imp 2817 5287
imp 5288 83
imp 5289 83
all 5290
= 250 481
imp 5292 83
imp 249 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
imp 295 5298
imp 5299 83
imp 466 5300
imp 5301 83
imp 5302 83
all 5303
imp 5304 83
spec 474 17 978
spec 5305 5 5306
= 420 2800
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
spec 5312 1 978
+ 111 3170
= 3948 5316
spec 548 0 978
= 403 1
+ 147 17
= 5320 1
+ 126 4983
= 1 5322
= 5322 1
= 5322 127
refl 5316
law 5326
subst 5325 3170 0 5018 5327
subst 5324 3896 111 3898 5328
subst 5323 5316 111 5329 5327
= 146 481
imp 5331 83
imp 516 5332
imp 5333 83
imp 5334 83
all 5335
imp 5336 83
imp 2841 5337
imp 5338 83
imp 3140 5339
imp 5340 83
imp 2836 2179
= 2842 481
imp 5343 83
all 5344
imp 5345 83
imp 5346 83
imp 447 5347
imp 5348 83
imp 2841 5349
imp 5350 83
imp 5342 5351
imp 5352 83
imp 5353 5279
imp 5341 5354
imp 699 289
= 5257 735
imp 5357 83
imp 2972 5358
imp 5359 83
imp 5360 83
all 5361
imp 5362 83
imp 705 5363
imp 5364 83
imp 5356 5365
imp 5366 83
imp 699 2675
= 723 735
imp 5369 83
all 5370
imp 5371 83
imp 5372 83
imp 516 5373
imp 5374 83
imp 705 5375
imp 5376 83
imp 5368 5377
imp 5378 83
imp 5379 518
imp 5367 5380
all 5381
= 449 1715
imp 5383 83
imp 447 5384
imp 5385 83
imp 5386 83
all 5387
imp 5388 83
imp 270 5389
imp 5390 83
imp 443 5391
imp 5392 83
= 1 735
imp 264 5394
= 272 1715
imp 5396 83
all 5397
imp 5398 83
imp 5399 83
imp 249 5400
imp 5401 83
imp 270 5402
imp 5403 83
imp 5395 5404
imp 5405 83
= 250 735
imp 5406 5407
imp 5393 5408
all 5409
all 5410
spec 544 111 978
spec 5411 17 5412
spec 5382 1 5413
spec 5355 5 5414
mp 5289 5415 978
mp 771 5416 978
subst 5321 111 5316 5330 5417
+ 4994 5
= 1 5320
= 5320 42
refl 300
law 5422
subst 5421 70 4994 5004 5423
subst 5420 300 5419 5424 5423
+ 5 4994
spec 15 5 978
spec 4486 4994 5427
= 403 25
refl 3948
law 5430
subst 5429 70 4994 5004 5431
subst 5319 5426 5419 5428 5432
subst 5319 5419 300 5425 5433
subst 5319 300 5316 5418 5434
mp 5317 5318 5435
intro 5436
mp 550 5315 5437
intro 5438
mp 5314 978 5439
intro 5440
gen 5441
mp 5291 5307 5442
intro 5443
dne 5444
intro 5445
gen 5446
gen 5447
gen 5448
mp 557 5278 5449
intro 5450
imp 2836 264
+ 507 1
= 5453 481
imp 5454 83
imp 516 5455
imp 5456 83
imp 5457 83
all 5458
imp 5459 83
imp 2841 5460
imp 5461 83
imp 5452 5462
imp 5463 83
imp 5353 453
imp 5464 5465
imp 2841 5466
imp 5379 521
imp 5367 5468
imp 705 5469
all 5470
imp 5407 83
imp 249 5472
imp 5473 83
imp 5406 5474
imp 5393 5475
imp 270 5476
all 5477
all 5478
spec 538 111 978
spec 5479 17 5480
spec 5471 5 5481
spec 5467 1 5482
mp 270 5483 3442
mp 460 5484 978
mp 283 5485 978
mp 251 978 978
intro 5487
intro 5488
mp 253 5486 5489
intro 5490
dne 5491
mp 251 978 5492
intro 5493
+ 448 5
= 5495 1
spec 3 1 978
= 5495 13
= 448 1
= 448 4994
refl 69
law 5501
subst 5500 17 0 978 5502
subst 5499 682 0 3900 5503
refl 250
law 5505
subst 5498 69 0 5504 5506
subst 5496 2 1 5497 5507
subst 5496 1 111 3453 5508
mp 251 978 5509
intro 5510
mp 3196 5494 5511
intro 5512
dne 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
mp 545 5451 5520
intro 5521
mp 457 978 978
intro 5523
intro 5524
mp 459 978 5525
intro 5526
dne 5527
mp 270 5528 978
= 5495 126
imp 5530 83
imp 2589 5531
imp 5532 83
* 481 126
+ 5534 1
= 5535 735
imp 5536 83
imp 2972 5537
imp 5538 83
imp 922 83
imp 4808 5540
+ 507 5
= 5542 481
imp 5543 83
imp 709 5544
imp 5545 83
+ 5534 17
= 5547 735
imp 5548 83
imp 3489 5549
imp 5550 83
imp 3235 3286
imp 5551 5552
= 480 1715
imp 5554 83
all 5555
imp 5556 83
* 735 481
+ 5558 111
= 5559 1715
imp 5560 83
imp 5557 5561
imp 5562 83
= 481 5
imp 5564 4809
imp 5565 83
imp 3258 5566
imp 5563 5567
all 5568
* 1715 735
+ 5570 17
= 5571 2985
imp 5572 83
imp 3269 5573
imp 5574 83
= 735 5
imp 5576 522
imp 5577 83
imp 3284 5578
imp 5575 5579
all 5580
all 5581
spec 3315 111 3332
spec 5582 5 5583
spec 5569 1 5584
spec 5553 17 5585
mp 5546 5586 978
mp 3208 5587 978
mp 922 978 978
intro 5589
intro 5590
mp 5541 5588 5591
intro 5592
dne 5593
subst 5539 5 17 5594 978
intro 5595
mp 3208 5596 3348
mp 512 978 5597
intro 5598
gen 5599
mp 3201 978 5600
intro 5601
dne 5602
intro 5603
mp 3202 5604 3362
intro 5605
mp 2589 5606 3370
intro 5607
mp 2841 3382 978
mp 3205 5608 5609
intro 5610
mp 450 978 978
intro 5612
intro 5613
mp 452 978 5614
intro 5615
dne 5616
mp 450 5611 5617
intro 5618
mp 447 978 978
intro 5620
intro 5621
mp 452 978 5622
intro 5623
dne 5624
mp 447 5619 5625
intro 5626
mp 453 5627 978
mp 5533 978 5628
intro 5629
gen 5630
mp 455 5529 5631
intro 5632
dne 5633
intro 5634
intro 5635
intro 5636
gen 5637
gen 5638
gen 5639
gen 5640
mp 539 5522 5641
intro 5642
= 481 192
imp 5644 83
all 5645
spec 220 126 978
spec 2724 126 2729
mp 2714 5648 2739
intro 3346
intro 5650
mp 511 978 5651
intro 5652
dne 5653
mp 506 5649 5654
mp 705 5647 5655
= 126 17
imp 317 83
imp 5657 5658
imp 5659 83
= 480 6
imp 5661 83
all 5662
imp 5663 83
* 192 126
+ 5665 111
= 5666 735
imp 5667 83
imp 5664 5668
imp 5669 83
* 192 17
+ 5671 5
= 5672 735
imp 5673 83
imp 172 5674
imp 5675 83
= 112 481
imp 5677 83
all 5678
imp 5679 83
= 4051 5
imp 5681 83
all 5682
imp 5683 83
= 8 735
imp 5685 83
all 5686
imp 5687 83
imp 5688 3259
imp 5684 5689
spec 213 126 978
spec 5690 17 5691
= 502 167
imp 5693 83
all 5694
imp 5695 83
* 6 111
+ 5697 17
= 5698 1715
+ 58 126
= 5700 1715
= 8 126
imp 5702 83
all 5703
imp 5704 83
imp 5701 5705
imp 5699 5706
imp 5696 5707
= 480 227
imp 5709 83
all 5710
imp 5711 83
* 167 5
+ 5713 111
= 5714 2985
* 167 1
+ 5716 481
= 5717 2985
imp 5718 203
imp 5715 5719
imp 5712 5720
all 5721
= 3220 479
imp 5723 83
all 5724
imp 5725 83
* 227 5
+ 5727 126
= 5728 3291
+ 232 17
= 5730 3291
imp 5731 203
imp 5729 5732
imp 5726 5733
all 5734
all 5735
= 488 3316
= 491 3316
imp 5738 203
imp 5737 5739
imp 486 5740
all 5741
all 5742
all 5743
v n11
= 488 5745
= 491 5745
imp 5747 203
imp 5746 5748
imp 486 5749
all 5750
all 5751
all 5752
all 5753
spec 500 735 978
spec 5754 1 5755
spec 5744 5 5756
spec 5736 111 5757
spec 5722 17 5758
spec 5708 126 5759
mp 172 5760 978
mp 5673 5761 978
mp 5667 5762 978
mp 5256 5692 5763
= 3220 167
imp 5765 83
all 5766
imp 5767 83
* 6 481
+ 5769 126
= 5770 1715
+ 58 17
= 5772 1715
imp 5773 5688
imp 5771 5774
imp 5768 5775
= 3243 227
imp 5777 83
all 5778
imp 5779 83
+ 5713 481
= 5781 2985
+ 5716 111
= 5783 2985
imp 5784 203
imp 5782 5785
imp 5780 5786
all 5787
s 1715
+ 5789 1
= 5790 479
imp 5791 83
all 5792
imp 5793 83
+ 5727 735
= 5795 3291
imp 5796 5732
imp 5794 5797
all 5798
all 5799
spec 5744 111 5756
spec 5800 5 5801
spec 5788 126 5802
spec 5776 17 5803
mp 5664 5804 978
mp 5667 5805 978
mp 5673 5806 978
mp 5680 5764 5807
mp 5657 978 5808
+ 5665 5
= 5666 5810
= 1772 42
imp 5812 5657
= 1863 13
imp 5814 5564
all 5815
spec 46 111 978
spec 5816 5 5817
spec 5813 5665 5818
= 5770 1
= 1715 1
= 5698 5772
refl 126
law 5823
subst 2675 126 17 5808 5824
refl 5672
law 5826
subst 5822 17 126 5825 5827
= 1 5698
subst 5829 5672 735 978 5827
subst 5821 5672 5810 5828 5830
subst 5820 735 5810 5831 978
mp 5811 5819 5832
mp 317 5809 5833
intro 5834
intro 5835
mp 5673 978 978
intro 5837
intro 5838
mp 5675 978 5839
intro 5840
dne 5841
mp 5673 5836 5842
intro 5843
mp 172 978 978
intro 5845
intro 5846
mp 5675 978 5847
intro 5848
dne 5849
mp 172 5844 5850
intro 5851
+ 5001 17
= 5853 1715
imp 5854 83
imp 4472 5855
imp 5856 83
subst 5857 481 192 978 978
mp 5676 5852 5858
intro 5859
mp 5667 978 978
intro 5861
intro 5862
mp 5669 978 5863
intro 5864
dne 5865
mp 5667 5860 5866
intro 5867
mp 5664 978 978
intro 5869
intro 5870
mp 5669 978 5871
intro 5872
dne 5873
mp 5664 5868 5874
intro 5875
= 3220 5
imp 5877 83
all 5878
imp 5879 83
+ 1744 126
= 5881 1715
imp 5882 83
imp 5880 5883
imp 5884 83
subst 5885 481 192 978 978
mp 5670 5876 5886
mp 5660 978 5887
intro 5888
gen 5889
mp 5646 5656 5890
intro 5891
dne 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
gen 5898
gen 5899
gen 5900
mp 532 5643 5901
intro 5902
* 482 17
+ 5904 126
s 5905
+ 5906 1
= 5907 5905
imp 5908 83
all 5909
imp 5910 83
spec 180 488 978
* 482 5
+ 5913 111
+ 5914 1
= 5915 5905
imp 5916 83
all 5917
imp 5918 83
= 5907 5914
imp 5920 83
all 5921
imp 5922 83
* 3242 111
+ 5924 481
s 5925
+ 5926 1
* 3242 17
+ 5928 126
= 5927 5929
imp 5930 83
all 5931
imp 5932 83
+ 5929 1
= 5934 5
imp 5935 83
all 5936
imp 5937 83
= 5927 5
imp 5939 83
all 5940
imp 5941 83
imp 5938 5942
imp 5933 5943
* 5789 126
+ 5945 735
s 5946
+ 5947 1
= 5948 17
imp 5949 83
all 5950
imp 5951 83
= 5948 5
imp 5953 83
all 5954
imp 5955 83
imp 107 5956
imp 5952 5957
all 5958
s 488
spec 124 5960 978
spec 5959 491 5961
spec 5944 488 5962
+ 5904 482
+ 5964 1
= 5965 5914
imp 5966 83
all 5967
imp 5968 83
= 5907 5964
imp 5970 83
all 5971
imp 5972 83
+ 5924 3242
= 5927 5974
imp 5975 83
all 5976
imp 5977 83
+ 5974 1
= 5979 5
imp 5980 83
all 5981
imp 5982 83
imp 5983 5942
imp 5978 5984
+ 487 479
spec 5959 5986 5961
spec 5985 491 5987
+ 5904 479
+ 5989 1
= 5990 5964
imp 5991 83
all 5992
imp 5993 83
= 5907 5989
imp 5995 83
all 5996
imp 5997 83
+ 5924 482
= 5927 5999
imp 6000 83
all 6001
imp 6002 83
+ 5999 1
= 6004 5
imp 6005 83
all 6006
imp 6007 83
imp 6008 5942
imp 6003 6009
+ 487 227
spec 5959 6011 5961
spec 6010 5986 6012
= 5960 6011
= 5906 1
imp 6015 5942
spec 109 5960 978
spec 6016 6011 6017
= 1 5989
addS 487 111
law 6020
refl 6011
law 6022
subst 6019 6011 5960 6021 6023
mp 6014 6018 6024
mp 5998 6013 6025
+ 5904 1
= 6027 5904
imp 6028 83
all 6029
imp 6030 83
+ 5924 1
= 6032 5924
imp 6033 83
all 6034
imp 6035 83
+ 5924 5
= 6004 6037
imp 6038 83
all 6039
imp 6040 83
imp 5880 6041
imp 6036 6042
+ 5945 1
= 6044 5945
imp 6045 83
all 6046
imp 6047 83
+ 5945 17
+ 6049 1
+ 5945 5
= 6050 6051
imp 6052 83
all 6053
imp 6054 83
imp 107 6055
imp 6048 6056
all 6057
s 2985
* 6059 481
+ 6060 1
= 6061 111
imp 6062 83
all 6063
imp 6064 83
+ 6060 17
+ 6066 1
= 6067 134
imp 6068 83
all 6069
imp 6070 83
imp 107 6071
imp 6065 6072
all 6073
all 6074
spec 143 487 978
spec 6075 487 6076
spec 6058 227 6077
spec 6043 479 6078
spec 91 487 978
mp 6031 6079 6080
mp 486 6081 978
mp 5994 6026 6082
mp 5973 5988 6083
+ 5913 1
= 6085 5914
imp 6086 83
all 6087
imp 6088 83
= 5965 5913
imp 6090 83
all 6091
imp 6092 83
= 5979 5928
imp 6094 83
all 6095
imp 6096 83
+ 5928 1
= 6098 5
imp 6099 83
all 6100
imp 6101 83
imp 6102 5983
imp 6097 6103
+ 5945 5789
+ 6105 1
= 6106 17
imp 6107 83
all 6108
imp 6109 83
= 6106 5
imp 6111 83
all 6112
imp 6113 83
imp 107 6114
imp 6110 6115
all 6116
spec 124 5986 978
spec 6117 490 6118
spec 6104 491 6119
* 482 167
+ 6121 1
= 6122 5913
imp 6123 83
all 6124
imp 6125 83
= 5965 6121
imp 6127 83
all 6128
imp 6129 83
* 3242 227
= 5979 6131
imp 6132 83
all 6133
imp 6134 83
+ 6131 1
= 6136 5
imp 6137 83
all 6138
imp 6139 83
imp 6140 5983
imp 6135 6141
* 479 6
spec 6117 6143 6118
spec 6142 490 6144
= 5986 6143
= 5964 1
imp 6147 5983
spec 109 5986 978
spec 6148 6143 6149
= 1 6121
mulS 479 5
law 6152
refl 6143
law 6154
subst 6151 6143 5986 6153 6155
mp 6146 6150 6156
mp 6130 6145 6157
= 3220 482
imp 6159 83
all 6160
imp 6161 83
= 3243 3242
imp 6163 83
all 6164
imp 6165 83
* 3242 5
= 6136 6167
imp 6168 83
all 6169
imp 6170 83
imp 4472 6171
imp 6166 6172
= 5790 5789
imp 6174 83
all 6175
imp 6176 83
* 5789 17
+ 6178 1
* 5789 5
= 6179 6180
imp 6181 83
all 6182
imp 6183 83
imp 107 6184
imp 6177 6185
all 6186
+ 6059 1
= 6188 111
imp 6189 83
all 6190
imp 6191 83
* 6059 17
+ 6193 1
= 6194 147
imp 6195 83
all 6196
imp 6197 83
imp 107 6198
imp 6192 6199
all 6200
all 6201
spec 156 479 978
spec 6202 479 6203
spec 6187 6 6204
spec 6173 1 6205
spec 91 479 978
mp 6162 6206 6207
mp 185 6208 978
mp 6126 6158 6209
mp 6093 6120 6210
= 491 491
spec 6087 17 978
refl 491
law 6214
mp 6212 6213 6215
intro 6216
mp 6089 6211 6217
mp 5969 6084 6218
mp 5923 5963 6219
= 491 488
= 5914 1
imp 6222 5938
spec 109 491 978
spec 6223 488 6224
= 1 5905
refl 488
law 6227
subst 6226 488 481 978 6228
subst 6222 481 488 6229 978
mp 6221 6225 6230
mp 5919 6220 6231
mp 5911 5912 6232
intro 6233
imp 203 83
spec 477 1 978
spec 476 5 6236
mp 6235 6237 978
mp 185 6234 6238
intro 6239
dne 6240
intro 6241
intro 6242
intro 6243
gen 6244
gen 6245
gen 6246
gen 6247
gen 6248
gen 6249
mp 501 5903 6250
intro 6251
imp 332 83
spec 209 1 978
spec 208 5 6254
imp 4596 4437
spec 205 5 978
spec 6256 1 6257
mp 199 6258 978
mp 203 6255 6259
spec 5226 1 5227
subst 332 1 5 978 1096
mp 103 6261 6262
mp 107 978 6263
intro 6264
mp 6253 6260 6265
intro 6266
gen 6267
gen 6268
mp 478 6252 6269
intro 6270
= 250 126
imp 6272 83
imp 249 6273
imp 6274 83
imp 6275 83
all 6276
imp 6277 83
imp 6278 83
all 6279
imp 6280 83
imp 219 6281
spec 262 5 978
spec 6282 1 6283
mp 219 6284 5172
imp 5291 83
imp 521 83
all 6287
imp 6288 83
imp 2841 6289
imp 6290 83
imp 2837 6291
imp 6292 83
imp 6293 83
all 6294
imp 6295 83
spec 6294 5 978
imp 453 5464
imp 521 5367
all 6299
imp 5474 5393
all 6301
all 6302
spec 464 111 978
spec 6303 17 6304
spec 6300 5 6305
spec 6298 1 6306
mp 254 6307 978
mp 460 6297 6308
intro 6309
mp 6296 978 6310
intro 6311
gen 6312
mp 256 978 6313
intro 6314
dne 6315
mp 6286 978 6316
intro 6317
gen 6318
mp 259 6285 6319
intro 6320
dne 6321
mp 473 978 6322
intro 6323
imp 190 3113
+ 3166 1
= 6326 17
imp 6327 83
imp 299 6328
imp 6329 83
imp 6330 83
all 6331
imp 6332 83
imp 219 6333
imp 6334 83
imp 6325 6335
imp 6336 83
spec 471 0 978
mp 6325 978 3163
spec 2502 1 2503
mp 219 6340 978
mp 2500 6341 4816
intro 6342
dne 6343
intro 6344
mp 6334 6339 6345
intro 6346
mp 6337 6338 6347
intro 6348
mp 473 978 6349
intro 6350
mp 191 6324 6351
intro 6352
dne 6353
gen 6354
gen 6355
mp 475 6271 6356
intro 6357
spec 2502 17 2503
= 215 167
imp 6360 83
all 6361
imp 6362 83
imp 185 219
imp 6363 6364
spec 2727 192 2728
spec 6365 17 6366
spec 2735 1 2736
mp 96 6368 5167
mp 225 6367 6369
mp 249 978 978
intro 6371
intro 6372
mp 253 978 6373
intro 6374
dne 6375
mp 249 6370 6376
mp 270 6359 6377
refl 17
law 6379
subst 265 17 0 978 6380
mp 3435 6378 6381
intro 6382
dne 6383
intro 6384
mp 443 978 6385
spec 454 1 978
mp 254 6387 978
intro 6388
intro 6389
mp 457 6386 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
gen 6396
mp 465 6358 6397
intro 6398
= 650 4505
imp 6400 83
all 6401
imp 6402 83
imp 6403 83
all 6404
imp 6405 83
= 1741 3516
imp 6407 83
all 6408
imp 6409 83
imp 6410 83
all 6411
imp 6412 83
spec 6411 1 978
= 422 420
spec 6401 5 978
+ 126 3225
= 1 6417
refl 420
law 6419
subst 6418 420 422 978 6420
mp 6415 6416 6421
intro 6422
mp 6403 6414 6423
intro 6424
mp 6413 978 6425
intro 6426
gen 6427
mp 425 978 6428
intro 6429
dne 6430
mp 6406 978 6431
intro 6432
gen 6433
mp 428 978 6434
intro 6435
dne 6436
intro 6437
gen 6438
gen 6439
gen 6440
mp 442 6399 6441
intro 6442
= 421 111
imp 6444 83
all 6445
imp 6446 83
+ 111 145
= 421 6448
imp 6449 83
all 6450
imp 6451 83
= 421 145
imp 6453 83
all 6454
imp 6455 83
= 573 1782
imp 6457 83
all 6458
imp 6459 83
= 573 126
imp 6461 83
all 6462
imp 6463 83
imp 6460 6464
imp 4734 6465
= 738 18
imp 6467 83
all 6468
imp 6469 83
= 738 17
imp 6471 83
all 6472
imp 6473 83
imp 6470 6474
imp 4775 6475
all 6476
spec 401 111 978
spec 6477 17 6478
spec 6466 147 6479
= 147 147
spec 6454 5 978
refl 147
law 6483
mp 6481 6482 6484
intro 6485
mp 6456 6480 6486
= 271 403
spec 6450 1 978
= 419 1
= 1 6448
refl 403
law 6492
subst 6491 403 404 978 6493
+ 0 419
= 1 6495
= 6495 1
+ 0 5001
spec 3 5001 978
= 6495 2
* 1 126
= 421 6501
spec 66 111 978
spec 6502 1 6503
refl 404
law 6505
subst 6500 271 5001 6504 6506
subst 6497 6498 5001 6499 6507
subst 6496 404 5001 6508 6506
subst 6490 5001 404 6509 6504
subst 6490 404 403 6494 6510
mp 6488 6489 6511
intro 6512
mp 6452 6487 6513
mp 6447 978 6514
intro 6515
gen 6516
mp 407 978 6517
intro 6518
dne 6519
mp 384 978 6520
intro 6521
gen 6522
mp 410 978 6523
intro 6524
dne 6525
intro 6526
gen 6527
gen 6528
mp 418 6443 6529
intro 6530
= 271 1149
imp 6532 83
all 6533
imp 6534 83
= 421 17
imp 6536 83
all 6537
imp 6538 83
= 421 18
imp 6540 83
all 6541
imp 6542 83
imp 6543 3084
imp 6539 6544
= 573 17
imp 6546 83
all 6547
imp 6548 83
= 573 18
imp 6550 83
all 6551
imp 6552 83
imp 6553 4734
imp 6549 6554
all 6555
spec 396 17 978
spec 6556 1 6557
spec 6545 5 6558
mp 392 6559 978
spec 4486 1 5427
subst 3084 8 13 6561 978
mp 6535 6560 6562
intro 6563
intro 6564
gen 6565
gen 6566
gen 6567
mp 402 6531 6568
intro 6569
= 421 319
imp 6571 83
all 6572
= 573 111
imp 6574 83
all 6575
imp 6576 83
+ 1502 1
= 6578 126
imp 6579 83
all 6580
imp 6581 83
spec 86 126 978
subst 4775 0 17 6381 6583
intro 6584
= 112 0
imp 6586 83
all 6587
imp 6588 83
spec 379 17 978
+ 0 126
= 1779 6591
imp 6592 83
all 6593
imp 6594 83
+ 0 5
= 1783 6596
imp 6597 83
all 6598
imp 6599 83
= 127 0
imp 6601 83
all 6602
imp 6603 83
imp 6600 6604
+ 4703 1
= 6606 18
imp 6607 83
all 6608
imp 6609 83
imp 6610 5152
all 6611
spec 165 17 978
spec 6612 0 6613
spec 6605 111 6614
= 6578 6591
imp 6616 83
all 6617
imp 6618 83
= 1779 1502
imp 6620 83
all 6621
imp 6622 83
= 4649 1527
imp 6624 83
all 6625
imp 6626 83
+ 1527 1
= 6628 5
imp 6629 83
all 6630
imp 6631 83
imp 6632 4661
imp 6627 6633
+ 0 111
spec 4676 319 4677
spec 6634 6635 6636
= 572 319
= 1750 1
imp 6639 4661
spec 109 572 978
spec 6640 319 6641
= 1 1502
refl 319
law 6644
subst 6643 319 572 1802 6645
mp 6638 6642 6646
mp 6623 6637 6647
= 127 6591
imp 6649 83
all 6650
imp 6651 83
= 6628 481
imp 6653 83
all 6654
imp 6655 83
imp 4691 6632
imp 6656 6657
+ 735 481
+ 6659 1
= 6660 17
imp 6661 83
all 6662
imp 6663 83
= 6660 5
imp 6665 83
all 6666
imp 6667 83
imp 107 6668
imp 6664 6669
all 6670
spec 124 319 978
spec 6671 111 6672
spec 6658 6635 6673
mp 6582 6674 978
= 111 6635
imp 3236 4691
spec 109 111 978
spec 6677 6635 6678
= 1 6591
spec 3 111 978
refl 6635
law 6682
subst 6680 6635 111 6681 6683
mp 6676 6679 6684
mp 6652 6675 6685
mp 6619 6648 6686
mp 6595 6615 6687
mp 6589 6590 6688
mp 264 6585 6689
intro 6690
= 3231 126
imp 6692 83
all 6693
imp 6694 83
= 6578 570
imp 6696 83
all 6697
imp 6698 83
= 6628 1727
imp 6700 83
all 6701
imp 6702 83
+ 1727 1
= 6704 5
imp 6705 83
all 6706
imp 6707 83
imp 6708 6632
imp 6703 6709
spec 6671 421 6672
spec 6710 111 6711
= 319 421
= 1502 1
imp 6714 6632
spec 109 319 978
spec 6715 421 6716
= 1 570
refl 421
law 6719
subst 6718 421 319 978 6720
mp 6713 6717 6721
mp 6699 6712 6722
= 5257 126
imp 6724 83
all 6725
imp 6726 83
= 3231 3225
imp 6728 83
all 6729
imp 6730 83
= 6704 3248
imp 6732 83
all 6733
imp 6734 83
+ 3248 1
= 6736 5
imp 6737 83
all 6738
imp 6739 83
imp 6740 6708
imp 6735 6741
+ 1979 1
= 6743 17
imp 6744 83
all 6745
imp 6746 83
= 6743 5
imp 6748 83
all 6749
imp 6750 83
imp 107 6751
imp 6747 6752
all 6753
spec 124 421 978
spec 6754 419 6755
spec 6742 111 6756
= 4051 735
imp 6758 83
all 6759
imp 6760 83
= 6704 736
imp 6762 83
all 6763
imp 6764 83
imp 107 6765
imp 6761 6766
= 4297 1715
imp 6768 83
all 6769
imp 6770 83
+ 4010 1
= 6772 1716
imp 6773 83
all 6774
imp 6775 83
imp 107 6776
imp 6771 6777
all 6778
= 4352 111
imp 6780 83
all 6781
imp 6782 83
+ 4007 1
= 6784 147
imp 6785 83
all 6786
imp 6787 83
imp 107 6788
imp 6783 6789
all 6790
all 6791
spec 156 126 978
spec 6792 126 6793
spec 6779 1 6794
spec 6767 5 6795
spec 91 126 978
mp 4701 6796 6797
mp 203 6798 6259
mp 6731 6757 6799
= 419 111
= 3225 1
imp 6802 6740
spec 109 419 978
spec 6803 111 6804
mp 6801 6805 978
mp 6727 6800 6806
mp 6695 6723 6807
mp 6582 6691 6808
mp 6577 978 6809
intro 6810
= 738 126
imp 6812 83
all 6813
imp 6814 83
spec 6813 1 978
= 4505 1502
= 1800 1772
= 736 126
imp 6818 6819
+ 1 4010
= 6821 13
= 4010 5
imp 6822 6823
all 6824
spec 46 573 978
spec 6825 111 6826
spec 6820 126 6827
= 737 1
+ 3225 573
+ 3248 736
= 6831 1
* 481 25
* 735 134
= 6834 1
= 6834 738
refl 6833
law 6837
subst 6836 25 5 978 6838
subst 6835 570 1502 978 6839
= 1 6834
* 735 112
+ 3248 738
= 6842 6843
* 1715 8
+ 1716 1718
= 6845 6846
all 6847
spec 74 481 978
spec 6848 17 6849
spec 6844 1 6850
subst 6841 6833 6830 6851 6838
subst 6832 6833 1502 6840 6852
= 737 1800
= 1 3248
refl 3225
law 6856
subst 6855 3225 126 978 6857
refl 4505
law 6859
subst 6854 126 3225 6858 6860
subst 6829 6830 1502 6853 6861
mp 6817 6828 6862
mp 6574 6816 6863
intro 6864
mp 6815 978 6865
intro 6866
gen 6867
mp 106 978 6868
intro 6869
dne 6870
mp 6577 978 6871
intro 6872
mp 199 6811 6873
intro 6874
dne 6875
mp 6577 978 6876
intro 6877
gen 6878
mp 6573 978 6879
intro 6880
dne 6881
mp 6539 978 6882
intro 6883
gen 6884
mp 383 978 6885
intro 6886
dne 6887
intro 6888
intro 6889
gen 6890
gen 6891
gen 6892
mp 397 6570 6893
intro 6894
spec 213 1 978
spec 212 0 6896
mp 378 6897 978
mp 96 6898 5167
intro 6899
gen 6900
mp 380 6895 6901
intro 6902
spec 2076 1 978
= 855 1
subst 290 5 360 978 3866
* 2414 1
* 2414 5
= 6908 1
+ 55 55
* 51 5
+ 6911 6911
= 6912 1
+ 1 55
+ 5 6911
= 6915 8
spec 56 1 978
refl 6914
law 6918
subst 6916 55 1 6917 6919
+ 1 6911
= 6912 6921
refl 6910
law 6923
subst 6922 55 1 6917 6924
subst 6913 6914 360 6920 6925
= 6907 6910
* 1135 1
+ 55 59
= 6928 6929
all 6930
spec 80 51 978
spec 6931 51 6932
spec 6927 1 6933
subst 6909 6910 360 6926 6934
= 855 64
refl 342
law 6937
subst 6936 330 2414 2428 6938
subst 6905 6907 360 6935 6939
subst 6905 360 5 6906 6940
mp 365 6904 6941
intro 6942
mp 2078 978 6943
intro 6944
gen 6945
mp 363 978 6946
intro 6947
dne 6948
intro 6949
mp 369 978 6950
spec 866 1 978
= 1 855
subst 6953 342 5 978 6938
subst 318 342 360 6940 6954
mp 361 6952 6955
intro 6956
mp 868 978 6957
intro 6958
gen 6959
mp 367 978 6960
intro 6961
dne 6962
intro 6963
mp 370 6951 6964
intro 6965
gen 6966
mp 374 6903 6967
intro 6968
imp 955 83
all 6970
imp 6971 83
spec 212 51 6896
spec 328 1 978
spec 327 51 6974
mp 351 978 978
intro 6976
intro 6977
mp 353 978 6978
intro 6979
dne 6980
spec 225 51 978
mp 337 6981 6982
mp 341 978 978
intro 6984
intro 6985
mp 349 6983 6986
intro 6987
dne 6988
mp 341 6975 6989
mp 6972 6973 6990
mp 219 6991 5172
intro 6992
intro 6993
gen 6994
gen 6995
mp 359 6969 6996
intro 6997
+ 940 1
= 6999 911
imp 7000 83
all 7001
imp 7002 83
= 1783 18
imp 7004 83
all 7005
imp 7006 83
imp 7007 4626
all 7008
spec 165 5 978
spec 7009 1 7010
spec 163 51 7011
= 168 911
imp 7013 83
all 7014
imp 7015 83
= 6999 167
imp 7017 83
all 7018
imp 7019 83
+ 943 1
= 7021 227
imp 7022 83
all 7023
imp 7024 83
= 7021 5
imp 7026 83
all 7027
imp 7028 83
imp 4472 7029
imp 7025 7030
+ 1 51
+ 983 1
= 7033 17
imp 7034 83
all 7035
imp 7036 83
= 7033 5
imp 7038 83
all 7039
imp 7040 83
imp 107 7041
imp 7037 7042
all 7043
spec 124 911 978
spec 7044 6 7045
spec 7031 7032 7046
= 911 6
= 940 1
imp 7049 7029
spec 109 911 978
spec 7050 6 7051
= 1 167
= 167 1
spec 4486 51 5427
s 1001
s 1013
= 7057 192
refl 7056
law 7059
subst 7058 1001 5 4913 7060
addS 5 0
law 7062
subst 7049 7056 6 7061 7063
refl 911
law 7065
subst 941 911 6 7064 7066
subst 7054 911 1135 7055 7067
refl 6
law 7069
subst 7053 6 1135 7068 7070
subst 7049 1135 6 7071 7055
mp 7048 7052 7072
mp 7020 7047 7073
= 7 911
imp 7075 83
all 7076
imp 7077 83
imp 185 4472
imp 5696 7079
spec 4481 192 4482
spec 7080 7032 7081
mp 172 7082 978
= 192 7032
= 6 1
imp 7085 185
spec 109 192 978
spec 7086 7032 7087
spec 15 1 978
spec 14 51 7089
refl 7032
law 7091
subst 961 7032 215 7090 7092
= 911 1
s 1137
= 7056 192
add0 1
law 7097
refl 7095
law 7099
subst 7096 1137 1 7098 7100
addS 1 0
law 7102
subst 7094 7095 192 7101 7103
subst 961 7032 192 7104 7092
subst 7085 7032 215 7090 7105
subst 7085 215 7032 7093 7106
mp 7084 7088 7107
mp 7078 7083 7108
mp 7016 7074 7109
mp 7003 7012 7110
intro 7111
gen 7112
gen 7113
mp 329 6998 7114
intro 7115
= 572 25
refl 1149
law 7118
subst 7117 17 1 978 7119
= 1502 1140
subst 7121 111 5 978 6645
subst 6714 1149 8 7120 7122
intro 7123
intro 7124
gen 7125
gen 7126
gen 7127
gen 7128
mp 326 7116 7129
intro 7130
imp 283 83
all 7132
imp 7133 83
imp 5353 83
all 7135
imp 7136 83
spec 7135 1 978
imp 453 5353
imp 521 5379
all 7140
imp 5474 5406
all 7142
all 7143
spec 287 111 978
spec 7144 17 7145
spec 7141 5 7146
spec 7139 1 7147
mp 254 7148 978
mp 283 7138 7149
intro 7150
mp 7137 978 7151
intro 7152
gen 7153
mp 256 978 7154
intro 7155
dne 7156
mp 7134 978 7157
intro 7158
gen 7159
mp 259 6285 7160
intro 7161
dne 7162
mp 314 978 7163
intro 7164
= 5 5
imp 190 7166
+ 59 17
= 7168 17
imp 7169 83
all 7170
imp 7171 83
imp 7172 83
imp 185 7173
imp 7174 83
imp 219 7175
imp 7176 83
imp 7167 7177
imp 7178 83
spec 312 5 978
intro 3866
mp 7167 978 7181
mp 7176 7182 6345
intro 7183
mp 7179 7180 7184
intro 7185
mp 314 978 7186
intro 7187
mp 191 7165 7188
intro 7189
dne 7190
gen 7191
gen 7192
mp 316 7131 7193
intro 7194
mp 266 978 6385
mp 249 978 6376
spec 274 5 978
mp 253 978 5489
intro 7199
dne 7200
mp 251 7198 7201
intro 7202
mp 276 7197 7203
intro 7204
intro 7205
mp 280 7196 7206
intro 7207
intro 7208
gen 7209
gen 7210
gen 7211
gen 7212
mp 288 7195 7213
intro 7214
spec 220 1 978
mp 219 7216 978
imp 5285 83
all 7218
imp 7219 83
imp 5298 83
all 7221
imp 7222 83
subst 290 5 192 978 3866
= 7 167
imp 7225 83
all 7226
imp 7227 83
+ 5716 5
= 7229 126
imp 7230 83
all 7231
imp 7232 83
imp 7233 83
imp 7228 7234
imp 7235 83
imp 7236 83
all 7237
spec 244 1 978
spec 243 17 7239
= 7 479
imp 7241 83
all 7242
imp 7243 83
+ 5727 1
= 7245 481
imp 7246 83
imp 7244 7247
imp 7248 83
imp 7249 83
all 7250
imp 7251 83
imp 7252 83
all 7253
imp 7254 83
= 7 482
imp 7256 83
all 7257
imp 7258 83
+ 487 1
= 7260 735
imp 7261 83
imp 7259 7262
imp 7263 83
imp 7264 83
all 7265
imp 7266 83
imp 7267 83
all 7268
imp 7269 83
spec 7268 1 978
= 168 227
imp 7272 83
all 7273
imp 7274 83
imp 7275 7231
imp 7276 83
spec 7250 5 978
mp 7275 978 978
mp 7230 7279 978
intro 7280
mp 7277 7278 7281
intro 7282
mp 7252 7271 7283
intro 7284
mp 7270 978 7285
intro 7286
gen 7287
mp 7232 978 7288
intro 7289
dne 7290
intro 7291
mp 7233 978 978
intro 7293
intro 7294
mp 7235 978 7295
intro 7296
dne 7297
mp 7233 7292 7298
intro 7299
mp 7228 978 978
intro 7301
intro 7302
mp 7235 978 7303
intro 7304
dne 7305
mp 7228 7300 7306
intro 7307
mp 7236 7308 978
mp 7255 978 7309
intro 7310
gen 7311
mp 7238 7240 7312
intro 7313
dne 7314
subst 7223 192 5 7224 7315
mp 7220 978 7316
intro 7317
gen 7318
mp 195 7217 7319
intro 7320
dne 7321
intro 7322
gen 7323
gen 7324
mp 263 7215 7325
intro 7326
= 233 167
imp 7328 83
all 7329
imp 7330 83
imp 7331 83
imp 231 7332
imp 7333 83
imp 7334 83
all 7335
imp 7336 83
imp 243 7337
all 7338
= 7229 0
imp 7340 83
all 7341
imp 7342 83
imp 7343 83
imp 7228 7344
imp 7345 83
imp 7346 83
all 7347
imp 7348 83
ind 243
+ 58 0
= 7351 0
imp 7352 83
all 7353
imp 7354 83
imp 7355 83
imp 225 7356
imp 7357 83
spec 7347 0 978
spec 225 1 978
mp 225 978 7360
* 192 0
+ 7362 0
= 7363 0
spec 7353 0 978
* 6 0
+ 7366 0
= 7367 1
mul0 192
law 7369
add0 7362
law 7371
subst 7368 7362 0 7370 7372
mp 7364 7365 7373
intro 7374
mp 7355 7361 7375
intro 7376
mp 7358 7359 7377
intro 7378
mp 7349 7350 7379
+ 490 5
= 7381 227
imp 7382 83
all 7383
imp 7384 83
imp 7385 83
imp 7244 7386
imp 7387 83
imp 7388 83
all 7389
imp 7390 83
mp 237 978 978
intro 7392
intro 7393
mp 239 978 7394
intro 7395
dne 7396
* 482 1
+ 7398 5
= 7399 479
imp 7400 83
all 7401
imp 7402 83
imp 7403 83
imp 7259 7404
imp 7405 83
imp 7406 83
all 7407
imp 7408 83
= 6 227
imp 7410 83
s 167
+ 7412 1
= 7413 479
imp 7414 83
all 7415
imp 7416 83
+ 490 167
= 7418 227
imp 7419 83
all 7420
imp 7421 83
imp 7422 83
imp 7417 7423
imp 7424 83
spec 7407 6 978
= 168 479
imp 7427 83
all 7428
imp 7429 83
imp 7054 83
s 227
+ 7432 1
= 7433 5
imp 7434 83
all 7435
imp 7436 83
imp 7431 7437
imp 4472 7438
spec 209 6 978
spec 7439 227 7440
mp 7430 7441 978
mp 7411 7442 978
mp 7417 978 7443
+ 232 6
= 7445 167
spec 7420 1 978
+ 487 167
= 7448 1
s 233
+ 487 17
s 7451
= 7452 192
refl 7450
law 7454
subst 7453 233 17 978 7455
addS 232 5
law 7457
subst 7449 7450 167 7456 7458
mp 7446 7447 7459
intro 7460
mp 7422 7444 7461
intro 7462
mp 7425 7426 7463
intro 7464
mp 7409 978 7465
intro 7466
+ 490 0
= 7468 227
imp 7469 83
all 7470
imp 7471 83
imp 7472 83
imp 2718 7473
imp 7474 83
spec 7407 0 978
spec 225 111 978
mp 2718 978 7477
* 227 192
+ 7479 0
= 7480 167
spec 7470 192 978
+ 6143 0
= 7483 1
+ 232 227
= 5986 1
+ 64 1
+ 64 167
= 7487 7488
= 1 479
subst 7053 6 227 978 7070
refl 227
law 7492
subst 7490 227 6 7491 7493
+ 58 6
refl 7495
law 7496
subst 7489 6 227 7494 7497
subst 7486 7445 167 7459 7498
mulS 227 1
law 7500
add0 7479
law 7502
subst 7484 7479 7485 7501 7503
subst 7484 7485 167 7499 7504
mp 7481 7482 7505
intro 7506
mp 7472 7478 7507
intro 7508
mp 7475 7476 7509
intro 7510
mp 7409 978 7511
intro 7512
mp 7411 7467 7513
intro 7514
dne 7515
mp 7409 978 7516
intro 7517
gen 7518
mp 236 7397 7519
intro 7520
dne 7521
intro 7522
mp 231 978 978
intro 7524
intro 7525
mp 239 978 7526
intro 7527
dne 7528
mp 231 7523 7529
mp 7391 978 7530
intro 7531
gen 7532
mp 242 978 7533
intro 7534
dne 7535
intro 7536
gen 7537
mp 7339 7380 7538
gen 7539
mp 245 7327 7540
intro 7541
gen 6369
mp 226 7542 7543
intro 7544
spec 197 1 978
mp 191 7546 6343
intro 7547
gen 7548
mp 221 7545 7549
intro 7550
spec 4481 1 4482
spec 4535 5 7552
imp 522 4472
imp 120 7554
spec 209 5 978
spec 7555 1 7556
mp 107 7557 978
mp 186 7558 978
mp 185 7553 7559
mp 203 7560 978
mp 4560 4561 7561
intro 7562
dne 7563
intro 7564
intro 7565
gen 7566
gen 7567
mp 214 7551 7568
intro 7569
mp 191 7546 978
= 480 111
imp 7572 83
all 7573
imp 7574 83
spec 7573 1 978
+ 479 5
= 7577 1
= 1 132
refl 134
law 7580
subst 7579 134 17 978 7581
subst 265 17 134 7582 6380
= 7577 127
+ 51 1140
+ 111 192
+ 126 6
= 1 7587
= 7587 1
+ 111 215
+ 126 1135
= 7591 1
+ 51 112
+ 51 1782
= 7594 215
spec 1773 1 1774
refl 7593
law 7597
subst 7595 112 1140 7596 7598
+ 126 215
+ 51 127
= 7600 7601
+ 481 8
+ 5 1862
= 7603 7604
all 7605
spec 34 111 978
spec 7606 51 7607
spec 7602 1 7608
subst 7592 7593 7585 7599 7609
= 7587 127
refl 7586
law 7612
subst 7611 192 215 7106 7613
subst 7589 7590 7585 7610 7614
subst 7588 7586 7585 7615 7613
+ 51 111
+ 7617 1
+ 51 126
+ 7619 5
= 7620 1
+ 7619 1
= 7622 7601
+ 1135 1
+ 51 8
= 7624 7625
all 7626
spec 23 51 978
spec 7627 111 7628
spec 7623 1 7629
subst 7621 7593 7585 7599 7630
= 7577 13
= 479 1
spec 1773 51 1774
= 983 1
s 3896
s 4943
= 7637 192
refl 7636
law 7639
subst 7638 3896 111 3898 7640
addS 111 0
law 7642
subst 7635 7636 227 7641 7643
refl 943
law 7645
subst 1068 943 227 7644 7646
subst 7633 943 7617 7634 7647
refl 502
law 7649
subst 7632 227 7617 7648 7650
subst 7578 7618 7585 7631 7651
subst 7578 7585 7586 7616 7652
subst 7584 192 5 7224 7653
subst 7578 134 17 7583 7654
mp 2582 7576 7655
intro 7656
mp 7575 978 7657
intro 7658
gen 7659
mp 195 7571 7660
intro 7661
dne 7662
mp 2585 978 7663
intro 7664
= 111 112
subst 7666 0 1 4816 4822
subst 4808 25 5 978 7667
mp 37 978 7668
intro 7669
dne 7670
mp 2585 978 7671
intro 7672
mp 191 7665 7673
intro 7674
dne 7675
mp 2585 978 7676
intro 7677
gen 7678
mp 106 978 7679
intro 7680
dne 7681
intro 7682
intro 7683
gen 7684
gen 7685
mp 210 7570 7686
intro 7687
imp 185 83
= 8 167
imp 7690 83
all 7691
imp 7692 83
imp 7689 7693
all 7694
imp 205 7695
all 7696
imp 96 83
imp 7698 378
all 7699
ind 205
mp 96 978 5167
intro 7702
dne 7703
intro 7704
gen 7705
mp 7700 7701 7706
= 25 227
imp 7708 83
all 7709
imp 7710 83
= 8 479
imp 7712 83
all 7713
imp 7714 83
spec 174 1 978
spec 173 17 7716
imp 4468 83
imp 7718 5705
spec 7719 1 978
imp 4468 5664
spec 174 17 978
spec 7721 1 7722
mp 120 7723 978
subst 2722 192 5 7224 7724
mp 2585 978 7725
intro 7726
mp 4596 7720 7727
mp 4437 7717 7728
subst 7715 192 5 7224 7729
mp 7711 978 7730
intro 7731
gen 7732
mp 195 7571 7733
intro 7734
dne 7735
mp 7693 978 7736
intro 7737
= 8 227
imp 7739 83
all 7740
imp 7741 83
spec 96 6 978
subst 7742 0 1 4816 7743
mp 7693 978 7744
intro 7745
mp 191 7738 7746
intro 7747
dne 7748
intro 7749
gen 7750
intro 7751
gen 7752
mp 7697 7707 7753
mp 206 7688 7754
intro 7755
= 192 0
imp 7757 83
= 6 192
imp 7759 83
all 7760
imp 7761 83
imp 7758 7762
imp 197 7763
all 7764
imp 3113 83
= 0 192
imp 7767 83
all 7768
imp 7769 83
imp 7766 7770
ind 197
mp 3113 978 1099
intro 7773
dne 7774
intro 7775
mp 7771 7772 7776
= 192 192
spec 7760 1 978
refl 192
law 7780
mp 7778 7779 7781
intro 7782
intro 7783
intro 7784
gen 7785
mp 7765 7777 7786
mp 198 7756 7787
intro 7788
mp 185 7553 978
spec 109 1 978
spec 108 5 7791
mp 332 7792 3867
mp 203 7790 7793
mp 4560 4561 7794
intro 7795
intro 7796
gen 7797
gen 7798
mp 189 7789 7799
intro 7800
nz 1
law 7802
+ 5 192
= 7804 1001
+ 1 6
= 7806 1137
= 6 0
imp 7807 7808
+ 1 167
= 7810 13
= 167 5
imp 7811 7812
all 7813
spec 46 192 978
spec 7814 0 7815
spec 7809 5 7816
+ 17 6
= 7818 1
+ 167 5
= 7820 1
subst 7821 5 1001 4916 978
+ 51 13
= 1 7820
+ 1147 5
= 7825 1
+ 51 18
= 7827 215
refl 7625
law 7829
subst 7828 8 13 6561 7830
+ 1147 1
+ 51 25
= 7832 7833
spec 7627 5 7628
spec 7834 1 7835
subst 7826 7625 7823 7831 7836
= 7820 13
refl 7
law 7839
subst 7838 6 1135 7068 7840
subst 7821 7624 7823 7837 7841
subst 7824 7 7823 7842 7840
+ 5 215
+ 17 1135
= 7845 1
+ 17 215
= 7847 7833
+ 111 8
+ 5 112
= 7849 7850
all 7851
spec 34 5 978
spec 7852 51 7853
spec 7848 1 7854
subst 7846 7625 7823 7831 7855
= 7818 25
refl 7804
law 7858
subst 7857 192 215 7106 7859
subst 7819 7844 7823 7856 7860
subst 7819 7823 7 7843 7861
subst 7819 7 1001 7822 7862
mp 7805 7817 7863
mp 7757 7803 7864
mp 83 978 7865
intro 7866
gen 7867
mp 178 978 7868
intro 7869
dne 7870
intro 7871
gen 7872
mp 181 7801 7873
intro 7874
spec 5694 1 978
+ 227 5
= 7877 192
subst 290 5 25 4794 3866
= 7877 1
+ 51 42
s 25
s 134
= 1 7883
= 7883 1
+ 42 51
+ 630 51
= 7887 1
+ 1 1147
= 7844 7625
spec 34 1 978
spec 33 51 7891
spec 7890 17 7892
+ 1 940
+ 5 943
= 7895 8
spec 4096 51 4097
refl 7894
law 7898
subst 7896 940 1147 7897 7899
= 4562 7850
spec 23 1 978
spec 22 17 7902
spec 7901 51 7903
subst 7888 7894 7889 7900 7904
subst 7888 7889 7881 7893 7905
s 42
= 1 7887
+ 42 0
s 7909
+ 630 0
s 7911
= 7912 192
add0 42
law 7914
refl 7910
law 7916
subst 7913 7909 42 7915 7917
addS 42 0
law 7919
subst 7888 7910 7907 7918 7920
refl 7886
law 7922
subst 7908 7886 7907 7921 7923
= 7883 192
refl 7882
law 7926
subst 7925 25 42 4098 7927
subst 7885 7907 7886 7924 7928
subst 7885 7886 7881 7906 7929
subst 7884 7882 7881 7930 7927
+ 7617 5
= 7932 1
+ 51 134
= 7934 215
refl 7833
law 7936
subst 7935 25 42 4098 7937
= 7618 7593
spec 7627 17 7628
spec 7939 1 7940
subst 7933 7833 7881 7938 7941
= 7877 13
= 227 1
= 943 1
= 7636 192
refl 7057
law 7947
subst 7946 1013 17 3887 7948
addS 17 0
law 7950
subst 7945 7057 167 7949 7951
refl 940
law 7953
subst 981 940 167 7952 7954
subst 7944 940 1147 7897 7955
refl 168
law 7957
subst 7943 167 1147 7956 7958
subst 7880 7832 7881 7942 7959
subst 7880 7881 7882 7931 7960
subst 7878 25 5 7879 7961
mp 169 7876 7962
intro 7963
mp 5696 978 7964
intro 7965
gen 7966
mp 106 978 7967
intro 7968
dne 7969
intro 7970
gen 7971
gen 7972
mp 175 7875 7973
intro 7974
spec 129 1 978
+ 112 5
= 7977 18
= 1783 112
= 1782 111
imp 7979 7980
= 4702 8
= 1461 5
imp 7982 7983
all 7984
spec 40 112 978
spec 7985 17 7986
spec 7981 5 7987
+ 1782 17
= 7989 1
+ 1 630
+ 132 5
= 1 7992
= 7992 1
+ 569 5
= 7995 1
+ 5 1140
spec 7852 1 7853
spec 32 111 7998
+ 17 1782
= 8000 25
refl 7850
law 8002
subst 8001 112 1140 7596 8003
+ 17 127
= 4571 8005
= 158 7849
all 8007
spec 23 5 978
spec 8008 111 8009
spec 8006 1 8010
subst 7996 7850 7997 8004 8011
subst 7996 7997 7991 7999 8012
= 7992 13
refl 158
law 8015
subst 8014 134 630 4387 8016
subst 7994 4562 7991 8013 8017
subst 7993 158 7991 8018 8016
+ 1140 5
+ 4442 17
= 8021 1
+ 1 134
+ 5 132
= 8024 8
refl 8023
law 8026
subst 8025 134 630 4387 8027
+ 4442 1
= 8029 1761
spec 22 111 7902
spec 8030 5 8031
subst 8022 8023 7991 8028 8032
= 7989 42
refl 7977
law 8035
subst 8034 112 1140 7596 8036
subst 7990 8020 7991 8033 8037
subst 7990 7991 158 8019 8038
subst 7990 158 18 978 8039
mp 7978 7988 8040
mp 113 7976 8041
intro 8042
mp 131 978 8043
intro 8044
gen 8045
mp 161 978 8046
intro 8047
dne 8048
intro 8049
gen 8050
gen 8051
gen 8052
mp 166 7975 8053
intro 8054
* 481 111
+ 8056 1
= 8057 145
imp 8058 83
all 8059
imp 8060 83
* 735 126
+ 8062 1
= 8063 8056
imp 8064 83
all 8065
imp 8066 83
* 5 111
+ 8068 421
+ 8056 8069
= 8070 145
spec 8065 8069 978
* 17 126
+ 8073 64
+ 8062 8074
= 8075 5001
= 1 4715
refl 4703
law 8078
subst 8077 4703 126 978 8079
subst 2675 126 4703 8080 5824
* 4715 5
+ 8073 8082
+ 8062 8083
* 4715 1
= 8084 8085
= 1 1782
refl 112
law 8088
subst 8087 112 17 978 8089
subst 265 17 112 8090 6380
= 8084 1
* 111 481
+ 8068 8093
+ 1744 8094
+ 64 8095
* 4703 112
* 4715 1782
= 1 8098
= 8098 1
* 4449 1140
+ 17 735
* 8102 4442
= 8103 1
+ 64 8068
+ 1744 8093
+ 8105 8106
* 5 17
+ 8108 8073
* 126 735
+ 1751 8110
+ 8109 8111
= 8112 1
+ 8068 8106
+ 64 8114
+ 8073 8111
+ 8108 8116
+ 8108 1
= 8117 8118
+ 8073 1756
+ 8073 1
+ 1751 8121
= 8120 8122
+ 8093 8
+ 8093 1
+ 5 8125
= 8124 8126
all 8127
spec 34 8068 978
spec 8128 1744 8129
spec 8123 8093 8130
refl 8115
law 8132
subst 8119 8114 8095 8131 8133
+ 8109 1
+ 8108 8121
= 8135 8136
* 17 111
+ 8138 5
+ 8139 1
+ 8138 8
= 8140 8141
all 8142
spec 23 64 978
spec 8143 8068 8144
spec 8137 8106 8145
subst 8113 8115 8096 8134 8146
* 5 1140
* 481 1140
+ 8148 8149
* 17 4442
* 735 4442
+ 8151 8152
= 8153 1
+ 8105 8149
+ 8109 8152
= 8156 8135
= 8152 1
+ 573 8056
+ 736 8062
= 8160 1
+ 1744 8056
+ 1751 8062
= 8163 1756
spec 1794 111 1795
refl 8162
law 8166
subst 8164 8056 8093 8165 8167
+ 1 8062
= 8160 8169
refl 8159
law 8171
subst 8170 573 1744 1796 8172
subst 8161 8162 8106 8168 8173
* 735 8
+ 736 738
= 8175 8176
spec 6848 1 6849
spec 8177 111 8178
subst 8158 8159 8106 8174 8179
refl 8155
law 8181
subst 8157 8149 8106 8180 8182
+ 1 8152
= 8153 8184
= 8151 1
+ 59 8068
+ 69 8073
+ 1 8073
= 8188 8189
= 70 4994
spec 66 5 978
spec 8191 1 8192
refl 8187
law 8194
subst 8190 59 64 8193 8195
* 111 8
+ 147 271
= 8197 8198
all 8199
spec 74 5 978
spec 8200 1 8201
spec 72 111 8202
subst 8186 8187 8105 8196 8203
refl 8150
law 8205
subst 8185 8148 8105 8204 8206
subst 8154 8155 8107 8183 8207
* 8102 1
+ 70 738
= 8209 8210
* 134 1
+ 271 59
= 8212 8213
all 8214
spec 80 5 978
spec 8215 481 8216
spec 8211 1140 8217
subst 8104 8150 8107 8208 8218
subst 8104 8107 8096 8147 8219
* 4449 112
* 8102 1782
= 8222 8209
refl 8221
law 8224
subst 8223 112 1140 7596 8225
* 1 1782
= 8098 8227
spec 4168 5 4169
refl 8097
law 8230
subst 8228 4703 4449 8229 8231
subst 8100 8221 8101 8226 8232
subst 8100 8101 8096 8220 8233
subst 8099 8097 8096 8234 8231
+ 1744 8068
+ 64 8236
+ 8093 8237
+ 1751 8073
+ 8108 8239
+ 8110 8240
= 8241 1
+ 8093 8236
+ 64 8243
+ 8110 8239
+ 8108 8245
= 8246 8118
= 8245 1
+ 8093 8068
+ 1744 8249
+ 8110 8073
+ 1751 8251
= 8252 1756
+ 8110 1
+ 1 8110
= 8254 8255
spec 15 8093 978
spec 8256 8068 8257
refl 8250
law 8259
subst 8253 8249 8094 8258 8260
+ 8110 1756
+ 1751 8254
= 8262 8263
* 481 1715
+ 8265 8
+ 8265 1
+ 5 8267
= 8266 8268
all 8269
spec 34 8093 978
spec 8270 1744 8271
spec 8264 8068 8272
subst 8248 8250 8095 8261 8273
refl 8244
law 8275
subst 8247 8243 8095 8274 8276
+ 8110 8118
+ 8108 8254
= 8278 8279
spec 8270 64 8271
spec 8280 8236 8281
subst 8242 8244 8096 8277 8282
* 4703 1
+ 8068 8284
+ 8093 8285
+ 8110 8083
= 8287 8254
= 8083 1
+ 64 1744
+ 8068 8290
+ 8108 1751
+ 8073 8292
= 8293 1
+ 8068 1744
+ 64 8295
+ 8073 1751
+ 8108 8297
= 8298 8118
= 8121 8189
spec 15 8068 978
spec 8300 1744 8301
refl 8296
law 8303
subst 8299 8295 8236 8302 8304
+ 8073 8118
= 8306 8136
spec 8128 64 8129
spec 8307 1744 8308
subst 8294 8296 8237 8305 8309
= 8083 8121
= 8082 1
* 4449 1
* 8102 5
= 8314 1
+ 59 573
+ 69 736
= 8317 1
+ 64 573
+ 8108 736
= 8320 8118
refl 8319
law 8322
subst 8321 573 1744 1796 8323
= 8317 1800
refl 8316
law 8326
subst 8325 59 64 8193 8327
subst 8318 8319 8290 8324 8328
spec 8211 1 8217
subst 8315 8316 8290 8329 8330
= 8082 64
refl 8284
law 8333
subst 8332 4703 4449 8229 8334
subst 8312 8313 8290 8331 8335
refl 8285
law 8337
subst 8311 8284 8290 8336 8338
subst 8289 8291 8237 8310 8339
refl 8286
law 8341
subst 8288 8285 8237 8340 8342
+ 1 8083
= 8084 8344
+ 8056 8285
refl 8346
law 8347
subst 8345 8056 8093 8165 8348
subst 8092 8286 8238 8343 8349
subst 8092 8238 8096 8283 8350
subst 8092 8096 8097 8235 8351
subst 8086 112 17 8091 8352
subst 8076 4703 126 8081 8353
mp 8071 8072 8354
intro 8355
mp 8067 978 8356
intro 8357
gen 8358
mp 115 978 8359
intro 8360
dne 8361
mp 8061 978 8362
intro 8363
gen 8364
mp 130 978 8365
intro 8366
dne 8367
intro 8368
intro 8369
gen 8370
gen 8371
gen 8372
gen 8373
mp 157 8055 8374
intro 8375
+ 1704 1
= 8377 132
imp 8378 83
all 8379
imp 8380 83
+ 1714 1
= 8382 1704
imp 8383 83
all 8384
imp 8385 83
+ 1704 8
= 8387 132
spec 8384 8 978
+ 1714 18
= 8390 1140
= 8390 4716
= 8390 1
+ 5 1896
+ 1 8394
+ 4703 112
+ 4715 1782
= 1 8397
= 8397 1
+ 4449 1140
+ 8102 4442
= 8401 1
+ 1 1896
+ 5 8403
spec 32 1896 7998
+ 481 1140
+ 5 8406
+ 735 4442
+ 17 8408
= 8409 25
= 8408 1
+ 1 1704
+ 5 1714
= 8413 8
spec 4168 111 4169
refl 8412
law 8416
subst 8414 1704 1896 8415 8417
+ 1715 8
+ 5 4297
= 8419 8420
all 8421
spec 34 481 978
spec 8422 1 8423
spec 4053 111 8424
subst 8411 8412 8403 8418 8425
refl 8407
law 8427
subst 8410 8406 8403 8426 8428
+ 8102 1
+ 17 4051
= 8430 8431
spec 8008 481 8009
spec 8432 1140 8433
subst 8402 8407 8404 8429 8434
subst 8402 8404 8395 8405 8435
+ 4449 112
+ 8102 1782
= 8438 8430
refl 8437
law 8440
subst 8439 112 1140 7596 8441
+ 1 1782
= 8397 8443
refl 8396
law 8445
subst 8444 4703 4449 8229 8446
subst 8399 8437 8400 8442 8447
subst 8399 8400 8395 8436 8448
subst 8398 8396 8395 8449 8446
+ 1896 13
+ 5048 1149
= 8452 1
+ 1 4449
+ 111 8454
+ 5 8102
+ 126 8456
= 8457 1
+ 111 4449
+ 1 8459
+ 126 8102
+ 5 8461
= 8462 8
+ 126 25
= 8464 8005
spec 7606 5 7607
spec 8465 481 8466
refl 8460
law 8468
subst 8463 8459 8394 8467 8469
spec 7606 1 7607
spec 1762 4449 8471
subst 8458 8460 8395 8470 8472
+ 481 13
+ 111 8474
+ 735 1149
+ 126 8476
= 8477 127
= 8476 1
+ 1 4703
+ 5 4715
= 8481 8
refl 8480
law 8483
subst 8482 4703 4449 8229 8484
spec 4053 5 8424
subst 8479 8480 8454 8485 8486
refl 8475
law 8488
subst 8478 8474 8454 8487 8489
+ 5048 1
+ 126 4051
= 8491 8492
= 6606 7603
all 8494
spec 23 111 978
spec 8495 481 8496
spec 8493 13 8497
subst 8453 8475 8455 8490 8498
subst 8453 8455 8395 8473 8499
+ 1896 8
+ 5048 18
= 8502 8491
refl 8501
law 8504
subst 8503 8 13 6561 8505
+ 1 18
= 8390 8507
refl 8387
law 8509
subst 8508 1704 1896 8415 8510
subst 8393 8501 8451 8506 8511
subst 8393 8451 8395 8500 8512
subst 8393 8395 8396 8450 8513
subst 8392 112 17 8091 8514
subst 8391 4703 126 8081 8515
mp 8388 8389 8516
intro 8517
mp 8386 978 8518
intro 8519
gen 8520
mp 115 978 8521
intro 8522
dne 8523
mp 8381 978 8524
intro 8525
gen 8526
mp 130 978 8527
intro 8528
dne 8529
intro 8530
intro 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 144 8376 8536
intro 8537
= 1760 17
spec 5254 8 978
+ 481 18
= 8541 1
= 8541 13
= 1 1461
refl 1782
law 8545
subst 8544 1782 111 978 8546
refl 111
law 8548
subst 2179 111 1782 8547 8549
+ 1 4442
+ 1461 5
= 1 8552
= 8552 1
+ 4583 5
= 8555 1
+ 5 1772
spec 32 126 7998
+ 17 4703
= 8559 25
spec 1864 1 1865
refl 1761
law 8562
subst 8560 127 1772 8561 8563
+ 17 1862
= 4584 8565
spec 8008 126 8009
spec 8566 1 8567
subst 8556 1761 8557 8564 8568
subst 8556 8557 8551 8558 8569
= 8552 13
spec 1864 5 1865
refl 1783
law 8573
subst 8571 1782 4442 8572 8574
subst 8554 8029 8551 8570 8575
subst 8553 1783 8551 8576 8574
+ 126 13
+ 481 1149
= 8579 1
+ 5 1461
= 8581 8
refl 8443
law 8583
subst 8582 1782 4442 8572 8584
spec 4054 1 4055
spec 7605 5 8586
subst 8580 8443 8551 8585 8587
= 8541 1862
refl 1760
law 8590
subst 8589 8 13 6561 8591
subst 8542 8578 8551 8588 8592
subst 8542 8551 1783 8577 8593
subst 8543 1782 111 8550 8594
subst 8542 112 17 8091 8595
mp 8539 8540 8596
intro 8597
mp 5256 978 8598
intro 8599
gen 8600
mp 115 978 8601
intro 8602
dne 8603
mp 4626 978 8604
intro 8605
gen 8606
mp 115 978 8607
intro 8608
dne 8609
intro 8610
intro 8611
gen 8612
gen 8613
gen 8614
mp 125 8538 8615
intro 8616
= 1001 1
spec 105 0 978
subst 1014 5 1 978 4913
mp 8618 8619 8620
intro 8621
intro 8622
gen 8623
gen 8624
mp 110 8617 8625
intro 8626
= 7032 192
spec 99 51 978
= 1 6
subst 8630 192 215 7106 7781
subst 7094 215 192 8631 7090
mp 8628 8629 8632
intro 8633
gen 8634
mp 102 8627 8635
intro 8636
spec 94 1 978
mp 3 8638 5497
intro 8639
gen 8640
mp 97 8637 8641
intro 8642
= 1137 1
spec 89 0 978
mp 8644 8645 7098
intro 8646
gen 8647
mp 92 8643 8648
intro 8649
* 1 0
= 8651 0
spec 84 0 978
mul0 1
law 8654
mp 8652 8653 8655
intro 8656
gen 8657
mp 87 8650 8658
intro 8659
* 319 5
= 8661 1
* 1 18
* 5 319
= 8664 1
+ 4994 64
+ 8068 8108
= 8667 1
+ 70 64
+ 147 8108
= 8670 5130
spec 66 1 978
spec 65 5 8672
refl 8669
law 8674
subst 8671 64 59 8673 8675
+ 1 8108
= 8667 8677
spec 65 17 8672
refl 8666
law 8680
subst 8678 4994 70 8679 8681
subst 8668 8669 77 8676 8682
* 5 112
+ 8068 59
= 8684 8685
spec 74 1 978
spec 73 17 8687
spec 8686 5 8688
subst 8665 8666 77 8683 8689
* 319 1
* 1 319
= 8691 8692
spec 66 18 978
spec 8693 1 8694
subst 8662 8663 77 8690 8695
gen 8696
gen 8697
gen 8698
mp 81 8660 8699
intro 8700
* 17 7804
* 17 192
+ 69 8703
= 8702 8704
imp 72 8705
all 8706
* 5 1137
+ 59 3166
= 8708 8709
ind 72
* 17 1001
= 8712 1
= 69 1
+ 59 0
+ 69 0
= 8716 250
= 1 3170
refl 3166
law 8719
subst 8718 3166 0 3178 8720
refl 8715
law 8722
subst 8717 0 3166 8721 8723
= 1 8716
add0 59
law 8726
subst 8725 8715 59 8727 8723
subst 8714 8715 8709 8724 8728
= 8712 70
refl 8708
law 8731
subst 8730 1137 1 7098 8732
subst 8713 59 8709 8729 8733
mp 8710 8711 8734
* 111 7818
= 8736 1
* 17 9
s 18
* 111 8739
= 8740 1
+ 68 17
* 111 18
+ 8743 111
= 8744 1
+ 71 17
+ 448 147
+ 8747 111
= 8748 1
+ 70 17
+ 69 8750
+ 147 111
+ 448 8752
= 8753 449
* 111 6
= 1 8755
mulS 17 1
law 8757
refl 8703
law 8759
subst 8756 8703 8750 8758 8760
refl 8751
law 8762
subst 8754 8750 8703 8761 8763
+ 8747 1
+ 448 5130
= 8765 8766
+ 5542 1
+ 507 8
= 8768 8769
all 8770
spec 23 69 978
spec 8771 70 8772
spec 8767 17 8773
subst 8749 8751 8704 8764 8774
= 8744 1140
refl 8742
law 8777
subst 8776 68 71 978 8778
subst 8745 8746 8704 8775 8779
mulS 17 8
law 8781
subst 8741 8742 8704 8780 8782
= 8736 271
addS 5 1
law 8785
refl 8702
law 8787
subst 8784 7804 9 8786 8788
subst 8737 8738 8704 8783 8789
intro 8790
gen 8791
mp 8707 8735 8792
gen 8793
gen 8794
mp 75 8701 8795
intro 8796
* 5 192
* 192 5
= 8798 8799
imp 65 8800
all 8801
= 8651 48
ind 65
= 3166 1
= 1 682
refl 48
law 8807
subst 8806 48 0 3889 8808
subst 8805 0 48 8809 8655
mp 8803 8804 8810
* 17 6
= 8812 1
+ 59 5
+ 69 17
= 8815 1
+ 64 5
* 6 17
= 1 8818
spec 62 1 978
spec 61 5 8820
refl 8799
law 8822
subst 8819 8799 8817 8821 8823
= 8815 42
refl 8814
law 8826
subst 8825 59 64 978 8827
subst 8816 8817 8799 8824 8828
mulS 5 1
law 8830
subst 8813 8814 8799 8829 8831
intro 8832
gen 8833
mp 8802 8811 8834
gen 8835
mp 67 8797 8836
intro 8837
* 6 192
+ 8798 192
= 8839 8840
imp 61 8841
all 8842
+ 8651 0
= 7362 8844
ind 61
= 7366 1
= 1 3167
add0 8651
law 8849
refl 8844
law 8851
subst 8848 8844 8651 8850 8852
= 1 3166
refl 8651
law 8855
subst 8854 8651 0 8655 8856
subst 2500 8651 8844 8853 8857
subst 8847 0 8844 8858 7370
mp 8845 8846 8859
* 167 6
= 8861 1
+ 5713 167
= 8863 1
+ 60 6
+ 69 5
+ 8866 167
= 8867 1
+ 60 5
s 8869
+ 8866 17
s 8871
= 8872 1
+ 8814 1
s 8874
+ 8815 5
s 8876
= 8877 1
+ 8814 192
+ 8815 6
= 8880 7806
= 1 8812
refl 8798
law 8883
subst 8882 8798 8814 8831 8884
refl 8879
law 8886
subst 8881 8814 8798 8885 8887
= 1 8880
addS 8814 1
law 8890
subst 8889 8879 8875 8891 8887
subst 8878 8879 8840 8888 8892
= 8872 192
+ 8866 1
+ 250 5
= 8895 8896
+ 5495 1
+ 449 5
= 8898 8899
all 8900
spec 29 59 978
spec 8901 1 8902
spec 8897 5 8903
refl 8870
law 8905
subst 8894 8869 8874 8904 8906
subst 8873 8875 8840 8893 8907
addS 60 5
law 8909
subst 8868 8870 8840 8908 8910
= 8863 7810
subst 8912 58 60 978 7497
subst 8864 8865 8840 8911 8913
mulS 6 1
law 8915
subst 8862 7495 8840 8914 8916
intro 8917
gen 8918
mp 8843 8860 8919
gen 8920
mp 63 8838 8921
intro 8922
* 51 192
= 8924 192
imp 56 8925
all 8926
* 51 0
= 8928 0
ind 56
mul0 51
law 8931
mp 8929 8930 8932
* 51 6
= 8934 1
+ 55 51
+ 6911 51
= 8937 1
+ 55 0
s 8939
+ 6911 0
s 8941
= 8942 1
s 55
s 6911
= 8945 192
refl 8944
law 8947
subst 8946 55 1 978 8948
= 8942 192
add0 55
law 8951
refl 8940
law 8953
subst 8950 8939 55 8952 8954
subst 8943 8944 192 8949 8955
addS 55 0
law 8957
subst 8938 8940 192 8956 8958
mulS 51 1
law 8960
subst 8935 8936 192 8959 8961
intro 8962
gen 8963
mp 8927 8933 8964
mp 57 8923 8965
intro 8966
= 5222 1
+ 8651 1
+ 3166 5
= 8970 1
= 8970 13
refl 8969
law 8973
subst 8972 8651 0 8655 8974
subst 8971 2 1 5497 8975
mulS 1 0
law 8977
subst 8968 8969 1 8976 8978
gen 8979
mp 54 8967 8980
intro 8981
* 0 192
= 8983 0
imp 49 8984
all 8985
* 0 0
= 8987 0
ind 49
mul0 0
law 8990
mp 8988 8989 8991
* 0 6
= 8993 1
+ 48 0
+ 682 0
= 8996 1
add0 48
law 8998
subst 8997 48 0 978 8999
mulS 0 1
law 9001
subst 8994 8995 0 9000 9002
intro 9003
gen 9004
mp 8986 8992 9005
mp 50 8982 9006
intro 9007
= 112 25
imp 9009 3206
= 127 8
imp 9011 1229
all 9012
spec 40 17 978
spec 9013 5 9014
spec 9010 1 9015
= 630 1
spec 14 5 7089
subst 9017 13 8 9018 978
subst 4801 42 8 9019 4098
mp 36 9016 9020
intro 9021
gen 9022
gen 9023
gen 9024
mp 47 9008 9025
intro 9026
+ 17 192
= 9028 7804
imp 9029 37
imp 38 9030
all 9031
= 1001 1137
imp 9033 103
ind 38
subst 1014 1137 1 7098 978
subst 318 1001 1 9036 4916
intro 9037
mp 9034 9035 9038
= 7882 9
inj 25 8
law 9041
+ 111 6
= 9043 1
subst 9044 7804 9 8786 978
= 1 9043
addS 17 1
law 9047
refl 9028
law 9049
subst 9046 9028 7882 9048 9050
subst 7885 9028 9 9045 9051
mp 9040 9042 9052
mp 36 978 9053
intro 9054
intro 9055
gen 9056
mp 9032 9039 9057
gen 9058
gen 9059
mp 41 9027 9060
intro 9061
+ 111 18
= 9063 1
+ 319 5
= 9065 1
+ 1149 1
+ 17 112
= 620 9068
spec 8008 17 8009
spec 9069 1 9070
= 9065 13
refl 19
law 9073
subst 9072 18 1149 4543 9074
subst 9066 9067 31 9071 9075
= 1 9065
+ 319 1
+ 111 25
= 9078 9079
spec 1785 5 1786
spec 9080 1 9081
subst 9077 19 20 9082 9074
subst 9064 19 31 9076 9083
gen 9084
gen 9085
gen 9086
mp 35 9062 9087
intro 9088
+ 17 13
+ 134 17
= 1 9091
spec 1785 1 1786
spec 8007 5 9093
refl 26
law 9095
subst 9092 26 9090 9094 9096
= 9063 112
refl 20
law 9099
subst 9098 8 13 6561 9100
subst 9064 9090 26 9097 9101
subst 9066 20 26 9102 9082
gen 9103
gen 9104
gen 9105
mp 30 9089 9106
intro 9107
+ 18 192
+ 17 7804
= 9109 9110
imp 21 9111
all 9112
+ 8 0
+ 5 1137
= 9114 9115
ind 21
+ 18 0
= 9118 1
= 18 25
= 1 1001
refl 1137
law 9122
subst 9121 1137 1 7098 9123
subst 9120 1 1137 9124 1102
add0 8
law 9126
subst 9119 8 9115 9125 9127
mp 9116 9117 9128
+ 319 6
= 9130 1
s 19
s 9065
= 9133 1
s 20
s 9063
= 9136 1
+ 17 9
+ 111 8739
= 9139 112
= 1 7818
subst 9141 7804 9 8786 7859
refl 9138
law 9143
subst 9140 9 7804 9142 9144
= 1 9139
addS 17 8
law 9147
subst 9146 9138 9135 9148 9144
subst 9137 9138 9110 9145 9149
= 9133 192
refl 9132
law 9152
subst 9151 19 20 978 9153
subst 9134 9135 9110 9150 9154
addS 18 1
law 9156
subst 9131 9132 9110 9155 9157
intro 9158
gen 9159
mp 9113 9129 9160
gen 9161
gen 9162
mp 24 9108 9163
intro 9164
+ 192 5
= 7804 9166
imp 14 9167
all 9168
= 1137 2
ind 14
= 1 6596
refl 2
law 9173
subst 9172 2 1 5497 9174
subst 8618 1 2 9175 7098
mp 9170 9171 9176
= 8739 1
s 13
+ 6 17
= 1 9180
spec 11 1 978
spec 10 5 9182
refl 9166
law 9184
subst 9181 9166 9179 9183 9185
= 8739 192
refl 9
law 9188
subst 9187 8 13 978 9189
subst 9178 9179 9166 9186 9190
subst 7819 9 9166 9191 8786
intro 9192
gen 9193
mp 9169 9177 9194
gen 9195
mp 16 9165 9196
intro 9197
+ 6 192
s 7804
= 9199 9200
imp 10 9201
all 9202
+ 192 0
= 9204 7095
ind 10
+ 6 0
= 9207 1
subst 7759 1 1137 9124 7781
add0 192
law 9210
subst 9208 192 7095 9209 9211
mp 9205 9206 9212
+ 167 6
= 9214 1
s 7
s 7820
= 9217 1
s 9
s 8739
= 9220 192
refl 9219
law 9222
subst 9221 9 7804 9142 9223
= 9217 192
refl 9216
law 9226
subst 9225 7 9 978 9227
subst 9218 9219 9200 9224 9228
addS 6 1
law 9230
subst 9215 9216 9200 9229 9231
intro 9232
gen 9233
mp 9203 9213 9234
gen 9235
mp 12 9198 9236
intro 9237
+ 0 192
= 9239 192
imp 3 9240
all 9241
= 3173 0
ind 3
mp 9243 9244 3175
+ 0 6
= 9246 1
s 2
s 6596
= 9249 192
refl 9248
law 9251
subst 9250 2 1 978 9252
addS 0 1
law 9254
subst 9247 9248 192 9253 9255
intro 9256
gen 9257
mp 9242 9245 9258
mp 4 9238 9259"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))))))) → (n1 = 0))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))))))) → (n1 = 0)))))) :=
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
