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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
v n2
* 10 11
= 3 12
imp 13 6
all 14
imp 15 6
* 10 4
= 3 17
imp 16 18
+ 12 2
= 20 1
imp 21 6
all 22
imp 23 6
= 2 0
imp 24 25
imp 26 6
imp 19 27
imp 28 6
* 10 2
= 30 4
imp 31 6
all 32
imp 33 6
imp 29 34
all 35
imp 36 6
imp 9 37
all 38"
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
* 113 17
+ 119 1
* 98 5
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
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 133 5
imp 147 80
all 148
imp 149 80
imp 90 80
imp 150 151
all 152
all 153
= 1 0
imp 155 80
s 1
= 5 157
imp 158 80
all 159
imp 160 80
imp 156 161
all 162
imp 94 80
= 8 17
imp 165 80
all 166
imp 167 80
imp 164 168
all 169
all 170
imp 151 150
imp 94 172
all 173
all 174
imp 168 90
imp 94 176
all 177
all 178
= 25 98
imp 180 80
all 181
imp 182 80
imp 183 165
imp 103 155
imp 185 80
imp 184 186
imp 187 80
imp 188 80
all 189
imp 190 80
all 191
all 192
+ 51 1
= 194 5
imp 195 80
all 196
imp 197 80
imp 198 161
all 199
= 7 17
imp 201 80
all 202
imp 203 80
imp 164 204
all 205
all 206
s 51
* 208 1
* 208 5
+ 210 51
= 209 211
imp 212 80
all 213
all 214
imp 214 80
imp 216 80
all 217
* 208 17
= 194 219
imp 220 80
all 221
imp 222 80
= 194 210
imp 223 224
+ 219 1
= 226 51
imp 227 80
all 228
imp 229 80
imp 230 155
imp 231 80
imp 225 232
imp 233 80
imp 234 80
all 235
* 208 98
= 25 237
imp 238 80
all 239
imp 240 80
= 8 219
imp 241 242
+ 237 1
= 244 17
imp 245 80
all 246
imp 247 80
imp 248 155
imp 249 80
imp 243 250
imp 251 80
imp 252 80
all 253
imp 254 80
hyp
spec 192 209 256
spec 255 51 257
= 209 5
imp 259 80
all 260
imp 261 80
= 17 157
imp 263 80
all 264
= 194 17
imp 266 80
all 267
imp 268 80
spec 199 5 256
mp 269 270 256
= 209 17
imp 272 80
all 273
imp 274 80
imp 275 80
imp 262 80
+ 209 51
+ 51 278
+ 51 5
= 279 280
+ 1 211
= 282 42
= 211 17
imp 283 284
+ 219 51
+ 1 286
= 287 13
= 286 5
imp 288 289
all 290
spec 46 278 256
spec 291 5 292
spec 285 51 293
+ 51 211
= 295 1
* 208 157
* 208 6
= 298 1
+ 51 17
= 1 300
= 194 237
imp 302 80
all 303
imp 304 80
= 280 219
imp 305 306
= 244 51
imp 308 80
all 309
imp 310 80
= 5 0
imp 311 312
imp 313 80
imp 307 314
mp 307 256 256
intro 316
intro 317
mp 315 256 318
intro 319
dne 320
* 208 51
+ 322 1
= 323 237
imp 324 80
all 325
imp 326 80
= 194 322
imp 328 80
all 329
imp 330 80
= 323 5
imp 332 80
all 333
imp 334 80
imp 335 198
imp 331 336
imp 94 198
imp 269 338
all 339
spec 111 51 256
spec 340 322 341
spec 337 219 342
+ 51 51
= 344 322
spec 329 51 256
= 1 322
= 322 1
* 344 51
= 349 1
* 51 51
+ 351 351
= 352 1
+ 51 351
= 354 194
spec 53 51 256
refl 354
law 357
subst 355 351 51 356 358
+ 1 351
= 352 360
refl 352
law 362
subst 361 351 51 356 363
subst 353 354 344 359 364
* 344 1
+ 52 52
= 366 367
* 280 1
+ 52 56
= 369 370
all 371
spec 77 51 256
spec 372 51 373
spec 368 51 374
subst 350 352 344 365 375
* 1 51
= 322 377
= 1 344
= 344 1
+ 51 0
s 381
= 382 157
add0 51
law 384
refl 382
law 386
subst 383 381 51 385 387
addS 51 0
law 389
subst 380 382 208 388 390
refl 344
law 392
subst 379 344 208 391 393
refl 322
law 395
subst 378 208 344 394 396
subst 348 349 344 376 397
subst 347 322 344 398 396
mp 345 346 399
intro 400
mp 331 343 401
= 194 98
imp 403 80
all 404
imp 405 80
+ 208 1
= 407 208
imp 408 80
all 409
imp 410 80
= 323 210
imp 412 80
all 413
imp 414 80
imp 198 415
imp 411 416
= 226 210
imp 418 80
all 419
imp 420 80
imp 94 421
imp 411 422
all 423
= 407 98
imp 425 80
all 426
imp 427 80
= 226 121
imp 429 80
all 430
imp 431 80
imp 94 432
imp 428 433
all 434
all 435
spec 130 208 256
spec 436 208 437
spec 424 51 438
spec 417 17 439
spec 83 208 256
mp 411 440 441
mp 406 442 256
mp 327 402 443
mp 305 321 444
refl 280
law 446
subst 301 280 219 445 447
= 298 209
= 1 98
refl 17
law 451
subst 450 17 157 256 452
refl 297
law 454
subst 449 157 17 453 455
subst 299 219 280 448 456
+ 1 1
+ 51 458
+ 51 459
= 1 298
* 344 194
* 344 280
= 463 1
+ 194 194
+ 280 280
= 466 1
+ 1 194
+ 51 468
+ 5 280
+ 51 470
= 471 194
+ 5 194
+ 51 8
= 473 474
spec 34 1 256
spec 33 51 476
spec 475 1 477
refl 469
law 479
subst 472 468 459 478 480
+ 280 1
= 482 474
all 483
spec 23 51 256
spec 484 1 485
spec 483 194 486
subst 467 469 460 481 487
* 51 194
+ 489 489
* 51 280
+ 491 491
= 492 1
+ 194 489
+ 280 491
= 495 482
= 491 1
+ 351 52
* 51 5
+ 351 499
= 500 1
+ 51 52
+ 51 499
= 503 194
spec 53 1 256
refl 502
law 506
subst 504 52 1 505 507
+ 1 499
= 500 509
refl 498
law 511
subst 510 351 51 356 512
subst 501 502 194 508 513
= 489 498
* 51 8
+ 499 52
= 516 517
all 518
spec 71 51 256
spec 519 51 520
spec 515 1 521
subst 497 498 194 514 522
refl 494
law 524
subst 496 489 194 523 525
+ 1 491
= 492 527
refl 490
law 529
subst 528 489 194 523 530
subst 493 494 465 526 531
spec 368 194 374
subst 464 490 465 532 533
subst 464 465 460 488 534
* 344 157
* 344 6
= 537 366
= 6 1
+ 1 51
spec 15 1 256
spec 14 51 541
+ 5 51
= 1 543
= 543 1
+ 1 0
s 546
+ 5 0
s 548
= 549 157
add0 1
law 551
refl 547
law 553
subst 550 546 1 552 554
addS 1 0
law 556
subst 545 547 157 555 557
refl 540
law 559
subst 544 540 157 558 560
subst 539 540 194 542 561
refl 536
law 563
subst 538 157 194 562 564
* 1 6
= 298 566
subst 567 208 344 394 455
subst 299 536 462 565 568
subst 299 462 460 535 569
subst 461 297 460 570 455
= 295 194
= 211 1
+ 458 51
+ 5 5
+ 575 51
= 576 1
+ 1 540
+ 5 543
= 579 8
refl 578
law 581
subst 580 540 194 542 582
+ 575 1
+ 5 8
= 584 585
spec 23 1 256
spec 22 1 587
spec 586 51 588
subst 577 578 468 583 589
subst 577 468 459 478 590
= 211 540
= 210 1
* 344 5
= 594 1
+ 499 499
= 596 1
+ 1 52
+ 5 499
= 599 8
refl 598
law 601
subst 600 52 1 505 602
= 596 509
refl 367
law 605
subst 604 52 1 505 606
subst 597 598 458 603 607
spec 368 1 374
subst 595 367 458 608 609
= 210 61
refl 209
law 612
subst 611 208 344 394 613
subst 593 366 458 610 614
refl 278
law 616
subst 592 209 458 615 617
subst 573 574 459 591 618
refl 279
law 620
subst 572 278 459 619 621
subst 296 460 297 571 622
subst 296 297 280 457 623
mp 281 294 624
spec 217 1 256
subst 277 278 5 625 626
mp 276 256 627
intro 628
gen 629
mp 265 271 630
intro 631
dne 632
imp 305 220
imp 311 155
imp 635 80
imp 634 636
imp 637 80
imp 638 262
spec 639 1 256
mp 234 640 256
mp 262 633 641
mp 80 256 642
intro 643
gen 644
mp 236 258 645
intro 646
dne 647
intro 648
intro 649
gen 650
intro 651
= 209 286
imp 653 80
spec 214 5 256
spec 654 1 655
mp 212 656 256
mp 80 256 657
intro 658
gen 659
mp 214 256 660
intro 661
dne 662
intro 663
gen 664
mp 218 652 665
intro 666
imp 168 80
s 286
+ 669 1
= 670 286
imp 671 80
all 672
imp 673 80
spec 145 211 256
+ 286 1
= 676 286
imp 677 80
all 678
imp 679 80
+ 237 51
s 681
+ 682 1
= 683 681
imp 684 80
all 685
imp 686 80
+ 681 1
= 688 5
imp 689 80
all 690
imp 691 80
= 683 5
imp 693 80
all 694
imp 695 80
imp 692 696
imp 687 697
* 208 113
+ 699 51
s 700
+ 701 1
= 702 17
imp 703 80
all 704
imp 705 80
= 702 5
imp 707 80
all 708
imp 709 80
imp 94 710
imp 706 711
all 712
s 211
spec 111 714 256
spec 713 211 715
spec 698 211 716
* 208 132
+ 718 1
= 719 286
imp 720 80
all 721
imp 722 80
= 670 718
imp 724 80
all 725
imp 726 80
s 98
* 208 728
= 683 729
imp 730 80
all 731
imp 732 80
+ 729 1
= 734 5
imp 735 80
all 736
imp 737 80
imp 738 696
imp 733 739
spec 713 298 715
spec 740 211 741
= 714 298
= 669 1
imp 744 696
spec 96 714 256
spec 745 298 746
+ 51 575
+ 51 748
= 1 718
= 718 1
* 344 300
= 752 1
+ 300 300
= 754 1
+ 17 300
+ 51 756
= 757 194
+ 17 194
+ 51 25
= 759 760
+ 98 8
+ 5 99
= 762 763
all 764
spec 34 5 256
spec 765 51 766
spec 761 5 767
refl 471
law 769
subst 758 470 748 768 770
+ 300 1
= 772 760
spec 484 5 485
spec 773 280 774
subst 755 471 749 771 775
* 51 300
+ 777 777
= 778 1
+ 300 777
= 780 772
= 777 1
* 51 17
+ 351 783
= 784 1
+ 51 783
= 786 194
spec 53 5 256
refl 503
law 789
subst 787 499 5 788 790
+ 1 783
= 784 792
refl 500
law 794
subst 793 351 51 356 795
subst 785 503 280 791 796
spec 515 5 521
subst 782 500 280 797 798
refl 495
law 800
subst 781 491 280 799 801
+ 1 777
= 778 803
refl 492
law 805
subst 804 491 280 799 806
subst 779 495 466 802 807
spec 368 280 374
subst 753 492 466 808 809
subst 753 466 749 776 810
* 344 132
= 812 366
= 132 1
= 25 42
spec 15 5 256
spec 815 51 816
+ 17 51
= 1 818
= 818 1
+ 17 0
s 821
= 822 157
add0 5
law 824
refl 549
law 826
subst 823 548 5 825 827
addS 5 0
law 829
subst 820 549 6 828 830
refl 543
law 832
subst 819 543 6 831 833
subst 814 543 280 817 834
refl 537
law 836
subst 813 6 280 835 837
* 1 132
= 718 839
refl 298
law 841
subst 840 208 344 394 842
subst 751 537 463 838 843
subst 751 463 749 811 844
subst 750 298 749 845 842
+ 748 51
+ 17 17
+ 51 848
+ 849 51
= 850 1
+ 51 576
+ 848 51
+ 51 853
= 854 194
= 853 1
+ 17 818
= 857 25
refl 579
law 859
subst 858 543 280 817 860
+ 848 1
+ 17 25
= 862 863
+ 98 5
+ 865 1
= 866 762
all 867
spec 23 5 256
spec 868 5 869
spec 864 51 870
subst 856 579 470 861 871
subst 856 470 748 768 872
refl 852
law 874
subst 855 576 748 873 875
+ 849 1
+ 51 862
= 877 878
spec 484 575 485
spec 879 51 880
subst 851 852 749 876 881
s 748
= 1 850
+ 748 0
s 885
+ 849 0
s 887
= 888 157
add0 748
law 890
refl 886
law 892
subst 889 885 748 891 893
addS 748 0
law 895
subst 851 886 883 894 896
refl 847
law 898
subst 884 847 883 897 899
= 669 157
= 286 1
= 286 540
= 219 1
* 344 17
= 905 1
+ 783 783
= 907 1
+ 17 783
= 909 25
refl 599
law 911
subst 910 499 5 788 912
= 907 792
refl 596
law 915
subst 914 499 5 788 916
subst 908 599 575 913 917
spec 368 5 374
subst 906 596 575 918 919
* 1 17
= 219 921
refl 210
law 923
subst 922 208 344 394 924
subst 904 594 575 920 925
refl 211
law 927
subst 903 210 575 926 928
subst 902 576 748 873 929
refl 714
law 931
subst 901 211 748 930 932
subst 744 883 847 900 933
subst 744 847 749 882 934
subst 744 749 298 846 935
mp 743 747 936
mp 727 742 937
+ 210 1
= 939 286
imp 940 80
all 941
imp 942 80
= 719 210
imp 944 80
all 945
imp 946 80
= 734 219
imp 948 80
all 949
imp 950 80
= 226 5
imp 952 80
all 953
imp 954 80
imp 955 738
imp 951 956
s 113
* 208 958
+ 959 1
= 960 17
imp 961 80
all 962
imp 963 80
= 960 5
imp 965 80
all 966
imp 967 80
imp 94 968
imp 964 969
all 970
spec 111 298 256
spec 971 209 972
spec 957 211 973
+ 728 1
= 975 5
imp 976 80
all 977
imp 978 80
= 734 210
imp 980 80
all 981
imp 982 80
imp 979 983
imp 411 984
spec 424 6 438
spec 985 1 986
mp 411 987 441
spec 206 1 256
spec 205 5 989
mp 668 990 256
mp 150 988 991
mp 947 974 992
imp 593 955
spec 96 209 256
spec 994 211 995
mp 212 996 256
mp 943 993 997
mp 723 938 998
mp 674 717 999
spec 83 211 256
mp 680 1000 1001
mp 674 675 1002
mp 80 256 1003
intro 1004
s 219
+ 1006 1
= 1007 219
imp 1008 80
all 1009
imp 1010 80
spec 145 210 256
= 226 219
imp 1013 80
all 1014
imp 1015 80
s 237
+ 1017 1
= 1018 237
imp 1019 80
all 1020
imp 1021 80
= 244 5
imp 1023 80
all 1024
imp 1025 80
= 1018 5
imp 1027 80
all 1028
imp 1029 80
imp 1026 1030
imp 1022 1031
s 699
+ 1033 1
= 1034 17
imp 1035 80
all 1036
imp 1037 80
= 1034 5
imp 1039 80
all 1040
imp 1041 80
imp 94 1042
imp 1038 1043
all 1044
s 210
spec 111 1046 256
spec 1045 210 1047
spec 1032 210 1048
= 939 219
imp 1050 80
all 1051
imp 1052 80
= 1007 210
imp 1054 80
all 1055
imp 1056 80
= 1018 219
imp 1058 80
all 1059
imp 1060 80
imp 955 1030
imp 1061 1062
spec 1045 209 1047
spec 1063 210 1064
= 1046 209
= 1006 1
imp 1067 1030
spec 96 1046 256
spec 1068 209 1069
= 1 210
subst 1071 209 211 256 613
= 1 286
subst 1073 211 748 930 928
s 575
= 1 853
+ 575 0
s 1077
+ 848 0
s 1079
= 1080 157
add0 575
law 1082
refl 1078
law 1084
subst 1081 1077 575 1083 1085
addS 575 0
law 1087
subst 856 1078 1075 1086 1088
refl 576
law 1090
subst 1076 576 1075 1089 1091
= 1006 157
refl 1046
law 1094
subst 1093 210 575 926 1095
subst 1067 1075 576 1092 1096
subst 1067 576 748 873 1097
subst 1067 748 211 1074 1098
subst 1067 211 209 1072 1099
mp 1066 1070 1100
mp 1057 1065 1101
spec 424 1 438
spec 423 5 1103
mp 411 1104 441
mp 168 1105 256
mp 1053 1102 1106
mp 1011 1049 1107
spec 83 210 256
mp 1016 1108 1109
mp 1011 1012 1110
mp 80 256 1111
intro 1112
mp 668 1005 1113
intro 1114
dne 1115
intro 1116
gen 1117
gen 1118
mp 215 667 1119
intro 1120
= 1 5
imp 1122 80
spec 174 1 256
spec 173 5 1124
imp 107 80
= 8 98
imp 1127 80
all 1128
imp 1129 80
imp 1126 1130
spec 170 5 256
spec 1131 1 1132
mp 164 1133 256
mp 168 1125 1134
= 17 1
imp 1136 107
spec 96 5 256
spec 1137 1 1138
refl 1
law 1140
subst 1122 1 5 256 1141
mp 90 1139 1142
mp 94 256 1143
intro 1144
mp 1123 1135 1145
intro 1146
gen 1147
gen 1148
mp 207 1121 1149
intro 1150
spec 162 1 256
= 0 1
imp 1153 80
imp 198 1154
spec 153 0 256
spec 1155 1 1156
mp 198 1157 256
subst 1122 1 0 256 1141
mp 1153 1158 1159
intro 1160
mp 156 1152 1161
intro 1162
gen 1163
mp 200 1151 1164
intro 1165
= 99 113
imp 1167 80
all 1168
imp 1169 80
imp 1170 180
imp 118 155
imp 1172 80
imp 1171 1173
imp 1174 80
imp 1175 80
all 1176
imp 1177 80
spec 1176 1 256
intro 256
mp 184 256 1180
mp 103 256 256
intro 1182
dne 1183
intro 1184
mp 185 1181 1185
intro 1186
mp 188 1179 1187
intro 1188
mp 1178 256 1189
intro 1190
gen 1191
mp 167 1134 1192
intro 1193
dne 1194
mp 191 256 1195
intro 1196
= 546 5
imp 168 1198
= 0 0
imp 94 1200
imp 1201 80
imp 1199 1202
imp 1203 80
spec 189 0 256
= 548 1
spec 178 1 256
spec 177 5 1207
mp 168 1208 256
mp 94 1209 256
subst 1206 1 5 1210 552
intro 1211
mp 1199 256 1212
refl 0
law 1214
intro 1215
mp 1201 1213 1216
intro 1217
mp 1204 1205 1218
intro 1219
mp 191 256 1220
intro 1221
mp 164 1197 1222
intro 1223
dne 1224
gen 1225
gen 1226
mp 193 1166 1227
intro 1228
= 133 17
imp 1230 80
all 1231
imp 1232 80
spec 145 5 256
= 975 17
imp 1235 80
all 1236
imp 1237 80
imp 94 979
imp 1238 1239
+ 958 1
= 1241 17
imp 1242 80
all 1243
imp 1244 80
= 1241 5
imp 1246 80
all 1247
imp 1248 80
imp 94 1249
imp 1245 1250
all 1251
spec 111 6 256
spec 1252 1 1253
spec 1240 5 1254
imp 1136 80
imp 1256 979
imp 107 1257
spec 174 5 256
spec 1258 1 1259
mp 94 1260 256
mp 151 1261 256
mp 150 1255 1262
mp 168 1263 256
mp 1233 1234 1264
intro 1265
dne 1266
intro 1267
intro 1268
gen 1269
gen 1270
mp 179 1229 1271
intro 1272
mp 156 1152 256
= 1241 98
imp 1275 80
all 1276
imp 1277 80
spec 1276 1 256
+ 958 5
= 1280 1
+ 113 17
= 1 1282
refl 865
law 1284
subst 1283 865 17 256 1285
subst 450 17 865 1286 452
= 1280 114
= 1 17
refl 5
law 1290
subst 1289 5 157 256 1291
+ 1 98
+ 51 1293
+ 98 157
+ 113 6
= 1 1296
= 1296 1
+ 98 194
+ 113 280
= 1300 1
+ 51 99
+ 113 5
+ 51 1303
= 1304 194
+ 1 113
= 114 1306
spec 15 98 256
spec 1307 1 1308
refl 1302
law 1310
subst 1305 99 1293 1309 1311
+ 113 194
+ 51 114
= 1313 1314
v n5
+ 1316 8
+ 1316 1
+ 5 1318
= 1317 1319
all 1320
spec 34 98 256
spec 1321 51 1322
spec 1315 1 1323
subst 1301 1302 1294 1312 1324
= 1296 114
refl 1295
law 1327
subst 1326 157 194 562 1328
subst 1298 1299 1294 1325 1329
subst 1297 1295 1294 1330 1328
+ 51 98
+ 1332 1
+ 51 113
+ 1334 5
= 1335 1
+ 1334 1
= 1337 1314
spec 484 98 485
spec 1338 1 1339
subst 1336 1302 1294 1312 1340
= 1280 13
= 958 1
+ 98 51
spec 1307 51 1308
+ 113 51
= 1 1346
= 1346 1
+ 98 0
s 1349
+ 113 0
s 1351
= 1352 157
add0 98
law 1354
refl 1350
law 1356
subst 1353 1349 98 1355 1357
addS 98 0
law 1359
subst 1348 1350 728 1358 1360
refl 1344
law 1362
subst 1347 1344 728 1361 1363
subst 1343 1344 1332 1345 1364
refl 975
law 1366
subst 1342 728 1332 1365 1367
subst 1281 1333 1294 1341 1368
subst 1281 1294 1295 1331 1369
subst 1288 157 5 1292 1370
subst 1281 865 17 1287 1371
mp 1235 1279 1372
intro 1373
mp 1278 256 1374
intro 1375
gen 1376
mp 160 1274 1377
intro 1378
dne 1379
mp 1238 256 1380
intro 1381
= 98 1
= 98 99
= 1 1349
add0 17
law 1386
refl 821
law 1388
subst 1385 821 17 1387 1389
subst 1384 0 1 1159 1390
subst 1383 25 5 256 1391
mp 37 256 1392
intro 1393
dne 1394
mp 1238 256 1395
intro 1396
mp 156 1382 1397
intro 1398
dne 1399
mp 1238 256 1400
intro 1401
gen 1402
mp 93 256 1403
intro 1404
dne 1405
intro 1406
intro 1407
gen 1408
gen 1409
mp 175 1273 1410
intro 1411
imp 150 80
= 8 132
imp 1414 80
all 1415
imp 1416 80
imp 1413 1417
all 1418
imp 170 1419
all 1420
imp 88 80
= 8 0
imp 1423 80
all 1424
imp 1425 80
imp 1422 1426
all 1427
ind 170
spec 88 1 256
mp 88 256 1430
intro 1431
dne 1432
intro 1433
gen 1434
mp 1428 1429 1435
= 25 728
imp 1437 80
all 1438
imp 1439 80
= 8 958
imp 1441 80
all 1442
imp 1443 80
spec 139 1 256
spec 138 17 1445
= 114 5
imp 1447 80
all 1448
imp 1449 80
imp 1450 80
= 8 113
imp 1452 80
all 1453
imp 1454 80
imp 1451 1455
spec 1456 1 256
= 1241 6
imp 1458 80
all 1459
imp 1460 80
imp 1450 1461
spec 139 17 256
spec 1462 1 1463
mp 107 1464 256
subst 1249 157 5 1292 1465
mp 1238 256 1466
intro 1467
mp 1126 1457 1468
mp 1130 1446 1469
subst 1444 157 5 1292 1470
mp 1440 256 1471
intro 1472
gen 1473
mp 160 1274 1474
intro 1475
dne 1476
mp 1417 256 1477
intro 1478
= 8 728
imp 1480 80
all 1481
imp 1482 80
spec 88 6 256
subst 1483 0 1 1159 1484
mp 1417 256 1485
intro 1486
mp 156 1479 1487
intro 1488
dne 1489
intro 1490
gen 1491
intro 1492
gen 1493
mp 1421 1436 1494
mp 171 1412 1495
intro 1496
= 157 0
imp 1498 80
= 6 157
imp 1500 80
all 1501
imp 1502 80
imp 1499 1503
imp 162 1504
all 1505
imp 1200 80
= 0 157
imp 1508 80
all 1509
imp 1510 80
imp 1507 1511
ind 162
mp 1200 256 1215
intro 1514
dne 1515
intro 1516
mp 1512 1513 1517
= 157 157
spec 1501 1 256
refl 157
law 1521
mp 1519 1520 1522
intro 1523
intro 1524
intro 1525
gen 1526
mp 1506 1518 1527
mp 163 1497 1528
intro 1529
mp 150 1255 256
spec 96 1 256
spec 95 5 1532
subst 1289 5 1 256 1291
mp 1122 1533 1534
mp 168 1531 1535
mp 1233 1234 1536
intro 1537
intro 1538
gen 1539
gen 1540
mp 154 1530 1541
intro 1542
nz 1
law 1544
+ 5 157
= 1546 548
+ 1 6
= 1548 546
= 6 0
imp 1549 1550
+ 1 132
= 1552 13
= 132 5
imp 1553 1554
all 1555
spec 46 157 256
spec 1556 0 1557
spec 1551 5 1558
+ 17 6
= 1560 1
+ 132 5
= 1562 1
= 1 821
refl 548
law 1565
subst 1564 548 5 825 1566
subst 1563 5 548 1567 256
+ 51 13
= 1 1562
+ 300 5
= 1571 1
+ 51 18
= 1573 194
spec 815 1 816
refl 474
law 1576
subst 1574 8 13 1575 1577
spec 773 1 774
subst 1572 474 1569 1578 1579
= 1562 13
refl 7
law 1582
subst 1581 6 280 835 1583
subst 1563 482 1569 1580 1584
subst 1570 7 1569 1585 1583
+ 17 280
= 1587 1
spec 761 1 767
subst 1588 474 1569 1578 1589
= 1560 25
refl 1546
law 1592
subst 1591 157 194 562 1593
subst 1561 473 1569 1590 1594
subst 1561 1569 7 1586 1595
subst 1561 7 548 1568 1596
mp 1547 1559 1597
mp 1498 1545 1598
mp 80 256 1599
intro 1600
gen 1601
mp 143 256 1602
intro 1603
dne 1604
intro 1605
gen 1606
mp 146 1543 1607
intro 1608
= 975 132
imp 1610 80
all 1611
imp 1612 80
spec 1611 1 256
+ 728 5
= 1615 157
= 1 865
refl 25
law 1618
subst 1617 25 5 256 1619
subst 1289 5 25 1620 1291
= 1615 1
+ 51 42
s 25
s 865
= 1 1625
= 1625 1
+ 42 51
+ 5 98
+ 1629 51
= 1630 1
+ 1 300
spec 475 17 477
+ 1 818
+ 5 1344
= 1635 8
= 99 1293
spec 15 17 256
spec 1637 51 1638
refl 1634
law 1640
subst 1636 818 300 1639 1641
+ 1629 1
= 1643 763
spec 22 17 587
spec 1644 51 1645
subst 1631 1634 1632 1642 1646
subst 1631 1632 1623 1633 1647
s 42
= 1 1630
+ 42 0
s 1651
+ 1629 0
s 1653
= 1654 157
add0 42
law 1656
refl 1652
law 1658
subst 1655 1651 42 1657 1659
addS 42 0
law 1661
subst 1631 1652 1649 1660 1662
refl 1628
law 1664
subst 1650 1628 1649 1663 1665
= 1625 157
spec 1637 1 1638
refl 1624
law 1669
subst 1667 25 42 1668 1670
subst 1627 1649 1628 1666 1671
subst 1627 1628 1623 1648 1672
subst 1626 1624 1623 1673 1670
+ 1332 5
= 1675 1
+ 51 865
= 1677 194
refl 760
law 1679
subst 1678 25 42 1668 1680
= 1333 1302
spec 484 17 485
spec 1682 1 1683
subst 1676 760 1623 1681 1684
= 1615 13
= 728 1
= 1 1344
= 1344 1
= 1350 157
refl 822
law 1691
subst 1690 821 17 1387 1692
addS 17 0
law 1694
subst 1689 822 132 1693 1695
refl 818
law 1697
subst 1688 818 132 1696 1698
subst 1687 818 300 1639 1699
refl 133
law 1701
subst 1686 132 300 1700 1702
subst 1622 772 1623 1685 1703
subst 1622 1623 1624 1674 1704
subst 1616 25 5 1621 1705
mp 134 1614 1706
intro 1707
mp 1613 256 1708
intro 1709
gen 1710
mp 93 256 1711
intro 1712
dne 1713
intro 1714
gen 1715
gen 1716
mp 140 1609 1717
intro 1718
* 1316 98
+ 1720 1
= 1721 119
imp 1722 80
all 1723
imp 1724 80
v n6
* 1726 113
+ 1727 1
= 1728 1720
imp 1729 80
all 1730
imp 1731 80
* 5 98
* 113 1
+ 1733 1734
+ 1720 1735
= 1736 119
spec 1730 1735 256
* 17 113
+ 1739 61
+ 1727 1740
* 1 98
= 1741 1742
+ 1316 5
= 1 1316
+ 1726 17
= 1 1746
refl 1744
law 1748
subst 1747 1744 113 256 1749
refl 113
law 1751
subst 1745 113 1744 1750 1752
* 1746 5
+ 1739 1754
+ 1727 1755
* 1746 1
= 1756 1757
= 1 1303
refl 99
law 1760
subst 1759 99 17 256 1761
subst 450 17 99 1762 452
= 1756 1
* 1 1316
* 98 1316
+ 1733 1766
+ 1765 1767
+ 61 1768
* 1744 99
* 1746 1303
= 1 1771
= 1771 1
+ 5 1316
* 1774 1293
+ 17 1726
+ 5 113
* 1776 1777
= 1778 1
+ 61 1733
+ 1765 1766
+ 1780 1781
* 5 17
+ 1783 1739
* 5 1726
* 113 1726
+ 1785 1786
+ 1784 1787
= 1788 1
+ 1733 1781
+ 61 1790
+ 1739 1787
+ 1783 1792
+ 1783 1
= 1793 1794
+ 1785 1
+ 1739 1796
+ 1739 1
+ 1785 1798
= 1797 1799
+ 1766 8
+ 1766 1
+ 5 1802
= 1801 1803
all 1804
spec 34 1733 256
spec 1805 1765 1806
spec 1800 1766 1807
refl 1791
law 1809
subst 1795 1790 1768 1808 1810
+ 1784 1
+ 1783 1798
= 1812 1813
* 17 98
+ 1815 5
+ 1816 1
+ 1815 8
= 1817 1818
all 1819
spec 23 61 256
spec 1820 1733 1821
spec 1814 1781 1822
subst 1789 1791 1769 1811 1823
* 5 1293
* 1316 1293
+ 1825 1826
* 17 1777
* 1726 1777
+ 1828 1829
= 1830 1
+ 1780 1826
+ 1784 1829
= 1833 1812
= 1829 1
* 1316 1
+ 1836 1720
* 1726 5
+ 1838 1727
= 1839 1
+ 1765 1720
+ 1785 1727
= 1842 1796
* 1726 1
* 1 1726
= 1844 1845
spec 63 1316 256
spec 1846 98 1847
refl 1841
law 1849
subst 1843 1720 1766 1848 1850
+ 1 1727
= 1839 1852
spec 1846 1 1847
refl 1837
law 1855
subst 1853 1836 1765 1854 1856
subst 1840 1841 1781 1851 1857
* 1726 8
+ 1838 1844
= 1859 1860
v n7
* 1862 8
* 1862 5
* 1862 1
+ 1864 1865
= 1863 1866
all 1867
spec 71 1316 256
spec 1868 1 1869
spec 1861 98 1870
subst 1835 1837 1781 1858 1871
refl 1832
law 1873
subst 1834 1826 1781 1872 1874
+ 1 1829
= 1830 1876
= 1828 1
+ 56 1733
+ 66 1739
+ 1 1739
= 1880 1881
= 67 921
spec 63 5 256
spec 1883 1 1884
refl 1879
law 1886
subst 1882 56 61 1885 1887
* 98 8
* 98 1
+ 121 1890
= 1889 1891
all 1892
spec 71 5 256
spec 1893 1 1894
spec 69 98 1895
subst 1878 1879 1780 1888 1896
refl 1827
law 1898
subst 1877 1825 1780 1897 1899
subst 1831 1832 1782 1875 1900
* 1776 1
+ 67 1844
= 1902 1903
* 865 1
+ 1890 56
= 1905 1906
all 1907
spec 77 5 256
spec 1908 1316 1909
spec 1904 1293 1910
subst 1779 1827 1782 1901 1911
subst 1779 1782 1769 1824 1912
* 1774 99
* 1776 1303
= 1915 1902
refl 1914
law 1917
subst 1916 99 1293 1309 1918
* 1 1303
= 1771 1920
+ 1726 1
+ 1 1726
= 1922 1923
spec 15 1316 256
spec 1924 5 1925
refl 1770
law 1927
subst 1921 1744 1774 1926 1928
subst 1773 1914 1775 1919 1929
subst 1773 1775 1769 1913 1930
subst 1772 1770 1769 1931 1928
+ 1765 1733
+ 61 1933
+ 1766 1934
+ 1785 1739
+ 1783 1936
+ 1786 1937
= 1938 1
+ 1766 1933
+ 61 1940
+ 1786 1936
+ 1783 1942
= 1943 1794
= 1942 1
+ 1766 1733
+ 1765 1946
+ 1786 1739
+ 1785 1948
= 1949 1796
+ 1786 1
+ 1 1786
= 1951 1952
spec 15 1766 256
spec 1953 1733 1954
refl 1947
law 1956
subst 1950 1946 1767 1955 1957
+ 1786 1796
+ 1785 1951
= 1959 1960
* 1316 1862
+ 1962 8
+ 1962 1
+ 5 1964
= 1963 1965
all 1966
spec 34 1766 256
spec 1967 1765 1968
spec 1961 1733 1969
subst 1945 1947 1768 1958 1970
refl 1941
law 1972
subst 1944 1940 1768 1971 1973
+ 1786 1794
+ 1783 1951
= 1975 1976
spec 1967 61 1968
spec 1977 1933 1978
subst 1939 1941 1769 1974 1979
* 1744 1
+ 1733 1981
+ 1766 1982
+ 1786 1755
= 1984 1951
= 1755 1
+ 61 1765
+ 1733 1987
+ 1783 1785
+ 1739 1989
= 1990 1
+ 1733 1765
+ 61 1992
+ 1739 1785
+ 1783 1994
= 1995 1794
= 1798 1881
spec 15 1733 256
spec 1997 1765 1998
refl 1993
law 2000
subst 1996 1992 1933 1999 2001
+ 1739 1794
= 2003 1813
spec 1805 61 1806
spec 2004 1765 2005
subst 1991 1993 1934 2002 2006
= 1755 1798
= 1754 1
* 1774 1
* 1776 5
= 2011 1
+ 56 1836
+ 66 1838
= 2014 1
+ 61 1836
+ 1783 1838
= 2017 1794
refl 2016
law 2019
subst 2018 1836 1765 1854 2020
+ 1 1838
= 2014 2022
refl 2013
law 2024
subst 2023 56 61 1885 2025
subst 2015 2016 1987 2021 2026
spec 1904 1 1910
subst 2012 2013 1987 2027 2028
= 1754 61
refl 1981
law 2031
subst 2030 1744 1774 1926 2032
subst 2009 2010 1987 2029 2033
refl 1982
law 2035
subst 2008 1981 1987 2034 2036
subst 1986 1988 1934 2007 2037
refl 1983
law 2039
subst 1985 1982 1934 2038 2040
+ 1 1755
= 1756 2042
+ 1720 1982
refl 2044
law 2045
subst 2043 1720 1766 1848 2046
subst 1764 1983 1935 2041 2047
subst 1764 1935 1769 1980 2048
subst 1764 1769 1770 1932 2049
subst 1758 99 17 1763 2050
subst 1743 1744 113 1753 2051
mp 1737 1738 2052
intro 2053
mp 1732 256 2054
intro 2055
gen 2056
mp 102 256 2057
intro 2058
dne 2059
mp 1725 256 2060
intro 2061
gen 2062
mp 117 256 2063
intro 2064
dne 2065
intro 2066
intro 2067
gen 2068
gen 2069
gen 2070
gen 2071
mp 131 1719 2072
intro 2073
= 114 17
imp 2075 80
all 2076
imp 2077 80
= 1318 98
imp 2079 80
all 2080
imp 2081 80
+ 113 8
= 2083 17
spec 2080 8 256
+ 1316 18
= 2086 1
= 2086 13
= 1 113
+ 1316 17
= 1 2090
refl 1303
law 2092
subst 2091 1303 98 256 2093
refl 98
law 2095
subst 2089 98 1303 2094 2096
+ 1 1777
+ 1303 1
+ 2090 5
= 1 2100
= 2100 1
+ 1777 1
+ 17 1316
+ 2104 5
= 2105 1
+ 5 1306
spec 765 1 766
spec 32 113 2108
+ 5 114
+ 17 1744
= 2111 25
+ 1 1316
= 1318 2113
spec 15 113 256
spec 2114 1 2115
refl 2110
law 2117
subst 2112 114 1306 2116 2118
+ 2104 1
+ 17 1318
= 2120 2121
spec 868 113 869
spec 2122 1 2123
subst 2106 2110 2107 2119 2124
subst 2106 2107 2098 2109 2125
= 2100 13
spec 2114 5 2115
refl 2099
law 2129
subst 2127 1303 1777 2128 2130
subst 2102 2103 2098 2126 2131
subst 2101 2099 2098 2132 2130
+ 113 13
+ 5 17
+ 1316 2135
= 2136 1
+ 1 1303
+ 5 2090
= 2139 8
refl 2138
law 2141
subst 2140 1303 1777 2128 2142
+ 1726 8
+ 5 1922
= 2144 2145
all 2146
spec 34 113 256
spec 2147 1 2148
spec 1320 5 2149
subst 2137 2138 2098 2143 2150
= 2086 1318
refl 2083
law 2153
subst 2152 8 13 1575 2154
subst 2087 2134 2098 2151 2155
subst 2087 2098 2099 2133 2156
subst 2088 1303 98 2097 2157
subst 2087 99 17 1763 2158
mp 2084 2085 2159
intro 2160
mp 2082 256 2161
intro 2162
gen 2163
mp 102 256 2164
intro 2165
dne 2166
mp 2078 256 2167
intro 2168
gen 2169
mp 102 256 2170
intro 2171
dne 2172
intro 2173
intro 2174
gen 2175
gen 2176
gen 2177
mp 112 2074 2178
intro 2179
spec 92 0 256
= 821 1
subst 2182 5 1 256 825
mp 1206 2181 2183
intro 2184
intro 2185
gen 2186
gen 2187
mp 97 2180 2188
intro 2189
spec 86 1 256
spec 3 1 256
mp 3 2191 2192
intro 2193
gen 2194
mp 89 2190 2195
intro 2196
= 546 1
spec 81 0 256
mp 2198 2199 552
intro 2200
gen 2201
mp 84 2197 2202
intro 2203
+ 98 17
* 2205 5
= 2206 1
* 1 18
* 5 2205
= 2209 1
+ 921 61
+ 1733 1783
= 2212 1
+ 67 61
+ 121 1783
+ 121 1
= 2215 2216
spec 63 1 256
spec 62 5 2218
refl 2214
law 2220
subst 2217 61 56 2219 2221
+ 1 1783
= 2212 2223
spec 62 17 2218
refl 2211
law 2226
subst 2224 921 67 2225 2227
subst 2213 2214 74 2222 2228
* 5 99
+ 1733 56
= 2230 2231
spec 71 1 256
spec 70 17 2233
spec 2232 5 2234
subst 2210 2211 74 2229 2235
* 2205 1
* 1 2205
= 2237 2238
spec 63 18 256
spec 2239 1 2240
subst 2207 2208 74 2236 2241
gen 2242
gen 2243
gen 2244
mp 78 2204 2245
intro 2246
* 17 1546
* 17 157
+ 66 2249
= 2248 2250
imp 69 2251
all 2252
* 5 546
* 5 0
+ 56 2255
= 2254 2256
ind 69
* 17 548
= 2259 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2263 2264
* 17 0
= 1 2266
mul0 5
law 2268
refl 2255
law 2270
subst 2267 2255 0 2269 2271
refl 2262
law 2273
subst 2265 0 2255 2272 2274
= 1 2263
add0 56
law 2277
subst 2276 2262 56 2278 2274
subst 2261 2262 2256 2275 2279
= 2259 67
refl 2254
law 2282
subst 2281 546 1 552 2283
subst 2260 56 2256 2280 2284
mp 2257 2258 2285
* 98 1560
= 2287 1
* 17 9
s 18
* 98 2290
= 2291 1
+ 65 17
* 98 18
+ 2294 98
= 2295 1
+ 68 17
* 98 17
+ 2298 121
+ 2299 98
= 2300 1
+ 67 17
+ 66 2302
+ 121 98
+ 2298 2304
+ 2298 1
= 2305 2306
* 98 6
= 1 2308
mulS 17 1
law 2310
refl 2249
law 2312
subst 2309 2249 2302 2311 2313
refl 2303
law 2315
subst 2307 2302 2249 2314 2316
+ 2299 1
+ 2298 2216
= 2318 2319
* 113 98
+ 2321 5
+ 2322 1
+ 2321 8
= 2323 2324
all 2325
spec 23 66 256
spec 2326 67 2327
spec 2320 17 2328
subst 2301 2303 2250 2317 2329
= 2295 1293
refl 2293
law 2332
subst 2331 65 68 256 2333
subst 2296 2297 2250 2330 2334
mulS 17 8
law 2336
subst 2292 2293 2250 2335 2337
= 2287 1890
addS 5 1
law 2340
refl 2248
law 2342
subst 2339 1546 9 2341 2343
subst 2288 2289 2250 2338 2344
intro 2345
gen 2346
mp 2253 2286 2347
gen 2348
gen 2349
mp 72 2247 2350
intro 2351
* 5 157
* 157 5
= 2353 2354
imp 62 2355
all 2356
* 1 0
= 2358 48
ind 62
= 2255 1
* 0 5
= 1 2362
spec 49 1 256
refl 48
law 2365
subst 2363 48 0 2364 2366
mul0 1
law 2368
subst 2361 0 48 2367 2369
mp 2359 2360 2370
* 17 6
= 2372 1
+ 56 5
+ 66 17
= 2375 1
+ 61 5
* 6 17
= 1 2378
spec 59 1 256
spec 58 5 2380
refl 2354
law 2382
subst 2379 2354 2377 2381 2383
= 2375 42
refl 2374
law 2386
subst 2385 56 61 256 2387
subst 2376 2377 2354 2384 2388
mulS 5 1
law 2390
subst 2373 2374 2354 2389 2391
intro 2392
gen 2393
mp 2357 2371 2394
gen 2395
mp 64 2352 2396
intro 2397
* 6 157
+ 2353 157
= 2399 2400
imp 58 2401
all 2402
* 157 0
+ 2358 0
= 2404 2405
ind 58
* 6 0
= 2408 1
+ 2255 0
= 1 2410
add0 2358
law 2412
refl 2405
law 2414
subst 2411 2405 2358 2413 2415
= 1 2255
refl 2358
law 2418
subst 2417 2358 0 2369 2419
subst 1153 2358 2405 2416 2420
mul0 157
law 2422
subst 2409 0 2405 2421 2423
mp 2406 2407 2424
* 132 6
= 2426 1
+ 55 6
* 132 5
+ 2429 132
= 2430 1
+ 57 6
+ 66 5
+ 2433 132
= 2434 1
+ 57 5
s 2436
+ 2433 17
s 2438
= 2439 1
+ 2374 1
s 2441
+ 2375 5
s 2443
= 2444 1
+ 2374 157
+ 2375 6
= 2447 1548
= 1 2372
refl 2353
law 2450
subst 2449 2353 2374 2391 2451
refl 2446
law 2453
subst 2448 2374 2353 2452 2454
= 1 2447
addS 2374 1
law 2457
subst 2456 2446 2442 2458 2454
subst 2445 2446 2400 2455 2459
= 2439 157
+ 2433 1
+ 2264 5
= 2462 2463
+ 2298 5
+ 2465 1
+ 2306 5
= 2466 2467
all 2468
spec 29 56 256
spec 2469 1 2470
spec 2464 5 2471
refl 2437
law 2473
subst 2461 2436 2441 2472 2474
subst 2440 2442 2400 2460 2475
addS 57 5
law 2477
subst 2435 2437 2400 2476 2478
= 2430 1552
refl 2428
law 2481
subst 2480 55 57 256 2482
subst 2431 2432 2400 2479 2483
mulS 6 1
law 2485
subst 2427 2428 2400 2484 2486
intro 2487
gen 2488
mp 2403 2425 2489
gen 2490
mp 60 2398 2491
intro 2492
* 51 157
= 2494 157
imp 53 2495
all 2496
* 51 0
= 2498 0
ind 53
mul0 51
law 2501
mp 2499 2500 2502
* 51 6
= 2504 1
+ 52 51
+ 499 51
= 2507 1
+ 52 0
s 2509
+ 499 0
s 2511
= 2512 1
s 52
s 499
= 2515 157
refl 2514
law 2517
subst 2516 52 1 256 2518
= 2512 157
add0 52
law 2521
refl 2510
law 2523
subst 2520 2509 52 2522 2524
subst 2513 2514 157 2519 2525
addS 52 0
law 2527
subst 2508 2510 157 2526 2528
mulS 51 1
law 2530
subst 2505 2506 157 2529 2531
intro 2532
gen 2533
mp 2497 2503 2534
mp 54 2493 2535
intro 2536
* 0 157
= 2538 0
imp 49 2539
all 2540
* 0 0
= 2542 0
ind 49
mul0 0
law 2545
mp 2543 2544 2546
* 0 6
= 2548 1
+ 48 0
+ 2362 0
= 2551 1
add0 48
law 2553
subst 2552 48 0 256 2554
mulS 0 1
law 2556
subst 2549 2550 0 2555 2557
intro 2558
gen 2559
mp 2541 2547 2560
mp 50 2537 2561
intro 2562
= 99 25
= 98 17
imp 2564 2565
= 114 8
= 113 5
imp 2567 2568
all 2569
spec 40 17 256
spec 2570 5 2571
spec 2566 1 2572
= 865 1
= 1629 1
spec 14 5 541
subst 2575 13 8 2576 256
subst 2574 42 8 2577 1668
mp 36 2573 2578
intro 2579
gen 2580
gen 2581
gen 2582
mp 47 2563 2583
intro 2584
+ 17 157
= 2586 1546
imp 2587 37
imp 38 2588
all 2589
= 548 546
imp 2591 90
ind 38
subst 2182 546 1 552 256
subst 1136 548 1 2594 1567
intro 2595
mp 2592 2593 2596
= 1624 9
inj 25 8
law 2599
+ 98 6
= 2601 1
subst 2602 1546 9 2341 256
= 1 2601
addS 17 1
law 2605
refl 2586
law 2607
subst 2604 2586 1624 2606 2608
subst 1627 2586 9 2603 2609
mp 2598 2600 2610
mp 36 256 2611
intro 2612
intro 2613
gen 2614
mp 2590 2597 2615
gen 2616
gen 2617
mp 41 2585 2618
intro 2619
+ 98 18
= 2621 1
+ 2205 5
= 2623 1
+ 2135 1
+ 17 98
+ 2626 1
+ 17 99
= 2627 2628
spec 868 17 869
spec 2629 1 2630
= 2623 13
spec 1637 5 1638
refl 19
law 2634
subst 2632 18 2135 2633 2635
subst 2624 2625 31 2631 2636
= 1 2623
+ 2205 1
+ 98 25
= 2639 2640
= 2099 2083
all 2642
spec 23 17 256
spec 2643 5 2644
spec 2641 1 2645
subst 2638 19 20 2646 2635
subst 2622 19 31 2637 2647
gen 2648
gen 2649
gen 2650
mp 35 2620 2651
intro 2652
+ 17 13
+ 865 17
= 1 2655
spec 2643 1 2644
spec 867 5 2657
refl 26
law 2659
subst 2656 26 2654 2658 2660
= 2621 99
refl 20
law 2663
subst 2662 8 13 1575 2664
subst 2622 2654 26 2661 2665
subst 2624 20 26 2666 2646
gen 2667
gen 2668
gen 2669
mp 30 2653 2670
intro 2671
+ 18 157
+ 17 1546
= 2673 2674
imp 21 2675
all 2676
+ 8 0
+ 5 546
= 2678 2679
ind 21
+ 18 0
= 2682 1
= 18 25
= 1 548
refl 546
law 2686
subst 2685 546 1 552 2687
refl 8
law 2689
subst 2684 1 546 2688 2690
add0 8
law 2692
subst 2683 8 2679 2691 2693
mp 2680 2681 2694
+ 2205 6
= 2696 1
s 19
s 2623
= 2699 1
s 20
s 2621
= 2702 1
+ 17 9
+ 98 2290
= 2705 99
= 1 1560
subst 2707 1546 9 2341 1593
refl 2704
law 2709
subst 2706 9 1546 2708 2710
= 1 2705
addS 17 8
law 2713
subst 2712 2704 2701 2714 2710
subst 2703 2704 2674 2711 2715
= 2699 157
refl 2698
law 2718
subst 2717 19 20 256 2719
subst 2700 2701 2674 2716 2720
addS 18 1
law 2722
subst 2697 2698 2674 2721 2723
intro 2724
gen 2725
mp 2677 2695 2726
gen 2727
gen 2728
mp 24 2672 2729
intro 2730
+ 157 5
= 1546 2732
imp 14 2733
all 2734
= 546 2
ind 14
+ 0 5
= 1 2738
refl 2
law 2740
subst 2739 2 1 2192 2741
subst 1206 1 2 2742 552
mp 2736 2737 2743
= 2290 1
s 13
+ 6 17
= 1 2747
spec 11 1 256
spec 10 5 2749
refl 2732
law 2751
subst 2748 2732 2746 2750 2752
= 2290 157
refl 9
law 2755
subst 2754 8 13 256 2756
subst 2745 2746 2732 2753 2757
subst 1561 9 2732 2758 2341
intro 2759
gen 2760
mp 2735 2744 2761
gen 2762
mp 16 2731 2763
intro 2764
+ 6 157
s 1546
= 2766 2767
imp 10 2768
all 2769
+ 157 0
= 2771 547
ind 10
+ 6 0
= 2774 1
subst 1500 1 546 2688 1522
add0 157
law 2777
subst 2775 157 547 2776 2778
mp 2772 2773 2779
+ 132 6
= 2781 1
s 7
s 1562
= 2784 1
s 9
s 2290
= 2787 157
refl 2786
law 2789
subst 2788 9 1546 2708 2790
= 2784 157
refl 2783
law 2793
subst 2792 7 9 256 2794
subst 2785 2786 2767 2791 2795
addS 6 1
law 2797
subst 2782 2783 2767 2796 2798
intro 2799
gen 2800
mp 2770 2780 2801
gen 2802
mp 12 2765 2803
intro 2804
+ 0 157
= 2806 157
imp 3 2807
all 2808
+ 0 0
= 2810 0
ind 3
add0 0
law 2813
mp 2811 2812 2814
+ 0 6
= 2816 1
s 2
s 2738
= 2819 157
refl 2818
law 2821
subst 2820 2 1 256 2822
addS 0 1
law 2824
subst 2817 2818 157 2823 2825
intro 2826
gen 2827
mp 2809 2815 2828
mp 4 2805 2829"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((Nat.succ 0) + n1) = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n1) → False)) → False))) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (((Nat.succ 0) + n1) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n1)))) → False))) :=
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
