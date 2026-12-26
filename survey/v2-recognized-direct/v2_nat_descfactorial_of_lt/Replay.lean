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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
* 11 4
s 14
= 13 15
imp 16 6
all 17
imp 18 6
* 2 15
+ 20 11
= 0 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
v n8
= 3 29
imp 30 6
all 31
imp 32 6
s 4
+ 34 2
v n3
* 1 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n4
* 2 38
+ 44 4
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
* 1 4
s 53
+ 54 2
s 1
* 56 36
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 53
= 43 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 52 71
imp 33 72
all 73
all 74
s 43
+ 76 2
v n6
s 78
* 79 4
s 80
= 77 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 43
= 0 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 94 6
imp 75 95
imp 96 6
imp 97 6
imp 28 98
imp 99 6
imp 100 6
all 101
imp 102 6
imp 103 6
all 104
imp 105 6
v n5
s 107
+ 108 2
= 109 43
imp 110 6
all 111
imp 112 6
= 2 10
imp 113 114
+ 43 2
= 116 107
imp 117 6
all 118
imp 119 6
v n7
+ 121 36
= 122 29
v n13
= 3 124
imp 125 6
all 126
imp 127 6
imp 128 72
all 129
all 130
v n11
s 132
* 133 4
s 134
= 109 135
imp 136 6
all 137
imp 138 6
* 2 135
+ 140 107
= 0 141
imp 142 6
all 143
imp 144 6
imp 145 6
imp 139 146
imp 147 6
imp 148 6
imp 131 149
imp 150 6
imp 151 6
imp 28 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 157 6
all 158
imp 159 6
v n12
= 3 161
imp 162 6
all 163
imp 164 6
imp 165 72
all 166
all 167
v n10
s 169
* 170 4
s 171
= 77 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 43
= 0 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 168 186
imp 187 6
imp 188 6
imp 28 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
s 36
+ 198 2
= 199 81
imp 200 6
all 201
imp 202 6
+ 86 36
= 0 204
imp 205 6
all 206
imp 207 6
imp 208 6
imp 203 209
imp 210 6
imp 211 6
imp 75 212
imp 213 6
imp 214 6
imp 28 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
* 4 2
* 224 43
= 225 0
imp 226 6
imp 223 227
imp 228 6
imp 229 6
imp 197 230
imp 231 6
imp 232 6
imp 160 233
imp 234 6
imp 235 6
imp 123 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 120 250
imp 251 6
imp 115 252
imp 253 6
= 0 224
imp 255 6
imp 254 256
imp 257 6
imp 258 6
imp 106 259
imp 260 6
imp 261 6
all 262
imp 263 6
imp 264 6
all 265
imp 266 6
imp 267 114
all 268
imp 9 269
all 270
all 271"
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
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 736 234
imp 890 89
all 891
imp 892 89
+ 239 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 289 902
imp 903 89
imp 904 89
imp 247 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 590
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 247 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
= 633 949
imp 986 89
all 987
imp 988 89
+ 954 127
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 947 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 974 104
imp 1009 1010
all 1011
all 1012
all 1013
imp 186 89
imp 1015 204
all 1016
all 1017
imp 843 315
all 1019
all 1020
s 590
+ 1022 1
= 1023 583
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 583 1
= 1030 590
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 286
all 1043
all 1044
+ 634 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 435
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 247 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 286
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 633 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 247 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 761
imp 1113 89
all 1114
imp 1115 89
imp 1116 286
all 1117
all 1118
* 844 5
s 1120
= 736 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 247 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 761
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 435 112
= 1177 583
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 286
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 435
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 247 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 286
all 1219
all 1220
s 761
* 1222 5
s 1223
= 633 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 247 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 736 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 446 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 633 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 583 112
= 1312 590
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 286
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 435
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 247 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 633 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 247 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 435
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 633 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 247 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 435
imp 1501 89
all 1502
imp 1503 89
+ 590 112
= 1505 761
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 286
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 435
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 247 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 633 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 247 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
= 0 0
imp 186 1599
+ 127 112
= 1601 435
= 1046 1224
imp 1603 89
all 1604
imp 1605 89
+ 1229 435
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1221 1615
imp 1616 89
imp 1617 89
imp 247 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 169 794
imp 1627 89
all 1628
imp 1629 89
imp 1630 286
all 1631
all 1632
* 1022 5
s 1634
= 633 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 247 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
* 59 0
= 1661 17
imp 1662 89
imp 1146 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1626 1669
imp 1670 89
imp 1671 89
imp 1602 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 204 1686
imp 1687 89
imp 1600 1688
imp 1689 89
imp 186 1690
all 1691
all 1692
imp 1590 89
imp 1589 1694
imp 1695 89
imp 1696 89
imp 1495 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 191
imp 1267 1706
all 1707
all 1708
all 1709
+ 844 1
= 1711 435
imp 1712 89
all 1713
imp 1714 89
imp 1715 191
+ 435 1
= 1717 583
imp 1718 89
all 1719
imp 1720 89
+ 761 112
= 1722 794
= 1046 1087
imp 1724 89
all 1725
imp 1726 89
+ 1092 435
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1083 1736
imp 1737 89
imp 1738 89
imp 247 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
= 633 1516
imp 1748 89
all 1749
imp 1750 89
+ 1521 127
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 1759 89
imp 1513 1760
imp 1761 89
imp 1762 89
imp 247 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 1272
imp 1772 89
imp 1773 89
imp 1747 1774
imp 1775 89
imp 1776 89
imp 1723 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1721 1791
imp 1792 89
imp 1716 1793
imp 1794 89
imp 1795 1694
imp 1796 89
imp 1797 89
imp 1660 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 191
imp 1305 1807
= 1046 17
imp 1809 89
all 1810
imp 1811 89
= 1023 127
imp 1813 89
all 1814
imp 1815 89
imp 1816 191
= 128 590
imp 1818 89
all 1819
imp 1820 89
= 1505 1036
imp 1075 1568
imp 1823 89
imp 1824 89
imp 1822 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1821 1839
imp 1840 89
imp 1817 1841
imp 1842 89
imp 1843 1694
imp 1844 89
imp 1845 89
imp 1495 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 191
imp 1812 1855
all 1856
hyp
spec 1709 17 1858
spec 1857 5 1859
spec 1808 1 1860
mp 1267 1861 1858
mp 1705 1862 1858
intro 1863
gen 1864
intro 1865
gen 1866
gen 1867
intro 1868
imp 974 89
all 1870
spec 888 5 1858
= 17 1
* 1 0
mul0 1
law 1875
imp 1305 1599
imp 1372 1666
imp 1878 89
imp 1879 89
imp 1348 1880
imp 1881 89
imp 1882 89
imp 1313 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1311 1897
imp 1898 89
imp 1877 1899
imp 1900 89
= 112 59
imp 1902 89
imp 1795 1903
imp 1904 89
imp 1905 89
imp 1660 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
+ 1222 1
= 1915 590
imp 1916 89
all 1917
imp 1918 89
imp 1919 191
+ 590 1
= 1921 761
imp 1922 89
all 1923
imp 1924 89
+ 1036 112
= 1926 1179
v n16
= 169 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 286
all 1933
all 1934
s 1076
* 1936 5
s 1937
= 1046 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 435
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1935 1952
imp 1953 89
imp 1954 89
imp 247 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 633 1050
imp 1964 89
all 1965
imp 1966 89
+ 1055 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1045 1976
imp 1977 89
imp 1978 89
imp 247 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 1272
imp 1988 89
imp 1989 89
imp 1963 1990
imp 1991 89
imp 1992 89
imp 1927 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1925 2007
imp 2008 89
imp 1920 2009
imp 2010 89
= 435 59
imp 2012 89
imp 2011 2013
imp 2014 89
imp 2015 89
imp 1372 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1795 1902
imp 1660 2025
imp 2024 2026
all 2027
+ 1187 1
= 2029 761
imp 2030 89
all 2031
imp 2032 89
imp 2033 191
+ 761 1
= 2035 794
imp 2036 89
all 2037
imp 2038 89
+ 1179 112
= 2040 1084
v n17
= 169 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 286
all 2047
all 2048
s 1038
* 2050 5
s 2051
= 1046 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 435
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2065 89
imp 2049 2066
imp 2067 89
imp 2068 89
imp 247 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 633 1938
imp 2078 89
all 2079
imp 2080 89
+ 1943 127
= 17 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
imp 2089 89
imp 1935 2090
imp 2091 89
imp 2092 89
imp 247 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 1272
imp 2102 89
imp 2103 89
imp 2077 2104
imp 2105 89
imp 2106 89
imp 2041 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2039 2121
imp 2122 89
imp 2034 2123
imp 2124 89
imp 2125 1460
imp 2126 89
imp 2127 89
imp 1565 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 1458 1590
imp 1249 2137
imp 2136 2138
all 2139
all 2140
+ 1321 1
= 2142 583
imp 2143 89
all 2144
imp 2145 89
imp 2146 191
= 1030 1036
imp 2148 89
all 2149
imp 2150 89
= 1035 1047
v n18
= 169 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 286
all 2158
all 2159
s 1928
* 2161 5
s 2162
= 1046 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 435
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2160 2177
imp 2178 89
imp 2179 89
imp 247 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 1437
imp 2189 89
imp 2190 89
imp 2152 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2151 2205
imp 2206 89
imp 2147 2207
imp 2208 89
imp 2209 1460
imp 2210 89
imp 2211 89
imp 1249 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 1915 127
imp 2221 89
all 2222
imp 2223 89
imp 2224 191
= 128 761
imp 2226 89
all 2227
imp 2228 89
= 1505 1179
imp 1963 1568
imp 2231 89
imp 2232 89
imp 2230 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2225 2249
imp 2250 89
imp 2251 1590
imp 1495 2252
imp 2220 2253
all 2254
all 2255
all 2256
spec 1597 112 1858
spec 2257 17 2258
spec 2141 5 2259
spec 2028 1 2260
spec 1593 0 2261
mp 1914 2262 1858
mp 974 2263 1858
= 1046 5
imp 2265 89
all 2266
imp 2267 89
imp 2268 1599
= 8 435
imp 2270 89
all 2271
imp 2272 89
= 1601 761
imp 1541 1669
imp 2275 89
imp 2276 89
imp 2274 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2273 2291
imp 2292 89
imp 2269 2293
imp 2294 89
imp 2268 2295
spec 1692 112 1858
spec 2296 17 2297
mp 1305 2298 1858
mp 1901 2264 2299
subst 1873 1874 0 1876 2300
mp 1306 1858 2301
intro 2302
gen 2303
mp 1871 1872 2304
intro 2305
dne 2306
intro 2307
intro 2308
gen 2309
gen 2310
gen 2311
mp 1710 1869 2312
intro 2313
refl 0
law 2315
intro 2316
mp 1600 1858 2317
= 169 17
imp 2319 89
all 2320
imp 2321 89
spec 181 5 1858
= 736 5
imp 2324 89
all 2325
imp 2326 89
imp 108 2327
imp 1267 2328
= 633 17
imp 2330 89
all 2331
imp 2332 89
= 633 5
imp 2334 89
all 2335
imp 2336 89
imp 108 2337
imp 2333 2338
all 2339
spec 125 6 1858
spec 2340 1 2341
spec 2329 5 2342
mp 186 2343 1858
mp 204 2344 1858
mp 2322 2323 2345
intro 2346
dne 2347
intro 2348
mp 1687 2318 2349
intro 2350
intro 2351
gen 2352
gen 2353
mp 1693 2314 2354
intro 2355
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2360
= 1 17
= 1711 1224
imp 2363 89
all 2364
imp 2365 89
+ 1229 583
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 1221 2375
imp 2376 89
imp 2377 89
imp 247 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 736 1189
imp 2387 89
all 2388
imp 2389 89
+ 1194 112
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
imp 2398 89
imp 1186 2399
imp 2400 89
imp 2401 89
imp 247 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 1873
imp 1214 2411
= 736 1323
imp 2413 89
all 2414
imp 2415 89
+ 1328 112
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 2424 89
imp 1320 2425
imp 2426 89
imp 2427 89
imp 247 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 104
imp 1565 2437
all 2438
spec 1013 435 1858
spec 2439 5 2440
spec 2412 112 2441
mp 1249 2442 1858
mp 2386 2443 1858
refl 5
law 2445
subst 2362 5 112 2444 2446
* 127 1
= 2448 2360
= 1 5
= 17 0
imp 1027 2451
* 59 583
= 2453 17
imp 2454 89
imp 1146 2455
imp 2456 89
imp 2457 89
imp 1112 2458
imp 2459 89
imp 2460 89
imp 1075 2461
imp 2462 89
imp 2463 89
imp 1037 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 1034 2478
imp 2479 89
imp 2452 2480
imp 2481 89
imp 1919 1306
imp 1987 1378
imp 2484 89
imp 2485 89
imp 1963 2486
imp 2487 89
imp 2488 89
imp 1927 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 1925 2503
imp 2504 89
imp 2483 2505
imp 2506 89
imp 2011 104
imp 2507 2508
imp 2033 1306
imp 2101 1378
imp 2511 89
imp 2512 89
imp 2077 2513
imp 2514 89
imp 2515 89
imp 2041 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2039 2530
imp 2531 89
imp 2510 2532
imp 2533 89
imp 2125 104
imp 2534 2535
all 2536
= 2142 112
imp 2538 89
all 2539
imp 2540 89
imp 2541 1306
= 113 1036
imp 2543 89
all 2544
imp 2545 89
= 1312 1047
imp 2188 1381
imp 2548 89
imp 2549 89
imp 2547 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2546 2564
imp 2565 89
imp 2542 2566
imp 2567 89
imp 2541 191
imp 2188 1406
imp 2570 89
imp 2571 89
imp 2547 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2546 2586
imp 2587 89
imp 2569 2588
imp 2589 89
imp 2590 104
imp 2568 2591
all 2592
all 2593
spec 1432 583 1858
spec 2594 435 2595
spec 2537 1 2596
spec 2509 17 2597
mp 1458 2598 1858
mp 2482 2599 1858
refl 1
law 2601
subst 2450 1 17 2600 2602
refl 419
law 2604
subst 2449 17 1 2603 2605
subst 2361 112 5 2447 2606
subst 2359 59 419 2607 1858
intro 2608
mp 1459 1858 1858
intro 2610
intro 2611
mp 1461 1858 2612
intro 2613
dne 2614
mp 1459 2609 2615
intro 2616
mp 1458 1858 1858
intro 2618
intro 2619
mp 1461 1858 2620
intro 2621
dne 2622
mp 1458 2617 2623
intro 2624
mp 1462 1858 1858
intro 2626
intro 2627
mp 1464 1858 2628
intro 2629
dne 2630
mp 1462 2625 2631
intro 2632
mp 1249 1858 1858
intro 2634
intro 2635
mp 1464 1858 2636
intro 2637
dne 2638
mp 1249 2633 2639
intro 2640
mp 1465 2641 1858
mp 2358 1858 2642
intro 2643
gen 2644
mp 1467 1858 2645
intro 2646
dne 2647
mp 2357 1858 2648
intro 2649
gen 2650
mp 1470 1858 2651
intro 2652
dne 2653
intro 2654
intro 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 1598 2356 2662
intro 2663
imp 1305 89
imp 2268 89
imp 2666 2273
spec 1017 112 1858
spec 2667 17 2668
mp 2665 2669 1858
= 736 1224
imp 2671 89
all 2672
imp 2673 89
+ 1229 112
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 1221 2683
imp 2684 89
imp 2685 89
imp 247 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
spec 888 127 1858
= 112 17
= 127 112
imp 1146 89
all 2700
spec 888 17 1858
= 435 127
= 69 193
imp 2704 89
all 2705
= 59 0
imp 2707 89
spec 198 59 1858
= 0 59
= 0 1
imp 2711 89
imp 315 2712
spec 189 0 1858
spec 2713 59 2714
= 302 148
imp 2716 89
all 2717
imp 2718 89
imp 315 2719
imp 564 2720
spec 322 5 1858
spec 2721 1 2722
imp 2436 315
spec 1020 583 1858
spec 2724 5 2725
mp 1372 2726 1858
mp 311 2723 2727
= 736 1635
imp 2729 89
all 2730
imp 2731 89
+ 1640 112
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1633 2741
imp 2742 89
imp 2743 89
imp 247 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 315
spec 1020 112 1858
spec 2753 1 2754
mp 1146 2755 1858
mp 315 2728 2756
mp 319 2715 2757
= 1 69
refl 59
law 2760
subst 2759 59 0 1858 2761
mp 2710 2758 2762
intro 2763
mp 2708 2709 2764
= 583 435
* 583 193
* 435 193
= 2767 2768
* 590 193
= 2770 2767
= 590 583
imp 2771 2772
* 761 193
= 2774 221
= 761 5
imp 2775 2776
all 2777
spec 229 583 1858
spec 2778 435 2779
spec 2773 1 2780
* 590 1
* 583 1
= 2782 2783
* 590 419
= 2785 1
* 69 583
* 435 69
* 419 590
= 2789 1
= 127 1
* 69 435
* 419 583
= 2793 1
* 17 435
* 5 2795
* 583 419
= 1 2797
= 2797 1
* 5 17
* 435 2800
* 17 112
* 583 2802
= 2803 1
* 435 17
* 5 2805
* 583 112
* 17 2807
= 2808 70
* 1 583
= 2783 2810
spec 66 435 1858
spec 2811 17 2812
refl 2806
law 2814
subst 2809 2805 2795 2813 2815
* 5 435
* 2817 17
* 17 583
* 2819 1
* 17 2783
= 2820 2821
* 148 1
* 112 59
= 2823 2824
all 2825
spec 86 5 1858
spec 2826 435 2827
spec 2822 17 2828
* 435 5
* 2830 17
* 583 17
* 2832 112
* 1 112
= 2833 2834
spec 2811 5 2812
refl 2831
law 2837
subst 2835 2830 2817 2836 2838
= 1 2833
* 2832 1
* 583 70
= 2841 2842
* 590 5
* 2844 1
* 590 59
= 2845 2846
all 2847
spec 86 435 1858
spec 2848 5 2849
spec 2843 17 2850
subst 2840 2831 2801 2851 2838
subst 2804 2831 2818 2839 2852
subst 2804 2818 2806 2829 2853
subst 2804 2806 2796 2816 2854
= 2797 2783
= 324 2834
spec 66 17 1858
spec 2857 5 2858
refl 2788
law 2860
subst 2856 69 2800 2859 2861
subst 2799 2801 2796 2855 2862
subst 2798 2788 2796 2863 2861
* 2800 435
* 2802 1
* 17 324
= 2866 2867
spec 2826 17 2827
spec 2868 435 2869
= 2793 2810
refl 2792
law 2872
subst 2871 69 2800 2859 2873
subst 2794 2865 2796 2870 2874
subst 2794 2796 2788 2864 2875
= 1 2793
= 1711 1516
imp 2878 89
all 2879
imp 2880 89
+ 1521 583
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
imp 1513 2890
imp 2891 89
imp 2892 89
imp 247 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
+ 590 127
= 2902 761
= 435 0
imp 2033 2904
* 59 794
= 2906 17
imp 2907 89
imp 1146 2908
imp 2909 89
imp 2910 89
imp 2101 2911
imp 2912 89
imp 2913 89
imp 2077 2914
imp 2915 89
imp 2916 89
imp 2041 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2039 2931
imp 2932 89
imp 2905 2933
imp 2934 89
= 2142 794
imp 2936 89
all 2937
imp 2938 89
= 583 0
imp 2939 2940
+ 794 1
= 2942 1036
imp 2943 89
all 2944
imp 2945 89
+ 1084 112
= 2947 1047
= 633 2052
imp 2949 89
all 2950
imp 2951 89
+ 2057 127
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2049 2961
imp 2962 89
imp 2963 89
imp 247 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
* 59 1036
= 2973 17
imp 2974 89
imp 1146 2975
imp 2976 89
imp 2977 89
imp 2972 2978
imp 2979 89
imp 2980 89
imp 2188 2981
imp 2982 89
imp 2983 89
imp 2948 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2946 2998
imp 2999 89
imp 2941 3000
imp 3001 89
+ 761 435
= 3003 794
= 1023 1087
imp 3005 89
all 3006
imp 3007 89
+ 1092 590
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
imp 3016 89
imp 1083 3017
imp 3018 89
imp 3019 89
imp 247 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
* 324 583
= 3029 127
imp 2694 3030
imp 2901 3031
imp 3028 3032
imp 3004 3033
imp 3002 3034
+ 1514 1
= 3036 1036
imp 3037 89
all 3038
imp 3039 89
= 590 0
imp 3040 3041
+ 1036 1
= 3043 1179
imp 3044 89
all 3045
imp 3046 89
+ 1047 112
= 3048 1076
v n19
= 169 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 286
all 3055
all 3056
s 2042
* 3058 5
s 3059
= 1046 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 435
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 89
imp 3057 3074
imp 3075 89
imp 3076 89
imp 247 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 633 2163
imp 3086 89
all 3087
imp 3088 89
+ 2168 127
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 3097 89
imp 2160 3098
imp 3099 89
imp 3100 89
imp 247 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
* 59 1179
= 3110 17
imp 3111 89
imp 1146 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
imp 3117 89
imp 3085 3118
imp 3119 89
imp 3120 89
imp 3049 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3047 3135
imp 3136 89
imp 3042 3137
imp 3138 89
+ 794 583
= 3140 1036
= 1915 1050
imp 3142 89
all 3143
imp 3144 89
+ 1055 761
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 1045 3154
imp 3155 89
imp 3156 89
imp 247 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
* 59 590
= 3166 435
imp 2410 3167
imp 1112 3168
imp 3165 3169
imp 3141 3170
imp 3139 3171
all 3172
+ 1085 1
= 3174 1179
imp 3175 89
all 3176
imp 3177 89
= 761 0
imp 3178 3179
+ 1179 1
= 3181 1084
imp 3182 89
all 3183
imp 3184 89
+ 1076 112
= 3186 1038
v n20
= 169 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 286
all 3193
all 3194
s 2153
* 3196 5
s 3197
= 1046 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 435
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3195 3212
imp 3213 89
imp 3214 89
imp 247 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 633 3060
imp 3224 89
all 3225
imp 3226 89
+ 3065 127
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 89
imp 3057 3236
imp 3237 89
imp 3238 89
imp 247 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
* 59 1084
= 3248 17
imp 3249 89
imp 1146 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3255 89
imp 3223 3256
imp 3257 89
imp 3258 89
imp 3187 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3185 3273
imp 3274 89
imp 3180 3275
imp 3276 89
+ 1036 590
= 3278 1179
imp 2436 1148
imp 1987 3280
imp 1963 3281
imp 3279 3282
imp 3277 3283
all 3284
all 3285
+ 1048 1
= 3287 1084
imp 3288 89
all 3289
imp 3290 89
= 794 0
imp 3291 3292
+ 1084 1
= 3294 1047
imp 3295 89
all 3296
imp 3297 89
+ 1038 112
= 3299 1928
v n21
= 169 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 286
all 3306
all 3307
s 3050
* 3309 5
s 3310
= 1046 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 435
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3308 3325
imp 3326 89
imp 3327 89
imp 247 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 633 3198
imp 3337 89
all 3338
imp 3339 89
+ 3203 127
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
imp 3348 89
imp 3195 3349
imp 3350 89
imp 3351 89
imp 247 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
* 59 1047
= 3361 17
imp 3362 89
imp 1146 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 3336 3369
imp 3370 89
imp 3371 89
imp 3300 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3298 3386
imp 3387 89
imp 3293 3388
imp 3389 89
imp 1146 2907
imp 2101 3391
imp 2077 3392
imp 2041 3393
imp 3390 3394
all 3395
all 3396
all 3397
+ 1936 1
= 3399 1047
imp 3400 89
all 3401
imp 3402 89
imp 3403 1028
+ 1047 1
= 3405 1076
imp 3406 89
all 3407
imp 3408 89
+ 1928 112
= 3410 2042
v n22
= 169 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 286
all 3417
all 3418
s 3188
* 3420 5
s 3421
= 1046 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 435
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 89
imp 3419 3436
imp 3437 89
imp 3438 89
imp 247 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 633 3311
imp 3448 89
all 3449
imp 3450 89
+ 3316 127
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3459 89
imp 3308 3460
imp 3461 89
imp 3462 89
imp 247 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 1152
imp 3472 89
imp 3473 89
imp 3447 3474
imp 3475 89
imp 3476 89
imp 3411 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3409 3491
imp 3492 89
imp 3404 3493
imp 3494 89
imp 2972 1252
imp 2188 3496
imp 2948 3497
imp 3495 3498
all 3499
all 3500
all 3501
all 3502
+ 2050 1
= 3504 583
imp 3505 89
all 3506
imp 3507 89
imp 3508 1028
= 1030 1038
imp 3510 89
all 3511
imp 3512 89
= 1035 2153
v n23
= 169 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 286
all 3520
all 3521
s 3301
* 3523 5
s 3524
= 1046 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 435
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
imp 3522 3539
imp 3540 89
imp 3541 89
imp 247 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 1155
imp 3551 89
imp 3552 89
imp 3514 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3513 3567
imp 3568 89
imp 3509 3569
imp 3570 89
= 1177 1076
imp 3085 1253
imp 3572 3573
imp 3571 3574
all 3575
all 3576
all 3577
all 3578
all 3579
spec 1262 761 1858
spec 3580 590 3581
spec 3503 435 3582
spec 3398 127 3583
spec 3286 112 3584
spec 3173 17 3585
spec 3035 5 3586
mp 2935 3587 1858
mp 2903 3588 1858
mp 2901 3589 1858
mp 1348 3590 1858
mp 1660 3591 1858
subst 2877 2792 112 3592 2873
subst 2791 2792 2788 2876 3593
imp 2033 2940
imp 2101 2978
imp 3596 89
imp 3597 89
imp 2077 3598
imp 3599 89
imp 3600 89
imp 2041 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 2039 3615
imp 3616 89
imp 3595 3617
imp 3618 89
imp 2939 3041
imp 2972 3115
imp 3621 89
imp 3622 89
imp 2188 3623
imp 3624 89
imp 3625 89
imp 2948 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 2946 3640
imp 3641 89
imp 3620 3642
imp 3643 89
* 324 590
= 3645 127
imp 2694 3646
imp 2901 3647
imp 3028 3648
imp 3004 3649
imp 3644 3650
imp 3040 3179
imp 3109 3253
imp 3653 89
imp 3654 89
imp 3085 3655
imp 3656 89
imp 3657 89
imp 3049 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3047 3672
imp 3673 89
imp 3652 3674
imp 3675 89
= 1147 435
imp 2410 3677
imp 1112 3678
imp 3165 3679
imp 3141 3680
imp 3676 3681
all 3682
imp 3178 3292
imp 3247 3366
imp 3685 89
imp 3686 89
imp 3223 3687
imp 3688 89
imp 3689 89
imp 3187 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3185 3704
imp 3705 89
imp 3684 3706
imp 3707 89
imp 2436 2907
imp 1987 3709
imp 1963 3710
imp 3279 3711
imp 3708 3712
all 3713
all 3714
= 1036 0
imp 3291 3716
* 59 1076
= 3718 17
imp 3719 89
imp 1146 3720
imp 3721 89
imp 3722 89
imp 3360 3723
imp 3724 89
imp 3725 89
imp 3336 3726
imp 3727 89
imp 3728 89
imp 3300 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3298 3743
imp 3744 89
imp 3717 3745
imp 3746 89
imp 1146 2974
imp 2101 3748
imp 2077 3749
imp 2041 3750
imp 3747 3751
all 3752
all 3753
all 3754
spec 3503 583 3582
spec 3755 127 3756
spec 3715 112 3757
spec 3683 17 3758
spec 3651 5 3759
mp 3619 3760 1858
mp 2903 3761 1858
mp 2901 3762 1858
mp 1348 3763 1858
mp 1660 3764 1858
subst 2790 112 2788 3594 3765
* 5 2819
= 1 2789
* 2800 583
spec 2868 583 2869
* 1 590
= 2789 3771
refl 2787
law 3773
subst 3772 69 2800 2859 3774
subst 2790 3769 3767 3770 3775
subst 3768 2787 3767 3776 3774
* 583 2800
* 590 2802
= 3779 1
* 5 2832
* 590 112
* 17 3782
= 3783 70
= 2782 3771
spec 66 583 1858
spec 3785 17 3786
refl 3781
law 3788
subst 3784 2832 2819 3787 3789
* 5 583
* 3791 17
* 17 590
* 3793 1
* 17 2782
= 3794 3795
spec 2826 583 2827
spec 3796 17 3797
* 583 5
* 3799 17
* 590 17
* 3801 112
= 3802 2834
spec 3785 5 3786
refl 3800
law 3805
subst 3803 3799 3791 3804 3806
= 1 3802
* 3801 1
* 590 70
= 3809 3810
* 761 5
* 3812 1
* 761 59
= 3813 3814
all 3815
spec 86 583 1858
spec 3816 5 3817
spec 3811 17 3818
subst 3808 3800 3778 3819 3806
subst 3780 3800 3792 3807 3820
subst 3780 3792 3781 3798 3821
subst 3780 3781 3767 3790 3822
= 2785 2782
* 583 69
refl 3825
law 3826
subst 3824 69 2800 2859 3827
subst 2786 3778 3767 3823 3828
subst 2786 3767 2787 3777 3829
subst 2786 2787 2788 3766 3830
subst 2784 69 193 1858 3831
mp 2769 2781 3832
mp 2766 1858 3833
intro 3834
gen 3835
mp 2706 2765 3836
intro 3837
dne 3838
mp 2703 1858 3839
intro 3840
gen 3841
mp 2701 2702 3842
intro 3843
dne 3844
mp 2699 1858 3845
intro 3846
gen 3847
mp 2696 2697 3848
intro 3849
dne 3850
mp 2698 1858 3851
intro 3852
gen 3853
mp 2696 2697 3854
intro 3855
dne 3856
mp 37 1858 3857
intro 3858
gen 3859
mp 1310 2670 3860
intro 3861
dne 3862
mp 104 1858 3863
intro 3864
imp 1589 191
imp 1499 3866
= 1711 17
imp 3868 89
all 3869
imp 3870 89
imp 3871 191
= 25 583
imp 3873 89
all 3874
imp 3875 89
= 1177 794
imp 1747 1275
imp 3878 89
imp 3879 89
imp 3877 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3876 3894
imp 3895 89
imp 3872 3896
imp 3897 89
imp 3898 191
imp 3871 3899
all 3900
spec 1300 112 1858
spec 3901 17 3902
spec 3867 1 3903
mp 1305 3904 1858
mp 1427 3905 1858
subst 2450 1 0 3906 2602
spec 3867 5 3903
mp 1305 3908 1858
mp 1402 3909 1858
subst 1873 0 1 3907 3910
mp 104 1858 3911
intro 3912
mp 2665 3865 3913
intro 3914
dne 3915
intro 3916
intro 3917
gen 3918
gen 3919
gen 3920
gen 3921
mp 1433 2664 3922
intro 3923
mp 1268 1858 1858
intro 3925
intro 3926
mp 1295 1858 3927
intro 3928
dne 3929
mp 1267 3930 1858
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
mp 1301 3924 3936
intro 3937
mp 1173 1858 1858
intro 3939
intro 3940
mp 1175 1858 3941
intro 3942
dne 3943
spec 1032 112 1858
mp 1178 3945 1858
intro 3946
mp 1034 3944 3947
= 2792 112
= 2793 127
* 2360 590
= 3951 435
* 435 127
* 3953 761
= 3954 583
* 583 435
* 3956 794
= 3957 1
= 1 590
= 2029 1050
imp 3960 89
all 3961
imp 3962 89
+ 1055 794
= 17 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3963 3969
imp 3970 89
imp 3971 89
imp 1045 3972
imp 3973 89
imp 3974 89
imp 247 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
= 2142 1938
imp 3984 89
all 3985
imp 3986 89
+ 1943 1036
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 1935 3996
imp 3997 89
imp 3998 89
imp 247 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 736 1938
imp 4008 89
all 4009
imp 4010 89
+ 1943 112
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
imp 4019 89
imp 1935 4020
imp 4021 89
imp 4022 89
imp 247 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
= 590 1
imp 4031 4032
imp 4007 4033
= 736 2052
imp 4035 89
all 4036
imp 4037 89
+ 2057 112
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 89
imp 2049 4047
imp 4048 89
imp 4049 89
imp 247 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 104
imp 2972 4059
all 4060
spec 1013 1036 1858
spec 4061 583 4062
spec 4034 17 4063
mp 3983 4064 1858
mp 1075 4065 1858
refl 583
law 4067
subst 3959 583 17 4066 4068
* 1 435
* 4070 794
= 4071 112
= 1 583
= 1915 1087
imp 4074 89
all 4075
imp 4076 89
+ 1092 761
= 17 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
imp 4085 89
imp 1083 4086
imp 4087 89
imp 4088 89
imp 247 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
= 736 1050
imp 4098 89
all 4099
imp 4100 89
+ 1055 112
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 1045 4110
imp 4111 89
imp 4112 89
imp 247 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
= 583 1
imp 4121 4122
imp 3983 4123
imp 4031 104
imp 2101 4125
all 4126
spec 1013 794 1858
spec 4127 435 4128
spec 4124 5 4129
mp 4097 4130 1858
mp 1112 4131 1858
refl 435
law 4133
subst 4073 435 5 4132 4134
* 70 794
= 4136 112
= 1 435
= 1023 1323
imp 4139 89
all 4140
imp 4141 89
+ 1328 590
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 1320 4151
imp 4152 89
imp 4153 89
imp 247 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
= 1915 1516
imp 4163 89
all 4164
imp 4165 89
+ 1521 761
= 17 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
imp 4174 89
imp 1513 4175
imp 4176 89
imp 4177 89
imp 247 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
= 736 1516
imp 4187 89
all 4188
imp 4189 89
+ 1521 112
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
imp 1513 4199
imp 4200 89
imp 4201 89
imp 247 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 2359
imp 4186 4211
= 736 1087
imp 4213 89
all 4214
imp 4215 89
+ 1092 112
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 89
imp 1083 4225
imp 4226 89
imp 4227 89
imp 247 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 104
imp 1112 4237
all 4238
spec 1013 590 1858
spec 4239 127 4240
spec 4212 1 4241
mp 4162 4242 1858
imp 582 286
all 4244
all 4245
* 369 5
s 4247
= 633 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 127
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
imp 4246 4262
imp 4263 89
imp 4264 89
imp 247 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
+ 794 590
= 1035 4274
+ 1 127
+ 1 761
= 4276 4277
= 127 761
imp 4278 4279
+ 1 435
= 4281 13
= 435 5
imp 4282 4283
all 4284
spec 46 112 1858
spec 4285 590 4286
spec 4280 794 4287
+ 1036 127
= 4289 1
+ 1036 761
= 1 4291
refl 4274
law 4293
subst 4292 4274 1036 1858 4294
subst 4290 1036 4274 4295 1858
mp 4275 4288 4296
subst 4273 112 590 4297 1858
mp 2436 4243 4298
refl 127
law 4300
subst 4138 127 1 4299 4301
subst 4137 1 127 4302 1858
subst 4072 5 435 4135 4303
subst 3958 17 583 4069 4304
intro 4305
mp 1148 1858 1858
intro 4307
intro 4308
mp 1150 1858 4309
intro 4310
dne 4311
mp 1148 4306 4312
intro 4313
mp 1146 1858 1858
intro 4315
intro 4316
mp 1150 1858 4317
intro 4318
dne 4319
mp 1146 4314 4320
intro 4321
mp 1151 1858 1858
intro 4323
intro 4324
mp 1153 1858 4325
intro 4326
dne 4327
mp 1151 4322 4328
intro 4329
mp 1112 1858 1858
intro 4331
intro 4332
mp 1153 1858 4333
intro 4334
dne 4335
mp 1112 4330 4336
intro 4337
mp 1154 1858 1858
intro 4339
intro 4340
mp 1156 1858 4341
intro 4342
dne 4343
mp 1154 4338 4344
intro 4345
mp 1075 1858 1858
intro 4347
intro 4348
mp 1156 1858 4349
intro 4350
dne 4351
mp 1075 4346 4352
intro 4353
mp 1157 1858 1858
intro 4355
intro 4356
mp 1159 1858 4357
intro 4358
dne 4359
mp 1157 4354 4360
intro 4361
mp 1037 1858 1858
intro 4363
intro 4364
mp 1159 1858 4365
intro 4366
dne 4367
mp 1037 4362 4368
intro 4369
mp 1160 4370 1858
mp 3955 1858 4371
intro 4372
gen 4373
mp 1162 1858 4374
intro 4375
dne 4376
mp 3952 1858 4377
intro 4378
gen 4379
mp 1165 1858 4380
intro 4381
dne 4382
mp 3950 1858 4383
intro 4384
gen 4385
mp 1168 1858 4386
intro 4387
dne 4388
mp 3949 1858 4389
intro 4390
gen 4391
mp 1171 3948 4392
intro 4393
dne 4394
intro 4395
intro 4396
intro 4397
intro 4398
intro 4399
gen 4400
gen 4401
gen 4402
gen 4403
gen 4404
gen 4405
gen 4406
mp 1263 3938 4407
intro 4408
imp 940 315
all 4410
imp 1020 4411
all 4412
imp 913 315
all 4414
ind 1020
spec 915 1 1858
mp 913 4417 1858
subst 2450 1 51 4418 2602
spec 306 0 1858
subst 315 51 1 4419 4420
intro 4421
gen 4422
mp 4415 4416 4423
= 169 1022
imp 4425 89
all 4426
imp 4427 89
imp 4428 286
all 4429
all 4430
s 634
* 4432 5
s 4433
= 736 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 112
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
imp 4447 89
imp 4431 4448
imp 4449 89
imp 4450 89
imp 247 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 5 374
imp 4460 89
imp 1146 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4459 4466
spec 984 5 1858
spec 4467 1 4468
mp 940 4469 1858
subst 2362 5 975 1858 2446
= 302 369
imp 4472 89
all 4473
imp 4474 89
= 302 632
imp 4476 89
all 4477
imp 4478 89
= 302 639
imp 4480 89
all 4481
imp 4482 89
imp 315 4483
imp 4479 4484
spec 322 168 1858
spec 4485 1 4486
spec 306 17 1858
mp 4475 4487 4488
imp 1146 315
spec 4490 1 1858
mp 974 4491 1858
mp 315 4489 4492
subst 315 975 5 4471 4493
intro 4494
mp 976 1858 1858
intro 4496
intro 4497
mp 978 1858 4498
intro 4499
dne 4500
mp 976 4495 4501
intro 4502
mp 974 1858 1858
intro 4504
intro 4505
mp 978 1858 4506
intro 4507
dne 4508
mp 974 4503 4509
intro 4510
mp 979 4511 1858
mp 311 1858 4512
intro 4513
gen 4514
mp 981 4470 4515
intro 4516
dne 4517
intro 4518
gen 4519
intro 4520
gen 4521
mp 4413 4424 4522
mp 1021 4409 4523
intro 4524
imp 204 89
spec 630 1 1858
spec 629 5 4527
mp 4526 4528 1858
mp 186 1858 4529
intro 4530
dne 4531
intro 4532
gen 4533
gen 4534
mp 1018 4525 4535
intro 4536
= 633 4434
imp 4538 89
all 4539
imp 4540 89
+ 4439 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 4431 4550
imp 4551 89
imp 4552 89
imp 247 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4459 104
imp 4561 4562
all 4563
all 4564
imp 1013 4565
all 4566
= 633 234
imp 4568 89
all 4569
imp 4570 89
+ 239 127
= 17 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4579 89
imp 289 4580
imp 4581 89
imp 4582 89
imp 247 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 913 104
imp 4591 4592
all 4593
all 4594
ind 1013
spec 915 5 1858
mp 4591 4597 1858
subst 1873 51 1 4419 4598
intro 4599
intro 4600
gen 4601
gen 4602
mp 4595 4596 4603
= 17 374
imp 4605 89
imp 1146 4606
imp 4607 89
imp 4608 89
all 4609
= 169 1222
imp 4611 89
all 4612
imp 4613 89
imp 4614 286
all 4615
all 4616
s 844
* 4618 5
s 4619
= 736 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 112
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 89
imp 4617 4634
imp 4635 89
imp 4636 89
imp 247 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
= 5 642
imp 4646 89
imp 2752 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4645 4652
spec 984 17 1858
spec 4653 5 4654
mp 4561 4655 1858
= 17 642
imp 4657 89
imp 2752 4658
imp 4659 89
imp 4660 89
all 4661
= 633 4620
imp 4663 89
all 4664
imp 4665 89
+ 4625 127
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
imp 4617 4675
imp 4676 89
imp 4677 89
imp 247 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
= 169 1187
imp 4687 89
all 4688
imp 4689 89
imp 4690 286
all 4691
all 4692
s 1022
* 4694 5
s 4695
= 736 4696
imp 4697 89
all 4698
imp 4699 89
* 1 4696
+ 4701 112
= 17 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4700 4707
imp 4708 89
imp 4709 89
imp 4693 4710
imp 4711 89
imp 4712 89
imp 247 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
* 634 1
= 5 4722
imp 4723 89
imp 2694 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4721 4729
spec 984 112 1858
spec 4730 5 4731
mp 4686 4732 1858
* 634 17
= 4734 1
= 1 112
mp 4657 1858 1858
intro 4737
intro 4738
mp 4659 1858 4739
intro 4740
dne 4741
refl 17
law 4743
subst 4736 17 642 4742 4744
= 4734 4722
imp 2694 1873
imp 1626 4747
imp 2410 104
imp 1372 4749
all 4750
spec 4751 5 1858
spec 4748 1 4752
= 112 639
imp 4754 89
imp 1660 4755
mp 1660 1858 1858
intro 4757
intro 4758
mp 4756 1858 4759
intro 4760
dne 4761
mp 1660 4753 4762
mp 2752 1858 1858
intro 4764
intro 4765
mp 4659 1858 4766
intro 4767
dne 4768
mp 2752 4763 4769
refl 639
law 4771
subst 4746 5 1 4770 4772
subst 4735 642 17 4745 4773
mp 4754 1858 1858
intro 4775
intro 4776
mp 4756 1858 4777
intro 4778
dne 4779
subst 2791 639 17 4774 4780
mp 2698 1858 4781
intro 4782
gen 4783
mp 4662 4733 4784
intro 4785
dne 4786
mp 37 1858 4787
intro 4788
gen 4789
mp 4610 4656 4790
intro 4791
dne 4792
intro 4793
intro 4794
gen 4795
gen 4796
intro 4797
gen 4798
mp 4567 4604 4799
mp 1014 4537 4800
intro 4801
imp 4610 89
= 112 642
imp 4804 89
imp 2752 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
s 4734
= 7 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 5
= 112 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
all 4825
= 435 259
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 257 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
all 4836
spec 406 5 1858
spec 4837 1 4838
spec 404 112 4839
= 127 4722
imp 4841 89
imp 2694 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
spec 4845 1 1858
= 127 240
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 238 4853
imp 4854 89
= 583 259
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 257 4860
imp 4861 89
= 583 278
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 276 4867
imp 4868 89
imp 4862 4869
imp 1116 4870
all 4871
all 4872
= 169 1121
imp 4874 89
all 4875
imp 4876 89
+ 1126 17
= 127 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4885 89
imp 4873 4886
imp 4887 89
imp 4888 89
imp 4855 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
spec 2750 17 1858
* 51 17
s 4896
= 232 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 51
= 112 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
* 270 127
s 4911
= 269 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 267
= 435 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 818 4925
imp 944 4926
all 4927
all 4928
imp 4929 4825
imp 4930 89
imp 4931 89
imp 4910 4932
imp 4933 89
spec 4892 5 1858
mp 4910 1858 1858
= 736 1222
imp 4937 89
all 4938
imp 4939 89
= 7 455
imp 4941 89
all 4942
imp 4943 89
* 1 455
+ 4945 5
= 583 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
+ 4248 1
s 369
* 4955 435
s 4956
= 4954 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 4247
= 583 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4953 4970
imp 4940 4971
* 270 583
s 4973
= 269 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 267
= 590 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 599 4987
imp 4690 4988
all 4989
spec 4990 5 1858
spec 4972 1 4991
= 1921 1022
imp 4993 89
all 4994
imp 4995 89
= 736 761
imp 4997 89
all 4998
imp 4999 89
= 2035 5
imp 5001 89
all 5002
imp 5003 89
imp 5004 2327
imp 5000 5005
spec 2340 583 2341
spec 5006 844 5007
mp 944 5008 1858
spec 102 583 1858
mp 4996 5009 5010
mp 4428 4992 5011
mp 818 5012 1858
intro 5013
intro 5014
gen 5015
gen 5016
mp 4929 1858 5017
mp 4824 5018 1858
intro 5019
mp 4931 4936 5020
intro 5021
mp 4934 4935 5022
intro 5023
mp 4894 4895 5024
intro 5025
mp 2752 1858 5026
+ 949 1
* 4432 17
s 5029
= 5028 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 948
= 112 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
= 633 5030
imp 5044 89
all 5045
imp 5046 89
+ 5035 127
= 112 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
* 4618 112
s 5056
= 1046 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 435
= 127 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
= 7 5057
imp 5071 89
all 5072
imp 5073 89
+ 5062 5
= 127 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 5082 2791
imp 5070 5083
* 4694 127
s 5085
= 169 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 17
= 435 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
= 7 5086
imp 5100 89
all 5101
imp 5102 89
+ 5091 5
= 435 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 104
imp 5099 5112
all 5113
= 169 455
imp 5115 89
all 5116
imp 5117 89
+ 4945 17
= 583 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 4953 104
imp 5126 5127
all 5128
all 5129
= 590 533
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 531 5135
imp 5136 89
= 590 688
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 687 5142
imp 5143 89
imp 5144 104
imp 5137 5145
all 5146
all 5147
all 5148
spec 701 17 1858
spec 5149 5 5150
spec 5130 632 5151
spec 5114 112 5152
spec 5084 642 5153
mp 5055 5154 1858
= 1046 634
imp 5156 89
all 5157
imp 5158 89
= 1711 844
imp 5160 89
all 5161
imp 5162 89
* 844 112
s 5164
= 7 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 5
= 127 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
+ 1121 1
= 5179 5057
imp 5180 89
all 5181
imp 5182 89
+ 5062 1120
= 127 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5178 5191
imp 5163 5192
imp 4428 4926
all 5194
spec 5195 127 1858
spec 5193 1 5196
spec 92 632 1858
mp 5159 5197 5198
mp 4824 5199 1858
mp 5043 5155 5200
mp 4804 5027 5201
intro 5202
mp 4807 4848 5203
intro 5204
mp 4847 1858 5205
intro 5206
gen 5207
mp 4826 4840 5208
intro 5209
dne 5210
intro 5211
mp 928 1858 1858
intro 5213
intro 5214
mp 930 1858 5215
intro 5216
dne 5217
mp 928 5212 5218
intro 5219
mp 851 1858 1858
intro 5221
intro 5222
mp 930 1858 5223
intro 5224
dne 5225
mp 851 5220 5226
intro 5227
mp 931 1858 1858
intro 5229
intro 5230
mp 933 1858 5231
intro 5232
dne 5233
mp 931 5228 5234
intro 5235
mp 247 1858 1858
intro 5237
intro 5238
mp 933 1858 5239
intro 5240
dne 5241
mp 247 5236 5242
intro 5243
mp 934 5244 1858
mp 4810 1858 5245
intro 5246
gen 5247
mp 936 1858 5248
intro 5249
dne 5250
mp 4803 1858 5251
intro 5252
gen 5253
mp 939 1858 5254
intro 5255
dne 5256
intro 5257
gen 5258
gen 5259
mp 985 4802 5260
intro 5261
= 5 51
= 17 51
= 633 4897
imp 5265 89
all 5266
imp 5267 89
+ 4902 127
= 112 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5268 5274
imp 5275 89
= 7 4897
imp 5277 89
all 5278
imp 5279 89
+ 4902 5
= 112 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
= 112 1
imp 5288 5289
imp 5276 5290
* 51 112
s 5292
= 169 5293
imp 5294 89
all 5295
imp 5296 89
* 1 5293
+ 5298 17
= 127 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5297 5304
imp 5305 89
= 7 5293
imp 5307 89
all 5308
imp 5309 89
+ 5298 5
= 127 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
imp 5318 104
imp 5306 5319
all 5320
= 583 533
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 531 5326
imp 5327 89
= 583 688
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 687 5333
imp 5334 89
imp 5335 104
imp 5328 5336
all 5337
all 5338
all 5339
spec 701 5 1858
spec 5340 1 5341
spec 699 0 5342
spec 5321 17 5343
spec 5291 51 5344
mp 901 5345 1858
mp 247 5346 1858
intro 5347
mp 901 1858 1858
intro 5349
intro 5350
mp 903 1858 5351
intro 5352
dne 5353
mp 901 5348 5354
intro 5355
mp 289 1858 1858
intro 5357
intro 5358
mp 903 1858 5359
intro 5360
dne 5361
mp 289 5356 5362
intro 5363
mp 904 1858 1858
intro 5365
intro 5366
mp 906 1858 5367
intro 5368
dne 5369
mp 904 5364 5370
intro 5371
mp 906 1858 5239
intro 5373
dne 5374
mp 247 5372 5375
intro 5376
mp 907 5377 1858
mp 5264 1858 5378
intro 5379
gen 5380
mp 909 1858 5381
intro 5382
dne 5383
mp 5263 1858 5384
intro 5385
gen 5386
mp 912 1858 5387
intro 5388
dne 5389
intro 5390
gen 5391
mp 916 5262 5392
intro 5393
imp 940 89
all 5395
imp 5396 89
imp 888 5397
all 5398
imp 913 89
all 5400
imp 5401 89
ind 888
spec 5400 51 1858
mp 301 5404 1858
intro 5405
mp 5402 5403 5406
imp 4459 89
all 5408
imp 5409 89
spec 5408 58 1858
* 634 112
s 5412
+ 5413 1
= 5414 4434
imp 5415 89
all 5416
imp 5417 89
+ 4439 5412
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 89
imp 4431 5427
imp 5428 89
imp 5429 89
imp 247 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 974 5438
spec 884 5 1858
spec 5439 1 5440
mp 843 5441 1858
mp 882 5411 5442
intro 5443
mp 5410 1858 5444
intro 5445
gen 5446
mp 887 1858 5447
intro 5448
dne 5449
intro 5450
gen 5451
mp 5399 5407 5452
mp 889 5394 5453
intro 5454
* 634 127
s 5456
+ 5457 1
= 5458 4434
imp 5459 89
all 5460
imp 5461 89
+ 4439 5456
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5470 89
imp 4431 5471
imp 5472 89
imp 5473 89
imp 247 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
* 844 435
s 5483
+ 5484 1
= 5485 4620
imp 5486 89
all 5487
imp 5488 89
+ 4625 5483
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 4617 5498
imp 5499 89
imp 5500 89
imp 247 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
= 7 452
imp 5510 89
all 5511
imp 5512 89
* 1 452
+ 5514 5
= 583 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5522 266
imp 4614 5523
all 5524
all 5525
imp 5526 89
imp 5497 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 599 266
imp 4690 5535
all 5536
all 5537
imp 5538 89
imp 4709 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
* 369 17
= 794 763
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 760 5553
imp 5554 89
imp 5555 266
imp 754 5556
all 5557
all 5558
imp 5559 89
imp 750 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
all 5568
all 5569
spec 786 5 1858
spec 5570 1 5571
spec 784 369 5572
spec 5547 5548 5573
* 1022 583
s 5575
+ 5576 1
= 5577 4696
imp 5578 89
all 5579
imp 5580 89
+ 4701 5575
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 4693 5590
imp 5591 89
imp 5592 89
imp 247 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
= 169 1321
imp 5602 89
all 5603
imp 5604 89
imp 5605 286
all 5606
all 5607
* 1222 590
s 5609
+ 5610 1
s 1222
* 5612 5
s 5613
= 5611 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 5609
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
imp 5608 5628
imp 5629 89
imp 5630 89
imp 247 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
= 112 240
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 238 5644
imp 5645 89
= 435 278
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 276 5651
imp 5652 89
imp 4833 5653
imp 4690 5654
all 5655
all 5656
= 112 5582
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5581 5662
imp 5663 89
imp 5664 89
imp 5657 5665
imp 5666 89
imp 5667 89
imp 5646 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
spec 5637 5 1858
spec 5671 1 1858
= 232 5293
imp 5676 89
all 5677
imp 5678 89
+ 5298 51
= 127 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
= 302 844
imp 5688 89
all 5689
imp 5690 89
= 302 1022
imp 5692 89
all 5693
imp 5694 89
* 51 127
s 5696
= 7 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 5
= 435 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
imp 5710 5288
imp 5695 5711
spec 5525 0 1858
spec 5712 51 5713
spec 306 435 1858
mp 5691 5714 5715
mp 5687 5716 1858
mp 247 1858 5717
= 5 590
imp 5719 89
* 270 435
s 5721
= 269 5722
imp 5723 89
all 5724
imp 5725 89
* 1 5722
+ 5727 267
= 583 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5726 5733
imp 5734 89
+ 270 1
= 5736 1222
imp 5737 89
all 5738
imp 5739 89
+ 4955 1
= 5741 1187
imp 5742 89
all 5743
imp 5744 89
* 4955 583
s 5746
= 7 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 5
= 590 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
* 4955 127
s 5761
= 7 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 5
= 435 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5760 5775
imp 5745 5776
imp 770 5522
imp 5605 5778
all 5779
spec 5780 6 1858
spec 5777 58 5781
= 5741 6
imp 5783 89
all 5784
imp 5785 89
imp 2327 5786
spec 175 6 1858
spec 5787 590 5788
mp 1116 5789 1858
mp 5740 5782 5790
= 736 794
imp 5792 89
all 5793
imp 5794 89
* 369 583
s 5796
= 7 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 5
= 590 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
= 4954 5747
imp 5811 89
all 5812
imp 5813 89
+ 5752 4247
= 590 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5810 5822
imp 5795 5823
* 270 590
s 5825
= 269 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 267
= 761 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 770 5839
imp 1218 5840
all 5841
spec 5842 5 1858
spec 5824 1 5843
mp 1116 5844 1858
all 5780
= 169 1514
imp 5847 89
all 5848
imp 5849 89
imp 5850 804
all 5851
all 5852
= 736 1187
imp 5854 89
all 5855
imp 5856 89
imp 695 5810
imp 5857 5858
imp 5853 5859
= 169 1085
imp 5861 89
all 5862
imp 5863 89
* 168 794
s 5865
= 7 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 5
= 1036 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 770
imp 5864 5880
all 5881
all 5882
imp 5522 770
imp 5605 5884
imp 5883 5885
all 5886
* 168 1036
s 5888
= 7 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 5
= 1179 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 803
imp 582 5903
all 5904
all 5905
imp 599 803
imp 811 5907
imp 5906 5908
all 5909
all 5910
* 168 1179
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 1084 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
= 1036 592
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 589 5931
imp 5932 89
imp 5926 5933
imp 582 5934
all 5935
all 5936
= 761 714
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 712 5942
imp 5943 89
imp 5944 5879
imp 811 5945
imp 5937 5946
all 5947
all 5948
all 5949
* 168 1084
s 5951
= 7 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 5
= 1047 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 5965 599
imp 582 5966
all 5967
all 5968
imp 818 5902
imp 811 5970
imp 5969 5971
all 5972
all 5973
all 5974
all 5975
= 1076 796
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 793 5981
imp 5982 89
imp 5983 599
imp 582 5984
all 5985
all 5986
= 1084 592
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 589 5992
imp 5993 89
imp 818 5994
imp 811 5995
imp 5987 5996
all 5997
all 5998
all 5999
all 6000
all 6001
spec 827 435 1858
spec 6002 127 6003
spec 5976 112 6004
spec 5950 17 6005
spec 5911 1022 6006
spec 5887 5 6007
spec 5860 1 6008
mp 5846 6009 1858
mp 4614 6010 1858
mp 266 6011 1858
mp 5522 5845 6012
mp 5735 5791 6013
intro 6014
= 25 761
imp 6016 89
all 6017
imp 6018 89
imp 1873 89
imp 6020 2327
imp 121 6021
spec 210 5 1858
spec 6022 590 6023
= 736 6
imp 6025 89
all 6026
imp 6027 89
imp 6028 121
spec 338 5 1858
spec 6029 590 6030
mp 4614 6031 1858
mp 6019 6024 6032
mp 5720 6033 1858
mp 1116 6015 6034
mp 285 1858 6035
intro 6036
* 6 17
s 6038
+ 6039 1
s 6
* 6041 127
s 6042
= 6040 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 6038
= 435 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
subst 2362 5 590 1858 2446
+ 1189 1
s 1187
* 6059 127
s 6060
= 6058 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 1188
= 435 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
* 1222 112
s 6075
= 7 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 5
= 127 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
= 1023 6076
imp 6090 89
all 6091
imp 6092 89
+ 6081 590
= 127 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
* 1187 127
s 6102
= 1915 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 761
= 435 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
= 7 6103
imp 6117 89
all 6118
imp 6119 89
+ 6108 5
= 435 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 4032
imp 6116 6129
* 1321 435
s 6131
= 169 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 17
= 583 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
= 7 6132
imp 6146 89
all 6147
imp 6148 89
+ 6137 5
= 583 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 104
imp 6145 6158
all 6159
= 169 5797
imp 6161 89
all 6162
imp 6163 89
+ 5802 17
= 590 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 5810 104
imp 6172 6173
all 6174
all 6175
= 761 533
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 531 6181
imp 6182 89
= 761 688
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 687 6188
imp 6189 89
imp 6190 104
imp 6183 6191
all 6192
all 6193
all 6194
spec 701 112 1858
spec 6195 17 6196
spec 6176 590 6197
spec 6160 583 6198
spec 6130 1 6199
* 1222 435
s 6201
= 1023 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 590
= 583 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
= 1915 1222
imp 6216 89
all 6217
imp 6218 89
= 2029 1187
imp 6220 89
all 6221
imp 6222 89
* 1187 583
s 6224
= 7 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 5
= 590 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
imp 6238 6128
imp 6223 6239
spec 5780 590 1858
spec 6240 583 6241
spec 92 1022 1858
mp 6219 6242 6243
mp 6215 6244 1858
mp 6101 6200 6245
= 169 496
imp 6247 89
all 6248
imp 6249 89
* 1 496
+ 6251 17
= 435 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6250 6257
imp 6258 89
subst 6259 5 590 1858 1858
mp 6089 6246 6260
subst 6074 583 1 6261 1858
subst 6056 590 5 6057 6262
mp 285 1858 6263
intro 6264
mp 5720 6037 6265
intro 6266
dne 6267
intro 6268
intro 6269
gen 6270
gen 6271
mp 4617 1858 6272
mp 5497 6273 1858
intro 6274
mp 5500 5718 6275
intro 6276
mp 5503 5675 6277
intro 6278
mp 5673 5674 6279
intro 6280
intro 6281
mp 5526 1858 1858
intro 6283
intro 6284
mp 5528 1858 6285
intro 6286
dne 6287
mp 5526 6282 6288
intro 6289
mp 5497 1858 1858
intro 6291
intro 6292
mp 5528 1858 6293
intro 6294
dne 6295
mp 5497 6290 6296
intro 6297
mp 5529 6298 1858
mp 5639 1858 6299
intro 6300
gen 6301
mp 5531 1858 6302
intro 6303
dne 6304
mp 5601 1858 6305
intro 6306
gen 6307
mp 5534 5574 6308
intro 6309
dne 6310
intro 6311
mp 750 1858 1858
intro 6313
intro 6314
mp 833 1858 6315
intro 6316
dne 6317
mp 750 6312 6318
intro 6319
mp 831 1858 1858
intro 6321
intro 6322
mp 833 1858 6323
intro 6324
dne 6325
mp 831 6320 6326
intro 6327
mp 834 1858 1858
intro 6329
intro 6330
mp 836 1858 6331
intro 6332
dne 6333
mp 834 6328 6334
intro 6335
mp 836 1858 5239
intro 6337
dne 6338
mp 247 6336 6339
intro 6340
mp 837 6341 1858
mp 5509 1858 6342
intro 6343
gen 6344
mp 839 1858 6345
intro 6346
dne 6347
mp 5482 1858 6348
intro 6349
gen 6350
mp 842 1858 6351
intro 6352
dne 6353
intro 6354
gen 6355
gen 6356
mp 885 5455 6357
intro 6358
* 369 590
s 6360
= 7 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 5
= 761 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
imp 6374 89
all 6375
imp 803 89
all 6377
imp 6378 89
= 1036 259
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 257 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
all 6389
spec 406 583 1858
spec 6390 435 6391
spec 6379 5 6392
= 169 6361
imp 6394 89
all 6395
imp 6396 89
+ 6366 17
= 761 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
* 632 761
s 6406
= 7 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 5
= 794 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
* 632 583
s 6421
= 169 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 17
= 590 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
= 7 6422
imp 6436 89
all 6437
imp 6438 89
+ 6427 5
= 590 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 104
imp 6435 6448
* 634 590
s 6450
= 169 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 17
= 761 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
= 7 6451
imp 6465 89
all 6466
imp 6467 89
+ 6456 5
= 761 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 104
imp 6464 6477
all 6478
* 369 761
s 6480
= 169 6481
imp 6482 89
all 6483
imp 6484 89
* 1 6481
+ 6486 17
= 794 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6485 6492
imp 6493 89
= 7 6481
imp 6495 89
all 6496
imp 6497 89
+ 6486 5
= 794 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 6506 104
imp 6494 6507
all 6508
all 6509
= 1036 533
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 531 6515
imp 6516 89
= 1036 688
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 687 6522
imp 6523 89
imp 6524 104
imp 6517 6525
all 6526
all 6527
all 6528
spec 701 435 1858
spec 6529 127 6530
spec 6510 17 6531
spec 6479 1 6532
spec 6449 5 6533
= 736 127
imp 6535 89
all 6536
imp 6537 89
= 633 435
imp 6539 89
all 6540
imp 6541 89
imp 6420 6447
imp 6542 6543
imp 754 5880
all 6545
spec 6546 17 1858
spec 6544 1 6547
mp 6538 6548 1858
mp 6374 6549 1858
mp 4953 6534 6550
mp 5126 6551 1858
subst 6420 1 5 6552 1858
mp 6405 1858 6553
intro 6554
gen 6555
mp 6376 6393 6556
intro 6557
dne 6558
intro 6559
intro 6560
intro 6561
gen 6562
gen 6563
gen 6564
gen 6565
gen 6566
gen 6567
gen 6568
mp 828 6359 6569
intro 6570
imp 434 354
imp 315 6572
all 6573
+ 435 17
+ 6575 1
= 6576 5
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6574 6581
imp 6582 89
imp 6583 89
imp 315 6584
imp 6585 89
imp 6586 89
all 6587
+ 1312 1
= 6589 5
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 357 6594
imp 6595 89
imp 6596 89
imp 315 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
spec 367 113 1858
spec 6602 5 6603
imp 803 266
imp 944 6605
all 6606
all 6607
imp 6608 89
imp 997 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 770 721
imp 754 6618
all 6619
all 6620
imp 6621 89
all 6622
= 1717 5
imp 6624 89
all 6625
imp 6626 89
imp 2273 354
imp 315 6628
all 6629
= 1030 5
imp 6631 89
all 6632
imp 6633 89
imp 803 721
imp 944 6635
all 6636
all 6637
imp 6638 89
all 6639
imp 6640 89
imp 6634 6641
imp 6630 6642
imp 315 6643
= 1921 5
imp 6645 89
all 6646
imp 6647 89
imp 5879 721
imp 582 6649
all 6650
all 6651
imp 6652 89
all 6653
imp 6654 89
imp 6648 6655
imp 357 6656
imp 315 6657
all 6658
= 1179 592
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 589 6664
imp 6665 89
imp 6666 721
imp 582 6667
all 6668
all 6669
imp 6670 89
all 6671
imp 6672 89
imp 5004 6673
imp 357 6674
imp 315 6675
all 6676
all 6677
spec 734 127 1858
spec 6678 112 6679
spec 6659 17 6680
spec 6644 1 6681
mp 315 6682 1858
mp 6574 6683 1858
= 1717 6575
imp 6685 89
all 6686
imp 6687 89
= 1030 1312
imp 6689 89
all 6690
imp 6691 89
imp 6593 6634
imp 6692 6693
= 1921 17
imp 6695 89
all 6696
imp 6697 89
imp 108 6648
imp 6698 6699
all 6700
+ 127 5
spec 125 127 1858
spec 6701 6702 6703
spec 6694 1 6704
= 6702 6702
spec 6686 5 1858
refl 6702
law 6708
mp 6706 6707 6709
intro 6710
mp 6688 6705 6711
mp 6580 6712 1858
mp 6627 6684 6713
= 1046 1121
imp 6715 89
all 6716
imp 6717 89
+ 1126 435
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 5879 266
imp 1116 6727
all 6728
all 6729
imp 6730 89
imp 6726 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
= 633 5413
imp 6740 89
all 6741
imp 6742 89
* 1 5413
+ 6744 127
= 5 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6743 6750
imp 6751 89
= 127 5515
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 5513 6757
imp 6758 89
= 112 5515
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 5513 6764
imp 6765 89
imp 6759 6766
imp 944 6767
all 6768
all 6769
imp 6770 89
imp 6752 6771
imp 6772 89
imp 6773 89
all 6774
imp 2273 487
imp 315 6776
all 6777
= 8 583
imp 6779 89
all 6780
imp 6781 89
imp 6782 568
imp 315 6783
all 6784
* 844 127
s 6786
= 169 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 17
= 5 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
= 435 592
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 589 6805
imp 6806 89
imp 6807 606
imp 1116 6808
all 6809
all 6810
imp 6811 89
imp 6800 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 350 6817
imp 6785 6818
imp 564 6819
imp 350 439
imp 315 6821
all 6822
= 5 5119
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 5118 6828
imp 6829 89
= 583 763
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 760 6835
imp 6836 89
= 112 763
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 760 6842
imp 6843 89
imp 6837 6844
imp 582 6845
all 6846
all 6847
imp 6848 89
imp 6830 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 434 6854
imp 6823 6855
imp 430 6856
all 6857
spec 622 1 1858
spec 621 5 6859
spec 6858 112 6860
spec 6820 17 6861
mp 311 6862 1858
mp 6778 6863 1858
= 6589 17
imp 6865 89
all 6866
imp 6867 89
= 113 1312
imp 6869 89
all 6870
imp 6871 89
= 128 2902
imp 6873 89
all 6874
imp 6875 89
+ 2902 1
= 6877 5
imp 6878 89
all 6879
imp 6880 89
imp 6881 706
imp 6876 6882
= 1717 17
imp 6884 89
all 6885
imp 6886 89
imp 108 6627
imp 6887 6888
all 6889
spec 125 17 1858
spec 6890 6575 6891
spec 6883 5 6892
+ 17 435
= 6894 6575
spec 6870 435 1858
+ 1 112
= 113 6897
spec 15 17 1858
spec 6898 435 6899
mp 6895 6896 6900
intro 6901
mp 6872 6893 6902
mp 6868 6903 1858
mp 117 6864 6904
= 1711 1635
imp 6906 89
all 6907
imp 6908 89
+ 1640 583
= 17 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 5902 266
imp 1630 6918
all 6919
all 6920
imp 6921 89
imp 6917 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
spec 6928 1 1858
imp 803 6766
imp 944 6932
all 6933
all 6934
imp 6935 89
imp 6752 6936
imp 6937 89
spec 6734 17 1858
mp 6752 1858 1858
= 435 5803
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 5801 6945
imp 6946 89
= 127 5803
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 5801 6952
imp 6953 89
imp 6947 6954
imp 5000 6955
= 435 763
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 760 6961
imp 6962 89
imp 6837 6963
imp 1630 6964
all 6965
spec 6966 5 1858
spec 6956 1 6967
mp 944 6968 1858
* 369 794
s 6970
= 7 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 5
= 1036 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 6947
imp 5000 6985
imp 5902 6837
imp 1630 6987
all 6988
spec 6989 5 1858
spec 6986 1 6990
mp 944 6991 1858
mp 803 6992 1858
mp 6759 6969 6993
intro 6994
intro 6995
gen 6996
gen 6997
mp 6935 6940 6998
intro 6999
mp 6938 6939 7000
intro 7001
mp 6736 6931 7002
intro 7003
intro 7004
mp 6770 1858 1858
intro 7006
intro 7007
mp 6772 1858 7008
intro 7009
dne 7010
mp 6770 7005 7011
intro 7012
intro 6940
intro 7014
mp 6772 1858 7015
intro 7016
dne 7017
mp 6752 7013 7018
intro 7019
mp 6773 7020 1858
mp 6930 1858 7021
intro 7022
gen 7023
mp 6775 6905 7024
intro 7025
dne 7026
mp 6739 1858 7027
intro 7028
gen 7029
mp 6623 6714 7030
intro 7031
dne 7032
intro 7033
mp 6580 1858 1858
intro 7035
intro 7036
mp 6582 1858 7037
intro 7038
dne 7039
mp 6580 7034 7040
intro 7041
mp 6574 1858 1858
intro 7043
intro 7044
mp 6582 1858 7045
intro 7046
dne 7047
mp 6574 7042 7048
intro 7049
mp 6583 1858 1858
intro 7051
intro 7052
mp 6585 1858 7053
intro 7054
dne 7055
mp 6583 7050 7056
intro 7057
mp 315 1858 1858
intro 7059
intro 7060
mp 6585 1858 7061
intro 7062
dne 7063
mp 315 7058 7064
intro 7065
mp 6586 7066 1858
mp 6617 1858 7067
intro 7068
gen 7069
mp 6588 6604 7070
intro 7071
dne 7072
gen 7073
gen 7074
gen 7075
gen 7076
mp 787 6571 7077
intro 7078
= 169 127
imp 7080 89
all 7081
imp 7082 89
imp 770 6766
imp 7083 7084
all 7085
all 7086
imp 7087 89
all 7088
imp 7089 89
imp 350 7090
all 7091
= 25 17
imp 7093 89
all 7094
imp 7095 89
spec 7091 5 1858
spec 92 5 1858
mp 7096 7097 7098
intro 7099
= 169 632
imp 7101 89
all 7102
imp 7103 89
imp 7104 7084
all 7105
all 7106
imp 7107 89
all 7108
imp 7109 89
imp 494 7110
imp 7091 7111
all 7112
= 2 17
imp 7114 89
all 7115
imp 7116 89
imp 251 722
all 7118
all 7119
imp 7120 89
all 7121
imp 7122 89
imp 7117 7123
ind 7091
= 0 259
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 257 7130
imp 7131 89
imp 5522 7132
imp 251 7133
all 7134
all 7135
spec 7121 0 1858
= 736 0
imp 7138 89
all 7139
imp 7140 89
imp 97 2327
imp 7141 7142
spec 2340 0 2341
spec 7143 5 7144
mp 251 7145 1858
spec 97 5 1858
mp 7117 7146 7147
mp 2322 2323 7148
intro 7149
dne 7150
intro 7151
intro 7152
gen 7153
gen 7154
mp 7136 7137 7155
intro 7156
intro 7157
mp 7124 7125 7158
mp 350 1858 1858
= 169 634
imp 7161 89
all 7162
imp 7163 89
imp 803 606
imp 7164 7165
all 7166
all 7167
imp 7168 89
all 7169
imp 7170 89
imp 5810 89
all 7172
imp 770 89
all 7174
imp 7175 89
= 794 259
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 257 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
all 7186
spec 406 435 1858
spec 7187 127 7188
spec 7176 5 7189
imp 5879 6844
imp 848 7191
all 7192
all 7193
imp 7194 89
all 7195
imp 7196 89
* 632 435
s 7198
= 169 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 17
= 5 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
imp 6963 6844
imp 754 7213
all 7214
all 7215
imp 7216 89
imp 7212 7217
imp 7218 89
imp 7219 89
all 7220
= 302 435
imp 7222 89
all 7223
imp 7224 89
= 59 583
imp 7226 89
all 7227
imp 7228 89
imp 2273 7229
imp 315 7230
all 7231
* 634 583
s 7233
= 169 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 17
= 5 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
= 583 796
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 793 7252
imp 7253 89
= 112 796
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 793 7259
imp 7260 89
imp 7254 7261
imp 944 7262
all 7263
all 7264
imp 7265 89
imp 7247 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 2273 7271
imp 7232 7272
imp 7225 7273
= 302 583
imp 7275 89
all 7276
imp 7277 89
= 59 590
imp 7279 89
all 7280
imp 7281 89
imp 350 7282
imp 315 7283
all 7284
= 5 6398
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 6397 7290
imp 7291 89
= 590 5872
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 5870 7297
imp 7298 89
= 112 5872
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 5870 7304
imp 7305 89
imp 7299 7306
imp 582 7307
all 7308
all 7309
imp 7310 89
imp 7292 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 6782 7316
imp 7285 7317
imp 7278 7318
all 7319
= 761 592
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 589 7325
imp 7326 89
imp 7327 606
imp 582 7328
all 7329
all 7330
imp 7331 89
imp 578 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 350 7337
imp 571 7338
imp 564 7339
all 7340
all 7341
spec 622 5 1858
spec 7342 112 7343
spec 7320 17 7344
spec 7274 1 7345
mp 430 7346 1858
= 8 590
imp 7348 89
all 7349
imp 7350 89
imp 7351 7229
imp 315 7352
spec 7353 1 1858
mp 315 7354 1858
= 128 583
imp 7356 89
all 7357
imp 7358 89
= 25 435
imp 7360 89
all 7361
imp 7362 89
imp 6627 108
imp 7363 7364
spec 125 1 1858
spec 124 112 7366
spec 7365 435 7367
mp 434 7368 1858
mp 7359 7369 1858
mp 6782 7355 7370
intro 7371
intro 7372
gen 7373
mp 442 7347 7374
= 1921 127
imp 7376 89
all 7377
imp 7378 89
imp 5004 108
imp 6019 7380
spec 124 583 7366
spec 7381 112 7382
* 632 590
s 7384
= 7 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 5
= 761 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
= 8 761
imp 7399 89
all 7400
imp 7401 89
imp 7398 7402
= 8 794
imp 7404 89
all 7405
imp 7406 89
imp 803 7407
all 7408
= 8 1036
imp 7410 89
all 7411
imp 7412 89
imp 6386 7413
all 7414
all 7415
spec 627 583 1858
spec 7416 435 7417
spec 7409 17 7418
spec 7403 1 7419
mp 5810 7420 1858
mp 7351 7383 7421
mp 7379 7422 1858
mp 434 7375 7423
imp 5902 7261
imp 4428 7425
all 7426
all 7427
imp 7428 89
all 7429
imp 7430 89
spec 7429 1 1858
= 5 435
imp 7433 89
= 736 590
imp 7435 89
all 7436
imp 7437 89
= 583 6499
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 6498 7443
imp 7444 89
= 127 6499
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 6498 7450
imp 7451 89
imp 7445 7452
imp 7438 7453
= 435 5872
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 5870 7459
imp 7460 89
imp 7299 7461
imp 1116 7462
all 7463
spec 7464 5 1858
spec 7454 1 7465
mp 754 7466 1858
* 369 1036
s 7468
= 7 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 5
= 1179 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
imp 7482 7445
imp 7438 7483
imp 5926 7299
imp 1116 7485
all 7486
spec 7487 5 1858
spec 7484 1 7488
mp 754 7489 1858
mp 5879 7490 1858
mp 6963 7467 7491
intro 7492
spec 6022 435 6023
spec 6029 435 6030
mp 848 7495 1858
mp 3876 7494 7496
mp 7434 7497 1858
mp 754 7493 7498
mp 6844 1858 7499
intro 7500
* 6 761
s 7502
= 169 7503
imp 7504 89
all 7505
imp 7506 89
* 1 7503
+ 7508 17
= 127 7509
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 7507 7514
imp 7515 89
subst 2362 5 435 1858 2446
* 844 794
s 7518
= 7 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 5
= 1036 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
* 1022 761
s 7533
= 7 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 5
= 127 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
= 633 7519
imp 7548 89
all 7549
imp 7550 89
+ 7524 127
= 1036 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
* 1022 1036
s 7560
= 1046 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 435
= 1179 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
= 7 7561
imp 7575 89
all 7576
imp 7577 89
+ 7566 5
= 1179 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7578 7584
imp 7585 89
imp 7586 2791
imp 7574 7587
* 1222 1179
s 7589
= 169 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 17
= 1084 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
= 7 7590
imp 7604 89
all 7605
imp 7606 89
+ 7595 5
= 1084 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7607 7613
imp 7614 89
imp 7615 104
imp 7603 7616
all 7617
* 369 1084
s 7619
= 169 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 17
= 1047 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
= 7 7620
imp 7634 89
all 7635
imp 7636 89
+ 7625 5
= 1047 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 104
imp 7633 7646
all 7647
all 7648
= 1076 533
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 531 7654
imp 7655 89
= 1076 688
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 687 7661
imp 7662 89
imp 7663 104
imp 7656 7664
all 7665
all 7666
all 7667
spec 701 794 1858
spec 7668 761 7669
spec 7649 435 7670
spec 7618 112 7671
spec 7588 1 7672
mp 7559 7673 1858
mp 7532 7674 1858
subst 7547 112 1 7675 1858
intro 7676
* 6 1036
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 1179 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
subst 4073 435 5 7517 4134
subst 7692 5 435 7693 1858
mp 7532 7677 7694
subst 7516 435 5 7517 7695
mp 6844 1858 7696
intro 7697
mp 7434 7501 7698
intro 7699
dne 7700
intro 7701
intro 7702
gen 7703
gen 7704
mp 7194 7432 7705
intro 7706
intro 7707
mp 7216 1858 1858
intro 7709
intro 7710
mp 7218 1858 7711
intro 7712
dne 7713
mp 7216 7708 7714
intro 7715
mp 7212 1858 1858
intro 7717
intro 7718
mp 7218 1858 7719
intro 7720
dne 7721
mp 7212 7716 7722
intro 7723
mp 7219 7724 1858
mp 7431 1858 7725
intro 7726
gen 7727
mp 7221 7424 7728
intro 7729
dne 7730
mp 7197 1858 7731
intro 7732
gen 7733
mp 7173 7190 7734
intro 7735
dne 7736
mp 7171 1858 7737
intro 7738
gen 7739
mp 7089 7160 7740
intro 7741
dne 7742
intro 7743
= 25 168
imp 7745 89
all 7746
imp 7747 89
imp 186 108
imp 7748 7749
spec 124 193 7366
spec 7750 17 7751
spec 102 1 1858
mp 102 7752 7753
mp 494 7754 1858
mp 350 7744 7755
intro 7756
intro 7757
gen 7758
mp 7113 7159 7759
mp 7092 7100 7760
intro 7761
intro 7762
intro 7763
gen 7764
gen 7765
gen 7766
gen 7767
mp 735 7079 7768
intro 7769
+ 541 5
= 7771 435
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 687 7776
imp 7777 89
+ 541 17
= 7779 435
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 531 7784
imp 7785 89
= 736 7199
imp 7787 89
all 7788
imp 7789 89
* 7199 1
+ 7791 112
= 7792 583
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 7 7199
imp 7800 89
all 7801
imp 7802 89
+ 7791 5
= 7804 583
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7811 1873
imp 7799 7812
* 7234 1
+ 7814 17
= 7815 590
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7238 7820
imp 7821 89
= 7 7234
imp 7823 89
all 7824
imp 7825 89
+ 7814 5
= 7827 590
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7826 7832
imp 7833 89
imp 7834 104
imp 7822 7835
all 7836
= 658 761
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 657 7842
imp 7843 89
= 375 761
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 373 7849
imp 7850 89
imp 7851 104
imp 7844 7852
all 7853
all 7854
spec 677 127 1858
spec 7855 252 7856
spec 7837 5 7857
spec 7813 1 7858
+ 7204 5
= 583 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 7803 7865
imp 7866 89
imp 7867 7811
* 585 1
+ 7869 5
= 7870 590
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 589 7875
imp 7876 89
imp 599 7877
all 7878
= 761 259
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 257 7884
imp 7885 89
= 389 761
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 257 7891
imp 7892 89
imp 7886 7893
all 7894
all 7895
spec 682 127 1858
spec 7896 112 7897
spec 7879 17 7898
spec 7868 5 7899
mp 540 7900 1858
mp 7786 7859 7901
spec 7868 1 7899
mp 695 7903 1858
mp 7778 7902 7904
intro 7905
intro 7906
gen 7907
gen 7908
gen 7909
gen 7910
gen 7911
mp 702 7770 7912
intro 7913
mp 257 1858 1858
intro 7915
intro 7916
mp 265 1858 7917
intro 7918
dne 7919
mp 257 1858 7920
mp 263 1858 1858
intro 7922
intro 7923
mp 265 1858 7924
intro 7925
dne 7926
spec 7781 1 1858
* 499 5
+ 7929 17
= 7930 1
subst 4138 127 259 1858 4301
= 7930 42
= 541 532
spec 66 253 1858
spec 7934 1 7935
refl 389
law 7937
subst 7933 388 258 7936 7938
subst 7931 259 127 7932 7939
mp 390 7928 7940
intro 7941
mp 7783 1858 7942
intro 7943
gen 7944
mp 262 7927 7945
intro 7946
dne 7947
mp 393 7921 7948
intro 7949
intro 7950
gen 7951
gen 7952
gen 7953
gen 7954
mp 683 7914 7955
intro 7956
imp 644 89
all 7958
+ 639 17
= 640 7960
= 4276 6897
imp 7962 2699
spec 4285 17 4286
spec 7963 639 7964
+ 4734 127
= 7966 1
+ 4722 112
+ 4734 112
= 7968 7969
imp 350 1873
imp 121 7971
spec 214 5 1858
spec 7972 1 7973
= 736 634
imp 7975 89
all 7976
imp 7977 89
= 633 844
imp 7979 89
all 7980
imp 7981 89
+ 948 112
= 7983 583
+ 4722 127
= 7985 583
imp 7986 204
imp 7984 7987
imp 7982 7988
= 1046 1022
imp 7990 89
all 7991
imp 7992 89
+ 1120 127
= 7994 590
* 844 1
+ 7996 435
= 7997 590
imp 7998 204
imp 7995 7999
imp 7993 8000
all 8001
= 1711 1222
imp 8003 89
all 8004
imp 8005 89
+ 1634 435
= 8007 761
* 1022 1
+ 8009 17
= 8010 761
imp 8011 204
imp 8008 8012
imp 8006 8013
all 8014
all 8015
= 633 1187
imp 8017 89
all 8018
imp 8019 89
+ 1223 112
= 8021 794
* 1222 1
+ 8023 17
= 8024 794
imp 8025 204
imp 8022 8026
imp 8020 8027
all 8028
all 8029
all 8030
= 640 1036
= 643 1036
imp 8033 204
imp 8032 8034
imp 638 8035
all 8036
all 8037
all 8038
all 8039
spec 652 435 1858
spec 8040 127 8041
spec 8031 17 8042
spec 8016 112 8043
spec 8002 1 8044
spec 7989 5 8045
mp 7978 8046 1858
mp 644 8047 1858
mp 641 8048 1858
mp 108 7974 8049
= 1046 844
imp 8051 89
all 8052
imp 8053 89
= 7966 583
= 7968 583
imp 8056 350
imp 8055 8057
imp 8054 8058
= 1711 1022
imp 8060 89
all 8061
imp 8062 89
+ 1120 435
= 8064 590
+ 7996 127
= 8066 590
imp 8067 204
imp 8065 8068
imp 8063 8069
all 8070
= 1023 1222
imp 8072 89
all 8073
imp 8074 89
+ 1634 583
= 8076 761
imp 8077 8012
imp 8075 8078
all 8079
all 8080
spec 8031 112 8042
spec 8081 17 8082
spec 8071 5 8083
spec 8059 1 8084
mp 638 8085 1858
mp 641 8086 1858
mp 644 8087 1858
mp 204 8050 8088
subst 2362 5 1 8089 2446
subst 2450 1 5 8090 2602
refl 7960
law 8092
subst 7970 5 1 8091 8093
= 1 7983
refl 643
law 8096
subst 8095 643 435 1858 8097
subst 4122 643 7960 8094 8098
subst 7967 435 7960 8099 1858
mp 7961 7965 8100
mp 2698 1858 8101
intro 8102
gen 8103
mp 7959 1858 8104
intro 8105
dne 8106
mp 37 1858 8107
intro 8108
gen 8109
mp 661 1858 8110
intro 8111
dne 8112
intro 8113
mp 669 1858 1858
intro 8115
intro 8116
mp 671 1858 8117
intro 8118
dne 8119
mp 669 8114 8120
intro 8121
mp 373 1858 1858
intro 8123
intro 8124
mp 671 1858 8125
intro 8126
dne 8127
mp 373 8122 8128
intro 8129
mp 672 8130 1858
intro 8131
mp 662 1858 1858
intro 8133
intro 8134
mp 664 1858 8135
intro 8136
dne 8137
mp 662 8132 8138
intro 8139
mp 657 1858 1858
intro 8141
intro 8142
mp 664 1858 8143
intro 8144
dne 8145
mp 657 8140 8146
intro 8147
mp 665 8148 1858
intro 8149
intro 8150
gen 8151
gen 8152
gen 8153
gen 8154
mp 678 7957 8155
intro 8156
s 7966
+ 8158 1
= 8159 7966
imp 8160 89
all 8161
imp 8162 89
spec 181 640 1858
+ 7983 1
= 8165 7966
imp 8166 89
all 8167
imp 8168 89
= 8159 7983
imp 8170 89
all 8171
imp 8172 89
+ 5164 435
s 8174
+ 8175 1
* 844 17
+ 8177 127
= 8176 8178
imp 8179 89
all 8180
imp 8181 89
+ 8178 1
= 8183 5
imp 8184 89
all 8185
imp 8186 89
= 8176 5
imp 8188 89
all 8189
imp 8190 89
imp 8187 8191
imp 8182 8192
* 1022 127
+ 8194 583
s 8195
+ 8196 1
= 8197 17
imp 8198 89
all 8199
imp 8200 89
= 8197 5
imp 8202 89
all 8203
imp 8204 89
imp 108 8205
imp 8201 8206
all 8207
s 640
spec 125 8209 1858
spec 8208 643 8210
spec 8193 640 8211
+ 4734 634
+ 8213 1
= 8214 7983
imp 8215 89
all 8216
imp 8217 89
= 8159 8213
imp 8219 89
all 8220
imp 8221 89
+ 5164 844
= 8176 8223
imp 8224 89
all 8225
imp 8226 89
+ 8223 1
= 8228 5
imp 8229 89
all 8230
imp 8231 89
imp 8232 8191
imp 8227 8233
+ 639 632
spec 8208 8235 8210
spec 8234 643 8236
+ 4734 632
+ 8238 1
= 8239 8213
imp 8240 89
all 8241
imp 8242 89
= 8159 8238
imp 8244 89
all 8245
imp 8246 89
+ 5164 634
= 8176 8248
imp 8249 89
all 8250
imp 8251 89
+ 8248 1
= 8253 5
imp 8254 89
all 8255
imp 8256 89
imp 8257 8191
imp 8252 8258
+ 639 369
spec 8208 8260 8210
spec 8259 8235 8261
= 8209 8260
= 8158 1
imp 8264 8191
spec 110 8209 1858
spec 8265 8260 8266
= 1 8238
addS 639 112
law 8269
refl 8260
law 8271
subst 8268 8260 8209 8270 8272
mp 8263 8267 8273
mp 8247 8262 8274
+ 4734 1
= 8276 4734
imp 8277 89
all 8278
imp 8279 89
+ 5164 1
= 8281 5164
imp 8282 89
all 8283
imp 8284 89
+ 5164 5
= 8253 8286
imp 8287 89
all 8288
imp 8289 89
imp 2268 8290
imp 8285 8291
+ 8194 1
= 8293 8194
imp 8294 89
all 8295
imp 8296 89
+ 8194 17
+ 8298 1
+ 8194 5
= 8299 8300
imp 8301 89
all 8302
imp 8303 89
imp 108 8304
imp 8297 8305
all 8306
+ 6201 1
= 8308 112
imp 8309 89
all 8310
imp 8311 89
+ 6201 17
+ 8313 1
= 8314 135
imp 8315 89
all 8316
imp 8317 89
imp 108 8318
imp 8312 8319
all 8320
all 8321
spec 144 639 1858
spec 8322 639 8323
spec 8307 369 8324
spec 8292 632 8325
spec 92 639 1858
mp 8280 8326 8327
mp 638 8328 1858
mp 8243 8275 8329
mp 8222 8237 8330
+ 948 1
= 8332 7983
imp 8333 89
all 8334
imp 8335 89
= 8214 948
imp 8337 89
all 8338
imp 8339 89
= 8228 8177
imp 8341 89
all 8342
imp 8343 89
+ 8177 1
= 8345 5
imp 8346 89
all 8347
imp 8348 89
imp 8349 8232
imp 8344 8350
+ 8194 1022
+ 8352 1
= 8353 17
imp 8354 89
all 8355
imp 8356 89
= 8353 5
imp 8358 89
all 8359
imp 8360 89
imp 108 8361
imp 8357 8362
all 8363
spec 125 8235 1858
spec 8364 642 8365
spec 8351 643 8366
* 634 168
+ 8368 1
= 8369 948
imp 8370 89
all 8371
imp 8372 89
= 8214 8368
imp 8374 89
all 8375
imp 8376 89
* 844 369
= 8228 8378
imp 8379 89
all 8380
imp 8381 89
+ 8378 1
= 8383 5
imp 8384 89
all 8385
imp 8386 89
imp 8387 8232
imp 8382 8388
* 632 6
spec 8364 8390 8365
spec 8389 642 8391
= 8235 8390
= 8213 1
imp 8394 8232
spec 110 8235 1858
spec 8395 8390 8396
= 1 8368
mulS 632 5
law 8399
refl 8390
law 8401
subst 8398 8390 8235 8400 8402
mp 8393 8397 8403
mp 8377 8392 8404
= 8383 1120
imp 8406 89
all 8407
imp 8408 89
imp 2327 8409
imp 5163 8410
= 1023 1022
imp 8412 89
all 8413
imp 8414 89
* 1022 17
+ 8416 1
= 8417 1634
imp 8418 89
all 8419
imp 8420 89
imp 108 8421
imp 8415 8422
all 8423
= 1915 112
imp 8425 89
all 8426
imp 8427 89
* 1222 17
+ 8429 1
= 8430 148
imp 8431 89
all 8432
imp 8433 89
imp 108 8434
imp 8428 8435
all 8436
all 8437
spec 157 632 1858
spec 8438 632 8439
spec 8424 6 8440
spec 8411 1 8441
mp 5159 8442 5198
mp 186 8443 1858
mp 8373 8405 8444
mp 8340 8367 8445
= 643 643
spec 8334 17 1858
mp 8447 8448 8097
intro 8449
mp 8336 8446 8450
mp 8218 8331 8451
mp 8173 8212 8452
= 643 640
= 7983 1
imp 8455 8187
spec 110 643 1858
spec 8456 640 8457
= 1 7966
refl 640
law 8460
subst 8459 640 435 1858 8461
subst 8455 435 640 8462 1858
mp 8454 8458 8463
mp 8169 8453 8464
mp 8163 8164 8465
intro 8466
mp 186 8467 4529
intro 8468
dne 8469
intro 8470
intro 8471
intro 8472
gen 8473
gen 8474
gen 8475
gen 8476
gen 8477
gen 8478
mp 653 8157 8479
intro 8480
imp 2450 89
spec 210 1 1858
spec 209 5 8483
imp 358 350
spec 206 5 1858
spec 8485 1 8486
mp 200 8487 1858
mp 204 8484 8488
imp 1873 121
spec 110 5 1858
spec 8490 1 8491
subst 2450 1 5 1858 2602
mp 104 8492 8493
mp 108 1858 8494
intro 8495
mp 8482 8489 8496
intro 8497
gen 8498
gen 8499
mp 631 8481 8500
intro 8501
+ 5 258
= 8503 127
spec 7361 258 1858
* 5 499
+ 17 8506
= 8507 1
= 25 42
spec 15 5 1858
spec 8509 258 8510
subst 8508 259 127 7932 8511
mp 8504 8505 8512
intro 8513
mp 7363 1858 8514
intro 8515
gen 8516
mp 262 7927 8517
intro 8518
dne 8519
intro 8520
gen 8521
gen 8522
gen 8523
gen 8524
mp 628 8502 8525
intro 8526
= 7 127
imp 8528 89
all 8529
imp 8530 89
* 6 435
s 8532
* 8533 1
* 7199 17
s 8535
= 8534 8536
imp 8537 89
all 8538
imp 8539 89
imp 8531 8540
all 8541
imp 8542 89
all 8543
imp 204 439
imp 315 8545
all 8546
* 6 583
s 8548
* 8549 1
* 5797 17
s 8551
= 8550 8552
imp 8553 89
all 8554
imp 8555 89
imp 494 8556
all 8557
imp 8558 89
all 8559
imp 8560 89
imp 8547 8561
imp 430 8562
spec 513 17 1858
spec 8563 5 8564
mp 564 8565 1858
mp 571 8566 1858
+ 7204 112
= 5 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 7790 8573
imp 8574 89
imp 770 6844
imp 754 8576
all 8577
all 8578
imp 8579 89
imp 8575 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
s 7929
* 498 435
+ 8587 17
* 8586 8588
+ 435 8589
= 8590 533
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 531 8595
imp 8596 89
* 7234 112
s 8598
* 7233 590
+ 8600 127
* 8599 8601
+ 590 8602
= 8603 592
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 589 8608
imp 8609 89
imp 599 8610
imp 582 8611
all 8612
all 8613
imp 8614 89
imp 8597 8615
imp 8616 89
s 388
* 252 127
+ 8619 5
* 8618 8620
+ 127 8621
spec 8583 8622 1858
= 25 498
imp 8624 89
all 8625
imp 8626 89
imp 121 6028
spec 175 5 1858
spec 8628 252 8629
= 128 498
imp 8631 89
all 8632
imp 8633 89
= 25 127
imp 8635 89
all 8636
imp 8637 89
= 113 435
imp 8639 89
all 8640
imp 8641 89
imp 6627 121
imp 8642 8643
= 128 17
imp 8645 89
all 8646
imp 8647 89
imp 108 706
imp 8648 8649
all 8650
spec 125 5 1858
spec 8651 112 8652
spec 8644 252 8653
mp 8638 8654 1858
+ 5696 1
= 8656 498
imp 8657 89
all 8658
imp 8659 89
= 128 5696
imp 8661 89
all 8662
imp 8663 89
* 51 435
= 1717 8665
imp 8666 89
all 8667
imp 8668 89
+ 8665 1
= 8670 5
imp 8671 89
all 8672
imp 8673 89
imp 8674 6627
imp 8669 8675
= 1030 17
imp 8677 89
all 8678
imp 8679 89
imp 108 6634
imp 8680 8681
all 8682
spec 125 112 1858
spec 8683 5292 8684
spec 8676 252 8685
= 112 5292
imp 2791 6627
spec 110 112 1858
spec 8688 5292 8689
= 1 5696
spec 56 112 1858
refl 5292
law 8693
subst 8691 5292 112 8692 8694
mp 8687 8690 8695
mp 8664 8686 8696
= 128 127
imp 8698 89
all 8699
imp 8700 89
= 8670 639
imp 8702 89
all 8703
imp 8704 89
imp 6627 8705
imp 4479 8706
= 302 634
imp 8708 89
all 8709
imp 8710 89
+ 4896 1
= 8712 948
imp 8713 89
all 8714
imp 8715 89
imp 108 8716
imp 8711 8717
all 8718
= 8712 148
imp 8720 89
all 8721
imp 8722 89
imp 108 8723
imp 564 8724
all 8725
all 8726
spec 157 51 1858
spec 8727 168 8728
spec 8719 112 8729
spec 8707 112 8730
mp 4475 8731 4488
spec 92 112 1858
mp 8701 8732 8733
mp 8660 8697 8734
mp 8634 8655 8735
mp 8627 8630 8736
mp 531 1858 8737
* 1 8620
+ 8739 127
* 8740 253
+ 8741 5
= 8622 8742
spec 8592 8740 1858
s 541
* 8745 8588
+ 435 8746
* 1 8588
+ 8748 435
* 8749 499
+ 8750 17
= 8747 8751
s 7791
* 7198 583
+ 8754 5
* 8753 8755
+ 583 8756
* 1 8755
+ 8758 583
* 8759 7199
+ 8760 5
= 8757 8761
all 8762
s 7814
* 7233 17
+ 8765 5
* 8764 8766
+ 17 8767
* 1 8766
+ 8769 17
* 8770 7234
+ 8771 5
= 8768 8772
all 8773
all 8774
spec 526 252 1858
spec 8775 127 8776
spec 8763 5 8777
spec 8752 1 8778
mp 8743 8744 8779
intro 8780
mp 8594 8738 8781
intro 8782
mp 8597 1858 8783
= 7869 8602
imp 8785 89
all 8786
imp 8787 89
* 6361 1
= 8789 5
imp 8790 89
all 8791
imp 8792 89
+ 761 5
= 8794 6398
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 6397 8799
imp 8800 89
imp 8793 8801
imp 6405 8802
+ 8754 112
* 8536 8804
= 169 6407
imp 8806 89
all 8807
imp 8808 89
+ 6412 17
= 794 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
* 6407 1
= 8818 5
imp 8819 89
all 8820
imp 8821 89
+ 794 5
= 8823 8810
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8809 8828
imp 8829 89
imp 8822 8830
imp 8817 8831
all 8832
= 169 6971
imp 8834 89
all 8835
imp 8836 89
+ 6976 17
= 1036 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8837 8843
imp 8844 89
* 6971 1
= 8846 5
imp 8847 89
all 8848
imp 8849 89
+ 1036 5
= 8851 8838
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8837 8856
imp 8857 89
imp 8850 8858
imp 8845 8859
all 8860
all 8861
= 1179 533
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 531 8867
imp 8868 89
+ 1179 5
= 8870 533
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 531 8875
imp 8876 89
imp 545 8877
imp 8869 8878
all 8879
all 8880
all 8881
spec 559 583 1858
spec 8882 435 8883
spec 8862 5 8884
spec 8833 1 8885
spec 8803 8805 8886
mp 599 8887 1858
= 7869 8599
imp 8889 89
all 8890
imp 8891 89
* 844 590
s 8893
* 8894 127
s 8895
= 8789 8896
imp 8897 89
all 8898
imp 8899 89
* 8896 5
= 8789 8901
imp 8902 89
all 8903
imp 8904 89
imp 8900 8905
= 8818 17
imp 8907 89
all 8908
imp 8909 89
= 8818 69
imp 8911 89
all 8912
imp 8913 89
imp 8910 8914
all 8915
spec 335 8533 1858
spec 8916 8536 8917
spec 8906 8804 8918
= 7 583
imp 8920 89
all 8921
imp 8922 89
* 6 590
s 8924
* 8925 1
= 8926 8896
imp 8927 89
all 8928
imp 8929 89
imp 8923 8930
spec 8931 5 1858
mp 582 8932 1858
mp 8892 8919 8933
mp 8788 8888 8934
intro 8935
intro 8936
gen 8937
gen 8938
mp 8614 8784 8939
intro 8940
mp 8617 8623 8941
intro 8942
mp 8585 1858 8943
intro 8944
gen 8945
mp 8544 8567 8946
intro 8947
dne 8948
intro 8949
intro 8950
intro 8951
gen 8952
gen 8953
gen 8954
gen 8955
mp 623 8527 8956
intro 8957
mp 531 1858 1858
intro 8959
intro 8960
mp 539 1858 8961
intro 8962
dne 8963
mp 531 1858 8964
mp 537 1858 1858
intro 8966
intro 8967
mp 539 1858 8968
intro 8969
dne 8970
+ 583 17
= 8972 8568
imp 8973 89
all 8974
imp 8975 89
= 7791 17
imp 8977 89
all 8978
+ 7239 127
= 1505 8980
imp 8981 89
all 8982
imp 8983 89
* 8 7199
+ 8985 112
= 8972 8986
spec 8982 8 1858
* 18 7234
+ 8989 127
= 6897 8990
* 5 7199
+ 8992 112
subst 3959 583 8993 1858 4068
* 17 7234
+ 8995 127
+ 8996 1
= 8997 8990
* 7234 5
= 1 8999
refl 7791
law 9001
subst 9000 7791 17 1858 9002
subst 4736 17 7791 9003 4744
+ 8996 8999
= 9005 1
* 127 435
* 1 9007
* 5 9007
+ 2817 112
+ 9009 9010
+ 5 9011
+ 4070 9012
+ 9008 9013
+ 1 9014
= 1 8990
= 8990 1
+ 9009 2817
+ 5 9018
+ 4070 9019
+ 9008 9020
+ 1 9021
+ 9022 112
* 435 583
* 5 9024
* 17 9024
+ 9026 2819
+ 17 9027
+ 3791 9028
+ 9025 9029
+ 5 9030
+ 9031 127
= 9032 1
+ 9021 112
+ 1 9034
+ 9030 127
+ 5 9036
= 9037 8
= 9036 1
+ 9020 112
+ 9008 9040
+ 9029 127
+ 9025 9042
+ 9025 1
= 9043 9044
= 9042 1
+ 9019 112
+ 4070 9047
+ 9028 127
+ 3791 9049
+ 3791 1
= 9050 9051
= 9049 1
+ 9018 112
+ 5 9054
+ 9027 127
+ 17 9056
= 9057 25
+ 9027 1
+ 2819 1
+ 9026 9060
= 9059 9061
* 583 590
* 112 9063
+ 9064 5
+ 9065 1
+ 9064 8
= 9066 9067
all 9068
spec 23 9009 1858
spec 9069 2817 9070
spec 9062 112 9071
refl 9055
law 9073
subst 9058 9054 9011 9072 9074
+ 9028 1
+ 17 9059
= 9076 9077
+ 112 8
= 159 9079
all 9080
spec 23 5 1858
spec 9081 9018 9082
spec 9078 112 9083
subst 9053 9055 9012 9075 9084
refl 9048
law 9086
subst 9052 9047 9012 9085 9087
+ 9029 1
+ 3791 9076
= 9089 9090
+ 3793 5
+ 9092 1
+ 3793 8
= 9093 9094
all 9095
spec 23 4070 1858
spec 9096 9019 9097
spec 9091 112 9098
subst 9046 9048 9013 9088 9099
refl 9041
law 9101
subst 9045 9040 9013 9100 9102
+ 9030 1
+ 9025 9089
= 9104 9105
* 17 9063
+ 9107 5
+ 9108 1
+ 9107 8
= 9109 9110
all 9111
spec 23 9008 1858
spec 9112 9020 9113
spec 9106 112 9114
subst 9039 9041 9014 9103 9115
refl 9035
law 9117
subst 9038 9034 9014 9116 9118
+ 9031 1
+ 5 9104
= 9120 9121
spec 23 1 1858
spec 22 9021 9123
spec 9122 112 9124
subst 9033 9035 9015 9119 9125
= 8990 4276
= 8989 1
+ 9007 435
+ 51 9129
* 13 9130
+ 5 17
+ 9024 583
+ 51 9133
* 9132 9134
= 9135 1
+ 9008 4070
+ 1 9137
+ 9138 9019
+ 9025 3791
+ 5 9140
+ 9141 9028
= 9142 1
+ 9137 9019
+ 1 9144
+ 9140 9028
+ 5 9146
= 9147 8
+ 9140 1
+ 9025 9051
= 9149 9150
spec 9112 4070 9113
spec 9151 9019 9152
refl 9145
law 9154
subst 9148 9144 9021 9153 9155
+ 9141 1
+ 5 9149
= 9157 9158
spec 22 9137 9123
spec 9159 9019 9160
subst 9143 9145 9022 9156 9161
* 1 9130
* 5 9130
+ 9163 9164
* 5 9134
* 17 9134
+ 9166 9167
= 9168 1
+ 9138 9164
+ 9141 9167
= 9171 9157
= 9167 1
* 5 51
* 5 9129
+ 9174 9175
* 17 51
* 17 9133
+ 9177 9178
= 9179 1
+ 5 9175
+ 17 9178
= 9182 25
+ 9024 1
* 17 9184
+ 9026 70
= 9185 9186
* 112 8
+ 148 324
= 9188 9189
all 9190
spec 74 5 1858
spec 9191 9007 9192
spec 9187 435 9193
refl 9181
law 9195
subst 9183 9175 9018 9194 9196
+ 1 9178
= 9179 9198
spec 53 5 1858
refl 9176
law 9201
subst 9199 9174 5 9200 9202
subst 9180 9181 9019 9197 9203
* 17 302
+ 9177 70
= 9205 9206
spec 9191 51 9192
spec 9207 9129 9208
subst 9173 9176 9019 9204 9209
refl 9170
law 9211
subst 9172 9164 9019 9210 9212
+ 1 9167
= 9168 9214
= 9166 1
* 1 9129
+ 52 9217
* 5 9133
+ 9174 9219
= 9220 1
+ 1 9217
+ 5 9219
= 9223 8
* 5 9184
+ 9025 59
= 9225 9226
spec 74 1 1858
spec 73 9007 9228
spec 9227 435 9229
refl 9222
law 9231
subst 9224 9217 9137 9230 9232
+ 1 9219
= 9220 9234
spec 53 1 1858
refl 9218
law 9237
subst 9235 52 1 9236 9238
subst 9221 9222 9138 9233 9239
* 5 302
+ 9174 59
= 9241 9242
spec 73 51 9228
spec 9243 9129 9244
subst 9216 9218 9138 9240 9245
refl 9165
law 9247
subst 9215 9163 9138 9246 9248
subst 9169 9170 9139 9213 9249
* 9132 1
+ 59 70
= 9251 9252
spec 80 1 1858
spec 79 5 9254
spec 9253 9130 9255
subst 9136 9165 9139 9250 9256
subst 9136 9139 9022 9162 9257
* 13 7199
* 9132 7234
= 9260 9251
= 7234 1
+ 9129 51
+ 9133 51
= 9264 1
+ 51 435
+ 9007 9266
+ 9024 302
+ 51 9184
= 9268 9269
+ 9063 8
+ 9063 1
+ 5 9272
= 9271 9273
all 9274
spec 34 9007 1858
spec 9275 51 9276
spec 9270 435 9277
+ 435 51
+ 9007 9279
+ 583 51
+ 9024 9281
= 9282 9184
+ 1 583
= 1030 9284
spec 15 435 1858
spec 9285 51 9286
refl 9280
law 9288
subst 9283 9279 9266 9287 9289
+ 9133 1
+ 9024 1030
= 9291 9292
+ 9063 5
+ 9294 1
= 9295 9271
all 9296
spec 23 9007 1858
spec 9297 435 9298
spec 9293 51 9299
subst 9265 9280 9267 9290 9300
subst 9265 9267 9130 9278 9301
s 9129
= 1 9264
+ 9129 0
s 9305
+ 9133 0
s 9307
= 9308 193
add0 9129
law 9310
refl 9306
law 9312
subst 9309 9305 9129 9311 9313
addS 9129 0
law 9315
subst 9265 9306 9303 9314 9316
refl 9263
law 9318
subst 9304 9263 9303 9317 9319
= 7234 193
= 7233 1
+ 51 127
* 9323 435
* 9266 583
= 9325 1
+ 435 9007
spec 9285 9007 9286
+ 8665 9007
* 51 583
+ 9330 9024
+ 1 9024
= 9331 9332
spec 56 435 1858
refl 9329
law 9335
subst 9333 8665 435 9334 9336
* 9266 1
* 435 1
+ 55 9339
= 9338 9340
+ 51 5
* 9342 1
+ 55 59
= 9343 9344
all 9345
spec 80 51 1858
spec 9346 127 9347
spec 9341 435 9348
subst 9326 9329 9327 9337 9349
subst 9326 9327 9129 9328 9350
= 7233 2810
= 634 1
+ 127 51
= 1717 4281
spec 15 127 1858
spec 9355 51 9356
= 1 9279
= 9279 1
+ 127 0
s 9360
+ 435 0
s 9362
= 9363 193
add0 127
law 9365
refl 9361
law 9367
subst 9364 9360 127 9366 9368
addS 127 0
law 9370
subst 9359 9361 632 9369 9371
refl 9354
law 9373
subst 9358 9354 632 9372 9374
subst 9353 9354 9323 9357 9375
refl 7198
law 9377
subst 9352 632 9323 9376 9378
subst 9322 9324 9129 9351 9379
refl 7199
law 9381
subst 9321 7198 9129 9380 9382
subst 9262 9303 9263 9320 9383
subst 9262 9263 9130 9302 9384
refl 9259
law 9386
subst 9261 7199 9130 9385 9387
= 8989 7239
spec 8509 1 8510
refl 8985
law 9391
subst 9389 8 13 9390 9392
subst 9128 9259 9131 9388 9393
subst 9128 9131 9022 9258 9394
refl 8986
law 9396
subst 9127 8985 9022 9395 9397
subst 9017 9023 9015 9126 9398
subst 9016 8986 9015 9399 9397
+ 9012 9138
+ 2819 127
+ 9026 9402
+ 17 9403
+ 9404 9141
= 9405 1
+ 4070 9011
+ 9008 9407
+ 1 9408
+ 5 9409
+ 3791 9403
+ 9025 9411
+ 5 9412
+ 17 9413
= 9414 1
+ 5 9408
+ 1 9416
+ 17 9412
+ 5 9418
= 9419 8
= 9418 1
+ 5 9407
+ 9008 9422
+ 17 9411
+ 9025 9424
= 9425 9044
+ 17 9051
+ 3791 25
= 9427 9428
+ 5 113
= 9079 9430
all 9431
spec 34 5 1858
spec 9432 4070 9433
spec 9429 9011 9434
refl 9423
law 9436
subst 9426 9422 9013 9435 9437
+ 17 9044
+ 9025 25
= 9439 9440
spec 9432 9008 9433
spec 9441 9407 9442
subst 9421 9423 9014 9438 9443
refl 9417
law 9445
subst 9420 9416 9014 9444 9446
spec 9432 1 9433
spec 32 9408 9448
subst 9415 9417 9015 9447 9449
+ 9011 9138
+ 5 9451
+ 9403 9141
+ 17 9453
= 9454 25
= 9453 1
+ 4070 9010
+ 9008 9457
+ 1 9458
+ 9009 9459
+ 3791 9402
+ 9025 9461
+ 5 9462
+ 9026 9463
= 9464 1
+ 9009 9458
+ 1 9466
+ 9026 9462
+ 5 9468
= 9469 8
= 9468 1
+ 9009 9457
+ 9008 9472
+ 9026 9461
+ 9025 9474
= 9475 9044
+ 9026 9051
+ 9026 1
+ 3791 9478
= 9477 9479
+ 9064 1
+ 5 9481
= 9067 9482
all 9483
spec 34 9009 1858
spec 9484 4070 9485
spec 9480 9010 9486
refl 9473
law 9488
subst 9476 9472 9407 9487 9489
+ 9026 9044
+ 9025 9478
= 9491 9492
spec 9484 9008 9485
spec 9493 9457 9494
subst 9471 9473 9408 9490 9495
refl 9467
law 9497
subst 9470 9466 9408 9496 9498
+ 9026 8
+ 5 9478
= 9500 9501
spec 9484 1 9485
spec 9502 9458 9503
subst 9465 9467 9409 9499 9504
+ 9010 9138
+ 9009 9506
+ 9402 9141
+ 9026 9508
= 9509 9478
= 9508 1
+ 4070 112
+ 9008 9512
+ 1 9513
+ 2817 9514
+ 3791 127
+ 9025 9516
+ 5 9517
+ 2819 9518
= 9519 1
+ 2817 9513
+ 1 9521
+ 2819 9517
+ 5 9523
= 9524 8
= 9523 1
+ 2817 9512
+ 9008 9527
+ 2819 9516
+ 9025 9529
= 9530 9044
+ 2819 9051
+ 3791 9060
= 9532 9533
* 112 590
+ 9535 8
+ 9535 1
+ 5 9537
= 9536 9538
all 9539
spec 34 2817 1858
spec 9540 4070 9541
spec 9534 112 9542
refl 9528
law 9544
subst 9531 9527 9457 9543 9545
+ 2819 9044
+ 9025 9060
= 9547 9548
spec 9540 9008 9541
spec 9549 9512 9550
subst 9526 9528 9458 9546 9551
refl 9522
law 9553
subst 9525 9521 9458 9552 9554
+ 2819 8
+ 5 9060
= 9556 9557
spec 9540 1 9541
spec 9558 9513 9559
subst 9520 9522 9459 9555 9560
+ 112 9138
+ 2817 9562
+ 127 9141
+ 2819 9564
= 9565 9060
= 9564 1
+ 112 9137
+ 1 9568
+ 127 9140
+ 5 9570
= 9571 8
= 9570 1
+ 112 4070
+ 9008 9574
+ 127 3791
+ 9025 9576
= 9577 9044
= 128 4276
spec 15 112 1858
spec 9579 4070 9580
refl 9575
law 9582
subst 9578 9574 9512 9581 9583
+ 127 9044
+ 9025 128
= 9585 9586
+ 435 8
+ 5 1717
= 9588 9589
all 9590
spec 34 112 1858
spec 9591 9008 9592
spec 9587 4070 9593
subst 9573 9575 9513 9584 9594
refl 9569
law 9596
subst 9572 9568 9513 9595 9597
+ 127 8
+ 5 128
= 9599 9600
spec 9591 1 9592
spec 9601 9137 9602
subst 9567 9569 9514 9598 9603
refl 9563
law 9605
subst 9566 9562 9514 9604 9606
+ 9402 1
+ 2819 128
= 9608 9609
+ 9535 5
+ 9611 1
= 9612 9536
all 9613
spec 23 2817 1858
spec 9614 112 9615
spec 9610 9138 9616
subst 9511 9563 9515 9607 9617
subst 9511 9515 9459 9561 9618
refl 9507
law 9620
subst 9510 9506 9459 9619 9621
+ 9403 1
+ 9026 9608
= 9623 9624
spec 9069 9010 9070
spec 9625 9138 9626
subst 9456 9507 9460 9622 9627
subst 9456 9460 9409 9505 9628
refl 9452
law 9630
subst 9455 9451 9409 9629 9631
+ 9404 1
+ 17 9623
= 9633 9634
spec 9081 9011 9082
spec 9635 9138 9636
subst 9406 9452 9410 9632 9637
subst 9406 9410 9015 9450 9638
+ 9012 7791
+ 9404 8999
= 9641 9633
= 8999 1
* 9130 1
* 9134 5
= 9645 1
* 9129 1
+ 55 9647
* 9133 5
+ 233 9649
= 9650 1
+ 1 9647
+ 5 9649
= 9653 8
= 9649 1
* 9007 1
+ 9656 9339
* 9024 5
+ 9658 3799
= 9659 1
+ 9008 9339
+ 9025 3799
= 9662 9044
spec 2811 1 2812
refl 9661
law 9665
subst 9663 9339 4070 9664 9666
+ 1 3799
= 9659 9668
= 9658 1
* 127 4070
* 435 3791
= 9672 1
* 1 127
* 9674 435
* 2817 1
* 5 9339
= 9676 9677
spec 86 1 1858
spec 85 127 9679
spec 9678 435 9680
* 2448 435
* 2830 583
= 9683 2810
= 9339 4070
spec 66 127 1858
spec 9685 1 9686
refl 9682
law 9688
subst 9684 2448 9674 9687 9689
= 1 9683
* 2830 1
* 435 59
= 9692 9693
* 3799 1
* 583 59
= 9695 9696
all 9697
spec 86 127 1858
spec 9698 1 9699
spec 9694 435 9700
subst 9691 9682 9671 9701 9689
subst 9673 9682 9675 9690 9702
subst 9673 9675 9008 9681 9703
* 127 9339
* 435 3799
= 9706 9339
refl 9705
law 9708
subst 9707 9339 4070 9664 9709
* 9024 1
* 435 2783
= 9711 9712
spec 9698 435 9699
spec 9713 1 9714
subst 9670 9705 9671 9710 9715
subst 9670 9671 9008 9704 9716
refl 9657
law 9718
subst 9669 9656 9008 9717 9719
subst 9660 9661 9137 9667 9720
* 9133 1
+ 9711 2783
= 9722 9723
* 9294 1
* 9063 1
+ 9726 59
= 9725 9727
all 9728
spec 80 9007 1858
spec 9729 435 9730
spec 9724 1 9731
subst 9655 9657 9137 9721 9732
refl 9652
law 9734
subst 9654 9647 9137 9733 9735
+ 1 9649
= 9650 9737
spec 56 1 1858
refl 9648
law 9740
subst 9738 55 1 9739 9741
subst 9651 9652 9138 9736 9742
* 9134 1
+ 55 9722
= 9744 9745
spec 9346 9129 9347
spec 9746 1 9747
subst 9646 9648 9138 9743 9748
= 8999 64
subst 9750 7199 9130 9385 9002
subst 9643 9644 9138 9749 9751
refl 9640
law 9753
subst 9642 7791 9138 9752 9754
+ 1 8999
= 9005 9756
= 8996 1
= 8996 4276
= 8995 1
= 8995 70
refl 8992
law 9762
subst 9761 7199 9130 9385 9763
subst 9760 9164 9019 9210 9764
refl 8993
law 9766
subst 9759 8992 9019 9765 9767
subst 9758 9047 9012 9085 9768
+ 8993 7791
refl 9770
law 9771
subst 9757 8993 9012 9769 9772
subst 9006 9640 9401 9755 9773
subst 9006 9401 9015 9639 9774
subst 9006 9015 8986 9400 9775
subst 8998 7791 17 9004 9776
subst 8991 8993 583 8994 9777
mp 8987 8988 9778
intro 9779
mp 8984 1858 9780
intro 9781
gen 9782
mp 8979 1858 9783
intro 9784
dne 9785
mp 8976 1858 9786
intro 9787
gen 9788
mp 536 8971 9789
intro 9790
dne 9791
mp 550 8965 9792
intro 9793
intro 9794
intro 9795
gen 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 560 8958 9801
intro 9802
+ 2360 17
* 737 9804
+ 112 9805
= 9806 1
* 5 112
* 1 9808
* 1 2802
* 112 112
* 17 9811
* 1 9812
+ 17 2802
+ 5 9814
+ 9813 9815
+ 9810 9816
+ 9809 9817
+ 64 9818
* 5 9804
+ 9820 112
* 9821 632
+ 9822 17
= 1 9823
= 9823 1
+ 9813 9814
+ 9810 9826
+ 9809 9827
+ 64 9828
+ 9829 5
* 17 127
* 5 9831
* 112 127
* 5 9833
* 127 127
* 112 9835
* 5 9836
+ 112 9833
+ 9837 9838
+ 9834 9839
+ 9832 9840
+ 2800 9841
+ 9842 17
= 9843 1
+ 9828 5
+ 64 9845
+ 9841 17
+ 2800 9847
+ 2800 1
= 9848 9849
= 9847 1
+ 9827 5
+ 9809 9852
+ 9840 17
+ 9832 9854
+ 9832 1
= 9855 9856
= 9854 1
+ 9826 5
+ 9810 9859
+ 9839 17
+ 9834 9861
+ 9834 1
= 9862 9863
= 9861 1
+ 9814 5
+ 9813 9866
+ 9838 17
+ 9837 9868
+ 9837 1
= 9869 9870
= 9868 1
+ 5 2802
+ 17 9873
+ 112 25
+ 17 113
= 9875 9876
all 9601
spec 34 17 1858
spec 9878 5 9879
spec 9877 2802 9880
+ 2802 5
+ 17 9882
+ 9833 17
+ 112 9884
= 9885 113
+ 9833 1
+ 1 9833
= 9887 9888
spec 15 2802 1858
spec 9889 5 9890
refl 9883
law 9892
subst 9886 9882 9873 9891 9893
+ 9838 1
+ 112 9887
= 9895 9896
+ 6702 1
= 9898 9599
all 9899
spec 23 17 1858
spec 9900 2802 9901
spec 9897 5 9902
subst 9872 9883 9874 9894 9903
subst 9872 9874 9815 9881 9904
refl 9867
law 9906
subst 9871 9866 9815 9905 9907
+ 9839 1
+ 9837 9895
= 9909 9910
* 435 435
* 127 9912
* 17 9913
+ 9914 5
+ 9915 1
+ 9914 8
= 9916 9917
all 9918
spec 23 9813 1858
spec 9919 9814 9920
spec 9911 5 9921
subst 9865 9867 9816 9908 9922
refl 9860
law 9924
subst 9864 9859 9816 9923 9925
+ 9840 1
+ 9834 9909
= 9927 9928
* 17 9007
+ 9930 5
+ 9931 1
+ 9930 8
= 9932 9933
all 9934
spec 23 9810 1858
spec 9935 9826 9936
spec 9929 5 9937
subst 9858 9860 9817 9926 9938
refl 9853
law 9940
subst 9857 9852 9817 9939 9941
+ 9841 1
+ 9832 9927
= 9943 9944
* 112 435
* 17 9946
+ 9947 5
+ 9948 1
+ 9947 8
= 9949 9950
all 9951
spec 23 9809 1858
spec 9952 9827 9953
spec 9945 5 9954
subst 9851 9853 9818 9942 9955
refl 9846
law 9957
subst 9850 9845 9818 9956 9958
+ 9842 1
+ 2800 9943
= 9960 9961
+ 9882 1
+ 2802 8
= 9963 9964
all 9965
spec 23 64 1858
spec 9966 9828 9967
spec 9962 5 9968
subst 9844 9846 9819 9959 9969
= 9823 42
= 9822 1
+ 9810 17
+ 64 9973
+ 51 112
* 9974 9975
+ 9834 112
+ 2800 9977
* 9978 9323
= 9979 1
+ 64 9809
+ 9981 9827
+ 2800 9832
+ 9983 1
+ 2800 9856
= 9984 9985
spec 9966 9809 9967
spec 9986 9827 9987
* 64 9975
* 9973 9975
+ 9989 9990
* 2800 9323
* 9977 9323
+ 9992 9993
= 9994 1
+ 9981 9990
+ 9983 9993
= 9997 9984
= 9993 1
+ 9810 9813
+ 10000 9814
+ 9834 9837
+ 10002 1
+ 9834 9870
= 10003 10004
spec 9935 9813 9936
spec 10005 9814 10006
* 9810 9975
* 17 9975
+ 10008 10009
* 9834 9323
* 112 9323
+ 10011 10012
= 10013 1
+ 10000 10009
+ 10002 10012
= 10016 10003
= 10012 1
+ 9177 2802
* 112 51
+ 10020 9833
= 10021 9888
spec 53 17 1858
refl 10019
law 10024
subst 10022 9177 17 10023 10025
* 112 302
+ 10020 324
= 10027 10028
* 127 8
* 127 5
+ 10031 2448
= 10030 10032
all 10033
spec 74 17 1858
spec 10034 51 10035
spec 10029 112 10036
subst 10018 10019 9814 10026 10037
refl 10015
law 10039
subst 10017 10009 9814 10038 10040
+ 1 10012
= 10013 10042
= 10011 1
* 9810 51
* 9810 112
+ 10045 10046
* 9834 51
* 9834 127
+ 10048 10049
= 10050 1
+ 9810 10046
+ 9834 10049
= 10053 9863
= 10049 1
* 2802 112
* 1 10056
* 9833 127
* 5 10058
= 10059 59
* 9833 1
* 112 2448
= 10061 10062
* 10031 1
* 127 59
= 10064 10065
all 10066
spec 86 17 1858
spec 10067 112 10068
spec 10063 112 10069
refl 10057
law 10071
subst 10060 10056 9812 10070 10072
* 9834 1
* 5 10061
= 10074 10075
spec 85 2802 9679
spec 10076 112 10077
subst 10055 10057 9813 10073 10078
refl 10052
law 10080
subst 10054 10046 9813 10079 10081
+ 1 10049
= 10050 10083
spec 53 9810 1858
refl 10047
law 10086
subst 10084 10045 9810 10085 10087
subst 10051 10052 10000 10082 10088
* 9834 302
+ 10048 10074
= 10090 10091
* 9930 8
* 9930 5
* 9930 1
+ 10094 10095
= 10093 10096
all 10097
spec 74 9810 1858
spec 10098 51 10099
spec 10092 112 10100
subst 10044 10047 10000 10089 10101
refl 10010
law 10103
subst 10043 10008 10000 10102 10104
subst 10014 10015 10001 10041 10105
* 9977 1
+ 10074 324
= 10107 10108
* 9931 1
+ 10095 59
= 10110 10111
all 10112
spec 80 9810 1858
spec 10113 17 10114
spec 10109 9975 10115
subst 9999 10010 10001 10106 10116
subst 9999 10001 9827 10007 10117
refl 9996
law 10119
subst 9998 9990 9827 10118 10120
+ 1 9993
= 9994 10122
= 9992 1
* 64 51
* 64 112
+ 10125 10126
* 2800 51
* 2800 127
+ 10128 10129
= 10130 1
+ 64 10126
+ 2800 10129
= 10133 9849
* 2800 1
* 5 70
= 10135 10136
spec 85 5 9679
spec 10137 112 10138
refl 10132
law 10140
subst 10134 10126 9809 10139 10141
+ 1 10129
= 10130 10143
spec 53 64 1858
refl 10127
law 10146
subst 10144 10125 64 10145 10147
subst 10131 10132 9981 10142 10148
* 2800 302
+ 10128 10135
= 10150 10151
* 2802 8
* 2802 5
+ 10154 2866
= 10153 10155
all 10156
spec 74 64 1858
spec 10157 51 10158
spec 10152 112 10159
subst 10124 10127 9981 10149 10160
refl 9991
law 10162
subst 10123 9989 9981 10161 10163
subst 9995 9996 9982 10121 10164
* 9978 1
+ 10135 10107
= 10166 10167
* 9882 1
+ 2866 59
= 10169 10170
all 10171
spec 80 64 1858
spec 10172 9973 10173
spec 10168 9975 10174
subst 9980 9991 9982 10165 10175
subst 9980 9982 9829 9988 10176
* 9974 369
* 9978 632
= 10179 10166
= 632 1
+ 112 51
spec 9579 51 9580
= 1 9354
= 9354 1
+ 112 0
s 10186
= 9361 193
add0 112
law 10189
refl 10187
law 10191
subst 10188 10186 112 10190 10192
addS 112 0
law 10194
subst 10185 10187 369 10193 10195
refl 10182
law 10197
subst 10184 10182 369 10196 10198
subst 10181 10182 9975 10183 10199
refl 10178
law 10201
subst 10180 369 9975 10200 10202
* 1 632
= 9822 10204
= 9821 1
+ 64 9810
+ 10207 17
+ 2800 9834
+ 10209 1
+ 2800 9863
= 10210 10211
spec 9966 9810 9967
spec 10212 17 10213
= 9821 6897
= 9820 1
* 1 9873
* 5 25
+ 2800 59
= 10218 10219
spec 73 5 9228
spec 10220 2802 10221
= 9820 59
= 9804 1
= 9804 42
= 2448 9674
spec 66 112 1858
spec 10226 17 10227
refl 516
law 10229
subst 10225 419 2802 10228 10230
subst 10224 9882 9873 9891 10231
refl 519
law 10233
subst 10223 516 9873 10232 10234
subst 10216 10217 10207 10222 10235
refl 520
law 10237
subst 10215 519 10207 10236 10238
subst 10206 10208 9974 10214 10239
refl 521
law 10241
subst 10205 520 9974 10240 10242
subst 9972 10178 9976 10203 10243
subst 9972 9976 9829 10177 10244
refl 522
law 10246
subst 9971 521 9829 10245 10247
subst 9825 9830 9819 9970 10248
subst 9824 522 9819 10249 10247
+ 9813 9873
+ 9810 10251
+ 9809 10252
+ 64 10253
+ 17 10254
+ 17 9833
+ 9837 10256
+ 9834 10257
+ 9832 10258
+ 2800 10259
+ 112 10260
= 10261 1
+ 17 10253
+ 64 10263
+ 112 10259
+ 2800 10265
= 10266 9849
= 10265 1
+ 17 10252
+ 9809 10269
+ 112 10258
+ 9832 10271
= 10272 9856
= 10271 1
+ 17 10251
+ 9810 10275
+ 112 10257
+ 9834 10277
= 10278 9863
= 10277 1
+ 9813 9874
+ 112 10256
+ 9837 10282
= 10283 9870
refl 10281
law 10285
subst 10284 9874 9815 9881 10286
+ 112 9870
+ 9837 113
= 10288 10289
spec 9878 9813 9879
spec 10290 9873 10291
subst 10280 10281 9816 10287 10292
refl 10276
law 10294
subst 10279 10275 9816 10293 10295
+ 112 9863
+ 9834 113
= 10297 10298
spec 9878 9810 9879
spec 10299 10251 10300
subst 10274 10276 9817 10296 10301
refl 10270
law 10303
subst 10273 10269 9817 10302 10304
+ 112 9856
+ 9832 113
= 10306 10307
spec 9878 9809 9879
spec 10308 10252 10309
subst 10268 10270 9818 10305 10310
refl 10264
law 10312
subst 10267 10263 9818 10311 10313
+ 112 9849
+ 2800 113
= 10315 10316
spec 9878 64 9879
spec 10317 10253 10318
subst 10262 10264 9819 10314 10319
= 9806 113
= 9805 1
+ 1 2834
+ 51 10323
* 10324 9873
* 5 127
+ 5 10326
+ 51 10327
* 10328 10256
= 10329 1
+ 9809 10000
+ 64 10331
+ 9873 10332
+ 9832 10002
+ 2800 10334
+ 10256 10335
= 10336 1
+ 9813 2802
+ 9810 10338
+ 9809 10339
+ 64 10340
+ 5 10341
+ 9837 9833
+ 9834 10343
+ 9832 10344
+ 2800 10345
+ 17 10346
= 10347 1
+ 5 10340
+ 64 10349
+ 17 10345
+ 2800 10351
= 10352 9849
= 10351 1
+ 5 10339
+ 9809 10355
+ 17 10344
+ 9832 10357
= 10358 9856
= 10357 1
+ 5 10338
+ 9810 10361
+ 17 10343
+ 9834 10363
= 10364 9863
+ 17 9870
+ 9837 25
= 10366 10367
spec 9432 9813 9433
spec 10368 2802 10369
refl 10362
law 10371
subst 10365 10361 10251 10370 10372
+ 17 9863
+ 9834 25
= 10374 10375
spec 9432 9810 9433
spec 10376 10338 10377
subst 10360 10362 10252 10373 10378
refl 10356
law 10380
subst 10359 10355 10252 10379 10381
+ 17 9856
+ 9832 25
= 10383 10384
spec 9432 9809 9433
spec 10385 10339 10386
subst 10354 10356 10253 10382 10387
refl 10350
law 10389
subst 10353 10349 10253 10388 10390
+ 17 9849
+ 2800 25
= 10392 10393
spec 9432 64 9433
spec 10394 10340 10395
subst 10348 10350 10254 10391 10396
+ 2802 10332
+ 5 10398
+ 9833 10335
+ 17 10400
= 10401 25
= 10400 1
+ 2802 10331
+ 64 10404
+ 9833 10334
+ 2800 10406
= 10407 9849
= 10406 1
+ 2802 10000
+ 9809 10410
+ 9833 10002
+ 9832 10412
= 10413 9856
= 10412 1
+ 2802 9813
+ 9810 10416
+ 9833 9837
+ 9834 10418
= 10419 9863
spec 9889 9813 9890
refl 10417
law 10422
subst 10420 10416 10338 10421 10423
+ 9833 9863
+ 9834 9887
= 10425 10426
+ 9007 8
+ 9007 1
+ 5 10429
= 10428 10430
all 10431
spec 34 2802 1858
spec 10432 9810 10433
spec 10427 9813 10434
subst 10415 10417 10339 10424 10435
refl 10411
law 10437
subst 10414 10410 10339 10436 10438
+ 9833 9856
+ 9832 9887
= 10440 10441
spec 10432 9809 10433
spec 10442 10000 10443
subst 10409 10411 10340 10439 10444
refl 10405
law 10446
subst 10408 10404 10340 10445 10447
+ 9833 9849
+ 2800 9887
= 10449 10450
spec 10432 64 10433
spec 10451 10331 10452
subst 10403 10405 10341 10448 10453
refl 10399
law 10455
subst 10402 10398 10341 10454 10456
+ 10256 1
+ 17 9887
= 10458 10459
spec 9081 2802 9082
spec 10460 10332 10461
subst 10337 10399 10342 10457 10462
subst 10337 10342 10254 10397 10463
* 51 9873
* 10323 9873
+ 10465 10466
* 51 10256
* 10327 10256
+ 10468 10469
= 10470 1
+ 9873 10466
+ 10256 10469
= 10473 10458
= 10469 1
+ 9809 9813
+ 10207 10476
+ 9832 9837
+ 10209 10478
= 10479 1
+ 9810 10476
+ 64 10481
+ 9834 10478
+ 2800 10483
= 10484 9849
+ 9834 9856
+ 9832 9863
= 10486 10487
+ 9930 1
+ 5 10489
= 9933 10490
all 10491
spec 34 9810 1858
spec 10492 9809 10493
spec 10488 9813 10494
refl 10482
law 10496
subst 10485 10481 10331 10495 10497
spec 10212 10476 10213
subst 10480 10482 10332 10498 10499
* 2834 9873
+ 10217 10501
* 5 10256
* 10326 10256
+ 10503 10504
= 10505 1
+ 10207 10501
+ 10209 10504
= 10508 10210
= 10504 1
* 2834 5
* 2834 2802
+ 10511 10512
* 10326 17
* 10326 9833
+ 10514 10515
= 10516 1
+ 9809 10512
+ 9832 10515
= 10519 9856
= 10515 1
* 112 2802
* 1 10522
* 127 9833
* 5 10524
= 10525 59
= 10524 1
* 419 112
* 2360 127
= 10529 9674
refl 10528
law 10531
subst 10530 419 2802 10228 10532
= 1 10529
* 2360 1
* 127 324
= 10535 10536
all 9694
spec 86 112 1858
spec 10538 17 10539
spec 10537 112 10540
subst 10534 10528 10522 10541 10532
subst 10527 10528 10056 10533 10542
subst 10527 10056 9812 10070 10543
refl 10523
law 10545
subst 10526 10522 9812 10544 10546
* 10326 1
* 5 2448
= 10548 10549
spec 85 112 9679
spec 10550 2802 10551
subst 10521 10523 9813 10547 10552
refl 10518
law 10554
subst 10520 10512 9813 10553 10555
+ 1 10515
= 10516 10557
= 10514 1
* 1 148
* 5 146
= 10561 59
spec 10226 5 10227
refl 10560
law 10564
subst 10562 148 9808 10563 10565
spec 10550 5 10551
subst 10559 10560 9809 10566 10567
refl 10513
law 10569
subst 10558 10511 9809 10568 10570
subst 10517 10518 10476 10556 10571
* 10326 25
+ 10514 10548
= 10573 10574
* 2795 8
* 2795 5
* 2795 1
+ 10577 10578
= 10576 10579
all 10580
spec 74 2834 1858
spec 10581 5 10582
spec 10575 2802 10583
subst 10510 10513 10476 10572 10584
refl 10507
law 10586
subst 10509 10501 10476 10585 10587
+ 1 10504
= 10505 10589
refl 10502
law 10591
subst 10590 10217 10207 10222 10592
subst 10506 10507 10477 10588 10593
* 10327 1
+ 59 10548
= 10595 10596
spec 79 2834 9254
spec 10597 9873 10598
subst 10475 10502 10477 10594 10599
subst 10475 10477 10332 10500 10600
refl 10472
law 10602
subst 10474 10466 10332 10601 10603
+ 1 10469
= 10470 10605
= 10468 1
* 51 2802
+ 233 10608
* 51 9833
+ 4896 10610
= 10611 1
+ 5 10608
+ 17 10610
= 10614 25
spec 56 2802 1858
refl 10613
law 10617
subst 10615 10608 2802 10616 10618
+ 1 10610
= 10611 10620
spec 56 5 1858
refl 10609
law 10623
subst 10621 233 5 10622 10624
subst 10612 10613 9873 10619 10625
* 51 25
+ 4896 55
= 10627 10628
* 51 8
+ 233 55
= 10630 10631
all 10632
spec 74 51 1858
spec 10633 5 10634
spec 10629 2802 10635
subst 10607 10609 9873 10626 10636
refl 10467
law 10638
subst 10606 10465 9873 10637 10639
subst 10471 10472 10333 10604 10640
* 10328 1
+ 55 10595
= 10642 10643
spec 9346 10323 9347
spec 10644 9873 10645
subst 10330 10467 10333 10641 10646
subst 10330 10333 10254 10464 10647
* 10324 516
* 10328 9804
= 10650 10642
refl 10649
law 10652
subst 10651 516 9873 10232 10653
* 1 9804
= 9805 10655
= 737 1
+ 10323 51
+ 10327 51
= 10659 1
+ 51 2834
+ 1 10661
+ 5 302
+ 51 8
= 10663 10664
spec 34 1 1858
spec 33 51 10666
spec 10665 2834 10667
+ 2834 51
+ 1 10669
+ 10326 51
+ 5 10671
= 10672 8
+ 10326 1
+ 1 10326
= 10674 10675
spec 15 2834 1858
spec 10676 51 10677
refl 10670
law 10679
subst 10673 10669 10661 10678 10680
+ 10327 1
+ 5 10674
= 10682 10683
spec 22 2834 9123
spec 10684 51 10685
subst 10660 10670 10662 10681 10686
subst 10660 10662 10324 10668 10687
s 10323
= 1 10659
+ 10323 0
s 10691
+ 10327 0
s 10693
= 10694 193
add0 10323
law 10696
refl 10692
law 10698
subst 10695 10691 10323 10697 10699
addS 10323 0
law 10701
subst 10660 10692 10689 10700 10702
refl 10658
law 10704
subst 10690 10658 10689 10703 10705
= 737 193
= 639 1
* 9975 1
* 9323 5
= 10710 1
+ 55 324
+ 233 10031
= 10713 1
+ 1 324
+ 5 10031
= 10716 8
spec 10226 1 10227
refl 10715
law 10719
subst 10717 324 2834 10718 10720
+ 1 10031
= 10713 10722
refl 10712
law 10724
subst 10723 55 1 9739 10725
subst 10714 10715 10323 10721 10726
* 9323 1
+ 55 2448
= 10728 10729
spec 9346 112 9347
spec 10730 1 10731
subst 10711 10712 10323 10727 10732
= 639 64
refl 374
law 10735
subst 10734 369 9975 10200 10736
subst 10708 10709 10323 10733 10737
refl 515
law 10739
subst 10707 374 10323 10738 10740
subst 10657 10689 10658 10706 10741
subst 10657 10658 10324 10688 10742
refl 517
law 10744
subst 10656 515 10324 10743 10745
subst 10322 10649 10325 10654 10746
subst 10322 10325 10254 10648 10747
refl 518
law 10749
subst 10321 517 10254 10748 10750
subst 9807 10255 9819 10320 10751
subst 9807 9819 522 10250 10752
gen 10753
gen 10754
gen 10755
gen 10756
mp 527 9803 10757
intro 10758
imp 494 8540
all 10760
imp 10761 89
all 10762
imp 10763 89
imp 204 10764
all 10765
spec 10765 1 1858
spec 92 1 1858
mp 92 10767 10768
intro 10769
imp 373 8540
all 10771
imp 10772 89
all 10773
imp 10774 89
imp 450 10775
imp 10765 10776
all 10777
= 7 0
imp 10779 89
all 10780
imp 10781 89
imp 10782 505
all 10783
imp 10784 89
all 10785
imp 10786 89
imp 97 10787
ind 10765
* 6 112
s 10790
* 10791 1
* 253 0
s 10793
= 10792 10794
imp 10795 89
all 10796
imp 10797 89
imp 10782 10798
all 10799
spec 10785 0 1858
spec 181 1 1858
imp 97 186
imp 251 10803
all 2329
spec 125 193 1858
spec 10805 0 10806
spec 10804 1 10807
mp 10782 10808 1858
spec 97 1 1858
mp 97 10809 10810
mp 180 10802 10811
intro 10812
dne 10813
intro 10814
gen 10815
mp 10800 10801 10816
intro 10817
intro 10818
mp 10788 10789 10819
spec 7750 5 7751
mp 102 10821 7753
mp 450 10822 1858
mp 204 1858 10823
= 7 632
imp 10825 89
all 10826
imp 10827 89
* 7234 17
s 10829
= 8550 10830
imp 10831 89
all 10832
imp 10833 89
imp 10828 10834
all 10835
imp 10836 89
all 10837
imp 10838 89
* 455 5
= 10840 8753
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
= 113 112
imp 10847 89
all 10848
imp 10849 89
* 585 5
= 10851 8764
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 8531 10858
imp 8701 10859
imp 7232 10860
imp 7225 10861
imp 6782 7282
imp 315 10863
all 10864
* 756 5
s 8789
= 10866 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 450 10874
imp 7363 10875
imp 10865 10876
imp 7278 10877
all 10878
= 302 590
imp 10880 89
all 10881
imp 10882 89
= 59 761
imp 10884 89
all 10885
imp 10886 89
imp 434 10887
imp 315 10888
all 10889
* 789 5
* 6481 1
s 10892
= 10891 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 450 10900
imp 446 10901
imp 10890 10902
imp 10883 10903
all 10904
all 10905
spec 471 112 1858
spec 10906 17 10907
spec 10879 17 10908
spec 10862 5 10909
mp 430 10910 1858
mp 442 10911 1858
spec 92 17 1858
mp 10850 10912 10913
mp 811 10914 1858
= 7 634
imp 10916 89
all 10917
imp 10918 89
* 8894 17
s 10920
= 8926 10921
imp 10922 89
all 10923
imp 10924 89
imp 10919 10925
all 10926
imp 10927 89
all 10928
imp 10929 89
= 7 844
imp 10931 89
all 10932
imp 10933 89
* 7503 1
* 7534 17
s 10936
= 10935 10937
imp 10938 89
all 10939
imp 10940 89
imp 10934 10941
all 10942
imp 10943 89
all 10944
imp 10945 89
* 127 10921
+ 10947 17
* 8894 10948
s 10949
= 8926 10950
imp 10951 89
all 10952
imp 10953 89
imp 10919 10954
all 10955
* 17 8753
+ 10957 1
spec 10944 10958 1858
* 789 1
= 10960 5
imp 10961 89
all 10962
imp 10963 89
s 8999
* 8599 10965
* 112 10965
+ 10967 5
* 7234 10968
s 10969
= 1 10950
* 8894 1
s 10972
* 127 10973
+ 10974 1
* 8894 10975
s 10976
* 8896 10973
= 10977 10978
* 7534 1
s 10980
* 5 10981
+ 10982 1
* 7534 10983
s 10984
* 7534 5
s 10986
* 10987 10981
= 10985 10988
all 10989
spec 482 7234 1858
spec 10990 112 10991
spec 10979 5 10992
refl 10970
law 10994
subst 10971 10970 10966 10993 10995
= 1 127
imp 10997 89
* 8896 10921
= 8926 10999
imp 11000 89
all 11001
imp 11002 89
* 7534 435
s 11004
= 10960 11005
imp 11006 89
all 11007
imp 11008 89
* 11005 5
= 10960 11010
imp 11011 89
all 11012
imp 11013 89
imp 11009 11014
= 8846 17
imp 11016 89
all 11017
imp 11018 89
= 8846 69
imp 11020 89
all 11021
imp 11022 89
imp 11019 11023
all 11024
* 193 583
s 11026
spec 335 11027 1858
spec 11025 8599 11028
spec 11015 10965 11029
= 7 435
imp 11031 89
all 11032
imp 11033 89
= 10935 11005
imp 11035 89
all 11036
imp 11037 89
imp 8923 11038
spec 11039 1 1858
spec 209 127 8483
spec 338 1 1858
spec 337 127 11042
mp 10919 11043 1858
mp 2273 11041 11044
mp 10998 11045 1858
mp 11034 11040 11046
mp 8930 11030 11047
mp 11003 1858 11048
intro 11049
* 7534 112
s 11051
* 11005 11052
= 10935 11053
imp 11054 89
all 11055
imp 11056 89
subst 2450 1 127 1858 2602
* 844 761
s 11059
* 11060 1
= 11061 5
imp 11062 89
all 11063
imp 11064 89
* 10965 8599
= 1 10999
* 8896 1
* 1 8896
= 11068 11069
spec 66 8599 1858
spec 11070 10965 11071
refl 10966
law 11073
subst 11067 10966 11066 11072 11074
* 6451 1
= 11076 10921
imp 11077 89
all 11078
imp 11079 89
= 11061 11052
imp 11081 89
all 11082
imp 11083 89
* 11052 5
= 11061 11085
imp 11086 89
all 11087
imp 11088 89
imp 11084 11089
* 1022 794
s 11091
* 11092 1
= 11093 17
imp 11094 89
all 11095
imp 11096 89
= 11093 69
imp 11098 89
all 11099
imp 11100 89
imp 11097 11101
all 11102
spec 335 6422 1858
spec 11103 10965 11104
spec 11090 8599 11105
* 6422 17
= 11107 10965
spec 11078 17 1858
mp 11108 11109 1858
intro 11110
mp 11080 11106 11111
subst 11065 11066 10966 11075 11112
subst 11057 127 1 11058 11113
mp 11003 1858 11114
intro 11115
mp 10998 11050 11116
intro 11117
dne 11118
subst 10964 10966 10970 10996 11119
intro 11120
gen 11121
mp 10956 10959 11122
intro 11123
mp 10946 1858 11124
intro 11125
gen 11126
mp 10843 1858 11127
intro 11128
dne 11129
mp 10930 1858 11130
intro 11131
gen 11132
mp 10846 10915 11133
intro 11134
dne 11135
mp 10839 1858 11136
intro 11137
gen 11138
mp 10763 10824 11139
intro 11140
dne 11141
intro 11142
intro 11143
gen 11144
mp 10778 10820 11145
mp 10766 10770 11146
intro 11147
intro 11148
gen 11149
gen 11150
mp 514 10759 11151
intro 11152
s 148
* 17 11154
+ 11155 5
* 112 11156
s 11157
= 11158 1
* 17 17
* 5 11160
* 1 11161
* 1 17
+ 11163 2800
+ 11162 11164
+ 51 11165
s 419
* 11167 11154
= 1 11168
= 11168 1
+ 51 2800
+ 51 11163
* 11171 11172
+ 51 2802
+ 51 9808
* 11174 11175
= 11176 1
+ 11162 2800
+ 11172 11178
* 5 9812
+ 11180 2802
+ 11175 11181
= 11182 1
+ 11163 11178
+ 51 11184
+ 9808 11181
+ 51 11186
= 11187 302
+ 11180 1
+ 9808 11189
+ 9808 1
+ 11180 11191
= 11190 11192
+ 9831 8
+ 9831 1
+ 5 11195
= 11194 11196
all 11197
spec 34 11163 1858
spec 11198 11162 11199
spec 11193 2800 11200
refl 11185
law 11202
subst 11188 11184 11165 11201 11203
+ 11175 1
+ 51 11191
= 11205 11206
+ 9342 1
= 11208 10664
all 11209
spec 23 51 1858
spec 11210 11163 11211
spec 11207 11178 11212
subst 11183 11185 11166 11204 11213
* 51 11172
* 2800 11172
+ 11215 11216
* 51 11175
* 2802 11175
+ 11218 11219
= 11220 1
+ 11172 11216
+ 11175 11219
= 11223 11205
= 11219 1
+ 2800 11162
+ 2802 1
+ 1 2802
= 11227 11228
spec 15 2800 1858
spec 11229 11162 11230
* 2800 11163
+ 10128 11232
* 2802 51
* 2802 9808
+ 11234 11235
= 11236 1
+ 2800 11232
+ 2802 11235
= 11239 11227
= 11235 1
* 1 11160
* 5 11242
* 5 9811
* 17 11244
= 11245 1
* 64 11160
spec 10137 11160 10138
* 59 11160
* 69 9811
* 1 9811
= 11250 11251
= 70 11163
spec 66 5 1858
spec 11253 1 11254
refl 11249
law 11256
subst 11252 59 64 11255 11257
= 1 11250
spec 2826 1 2827
spec 84 11160 11260
subst 11259 11249 11243 11261 11257
subst 11246 11249 11247 11258 11262
subst 11246 11247 11162 11248 11263
* 17 11163
* 5 11265
* 112 9808
* 17 11267
= 11268 70
= 11267 1
* 11163 17
* 9808 1
* 5 324
= 11272 11273
spec 85 17 9679
spec 11274 17 11275
* 70 17
* 148 112
= 11278 2834
spec 2857 1 2858
refl 11277
law 11281
subst 11279 70 11163 11280 11282
= 1 11278
spec 10067 1 10068
spec 2825 17 11285
subst 11284 11277 11265 11286 11282
subst 11270 11277 11271 11283 11287
subst 11270 11271 11242 11276 11288
refl 11266
law 11290
subst 11269 11265 11242 11289 11291
spec 2868 11163 2869
subst 11241 11266 11243 11292 11293
subst 11241 11243 11162 11264 11294
refl 11238
law 11296
subst 11240 11232 11162 11295 11297
+ 1 11235
= 11236 11299
spec 53 2800 1858
refl 11233
law 11302
subst 11300 10128 2800 11301 11303
subst 11237 11238 11226 11298 11304
* 2802 302
+ 11234 2866
= 11306 11307
* 9833 8
* 9833 5
+ 11310 10061
= 11309 11311
all 11312
spec 74 2800 1858
spec 11313 51 11314
spec 11308 11163 11315
subst 11225 11233 11226 11305 11316
subst 11225 11226 11178 11231 11317
refl 11222
law 11319
subst 11224 11216 11178 11318 11320
+ 1 11219
= 11220 11322
= 11218 1
* 51 51
* 51 11163
+ 11325 11326
* 51 9808
+ 11325 11328
= 11329 1
+ 51 11326
+ 51 11328
= 11332 302
spec 56 11163 1858
refl 11331
law 11335
subst 11333 11326 11163 11334 11336
+ 1 11328
= 11329 11338
spec 56 51 1858
refl 11327
law 11341
subst 11339 11325 51 11340 11342
subst 11330 11331 11172 11337 11343
* 51 302
+ 11325 55
= 11345 11346
spec 10633 51 10634
spec 11347 11163 11348
subst 11324 11327 11172 11344 11349
refl 11217
law 11351
subst 11323 11215 11172 11350 11352
subst 11221 11222 11179 11321 11353
* 11174 1
+ 55 2866
= 11355 11356
spec 9346 2800 9347
spec 11357 11172 11358
subst 11177 11217 11179 11354 11359
subst 11177 11179 11166 11214 11360
* 11171 473
* 11174 11154
= 11363 11355
= 11154 1
+ 11163 51
+ 1 9808
= 11191 11367
spec 15 11163 1858
spec 11368 51 11369
s 11163
+ 9808 51
= 1 11372
= 11372 1
+ 11163 0
s 11375
+ 9808 0
s 11377
= 11378 193
add0 11163
law 11380
refl 11376
law 11382
subst 11379 11375 11163 11381 11383
addS 11163 0
law 11385
subst 11374 11376 11371 11384 11386
refl 11366
law 11388
subst 11373 11366 11371 11387 11389
= 11154 193
refl 473
law 11392
subst 11391 70 11163 11280 11393
subst 11365 11371 11366 11390 11394
subst 11365 11366 11172 11370 11395
refl 11362
law 11397
subst 11364 473 11172 11396 11398
* 1 11154
= 11168 11400
= 11167 1
+ 2800 51
spec 11229 51 11230
s 2800
+ 2802 51
= 1 11406
= 11406 1
+ 2800 0
s 11409
+ 2802 0
s 11411
= 11412 193
add0 2800
law 11414
refl 11410
law 11416
subst 11413 11409 2800 11415 11417
addS 2800 0
law 11419
subst 11408 11410 11405 11418 11420
refl 11403
law 11422
subst 11407 11403 11405 11421 11423
= 11167 193
refl 478
law 11426
subst 11425 69 2800 2859 11427
subst 11402 11405 11403 11424 11428
subst 11402 11403 11171 11404 11429
refl 479
law 11431
subst 11401 478 11171 11430 11432
subst 11170 11362 11173 11399 11433
subst 11170 11173 11166 11361 11434
subst 11169 479 11166 11435 11432
+ 11165 51
+ 9808 2802
+ 11180 11438
+ 11439 51
= 11440 1
+ 51 11164
+ 11162 11442
+ 11180 302
+ 51 11189
= 11444 11445
* 17 9836
+ 11447 8
+ 11447 1
+ 5 11449
= 11448 11450
all 11451
spec 34 11162 1858
spec 11452 51 11453
spec 11446 11164 11454
+ 11164 51
+ 11162 11456
+ 11438 51
+ 11180 11458
= 11459 11189
= 11458 1
+ 11163 11171
+ 9808 302
= 11463 11206
spec 11198 51 11199
spec 11464 2800 11465
+ 11163 11403
+ 9808 11406
= 11468 11191
refl 11467
law 11470
subst 11469 11403 11171 11404 11471
+ 11438 1
+ 9808 11227
= 11473 11474
+ 9831 5
+ 11476 1
= 11477 11194
all 11478
spec 23 11163 1858
spec 11479 2800 11480
spec 11475 51 11481
subst 11461 11467 11462 11472 11482
subst 11461 11462 11442 11466 11483
refl 11457
law 11485
subst 11460 11456 11442 11484 11486
+ 11439 1
+ 11180 11473
= 11488 11489
+ 11447 5
+ 11491 1
= 11492 11448
all 11493
spec 23 11162 1858
spec 11494 11164 11495
spec 11490 51 11496
subst 11441 11457 11443 11487 11497
subst 11441 11443 11166 11455 11498
s 11165
= 1 11440
+ 11165 0
s 11502
+ 11439 0
s 11504
= 11505 193
add0 11165
law 11507
refl 11503
law 11509
subst 11506 11502 11165 11508 11510
addS 11165 0
law 11512
subst 11441 11503 11500 11511 11513
refl 11437
law 11515
subst 11501 11437 11500 11514 11516
= 11158 193
= 11157 1
* 1 2800
+ 11520 5
+ 1 11521
* 17 11522
* 5 2802
+ 11524 17
+ 5 11525
* 112 11526
= 11527 1
* 17 11521
+ 70 11529
* 112 11525
+ 148 11531
= 11532 1
+ 11163 11529
+ 9808 11531
= 11535 11191
= 11531 1
* 17 11520
+ 11538 69
* 112 11524
+ 11540 419
= 11541 1
+ 11162 69
+ 11180 419
= 11544 11189
refl 11543
law 11546
subst 11545 69 2800 2859 11547
+ 1 419
= 11541 11549
= 11540 1
* 17 2800
* 1 11552
* 5 10522
= 11554 59
= 10522 1
* 2800 17
spec 2868 17 2869
* 69 17
= 10528 2834
refl 11559
law 11561
subst 11560 69 2800 2859 11562
= 1 10528
* 419 1
* 112 70
= 11565 11566
spec 10067 5 10068
spec 11567 17 11568
subst 11564 11559 11552 11569 11562
subst 11556 11559 11557 11563 11570
subst 11556 11557 11161 11558 11571
refl 11553
law 11573
subst 11555 11552 11161 11572 11574
* 11163 2800
spec 11274 2800 11275
* 70 2800
* 148 2802
= 11579 9810
refl 11578
law 11581
subst 11580 70 11163 11280 11582
= 1 11579
spec 2825 2800 11285
subst 11584 11578 11538 11585 11582
subst 11551 11578 11576 11583 11586
subst 11551 11576 11553 11577 11587
subst 11551 11553 11162 11575 11588
refl 11539
law 11590
subst 11550 11538 11162 11589 11591
subst 11542 11543 11178 11548 11592
+ 11524 1
* 112 11594
+ 11540 324
= 11595 11596
spec 10034 11520 10035
spec 11597 5 11598
subst 11537 11539 11178 11593 11599
refl 11534
law 11601
subst 11536 11529 11178 11600 11602
+ 1 11531
= 11532 11604
refl 11530
law 11606
subst 11605 70 11163 11280 11607
subst 11533 11534 11184 11603 11608
spec 10034 1 10035
spec 9190 11521 11610
subst 11528 11530 11184 11609 11611
subst 11528 11184 11165 11201 11612
= 11157 324
= 11156 1
+ 11521 1
+ 11525 5
= 11617 1
+ 11520 13
+ 11524 8
+ 5 11594
= 11620 11621
* 17 9833
+ 11623 8
+ 11623 1
+ 5 11625
= 11624 11626
all 11627
spec 34 11520 1858
spec 11628 1 11629
spec 11622 5 11630
+ 11520 8
+ 11524 18
= 11633 11594
refl 11632
law 11635
subst 11634 8 13 9390 11636
+ 11525 1
+ 11524 25
= 11638 11639
+ 11623 5
+ 11641 1
= 11642 11624
all 11643
spec 23 11520 1858
spec 11644 5 11645
spec 11640 1 11646
subst 11618 11632 11619 11637 11647
subst 11618 11619 11522 11631 11648
= 11156 13
= 11155 1
* 5 11172
* 17 11175
= 11653 1
+ 5 11520
spec 8509 11520 8510
* 5 11163
+ 9174 11657
* 17 9808
+ 9177 11659
= 11660 1
+ 5 11657
+ 17 11659
= 11663 25
= 11659 1
* 64 17
spec 10137 17 10138
* 59 17
* 69 112
= 11669 2834
refl 11668
law 11671
subst 11670 59 64 11255 11672
= 1 11669
spec 84 17 11260
subst 11674 11668 11657 11675 11672
subst 11665 11668 11666 11673 11676
subst 11665 11666 11520 11667 11677
refl 11662
law 11679
subst 11664 11657 11520 11678 11680
+ 1 11659
= 11660 11682
refl 11658
law 11684
subst 11683 9174 5 9200 11685
subst 11661 11662 11655 11681 11686
spec 9207 11163 9208
subst 11654 11658 11655 11687 11688
subst 11654 11655 11521 11656 11689
= 11155 70
refl 474
law 11692
subst 11691 473 11172 11396 11693
subst 11651 11652 11521 11690 11694
refl 475
law 11696
subst 11650 474 11521 11695 11697
subst 11615 11616 11522 11649 11698
refl 476
law 11700
subst 11614 475 11522 11699 11701
subst 11519 11523 11165 11613 11702
refl 477
law 11704
subst 11518 476 11165 11703 11705
subst 11159 11500 11437 11517 11706
subst 11159 11437 11166 11499 11707
subst 11159 11166 479 11436 11708
gen 11709
gen 11710
gen 11711
mp 483 11153 11712
intro 11713
* 5797 5
* 6422 1
s 11716
= 11715 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
= 58 435
imp 11725 89
all 11726
spec 7231 193 1858
spec 306 1 1858
mp 306 11728 11729
imp 706 186
imp 7083 11731
spec 10805 17 10806
spec 11732 112 11733
+ 193 5
= 11735 17
spec 492 5 1858
+ 6 17
= 11738 1
+ 51 13
+ 168 5
= 1 11741
= 11741 1
+ 51 17
+ 11744 5
= 11745 1
+ 51 18
= 11747 302
refl 10664
law 11749
subst 11748 8 13 9390 11750
+ 11744 1
+ 51 25
= 11752 11753
spec 11210 5 11211
spec 11754 1 11755
subst 11746 10664 11740 11751 11756
= 11741 13
= 168 1
+ 5 51
spec 8509 51 8510
+ 17 51
= 1 11762
= 11762 1
+ 5 0
s 11765
+ 17 0
s 11767
= 11768 193
add0 5
law 11770
refl 11766
law 11772
subst 11769 11765 5 11771 11773
addS 5 0
law 11775
subst 11764 11766 6 11774 11776
refl 11760
law 11778
subst 11763 11760 6 11777 11779
subst 11759 11760 9342 11761 11780
refl 7
law 11782
subst 11758 6 9342 11781 11783
subst 11743 11208 11740 11757 11784
subst 11742 7 11740 11785 11783
+ 302 5
spec 11210 1 11211
spec 11209 5 11788
= 11738 42
= 6 1
+ 1 51
spec 15 1 1858
spec 14 51 11793
= 1 11760
= 11760 1
+ 1 0
s 11797
= 11766 193
add0 1
law 11800
refl 11798
law 11802
subst 11799 11797 1 11801 11803
addS 1 0
law 11805
subst 11796 11798 193 11804 11806
refl 11792
law 11808
subst 11795 11792 193 11807 11809
subst 11791 11792 302 11794 11810
refl 11735
law 11812
subst 11790 193 302 11811 11813
subst 11739 11787 11740 11789 11814
subst 11739 11740 7 11786 11815
subst 11739 7 17 1858 11816
mp 11736 11737 11817
intro 11818
mp 494 11734 11819
mp 1311 11820 1858
mp 8531 11730 11821
* 7385 5
s 11076
= 11823 11824
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
* 5797 1
* 5796 5796
* 5796 11833
s 11834
= 11832 11835
imp 11836 89
all 11837
= 302 5796
imp 11839 89
all 11840
imp 11841 89
spec 417 451 1858
spec 4485 435 4486
mp 4475 11844 4488
mp 7278 11845 1858
mp 11842 11843 11846
* 634 761
s 11848
* 11849 5
s 11061
= 11850 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
* 632 17
* 632 7384
* 11859 11860
+ 11861 5
* 7385 11862
= 11863 11824
imp 11864 89
all 11865
imp 11866 89
* 369 5796
* 4247 11868
+ 11869 1
spec 11856 11870 1858
* 5797 11870
* 6422 11869
s 11873
= 11872 11874
spec 11865 11869 1858
= 11863 1
* 5797 11869
+ 11878 11832
* 7385 11861
+ 11880 11823
= 11881 1
+ 11878 11835
* 7384 7384
* 7384 11884
s 11885
+ 11880 11886
= 11887 1
* 584 11869
s 11889
+ 11878 11890
* 6360 11861
s 11892
+ 11880 11893
= 11894 1
+ 5797 584
* 11896 11869
s 11897
+ 7385 6360
* 11899 11861
s 11900
* 1 11861
s 11902
= 11901 11903
= 1 6451
= 6451 1
+ 369 168
* 11907 583
s 11908
+ 632 369
* 11910 590
s 11911
= 11912 1
+ 5796 584
s 11914
= 1 11899
+ 7385 1
+ 7384 1
s 11918
= 11917 11919
spec 11 5796 1858
spec 11920 584 11921
refl 11896
law 11923
subst 11916 11896 11915 11922 11924
= 11912 193
* 11910 1
+ 642 374
= 11927 11928
+ 634 5
* 11930 1
+ 4722 59
= 11931 11932
all 11933
spec 80 369 1858
spec 11934 168 11935
spec 11929 583 11936
refl 11909
law 11938
subst 11926 11908 11914 11937 11939
subst 11913 11915 11896 11925 11940
s 3771
= 6451 11942
+ 369 17
s 11944
= 1 11910
addS 369 17
law 11947
refl 11907
law 11949
subst 11946 11907 11945 11948 11950
= 634 193
+ 632 112
= 1 11953
refl 11944
law 11955
subst 11954 11944 127 1858 11956
refl 632
law 11958
subst 11952 127 11944 11957 11959
subst 9353 11945 11907 11951 11960
refl 6422
law 11962
subst 11943 632 11907 11961 11963
subst 11906 11909 11896 11941 11964
subst 11905 6422 11896 11965 11963
refl 11898
law 11967
subst 11904 11896 6422 11966 11968
+ 11878 11889
s 11970
+ 11880 11892
s 11972
= 11973 193
= 1 11900
* 11899 1
* 7385 1
* 6360 1
+ 11977 11978
= 11976 11979
+ 11849 5
* 11981 1
* 11849 1
+ 11983 59
= 11982 11984
all 11985
spec 80 5797 1858
spec 11986 584 11987
spec 11980 11869 11988
refl 11897
law 11990
subst 11975 11897 11970 11989 11991
refl 11971
law 11993
subst 11974 11970 11897 11992 11994
addS 11878 11889
law 11996
subst 11895 11971 11898 11995 11997
subst 11895 11898 11874 11969 11998
+ 11880 193
= 11887 12000
= 1 11892
= 11892 1
* 168 4247
* 583 11868
* 12004 12005
* 590 11860
* 1 12007
= 12008 11885
* 369 11859
= 1 12010
= 12010 1
* 369 267
* 632 5548
= 12014 642
refl 12013
law 12016
subst 12015 267 583 1858 12017
+ 11524 9808
+ 2800 12019
+ 5 12020
= 1 12014
= 12014 1
+ 5 2800
* 9975 12024
* 9323 9814
= 12026 1
+ 12024 12019
+ 9814 1
+ 17 11227
= 12029 12030
spec 9081 2800 9082
spec 12031 12019 12032
* 51 12024
* 112 12024
+ 12034 12035
* 51 9814
* 127 9814
+ 12037 12038
= 12039 1
+ 12024 12035
+ 9814 12038
= 12042 12029
= 12038 1
+ 9808 11524
+ 1 9831
= 11195 12046
spec 15 9808 1858
spec 12047 11524 12048
* 112 2800
+ 148 12050
* 127 2802
+ 146 12052
= 12053 1
+ 9808 12050
+ 9831 12052
= 12056 11195
= 12052 1
* 5 419
* 17 2360
= 12060 70
refl 12059
law 12062
subst 12061 419 2802 10228 12063
* 9808 17
* 9831 1
* 17 2448
= 12066 12067
spec 2826 112 2827
spec 12068 17 12069
* 148 17
* 146 112
= 12072 2834
refl 12071
law 12074
subst 12073 148 9808 10563 12075
= 1 12072
* 146 1
* 127 70
= 12078 12079
spec 10538 5 10539
spec 12080 17 12081
subst 12077 12071 12050 12082 12075
subst 12058 12071 12065 12076 12083
subst 12058 12065 12059 12070 12084
subst 12058 12059 11524 12064 12085
refl 12055
law 12087
subst 12057 12050 11524 12086 12088
+ 1 12052
= 12053 12090
refl 12051
law 12092
subst 12091 148 9808 10563 12093
subst 12054 12055 12045 12089 12094
* 127 25
+ 146 2448
= 12096 12097
* 435 8
+ 2830 9339
= 12099 12100
all 12101
spec 74 112 1858
spec 12102 5 12103
spec 12098 2800 12104
subst 12044 12051 12045 12095 12105
subst 12044 12045 12019 12049 12106
refl 12041
law 12108
subst 12043 12035 12019 12107 12109
+ 1 12038
= 12039 12111
= 12037 1
* 51 2800
+ 233 12114
+ 4896 10608
= 12116 1
+ 5 12114
+ 17 10608
= 12119 25
spec 56 2800 1858
refl 12118
law 12122
subst 12120 12114 2800 12121 12123
+ 1 10608
= 12116 12125
refl 12115
law 12127
subst 12126 233 5 10622 12128
subst 12117 12118 12024 12124 12129
spec 10629 2800 10635
subst 12113 12115 12024 12130 12131
refl 12036
law 12133
subst 12112 12034 12024 12132 12134
subst 12040 12041 12028 12110 12135
spec 10730 12024 10731
subst 12027 12036 12028 12136 12137
subst 12027 12028 12021 12033 12138
* 9975 267
* 9323 5548
= 12141 10728
= 5548 1
* 11744 5
* 9975 17
= 12145 1
+ 233 69
+ 4896 419
= 12148 1
+ 5 69
+ 17 419
= 12151 25
refl 12150
law 12153
subst 12152 69 2800 2859 12154
= 12148 11549
refl 12147
law 12157
subst 12156 233 5 10622 12158
subst 12149 12150 12024 12155 12159
= 10709 10712
spec 9346 17 9347
spec 12161 5 12162
subst 12146 12147 12024 12160 12163
= 5548 11163
= 369 1
spec 6898 51 6899
= 1 10182
= 10182 1
= 10187 193
add0 17
law 12171
refl 11768
law 12173
subst 12170 11767 17 12172 12174
addS 17 0
law 12176
subst 12169 11768 168 12175 12177
refl 11762
law 12179
subst 12168 11762 168 12178 12180
subst 12166 11762 11744 12167 12181
refl 267
law 12183
subst 12165 168 11744 12182 12184
subst 12143 12144 12024 12164 12185
refl 12140
law 12187
subst 12142 267 12024 12186 12188
* 1 5548
= 12014 12190
subst 12191 369 9975 10200 12017
subst 12023 12140 12025 12189 12192
subst 12023 12025 12021 12139 12193
subst 12022 12013 12021 12194 12017
+ 5 9808
* 11744 12196
+ 17 9831
* 9975 12198
= 12199 1
+ 2800 11524
+ 12196 12201
+ 2802 11623
+ 12198 12203
= 12204 1
+ 9808 12201
+ 5 12206
+ 9831 12203
+ 17 12208
= 12209 25
= 12208 1
+ 2800 12045
+ 9831 11623
+ 2802 12213
= 12214 11227
refl 12212
law 12216
subst 12215 12045 12019 12049 12217
+ 9831 11227
+ 2802 11195
= 12219 12220
+ 9946 8
+ 9946 1
+ 5 12223
= 12222 12224
all 12225
spec 34 9808 1858
spec 12226 2800 12227
spec 12221 11524 12228
subst 12211 12212 12020 12218 12229
refl 12207
law 12231
subst 12210 12206 12020 12230 12232
+ 12198 1
+ 17 11195
= 12234 12235
spec 9081 9808 9082
spec 12236 12201 12237
subst 12205 12207 12021 12233 12238
* 51 12196
* 17 12196
+ 12240 12241
* 51 12198
* 112 12198
+ 12243 12244
= 12245 1
+ 12196 12241
+ 12198 12244
= 12248 12234
= 12244 1
+ 69 11659
* 112 9831
+ 419 12252
= 12253 1
+ 2800 11659
+ 2802 12252
= 12256 11227
= 12252 1
* 2800 112
spec 2868 112 2869
* 419 127
= 12261 9674
refl 11669
law 12263
subst 12262 69 2800 2859 12264
= 1 12261
spec 11567 112 11568
subst 12266 11669 11659 12267 12264
subst 12258 11669 12259 12265 12268
subst 12258 12259 11524 12260 12269
refl 12255
law 12271
subst 12257 11659 11524 12270 12272
+ 1 12252
= 12253 12274
refl 12251
law 12276
subst 12275 69 2800 2859 12277
subst 12254 12255 12201 12273 12278
* 112 25
+ 419 324
= 12280 12281
spec 10034 5 10035
spec 12282 9808 12283
subst 12250 12251 12201 12279 12284
refl 12247
law 12286
subst 12249 12241 12201 12285 12287
+ 1 12244
= 12245 12289
= 12243 1
+ 233 11328
* 51 9831
+ 4896 12293
= 12294 1
+ 5 11328
+ 17 12293
= 12297 25
spec 56 9808 1858
refl 12296
law 12300
subst 12298 11328 9808 12299 12301
+ 1 12293
= 12294 12303
refl 12292
law 12305
subst 12304 233 5 10622 12306
subst 12295 12296 12196 12302 12307
spec 10629 9808 10635
subst 12291 12292 12196 12308 12309
refl 12242
law 12311
subst 12290 12240 12196 12310 12312
subst 12246 12247 12202 12288 12313
spec 12161 12196 12162
subst 12200 12242 12202 12314 12315
subst 12200 12202 12021 12239 12316
* 11744 4247
* 9975 11859
= 12319 10709
= 11859 1
* 9975 5
* 9323 17
= 12323 1
+ 233 148
+ 4896 146
= 12326 1
+ 5 148
+ 17 146
= 12329 25
refl 12328
law 12331
subst 12330 148 9808 10563 12332
+ 1 146
= 12326 12334
refl 12325
law 12336
subst 12335 233 5 10622 12337
subst 12327 12328 12196 12333 12338
spec 10730 5 10731
subst 12324 12325 12196 12339 12340
= 11859 11163
refl 4247
law 12343
subst 12342 369 9975 10200 12344
subst 12321 12322 12196 12341 12345
refl 12318
law 12347
subst 12320 4247 12196 12346 12348
* 1 11859
= 12010 12350
refl 12004
law 12352
subst 12351 168 11744 12182 12353
subst 12012 12318 12197 12349 12354
subst 12012 12197 12021 12317 12355
subst 12012 12021 12013 12195 12356
subst 12012 12013 5796 12018 12357
subst 12011 12004 5796 12358 12353
* 7384 1
= 12360 11885
= 1 12007
= 12007 1
* 583 369
* 12364 5796
* 590 632
* 12366 7384
* 1 7384
= 12367 12368
spec 3785 369 3786
refl 12365
law 12371
subst 12369 12364 5796 12370 12372
= 1 12367
* 12366 1
* 590 642
= 12375 12376
spec 3816 369 3817
spec 12377 5796 12378
subst 12374 12365 12005 12379 12372
subst 12363 12365 11833 12373 12380
refl 12005
law 12382
subst 12362 12005 11833 12381 12383
refl 11834
law 12385
subst 12361 11833 12005 12384 12386
subst 12009 5796 12004 12359 12387
* 11859 1
* 6360 12389
* 12010 2782
= 12390 12391
* 6406 59
* 761 1
* 639 12394
= 12393 12395
all 12396
* 4734 59
* 948 70
= 12398 12399
all 12400
all 12401
spec 425 168 1858
spec 12402 583 12403
spec 12397 4247 12404
spec 12392 11868 12405
subst 12003 12006 11834 12388 12406
refl 11889
law 12408
subst 12002 11889 11834 12407 12409
refl 11883
law 12411
subst 12001 11834 11889 12410 12412
subst 11888 11891 11874 11999 12413
+ 11880 1
= 11881 12415
refl 11879
law 12417
subst 12416 11832 11835 1858 12418
subst 11882 11883 11874 12414 12419
+ 11861 1
* 7385 12421
+ 11880 11977
= 12422 12423
* 11849 8
+ 11850 11983
= 12425 12426
all 12427
spec 74 5797 1858
spec 12428 11869 12429
spec 12424 1 12430
subst 11877 11879 11874 12420 12431
mp 11875 11876 12432
intro 12433
mp 11867 11871 12434
intro 12435
mp 11858 1858 12436
intro 12437
gen 12438
mp 11838 11847 12439
intro 12440
dne 12441
mp 11831 1858 12442
intro 12443
gen 12444
mp 11727 11822 12445
intro 12446
dne 12447
mp 11724 1858 12448
intro 12449
gen 12450
mp 449 1858 12451
intro 12452
dne 12453
intro 12454
intro 12455
intro 12456
intro 12457
gen 12458
gen 12459
gen 12460
gen 12461
mp 472 11714 12462
intro 12463
* 2360 69
= 12465 1
* 112 83
* 112 69
* 127 12468
= 12469 1
* 112 10136
* 146 148
= 1 12472
spec 12080 70 12081
refl 421
law 12475
subst 12473 421 12471 12474 12476
= 12469 2448
= 12468 1
* 17 148
= 1 12480
= 12480 1
= 12480 70
refl 10136
law 12484
subst 12483 70 11163 11280 12485
subst 12482 11657 11520 11678 12486
subst 12481 10136 11520 12487 12485
* 17 64
= 12050 1
* 1 69
= 12059 59
refl 12491
law 12493
subst 12492 69 2800 2859 12494
* 11163 5
spec 11274 5 11275
* 70 5
= 12071 11163
refl 12498
law 12500
subst 12499 70 11163 11280 12501
= 1 12071
spec 2825 5 11285
subst 12503 12498 12489 12504 12501
subst 12490 12498 12496 12502 12505
subst 12490 12496 12491 12497 12506
subst 12490 12491 11520 12495 12507
= 12468 324
refl 83
law 12510
subst 12509 59 64 11255 12511
subst 12479 12489 11520 12508 12512
subst 12479 11520 10136 12488 12513
refl 12467
law 12515
subst 12478 83 10136 12514 12516
subst 12470 12471 421 12477 12517
spec 10537 59 10540
subst 12466 12467 421 12518 12519
gen 12520
gen 12521
gen 12522
gen 12523
mp 426 12464 12524
intro 12525
spec 408 1 1858
mp 315 12527 1858
* 17 11160
s 12529
= 975 12530
imp 12531 89
all 12532
imp 12533 89
s 59
* 6 12535
= 12536 412
spec 12532 12535 1858
s 64
* 193 12539
* 1 1
* 1 12541
s 12542
= 12540 12543
subst 2362 5 193 1858 2446
* 6 5
s 12546
* 6041 12547
= 12548 1
+ 12541 12542
+ 12541 12550
+ 12541 12551
+ 1 12552
+ 1 12553
+ 1 12554
+ 51 12555
+ 51 12556
* 193 193
* 193 12558
s 12559
* 6 6
* 6 12561
s 12562
= 1 12563
= 12563 1
+ 12556 51
+ 410 411
+ 410 12567
+ 410 12568
+ 5 12569
+ 5 12570
+ 5 12571
+ 51 12572
+ 12573 51
= 12574 1
+ 12555 51
+ 51 12576
+ 12572 51
+ 51 12578
= 12579 302
= 12578 1
+ 51 12554
+ 1 12582
spec 10665 12554 10667
+ 12554 51
+ 1 12585
+ 12571 51
+ 5 12587
= 12588 8
= 12587 1
+ 51 12553
+ 1 12591
spec 10665 12553 10667
+ 12553 51
+ 1 12594
+ 12570 51
+ 5 12596
= 12597 8
= 12596 1
+ 51 12552
+ 1 12600
spec 10665 12552 10667
+ 12552 51
+ 1 12603
+ 12569 51
+ 5 12605
= 12606 8
= 12605 1
+ 51 12551
+ 12541 12609
+ 410 302
+ 410 1
+ 51 12612
= 12611 12613
+ 11160 8
+ 11160 1
+ 5 12616
= 12615 12617
all 12618
spec 34 12541 1858
spec 12619 51 12620
spec 12614 12551 12621
+ 12551 51
+ 12541 12623
+ 12568 51
+ 410 12625
= 12626 12612
= 12625 1
+ 51 12550
+ 12541 12629
spec 12614 12550 12621
+ 12550 51
+ 12541 12632
+ 12567 51
+ 410 12634
= 12635 12612
= 12634 1
+ 51 12542
+ 12541 12638
spec 12614 12542 12621
+ 12542 51
+ 12541 12641
+ 411 51
+ 410 12643
= 12644 12612
+ 411 1
+ 1 411
= 12646 12647
spec 15 12542 1858
spec 12648 51 12649
refl 12642
law 12651
subst 12645 12641 12638 12650 12652
+ 12567 1
+ 410 12646
= 12654 12655
+ 11160 5
+ 12657 1
= 12658 12615
all 12659
spec 23 12541 1858
spec 12660 12542 12661
spec 12656 51 12662
subst 12637 12642 12639 12653 12663
subst 12637 12639 12629 12640 12664
refl 12633
law 12666
subst 12636 12632 12629 12665 12667
+ 12568 1
+ 410 12654
= 12669 12670
spec 12660 12550 12661
spec 12671 51 12672
subst 12628 12633 12630 12668 12673
subst 12628 12630 12609 12631 12674
refl 12624
law 12676
subst 12627 12623 12609 12675 12677
+ 12569 1
+ 410 12669
= 12679 12680
spec 12660 12551 12661
spec 12681 51 12682
subst 12608 12624 12610 12678 12683
subst 12608 12610 12600 12622 12684
refl 12604
law 12686
subst 12607 12603 12600 12685 12687
+ 12570 1
+ 5 12679
= 12689 12690
spec 22 12552 9123
spec 12691 51 12692
subst 12599 12604 12601 12688 12693
subst 12599 12601 12591 12602 12694
refl 12595
law 12696
subst 12598 12594 12591 12695 12697
+ 12571 1
+ 5 12689
= 12699 12700
spec 22 12553 9123
spec 12701 51 12702
subst 12590 12595 12592 12698 12703
subst 12590 12592 12582 12593 12704
refl 12586
law 12706
subst 12589 12585 12582 12705 12707
+ 12572 1
+ 5 12699
= 12709 12710
spec 22 12554 9123
spec 12711 51 12712
subst 12581 12586 12583 12708 12713
subst 12581 12583 12556 12584 12714
refl 12577
law 12716
subst 12580 12576 12556 12715 12717
+ 12573 1
+ 51 12709
= 12719 12720
spec 11210 12555 11211
spec 12721 51 12722
subst 12575 12577 12557 12718 12723
s 12556
= 1 12574
+ 12556 0
s 12727
+ 12573 0
s 12729
= 12730 193
add0 12556
law 12732
refl 12728
law 12734
subst 12731 12727 12556 12733 12735
addS 12556 0
law 12737
subst 12575 12728 12725 12736 12738
refl 12566
law 12740
subst 12726 12566 12725 12739 12741
= 12563 193
= 12562 1
+ 1 12541
+ 1 12745
+ 51 12746
* 302 12747
+ 5 410
+ 5 12749
+ 51 12750
* 9342 12751
= 12752 1
+ 1 12551
+ 12747 12754
+ 5 12568
+ 12751 12756
= 12757 1
+ 12746 12754
+ 51 12759
+ 12750 12756
+ 51 12761
= 12762 302
= 12761 1
+ 12745 12754
+ 1 12765
+ 12749 12756
+ 5 12767
= 12768 8
= 12767 1
+ 12541 12754
+ 1 12771
+ 410 12756
+ 5 12773
= 12774 8
+ 410 8
+ 5 12612
= 12776 12777
spec 12619 1 12620
spec 12778 12551 12779
refl 12772
law 12781
subst 12775 12771 12553 12780 12782
+ 12749 1
= 12784 12777
spec 22 12541 9123
spec 12785 12754 12786
subst 12770 12772 12554 12783 12787
refl 12766
law 12789
subst 12769 12765 12554 12788 12790
+ 12750 1
+ 5 12784
= 12792 12793
spec 22 12745 9123
spec 12794 12754 12795
subst 12764 12766 12555 12791 12796
refl 12760
law 12798
subst 12763 12759 12555 12797 12799
+ 12751 1
+ 51 12792
= 12801 12802
spec 11210 12746 11211
spec 12803 12754 12804
subst 12758 12760 12556 12800 12805
* 51 12747
* 1 12747
+ 12807 12808
* 51 12751
* 5 12751
+ 12810 12811
= 12812 1
+ 12747 12808
+ 12751 12811
= 12815 12801
= 12811 1
* 1 12746
+ 52 12818
* 5 12750
+ 9174 12820
= 12821 1
+ 1 12818
+ 5 12820
= 12824 8
= 12820 1
* 1 12745
+ 12541 12827
* 5 12749
+ 410 12829
= 12830 12612
* 5 8
+ 410 59
= 12832 12833
spec 73 1 9228
spec 12834 12541 12835
refl 12828
law 12837
subst 12831 12827 12550 12836 12838
spec 12834 12745 12835
subst 12826 12828 12551 12839 12840
refl 12823
law 12842
subst 12825 12818 12551 12841 12843
+ 1 12820
= 12821 12845
refl 12819
law 12847
subst 12846 52 1 9236 12848
subst 12822 12823 12754 12844 12849
spec 9243 12746 9244
subst 12817 12819 12754 12850 12851
refl 12814
law 12853
subst 12816 12808 12754 12852 12854
+ 1 12811
= 12812 12856
= 12810 1
* 51 12746
+ 11325 12859
* 51 12750
+ 11325 12861
= 12862 1
+ 51 12859
+ 51 12861
= 12865 302
= 12861 1
* 51 12745
+ 55 12868
* 51 12749
+ 233 12870
= 12871 1
+ 1 12868
+ 5 12870
= 12874 8
= 12870 1
* 51 12541
+ 55 12877
* 51 410
+ 233 12879
= 12880 1
+ 1 12877
+ 5 12879
= 12883 8
spec 56 12541 1858
refl 12882
law 12886
subst 12884 12877 12541 12885 12887
+ 1 12879
= 12880 12889
refl 12878
law 12891
subst 12890 55 1 9739 12892
subst 12881 12882 12745 12888 12893
spec 10633 1 10634
spec 10632 12541 12895
subst 12876 12878 12745 12894 12896
refl 12873
law 12898
subst 12875 12868 12745 12897 12899
+ 1 12870
= 12871 12901
refl 12869
law 12903
subst 12902 55 1 9739 12904
subst 12872 12873 12746 12900 12905
spec 10632 12745 12895
subst 12867 12869 12746 12906 12907
refl 12864
law 12909
subst 12866 12859 12746 12908 12910
+ 1 12861
= 12862 12912
refl 12860
law 12914
subst 12913 11325 51 11340 12915
subst 12863 12864 12747 12911 12916
spec 11347 12746 11348
subst 12858 12860 12747 12917 12918
refl 12809
law 12920
subst 12857 12807 12747 12919 12921
subst 12813 12814 12755 12855 12922
spec 9346 1 9347
spec 9345 12747 12924
subst 12753 12809 12755 12923 12925
subst 12753 12755 12556 12806 12926
* 302 12558
* 9342 12561
= 12929 9343
= 12561 1
* 302 302
* 9342 9342
= 12933 1
+ 302 12745
spec 11209 12745 11788
* 1 302
+ 11345 12937
* 51 9342
* 5 9342
+ 12939 12940
= 12941 1
+ 302 12937
+ 9342 12940
= 12944 11208
= 12940 1
+ 52 12541
+ 9174 410
+ 1 410
= 12948 12949
refl 12947
law 12951
subst 12950 52 1 9236 12952
spec 9243 1 9244
subst 12946 12947 12745 12953 12954
refl 12943
law 12956
subst 12945 12937 12745 12955 12957
+ 1 12940
= 12941 12959
= 12939 1
+ 11325 233
= 12962 1
+ 51 55
+ 51 233
= 12965 302
refl 12964
law 12967
subst 12966 55 1 9739 12968
+ 1 233
= 12962 12970
refl 11346
law 12972
subst 12971 11325 51 11340 12973
subst 12963 12964 302 12969 12974
spec 11347 1 11348
subst 12961 11346 302 12975 12976
refl 12938
law 12978
subst 12960 11345 302 12977 12979
subst 12942 12943 12935 12958 12980
spec 9345 302 12924
subst 12934 12938 12935 12981 12982
subst 12934 12935 12747 12936 12983
* 302 193
* 9342 6
= 12986 9343
refl 12985
law 12988
subst 12987 193 302 11811 12989
* 1 6
= 12561 12991
refl 12558
law 12993
subst 12992 193 302 11811 12994
subst 12931 12985 12932 12990 12995
subst 12931 12932 12747 12984 12996
refl 12928
law 12998
subst 12930 12558 12747 12997 12999
* 1 12561
= 12562 13001
refl 12559
law 13003
subst 13002 193 302 11811 13004
subst 12744 12928 12748 13000 13005
subst 12744 12748 12556 12927 13006
refl 12560
law 13008
subst 12743 12559 12556 13007 13009
subst 12565 12725 12566 12742 13010
subst 12565 12566 12557 12724 13011
subst 12564 12560 12557 13012 13009
+ 51 302
+ 51 12745
* 13014 13015
+ 51 9342
+ 51 12749
* 13017 13018
= 13019 1
+ 1 12754
+ 51 13021
+ 13015 13022
+ 5 12756
+ 51 13024
+ 13018 13025
= 13026 1
+ 12745 13022
+ 51 13028
+ 12749 13025
+ 51 13030
= 13031 302
= 13030 1
+ 12541 13022
+ 1 13034
+ 410 13025
+ 5 13036
= 13037 8
= 13036 1
+ 12541 13021
+ 51 13040
+ 410 13024
+ 51 13042
= 13043 302
= 13042 1
spec 12778 12754 12779
subst 13045 12772 12554 12783 13046
refl 13041
law 13048
subst 13044 13040 12554 13047 13049
spec 12614 13021 12621
subst 13039 13041 12582 13050 13051
refl 13035
law 13053
subst 13038 13034 12582 13052 13054
spec 12785 13022 12786
subst 13033 13035 12583 13055 13056
subst 13033 12583 12556 12584 13057
refl 13029
law 13059
subst 13032 13028 12556 13058 13060
+ 13018 1
+ 51 12784
= 13062 13063
spec 11210 12745 11211
spec 13064 13022 13065
subst 13027 13029 12557 13061 13066
* 51 13015
* 302 13015
+ 13068 13069
* 51 13018
* 9342 13018
+ 13071 13072
= 13073 1
+ 13015 13069
+ 13018 13072
= 13076 13062
= 13072 1
+ 1 12550
+ 13015 13079
+ 5 12567
+ 13018 13081
= 13082 1
+ 12745 13079
+ 51 13084
+ 12749 13081
+ 51 13086
= 13087 302
= 13086 1
+ 12541 13079
+ 1 13090
+ 410 13081
+ 5 13092
= 13093 8
spec 12778 12550 12779
refl 13091
law 13096
subst 13094 13090 12754 13095 13097
spec 12785 13079 12786
subst 13089 13091 13021 13098 13099
refl 13085
law 13101
subst 13088 13084 13021 13100 13102
spec 13064 13079 13065
subst 13083 13085 13022 13103 13104
* 1 13015
+ 13068 13106
* 5 13018
+ 13071 13108
= 13109 1
+ 13015 13106
+ 13018 13108
= 13112 13062
= 13108 1
+ 52 12827
+ 9174 12829
= 13116 1
+ 1 12827
+ 5 12829
= 13119 8
refl 13118
law 13121
subst 13120 12827 12550 12836 13122
+ 1 12829
= 13116 13124
refl 13115
law 13126
subst 13125 52 1 9236 13127
subst 13117 13118 13079 13123 13128
spec 9243 12745 9244
subst 13114 13115 13079 13129 13130
refl 13111
law 13132
subst 13113 13106 13079 13131 13133
+ 1 13108
= 13109 13135
= 13071 1
+ 11325 12868
+ 11325 12870
= 13139 1
+ 51 12868
+ 51 12870
= 13142 302
refl 13141
law 13144
subst 13143 12868 12745 12897 13145
= 13139 12901
refl 13138
law 13148
subst 13147 11325 51 11340 13149
subst 13140 13141 13015 13146 13150
spec 11347 12745 11348
subst 13137 13138 13015 13151 13152
refl 13107
law 13154
subst 13136 13068 13015 13153 13155
subst 13110 13111 13080 13134 13156
spec 9345 13015 12924
subst 13078 13107 13080 13157 13158
subst 13078 13080 13022 13105 13159
refl 13075
law 13161
subst 13077 13069 13022 13160 13162
+ 1 13072
= 13073 13164
refl 13070
law 13166
subst 13165 13068 13015 13153 13167
subst 13074 13075 13023 13163 13168
* 13017 1
+ 55 9343
= 13170 13171
spec 9346 302 9347
spec 13172 13015 13173
subst 13020 13070 13023 13169 13174
subst 13020 13023 12557 13067 13175
* 193 1
s 13177
* 13014 13178
* 13017 12547
= 13180 13170
= 12547 1
+ 12745 51
+ 12749 51
= 13184 1
+ 51 12541
+ 1 13186
spec 10665 12541 10667
+ 12541 51
+ 1 13189
+ 410 51
+ 5 13191
= 13192 8
= 12612 12949
spec 15 12541 1858
spec 13194 51 13195
refl 13190
law 13197
subst 13193 13189 13186 13196 13198
spec 12785 51 12786
subst 13185 13190 13187 13199 13200
subst 13185 13187 13015 13188 13201
s 12745
= 1 13184
+ 12745 0
s 13205
+ 12749 0
s 13207
= 13208 193
add0 12745
law 13210
refl 13206
law 13212
subst 13209 13205 12745 13211 13213
addS 12745 0
law 13215
subst 13185 13206 13203 13214 13216
refl 13183
law 13218
subst 13204 13183 13203 13217 13219
= 12547 193
= 12546 1
* 302 1
* 9342 5
= 13224 1
+ 55 12541
+ 233 410
= 13227 12949
refl 13226
law 13229
subst 13228 55 1 9739 13230
spec 9345 1 12924
subst 13225 13226 12745 13231 13232
= 12546 64
refl 13177
law 13235
subst 13234 193 302 11811 13236
subst 13222 13223 12745 13233 13237
refl 13178
law 13239
subst 13221 13177 12745 13238 13240
subst 13182 13203 13183 13220 13241
subst 13182 13183 13015 13202 13242
refl 13179
law 13244
subst 13181 13178 13015 13243 13245
* 1 12547
= 12548 13247
s 193
= 6041 1
+ 302 51
+ 9342 51
= 13252 1
+ 51 11792
+ 51 11760
= 13255 302
refl 13254
law 13257
subst 13256 11792 302 11794 13258
spec 11209 51 11788
subst 13253 13254 13014 13259 13260
s 302
= 1 13252
+ 302 0
s 13264
+ 9342 0
s 13266
= 13267 193
add0 302
law 13269
refl 13265
law 13271
subst 13268 13264 302 13270 13272
addS 302 0
law 13274
subst 13253 13265 13262 13273 13275
refl 13251
law 13277
subst 13263 13251 13262 13276 13278
= 6041 193
refl 13249
law 13281
subst 13280 193 302 11811 13282
subst 13250 13262 13251 13279 13283
subst 13250 13251 13014 13261 13284
* 13249 13178
refl 13286
law 13287
subst 13248 13249 13014 13285 13288
subst 12549 13179 13016 13246 13289
subst 12549 13016 12557 13176 13290
subst 12549 12557 12560 13013 13291
subst 12544 193 5 12545 13292
mp 12537 12538 13293
intro 13294
mp 12534 1858 13295
intro 13296
gen 13297
mp 196 12528 13298
intro 13299
dne 13300
intro 13301
gen 13302
mp 418 12526 13303
intro 13304
spec 198 1 1858
spec 2713 1 2714
mp 315 13307 1858
subst 2450 1 0 1858 2602
mp 2711 13308 13309
intro 13310
mp 192 13306 13311
intro 13312
gen 13313
mp 409 13305 13314
intro 13315
imp 396 89
all 13317
= 7771 17
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 687 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
* 193 5
spec 386 13329 1858
spec 13328 17 13330
imp 695 89
all 13332
imp 13333 89
spec 13332 1 1858
imp 7778 695
* 452 1
+ 13337 5
= 13338 583
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 5513 13343
imp 13344 89
imp 13345 5522
all 13346
= 389 590
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 257 13352
imp 13353 89
= 590 259
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 257 13359
imp 13360 89
imp 13354 13361
all 13362
all 13363
spec 400 112 1858
spec 13364 17 13365
spec 13347 5 13366
spec 13336 1 13367
mp 396 13368 1858
mp 266 13335 13369
intro 13370
mp 13334 1858 13371
intro 13372
gen 13373
mp 13318 13331 13374
intro 13375
dne 13376
gen 13377
gen 13378
gen 13379
mp 407 13316 13380
intro 13381
mp 395 1858 7917
intro 13383
dne 13384
mp 257 1858 13385
mp 393 1858 1858
intro 13387
intro 13388
mp 395 1858 13389
intro 13390
dne 13391
spec 535 1 1858
= 1 7930
subst 13394 389 127 1858 7938
subst 2359 389 259 7939 13395
mp 260 13393 13396
intro 13397
mp 537 1858 13398
intro 13399
gen 13400
mp 392 13392 13401
intro 13402
dne 13403
mp 263 13386 13404
intro 13405
intro 13406
gen 13407
gen 13408
gen 13409
gen 13410
mp 401 13382 13411
intro 13412
= 375 168
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 373 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 385 13423
all 13424
= 7 168
imp 13426 89
all 13427
imp 13428 89
+ 975 5
= 13430 0
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
ind 385
+ 58 0
= 13442 0
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 306 13447
imp 13448 89
spec 13438 0 1858
mp 306 1858 11729
* 193 0
+ 13452 0
= 13453 0
spec 13444 0 1858
* 6 0
+ 13456 0
= 13457 1
mul0 193
law 13459
add0 13452
law 13461
subst 13458 13452 0 13460 13462
mp 13454 13455 13463
intro 13464
mp 13446 13451 13465
intro 13466
mp 13449 13450 13467
intro 13468
mp 13440 13441 13469
+ 642 5
= 13471 369
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 10828 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
mp 379 1858 1858
intro 13482
intro 13483
mp 381 1858 13484
intro 13485
dne 13486
+ 4722 5
= 13488 632
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 10919 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
= 6 369
imp 13499 89
= 5736 632
imp 13501 89
all 13502
imp 13503 89
+ 642 168
= 13505 369
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13504 13510
imp 13511 89
spec 13496 6 1858
imp 11759 89
= 5741 5
imp 13515 89
all 13516
imp 13517 89
imp 13514 13518
imp 2327 13519
spec 210 6 1858
spec 13520 369 13521
mp 7104 13522 1858
mp 13500 13523 1858
mp 13504 1858 13524
+ 374 6
= 13526 168
spec 13507 1 1858
+ 639 168
= 13529 1
s 375
s 7960
= 13532 193
refl 13531
law 13534
subst 13533 375 17 1858 13535
addS 374 5
law 13537
subst 13530 13531 168 13536 13538
mp 13527 13528 13539
intro 13540
mp 13509 13525 13541
intro 13542
mp 13512 13513 13543
intro 13544
mp 13498 1858 13545
intro 13546
+ 642 0
= 13548 369
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 4479 13553
imp 13554 89
spec 13496 0 1858
spec 306 112 1858
mp 4479 1858 13557
* 369 193
+ 13559 0
= 13560 168
spec 13550 193 1858
+ 8390 0
= 13563 1
+ 374 369
= 8235 1
+ 64 1
+ 64 168
= 13567 13568
= 1 632
= 1 168
refl 6
law 13572
subst 13571 6 369 1858 13573
refl 369
law 13575
subst 13570 369 6 13574 13576
+ 58 6
refl 13578
law 13579
subst 13569 6 369 13577 13580
subst 13566 13526 168 13539 13581
mulS 369 1
law 13583
add0 13559
law 13585
subst 13564 13559 13565 13584 13586
subst 13564 13565 168 13582 13587
mp 13561 13562 13588
intro 13589
mp 13552 13558 13590
intro 13591
mp 13555 13556 13592
intro 13593
mp 13498 1858 13594
intro 13595
mp 13500 13547 13596
intro 13597
dne 13598
mp 13498 1858 13599
intro 13600
gen 13601
mp 378 13487 13602
intro 13603
dne 13604
intro 13605
mp 381 1858 8125
intro 13607
dne 13608
mp 373 13606 13609
mp 13481 1858 13610
intro 13611
gen 13612
mp 384 1858 13613
intro 13614
dne 13615
intro 13616
gen 13617
mp 13425 13470 13618
gen 13619
mp 387 13413 13620
intro 13621
= 8 369
imp 13623 89
all 13624
imp 13625 89
imp 13626 354
imp 315 13627
all 13628
imp 13629 358
imp 13630 89
imp 13631 89
imp 315 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 366 13637
all 13638
imp 216 89
all 13640
imp 13641 89
imp 13642 354
imp 315 13643
all 13644
imp 13645 200
imp 13646 89
imp 13647 89
imp 315 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
ind 366
= 59 168
imp 13655 89
all 13656
imp 13657 89
imp 13642 13658
imp 315 13659
all 13660
imp 102 89
imp 13661 13662
imp 13663 89
imp 13664 89
imp 306 13665
imp 13666 89
spec 13651 193 1858
= 302 0
imp 13669 89
all 13670
imp 13671 89
spec 181 0 1858
imp 108 315
imp 311 13674
all 13675
spec 125 51 1858
spec 13676 1 13677
spec 13675 0 13678
mp 315 13679 1858
mp 13642 13680 1858
mp 13672 13673 13681
intro 13682
dne 13683
intro 13684
intro 13685
gen 13686
mp 13661 1858 13687
mp 102 13688 7753
intro 13689
mp 13664 13451 13690
intro 13691
mp 13667 13668 13692
intro 13693
mp 13653 13654 13694
= 8 632
imp 13696 89
all 13697
imp 13698 89
imp 13699 354
imp 315 13700
all 13701
imp 706 89
imp 13702 13703
imp 13704 89
imp 13705 89
imp 315 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
* 5 168
= 302 13712
imp 13713 89
all 13714
imp 13715 89
* 17 369
= 59 13717
imp 13718 89
all 13719
imp 13720 89
imp 13626 13721
imp 315 13722
all 13723
= 113 13712
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13724 13729
imp 13730 89
imp 13731 89
imp 13716 13732
imp 13733 89
spec 13709 12991 1858
= 302 168
imp 13736 89
all 13737
imp 13738 89
spec 322 1 1858
spec 321 6 13740
mp 315 13741 1858
spec 306 5 1858
mp 13739 13742 13743
mp 13716 1858 13744
imp 13571 89
= 70 112
imp 13747 89
all 13748
imp 13749 89
= 70 148
imp 13751 89
all 13752
imp 13753 89
imp 13750 13754
spec 335 1 1858
spec 334 5 13756
spec 13755 168 13757
imp 434 487
imp 315 13759
spec 13760 1 1858
mp 315 13761 1858
spec 337 17 11042
spec 209 168 8483
mp 13626 13764 1858
mp 13746 13765 1858
mp 373 13763 13766
mp 350 13762 13767
mp 354 13758 13768
mp 13721 1858 13769
intro 13770
= 64 13712
spec 13719 5 1858
= 11163 13717
subst 2450 1 168 1858 2602
* 1 369
= 374 13776
spec 66 168 1858
spec 13777 5 13778
subst 13774 168 1 13775 13779
mp 13772 13773 13780
intro 13781
mp 13721 1858 13782
intro 13783
mp 13746 13771 13784
intro 13785
dne 13786
intro 13787
intro 13788
gen 13789
mp 13724 1858 13790
= 8 13712
imp 13792 89
all 13793
imp 13794 89
spec 6890 1 6891
spec 8650 12991 13796
mp 121 13797 1858
spec 345 1 1858
spec 344 6 13799
mp 13739 13800 13743
mp 13795 13798 13801
mp 13728 13791 13802
intro 13803
mp 13731 13745 13804
intro 13805
mp 13734 13735 13806
intro 13807
intro 13808
mp 121 1858 1858
intro 13810
intro 13811
mp 359 1858 13812
intro 13813
dne 13814
mp 121 13809 13815
intro 13816
mp 357 1858 1858
intro 13818
intro 13819
mp 359 1858 13820
intro 13821
dne 13822
mp 357 13817 13823
intro 13824
mp 360 1858 1858
intro 13826
intro 13827
mp 362 1858 13828
intro 13829
dne 13830
mp 360 13825 13831
intro 13832
mp 362 1858 7061
intro 13834
dne 13835
mp 315 13833 13836
intro 13837
mp 363 13838 1858
mp 13711 1858 13839
intro 13840
gen 13841
mp 365 1858 13842
intro 13843
dne 13844
intro 13845
gen 13846
mp 13639 13695 13847
gen 13848
mp 368 13622 13849
intro 13850
+ 9177 1
= 13852 69
imp 13853 89
all 13854
imp 13855 89
= 25 9177
imp 13857 89
all 13858
imp 13859 89
= 113 10020
imp 13861 89
all 13862
imp 13863 89
+ 10020 1
= 13865 5
imp 13866 89
all 13867
imp 13868 89
imp 13869 121
imp 13864 13870
spec 8651 9174 8652
spec 13871 59 13872
= 5 9174
spec 8490 9174 8491
= 1 9177
refl 9174
law 13877
subst 13876 9174 5 9200 13878
mp 13874 13875 13879
mp 13860 13873 13880
= 13865 148
imp 13882 89
all 13883
imp 13884 89
imp 315 13885
imp 10850 13886
= 147 10031
imp 13888 89
all 13889
imp 13890 89
imp 108 13891
imp 8701 13892
all 13893
= 1717 112
imp 13895 89
all 13896
imp 13897 89
+ 2805 1
= 13899 148
imp 13900 89
all 13901
imp 13902 89
imp 108 13903
imp 13898 13904
all 13905
all 13906
spec 157 5 1858
spec 13907 5 13908
spec 13894 51 13909
spec 13887 1 13910
mp 7096 13911 7098
mp 315 13912 1858
mp 13856 13881 13913
intro 13914
gen 13915
gen 13916
mp 346 13851 13917
intro 13918
+ 11762 1
= 13920 11760
imp 13921 89
all 13922
imp 13923 89
= 9898 18
imp 13925 89
all 13926
imp 13927 89
imp 13928 8648
all 13929
spec 166 5 1858
spec 13930 1 13931
spec 164 51 13932
= 169 11760
imp 13934 89
all 13935
imp 13936 89
= 13920 168
imp 13938 89
all 13939
imp 13940 89
+ 10182 1
= 13942 369
imp 13943 89
all 13944
imp 13945 89
= 13942 5
imp 13947 89
all 13948
imp 13949 89
imp 2327 13950
imp 13946 13951
+ 9354 1
= 13953 17
imp 13954 89
all 13955
imp 13956 89
= 13953 5
imp 13958 89
all 13959
imp 13960 89
imp 108 13961
imp 13957 13962
all 13963
spec 125 11760 1858
spec 13964 6 13965
spec 13952 11792 13966
= 11760 6
imp 11764 13950
spec 110 11760 1858
spec 13969 6 13970
subst 13571 6 9342 11781 13573
subst 11764 9342 6 13972 11761
mp 13968 13971 13973
mp 13941 13967 13974
= 7 11760
imp 13976 89
all 13977
imp 13978 89
= 736 168
imp 13980 89
all 13981
imp 13982 89
imp 186 2327
imp 13983 13984
spec 2340 193 2341
spec 13985 11792 13986
mp 173 13987 1858
= 193 11792
imp 11791 186
spec 110 193 1858
spec 13990 11792 13991
subst 11795 11792 302 11794 11809
subst 11791 302 11792 13993 11811
mp 13989 13992 13994
mp 13979 13988 13995
mp 13937 13975 13996
mp 13924 13933 13997
intro 13998
gen 13999
gen 14000
mp 339 13919 14001
intro 14002
= 2448 419
imp 14004 89
all 14005
imp 14006 89
* 112 64
= 14008 69
spec 14005 64 1858
* 127 2800
= 14011 1
* 324 5
* 10031 17
= 14014 11163
refl 14013
law 14016
subst 14015 324 17 1858 14017
= 1 14014
spec 10538 1 10539
spec 10066 5 14020
subst 14019 14013 14008 14021 14017
subst 14012 14013 69 14018 14022
mp 14009 14010 14023
intro 14024
mp 14007 1858 14025
intro 14026
gen 14027
mp 327 1858 14028
intro 14029
dne 14030
intro 14031
gen 14032
gen 14033
gen 14034
mp 336 14003 14035
intro 14036
+ 11325 1
= 14038 69
imp 14039 89
all 14040
imp 14041 89
= 302 11325
imp 14043 89
all 14044
imp 14045 89
= 14038 5
imp 14047 89
all 14048
imp 14049 89
imp 14050 315
imp 14046 14051
spec 13676 11325 13677
spec 14052 59 14053
= 51 11325
= 51 1
imp 14056 315
spec 110 51 1858
spec 14057 11325 14058
= 1 11325
refl 11325
law 14061
subst 14060 11325 51 11340 14062
mp 14055 14059 14063
mp 14046 14054 14064
= 14038 148
imp 14066 89
all 14067
imp 14068 89
imp 315 14069
imp 564 14070
= 8712 10031
imp 14072 89
all 14073
imp 14074 89
imp 108 14075
imp 430 14076
all 14077
spec 8727 5 8728
spec 14078 51 14079
spec 14071 1 14080
mp 311 14081 1858
mp 315 14082 1858
mp 14042 14065 14083
intro 14084
intro 14085
gen 14086
gen 14087
mp 323 14037 14088
intro 14089
imp 97 306
spec 175 0 1858
spec 14091 1 14092
mp 97 14093 10810
gen 14094
mp 307 14090 14095
intro 14096
= 51 240
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 238 14102
imp 14103 89
= 51 259
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 257 14109
imp 14110 89
= 51 278
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 276 14116
imp 14117 89
imp 14111 14118
imp 251 14119
all 14120
all 14121
imp 14104 89
imp 14122 14123
imp 14124 89
imp 14125 89
imp 14104 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
spec 299 51 1858
s 11325
= 232 14133
imp 14134 89
all 14135
imp 14136 89
* 1 14133
+ 14138 51
= 51 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14137 14144
imp 14145 89
* 168 51
s 14147
= 7 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 5
= 51 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
* 270 51
s 14162
= 269 14163
imp 14164 89
all 14165
imp 14166 89
* 1 14163
+ 14168 267
= 51 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14167 14174
imp 14175 89
imp 14161 14176
imp 251 14177
all 14178
all 14179
imp 14146 89
imp 14180 14181
imp 14182 89
imp 14183 89
imp 14146 14184
imp 14185 89
spec 14129 51 1858
+ 231 0
= 14188 14133
spec 14135 0 1858
= 14188 1
+ 51 51
= 1 14133
= 14133 1
= 1 14192
= 14192 1
+ 51 0
s 14197
= 14198 193
add0 51
law 14200
refl 14198
law 14202
subst 14199 14197 51 14201 14203
addS 51 0
law 14205
subst 14196 14198 231 14204 14206
refl 14192
law 14208
subst 14195 14192 231 14207 14209
= 14133 193
refl 14133
law 14212
subst 14211 11325 51 11340 14213
subst 14194 231 14192 14210 14214
subst 14193 14133 14192 14215 14213
+ 14192 0
add0 14192
law 14218
= 14188 11797
refl 14188
law 14221
subst 14220 231 14192 14210 14222
subst 14191 14217 14192 14219 14223
subst 14191 14192 14133 14216 14224
mp 14189 14190 14225
intro 14226
mp 14137 1858 14227
* 0 14133
+ 14229 51
= 51 14230
spec 14141 0 1858
= 1 14230
= 14230 1
+ 0 51
spec 3 51 1858
= 14230 11792
= 14229 1
* 0 14192
spec 49 14192 1858
= 14229 48
refl 14229
law 14242
subst 14241 14133 14192 14215 14243
subst 14238 14239 0 14240 14244
refl 14230
law 14246
subst 14237 14229 0 14245 14247
subst 14234 14235 51 14236 14248
subst 14233 14230 51 14249 14247
mp 14231 14232 14250
intro 14251
mp 14143 14228 14252
intro 14253
mp 14146 1858 14254
mp 14180 1858 7155
mp 14146 14256 14254
intro 14257
mp 14183 14255 14258
intro 14259
mp 14186 14187 14260
intro 14261
mp 14131 14132 14262
intro 14263
mp 301 14097 14264
intro 14265
imp 117 89
= 221 220
* 112 193
= 220 14269
= 17 112
imp 14270 14271
imp 1311 14272
= 14269 221
= 112 5
imp 14274 14275
imp 8648 14276
all 14277
spec 226 5 1858
spec 14278 17 14279
spec 14273 1 14280
imp 13703 434
spec 206 17 1858
spec 14282 5 14283
mp 14267 14284 1858
mp 446 14281 14285
* 112 6
= 1 14287
refl 220
law 14289
subst 14288 220 221 1858 14290
mp 14268 14286 14291
subst 2362 5 17 14292 2446
mp 37 1858 14293
intro 14294
= 14269 220
imp 14296 2698
imp 132 14297
* 127 193
= 14299 221
= 127 5
imp 14300 14301
imp 6887 14302
all 14303
spec 226 17 1858
spec 14304 5 14305
spec 14298 1 14306
mp 117 14307 1858
mp 222 14308 1858
mp 37 1858 14309
intro 14310
mp 14267 14295 14311
intro 14312
dne 14313
intro 14314
gen 14315
gen 14316
gen 14317
mp 230 14266 14318
intro 14319
= 12991 0
= 127 128
= 1 9360
refl 10186
law 14324
subst 14323 10186 112 10190 14325
subst 14322 0 1 13309 14326
subst 2791 113 17 1858 14327
intro 14328
= 13567 0
= 9849 0
imp 14331 191
spec 218 64 1858
spec 14332 1 14333
+ 2800 5
= 14335 1
= 1 13712
mulS 1 5
law 14338
refl 12991
law 14340
subst 14337 12991 13567 14339 14341
subst 14336 12991 0 1858 14342
mp 14330 14334 14343
mp 191 14329 14344
intro 14345
+ 14287 12991
+ 14287 0
= 14347 14348
+ 1 13712
= 14350 11797
= 13712 0
imp 14351 14352
+ 1 13717
= 14354 13
= 13717 5
imp 14355 14356
all 14357
spec 46 12991 1858
spec 14358 0 14359
spec 14353 14287 14360
* 127 168
+ 14362 13712
= 14363 1
* 113 6
* 6702 168
= 14366 1
* 17 6
* 112 168
= 14369 1
+ 14362 0
= 1 14371
add0 14287
law 14373
refl 14348
law 14375
subst 14372 14348 14287 14374 14376
= 1 14362
refl 14287
law 14379
subst 14378 14287 14368 1858 14380
subst 14370 14287 14348 14377 14381
* 1 168
= 14366 14383
refl 14365
law 14385
subst 14384 113 17 1858 14386
subst 14367 14368 14348 14382 14387
+ 9808 112
+ 64 14389
+ 1 14390
= 1 14366
* 6897 9342
+ 5 127
* 14394 11744
= 14395 1
+ 1 64
+ 14397 14389
+ 12024 1
+ 5 9849
= 14399 14400
spec 22 64 9123
spec 14401 14389 14402
* 1 9342
* 112 9342
+ 14404 14405
* 5 11744
* 127 11744
+ 14407 14408
= 14409 1
+ 14397 14405
+ 12024 14408
= 14412 14399
= 14408 1
+ 112 9808
spec 9579 9808 9580
+ 10020 148
* 127 51
+ 14418 146
= 14419 1
+ 112 148
+ 127 146
= 14422 128
refl 14421
law 14424
subst 14423 148 9808 10563 14425
= 14419 12334
spec 53 112 1858
refl 14417
law 14429
subst 14427 10020 112 14428 14430
subst 14420 14421 14415 14426 14431
* 127 302
+ 14418 2448
= 14433 14434
spec 12102 51 12103
spec 14435 5 14436
subst 14414 14417 14415 14432 14437
subst 14414 14415 14389 14416 14438
refl 14411
law 14440
subst 14413 14405 14389 14439 14441
+ 1 14408
= 14409 14443
= 14407 1
+ 52 64
+ 9174 2800
+ 1 2800
= 14447 14448
refl 14446
law 14450
subst 14449 52 1 9236 14451
spec 9243 5 9244
subst 14445 14446 14397 14452 14453
refl 14406
law 14455
subst 14444 14404 14397 14454 14456
subst 14410 14411 14398 14442 14457
* 14394 1
+ 59 2448
= 14459 14460
spec 79 112 9254
spec 14461 9342 14462
subst 14396 14406 14398 14458 14463
subst 14396 14398 14391 14403 14464
* 6897 6
* 14394 168
= 14467 14459
refl 14466
law 14469
subst 14468 6 9342 11781 14470
spec 9579 1 9580
subst 14384 113 6897 14472 14386
subst 14367 14466 14393 14471 14473
subst 14367 14393 14391 14465 14474
subst 14392 14365 14391 14475 14386
+ 14389 14397
+ 9831 127
+ 14478 12024
= 14479 1
+ 64 112
+ 1 14481
+ 9808 14482
+ 2800 127
+ 5 14484
+ 9831 14485
= 14486 1
+ 9808 14481
+ 1 14488
+ 9831 14484
+ 5 14490
= 14491 8
+ 9831 9849
+ 2800 11195
= 14493 14494
spec 12226 64 12227
spec 14495 112 14496
refl 14489
law 14498
subst 14492 14488 14390 14497 14499
spec 12226 1 12227
spec 11197 14481 14501
subst 14487 14489 14391 14500 14502
+ 112 14397
+ 9808 14504
+ 127 12024
+ 9831 14506
= 14507 11195
= 14506 1
+ 112 64
+ 1 14510
+ 127 2800
+ 5 14512
= 14513 8
spec 9579 64 9580
refl 14511
law 14516
subst 14514 14510 14481 14515 14517
spec 9601 64 9602
subst 14509 14511 14482 14518 14519
refl 14505
law 14521
subst 14508 14504 14482 14520 14522
+ 14478 1
+ 9831 128
= 14524 14525
+ 9946 5
+ 14527 1
= 14528 12222
all 14529
spec 23 9808 1858
spec 14530 112 14531
spec 14526 14397 14532
subst 14480 14505 14483 14523 14533
subst 14480 14483 14391 14503 14534
+ 14389 12991
+ 14478 13712
= 14537 14524
= 13712 1
= 13712 59
subst 14540 6 9342 11781 14341
subst 14539 14404 14397 14454 14541
refl 14536
law 14543
subst 14538 12991 14397 14542 14544
= 14363 14350
= 14362 1
= 14362 2448
subst 14548 6 9342 11781 14380
subst 14547 14405 14389 14439 14549
refl 14347
law 14551
subst 14546 14287 14389 14550 14552
subst 14364 14536 14477 14545 14553
subst 14364 14477 14391 14535 14554
subst 14364 14391 14365 14476 14555
subst 14364 14365 14348 14388 14556
mp 14349 14361 14557
mp 14321 14346 14558
mp 2698 1858 14559
intro 14560
gen 14561
mp 116 1858 14562
intro 14563
dne 14564
intro 14565
intro 14566
gen 14567
gen 14568
gen 14569
mp 227 14320 14570
intro 14571
+ 5 193
= 14573 0
= 193 0
imp 14574 14575
imp 217 14576
all 14577
= 11797 0
imp 14579 1599
ind 217
mp 14580 14581 2317
= 9 0
nz 8
law 14584
s 18
= 14586 1
+ 17 6
= 1 14588
addS 5 1
law 14590
refl 14573
law 14592
subst 14589 14573 9 14591 14593
subst 14587 14573 0 1858 14594
mp 14583 14585 14595
intro 14596
dne 14597
intro 14598
intro 14599
gen 14600
mp 14578 14582 14601
gen 14602
mp 219 14572 14603
intro 14604
spec 6022 1 6023
mp 108 14606 1858
mp 187 14607 1858
mp 186 2343 14608
mp 204 14609 1858
mp 2322 2323 14610
intro 14611
dne 14612
intro 14613
intro 14614
gen 14615
gen 14616
mp 215 14605 14617
intro 14618
mp 192 13306 1858
spec 1303 1 1858
+ 632 5
= 14622 1
= 1 133
refl 135
law 14625
subst 14624 135 17 1858 14626
subst 4736 17 135 14627 4744
= 14622 128
+ 51 6897
+ 112 193
+ 127 6
= 1 14632
= 14632 1
+ 112 302
+ 127 9342
= 14636 1
+ 51 113
+ 51 6702
= 14639 302
refl 14638
law 14641
subst 14640 113 6897 14472 14642
+ 127 302
+ 51 128
= 14644 14645
spec 9591 51 9592
spec 14646 1 14647
subst 14637 14638 14630 14643 14648
= 14632 128
refl 14631
law 14651
subst 14650 193 302 11811 14652
subst 14634 14635 14630 14649 14653
subst 14633 14631 14630 14654 14652
+ 9975 1
+ 9323 5
= 14657 1
+ 9323 1
= 14659 14645
spec 11210 112 11211
spec 14660 1 14661
subst 14658 14638 14630 14643 14662
= 14622 13
refl 736
law 14665
subst 14664 369 9975 10200 14666
subst 14623 14656 14630 14663 14667
subst 14623 14630 14631 14655 14668
subst 14629 193 5 12545 14669
subst 14623 135 17 14628 14670
mp 1264 14621 14671
intro 14672
mp 1305 1858 14673
intro 14674
gen 14675
mp 196 14620 14676
intro 14677
dne 14678
mp 1267 1858 14679
intro 14680
= 112 113
= 1 10186
refl 11767
law 14684
subst 14683 11767 17 12172 14685
subst 14682 0 1 13309 14686
subst 5289 25 5 1858 14687
mp 37 1858 14688
intro 14689
dne 14690
mp 1267 1858 14691
intro 14692
mp 192 14681 14693
intro 14694
dne 14695
mp 1267 1858 14696
intro 14697
gen 14698
mp 107 1858 14699
intro 14700
dne 14701
intro 14702
intro 14703
gen 14704
gen 14705
mp 211 14619 14706
intro 14707
= 8 168
imp 14709 89
all 14710
imp 14711 89
imp 1015 14712
all 14713
imp 206 14714
all 14715
imp 97 89
imp 14717 13642
all 14718
ind 206
mp 97 1858 10810
intro 14721
dne 14722
intro 14723
gen 14724
mp 14719 14720 14725
= 25 369
imp 14727 89
all 14728
imp 14729 89
spec 175 1 1858
spec 174 17 14731
spec 14282 1 1858
= 633 6
imp 14734 89
all 14735
imp 14736 89
imp 706 14737
spec 175 17 1858
spec 14738 1 14739
mp 121 14740 1858
subst 2337 193 5 12545 14741
mp 1267 1858 14742
intro 14743
mp 358 14733 14744
mp 350 14732 14745
subst 13699 193 5 12545 14746
mp 14730 1858 14747
intro 14748
gen 14749
mp 196 14620 14750
intro 14751
dne 14752
mp 14712 1858 14753
intro 14754
spec 97 6 1858
subst 13626 0 1 13309 14756
mp 14712 1858 14757
intro 14758
mp 192 14755 14759
intro 14760
dne 14761
intro 14762
gen 14763
intro 14764
gen 14765
mp 14716 14726 14766
mp 207 14708 14767
intro 14768
imp 14575 89
= 6 193
imp 14771 89
all 14772
imp 14773 89
imp 14770 14774
imp 198 14775
all 14776
imp 1599 89
= 0 193
imp 14779 89
all 14780
imp 14781 89
imp 14778 14782
ind 198
mp 1599 1858 2316
intro 14785
dne 14786
intro 14787
mp 14783 14784 14788
= 193 193
spec 14772 1 1858
refl 193
law 14792
mp 14790 14791 14793
intro 14794
intro 14795
intro 14796
gen 14797
mp 14777 14789 14798
mp 199 14769 14799
intro 14800
spec 110 1 1858
spec 109 5 14802
subst 2362 5 1 1858 2446
mp 2450 14803 14804
mp 204 2344 14805
mp 2322 2323 14806
intro 14807
intro 14808
gen 14809
gen 14810
mp 190 14801 14811
intro 14812
nz 1
law 14814
= 14573 11765
+ 1 6
= 14817 11797
= 6 0
imp 14818 14819
+ 1 168
= 14821 13
= 168 5
imp 14822 14823
all 14824
spec 46 193 1858
spec 14825 0 14826
spec 14820 5 14827
= 14588 1
= 1 11767
refl 11765
law 14831
subst 14830 11765 5 11771 14832
subst 11743 5 11765 14833 1858
+ 17 9342
= 14835 1
+ 17 302
= 14837 11753
spec 9432 51 9433
spec 14838 1 14839
subst 14836 10664 11740 11751 14840
= 14588 25
subst 14842 193 302 11811 14593
subst 14829 10663 11740 14841 14843
subst 14829 11740 7 11786 14844
subst 14829 7 11765 14834 14845
mp 14816 14828 14846
mp 14575 14815 14847
mp 89 1858 14848
intro 14849
gen 14850
mp 179 1858 14851
intro 14852
dne 14853
intro 14854
gen 14855
mp 182 14813 14856
intro 14857
spec 13981 1 1858
+ 369 5
= 14860 193
= 1 135
refl 25
law 14863
subst 14862 25 5 1858 14864
subst 2362 5 25 14865 2446
= 14860 1
+ 51 42
s 25
s 135
= 1 14870
= 14870 1
+ 42 51
+ 5 112
+ 14874 51
= 14875 1
+ 1 11744
spec 10665 17 10667
+ 1 11762
+ 5 10182
= 14880 8
refl 14879
law 14882
subst 14881 11762 11744 12167 14883
+ 14874 1
= 14885 9430
spec 22 17 9123
spec 14886 51 14887
subst 14876 14879 14877 14884 14888
subst 14876 14877 14868 14878 14889
s 42
= 1 14875
+ 42 0
s 14893
+ 14874 0
s 14895
= 14896 193
add0 42
law 14898
refl 14894
law 14900
subst 14897 14893 42 14899 14901
addS 42 0
law 14903
subst 14876 14894 14891 14902 14904
refl 14873
law 14906
subst 14892 14873 14891 14905 14907
= 14870 193
spec 6898 1 6899
refl 14869
law 14911
subst 14909 25 42 14910 14912
subst 14872 14891 14873 14908 14913
subst 14872 14873 14868 14890 14914
subst 14871 14869 14868 14915 14912
+ 9975 5
= 14917 1
+ 51 135
= 14919 302
refl 11753
law 14921
subst 14920 25 42 14910 14922
= 14656 14638
spec 11210 17 11211
spec 14924 1 14925
subst 14918 11753 14868 14923 14926
= 14860 13
refl 169
law 14929
subst 14928 168 11744 12182 14930
subst 14867 11752 14868 14927 14931
subst 14867 14868 14869 14916 14932
subst 14861 25 5 14866 14933
mp 170 14859 14934
intro 14935
mp 13983 1858 14936
intro 14937
gen 14938
mp 107 1858 14939
intro 14940
dne 14941
intro 14942
gen 14943
gen 14944
mp 176 14858 14945
intro 14946
spec 130 1 1858
+ 113 5
= 14949 18
= 9898 113
= 6702 112
imp 14951 14952
= 6576 8
= 6575 5
imp 14954 14955
all 14956
spec 40 113 1858
spec 14957 17 14958
spec 14953 5 14959
+ 6702 17
= 14961 1
+ 1 14874
+ 133 5
= 1 14964
= 14964 1
+ 17 127
+ 14967 5
= 14968 1
+ 5 6897
spec 32 112 9448
+ 17 6702
= 14972 25
refl 9430
law 14974
subst 14973 113 6897 14472 14975
+ 14967 1
+ 17 128
= 14977 14978
spec 9081 112 9082
spec 14979 1 14980
subst 14969 9430 14970 14976 14981
subst 14969 14970 14963 14971 14982
= 14964 13
spec 9579 5 9580
refl 159
law 14986
subst 14984 135 14874 14985 14987
subst 14966 14885 14963 14983 14988
subst 14965 159 14963 14989 14987
+ 6897 5
+ 14394 17
= 14992 1
+ 1 135
+ 5 133
= 14995 8
refl 14994
law 14997
subst 14996 135 14874 14985 14998
+ 14394 1
= 15000 9600
spec 22 112 9123
spec 15001 5 15002
subst 14993 14994 14963 14999 15003
= 14961 42
refl 14949
law 15006
subst 15005 113 6897 14472 15007
subst 14962 14991 14963 15004 15008
subst 14962 14963 159 14990 15009
subst 14962 159 18 1858 15010
mp 14950 14960 15011
mp 114 14948 15012
intro 15013
mp 132 1858 15014
intro 15015
gen 15016
mp 162 1858 15017
intro 15018
dne 15019
intro 15020
gen 15021
gen 15022
gen 15023
mp 167 14947 15024
intro 15025
* 435 112
+ 15027 1
= 15028 146
imp 15029 89
all 15030
imp 15031 89
* 583 127
+ 15033 1
= 15034 15027
imp 15035 89
all 15036
imp 15037 89
+ 9808 2448
+ 15027 15039
= 15040 146
spec 15036 15039 1858
+ 9831 64
+ 15033 15043
= 15044 2834
= 1 8972
refl 546
law 15047
subst 15046 546 127 1858 15048
subst 4138 127 546 15049 4301
* 8972 5
+ 9831 15051
+ 15033 15052
* 8972 1
= 15053 15054
= 1 6702
refl 113
law 15057
subst 15056 113 17 1858 15058
subst 4736 17 113 15059 4744
= 15053 1
+ 9808 9946
+ 4070 15062
+ 64 15063
* 546 113
* 8972 6702
= 1 15066
= 15066 1
+ 5 435
* 15069 6897
+ 17 583
* 15071 14394
= 15072 1
+ 64 9808
+ 4070 9946
+ 15074 15075
+ 2800 9831
* 127 583
+ 3791 15078
+ 15077 15079
= 15080 1
+ 9808 15075
+ 64 15082
+ 9831 15079
+ 2800 15084
= 15085 9849
+ 9831 9051
+ 3791 11195
= 15087 15088
spec 12226 4070 12227
spec 15089 9946 15090
refl 15083
law 15092
subst 15086 15082 15063 15091 15093
+ 15077 1
= 15095 14494
spec 9966 9808 9967
spec 15096 15075 15097
subst 15081 15083 15064 15094 15098
* 5 6897
* 435 6897
+ 15100 15101
* 17 14394
* 583 14394
+ 15103 15104
= 15105 1
+ 15074 15101
+ 15077 15104
= 15108 15095
= 15104 1
+ 9339 15027
+ 3799 15033
= 15112 1
+ 4070 15027
+ 3791 15033
= 15115 9051
spec 2811 112 2812
refl 15114
law 15118
subst 15116 15027 9946 15117 15119
+ 1 15033
= 15112 15121
refl 15111
law 15123
subst 15122 9339 4070 9664 15124
subst 15113 15114 15075 15120 15125
* 583 8
+ 3799 2783
= 15127 15128
* 590 8
+ 2844 2782
= 15130 15131
all 15132
spec 74 435 1858
spec 15133 1 15134
spec 15129 112 15135
subst 15110 15111 15075 15126 15136
refl 15107
law 15138
subst 15109 15101 15075 15137 15139
+ 1 15104
= 15105 15141
= 15103 1
+ 59 9808
+ 69 9831
= 15145 12046
refl 15144
law 15147
subst 15146 59 64 11255 15148
spec 9191 1 9192
spec 72 112 15150
subst 15143 15144 15074 15149 15151
refl 15102
law 15153
subst 15142 15100 15074 15152 15154
subst 15106 15107 15076 15140 15155
* 15071 1
+ 70 2783
= 15157 15158
* 135 1
+ 324 59
= 15160 15161
all 15162
spec 80 5 1858
spec 15163 435 15164
spec 15159 6897 15165
subst 15073 15102 15076 15156 15166
subst 15073 15076 15064 15099 15167
* 15069 113
* 15071 6702
= 15170 15157
refl 15169
law 15172
subst 15171 113 6897 14472 15173
* 1 6702
= 15066 15175
spec 9285 5 9286
refl 15065
law 15178
subst 15176 546 15069 15177 15179
subst 15068 15169 15070 15174 15180
subst 15068 15070 15064 15168 15181
subst 15067 15065 15064 15182 15179
+ 4070 9808
+ 64 15184
+ 9946 15185
+ 3791 9831
+ 2800 15187
+ 15078 15188
= 15189 1
+ 9946 15184
+ 64 15191
+ 15078 15187
+ 2800 15193
= 15194 9849
= 15193 1
+ 9946 9808
+ 4070 15197
+ 15078 9831
+ 3791 15199
= 15200 9051
+ 15078 1
+ 1 15078
= 15202 15203
spec 15 9946 1858
spec 15204 9808 15205
refl 15198
law 15207
subst 15201 15197 15062 15206 15208
+ 15078 9051
+ 3791 15202
= 15210 15211
* 435 590
+ 15213 8
+ 15213 1
+ 5 15215
= 15214 15216
all 15217
spec 34 9946 1858
spec 15218 4070 15219
spec 15212 9808 15220
subst 15196 15198 15063 15209 15221
refl 15192
law 15223
subst 15195 15191 15063 15222 15224
+ 15078 9849
+ 2800 15202
= 15226 15227
spec 15218 64 15219
spec 15228 15184 15229
subst 15190 15192 15064 15225 15230
* 546 1
+ 9808 15232
+ 9946 15233
+ 15078 15052
= 15235 15202
= 15052 1
+ 64 4070
+ 9808 15238
+ 2800 3791
+ 9831 15240
= 15241 1
+ 9808 4070
+ 64 15243
+ 9831 3791
+ 2800 15245
= 15246 9849
spec 12047 4070 12048
refl 15244
law 15249
subst 15247 15243 15184 15248 15250
spec 14495 4070 14496
subst 15242 15244 15185 15251 15252
= 15052 11195
= 15051 1
* 15069 1
* 15071 5
= 15257 1
+ 59 9339
+ 69 3799
= 15260 1
+ 64 9339
+ 2800 3799
= 15263 9849
refl 15262
law 15265
subst 15264 9339 4070 9664 15266
= 15260 9668
refl 15259
law 15269
subst 15268 59 64 11255 15270
subst 15261 15262 15238 15267 15271
spec 15159 1 15165
subst 15258 15259 15238 15272 15273
= 15051 64
refl 15232
law 15276
subst 15275 546 15069 15177 15277
subst 15255 15256 15238 15274 15278
refl 15233
law 15280
subst 15254 15232 15238 15279 15281
subst 15237 15239 15185 15253 15282
refl 15234
law 15284
subst 15236 15233 15185 15283 15285
+ 1 15052
= 15053 15287
+ 15027 15233
refl 15289
law 15290
subst 15288 15027 9946 15117 15291
subst 15061 15234 15186 15286 15292
subst 15061 15186 15064 15231 15293
subst 15061 15064 15065 15183 15294
subst 15055 113 17 15060 15295
subst 15045 546 127 15050 15296
mp 15041 15042 15297
intro 15298
mp 15038 1858 15299
intro 15300
gen 15301
mp 116 1858 15302
intro 15303
dne 15304
mp 15032 1858 15305
intro 15306
gen 15307
mp 131 1858 15308
intro 15309
dne 15310
intro 15311
intro 15312
gen 15313
gen 15314
gen 15315
gen 15316
mp 158 15026 15317
intro 15318
+ 1177 1
= 15320 133
imp 15321 89
all 15322
imp 15323 89
+ 583 127
+ 15325 1
= 15326 1177
imp 15327 89
all 15328
imp 15329 89
+ 1177 8
= 15331 133
spec 15328 8 1858
+ 15325 18
= 15334 6897
+ 8972 1
= 15334 15336
= 15334 1
+ 112 435
+ 5 15339
+ 1 15340
+ 546 113
+ 8972 6702
= 1 15343
= 15343 1
+ 15069 6897
+ 15071 14394
= 15347 1
+ 1 15339
+ 5 15349
spec 32 15339 9448
+ 435 6897
+ 5 15352
+ 583 14394
+ 17 15354
= 15355 25
= 15354 1
+ 1 1177
+ 5 15325
= 15359 8
spec 9285 112 9286
refl 15358
law 15362
subst 15360 1177 15339 15361 15363
+ 583 8
+ 5 1030
= 15365 15366
+ 590 8
+ 5 1921
= 15368 15369
all 15370
spec 34 435 1858
spec 15371 1 15372
spec 15367 112 15373
subst 15357 15358 15349 15364 15374
refl 15353
law 15376
subst 15356 15352 15349 15375 15377
+ 15071 1
+ 17 1030
= 15379 15380
spec 9081 435 9082
spec 15381 6897 15382
subst 15348 15353 15350 15378 15383
subst 15348 15350 15341 15351 15384
+ 15069 113
+ 15071 6702
= 15387 15379
refl 15386
law 15389
subst 15388 113 6897 14472 15390
+ 1 6702
= 15343 15392
refl 15342
law 15394
subst 15393 546 15069 15177 15395
subst 15345 15386 15346 15391 15396
subst 15345 15346 15341 15385 15397
subst 15344 15342 15341 15398 15395
+ 15339 13
+ 127 583
+ 15401 9132
= 15402 1
+ 1 15069
+ 112 15404
+ 5 15071
+ 127 15406
= 15407 1
+ 112 15069
+ 1 15409
+ 127 15071
+ 5 15411
= 15412 8
+ 127 25
= 15414 14978
spec 9591 5 9592
spec 15415 435 15416
refl 15410
law 15418
subst 15413 15409 15340 15417 15419
spec 9601 15069 9602
subst 15408 15410 15341 15420 15421
+ 435 13
+ 112 15423
+ 583 9132
+ 127 15425
= 15426 128
= 15425 1
+ 1 546
+ 5 8972
= 15430 8
refl 15429
law 15432
subst 15431 546 15069 15177 15433
spec 15367 5 15373
subst 15428 15429 15404 15434 15435
refl 15424
law 15437
subst 15427 15423 15404 15436 15438
+ 15401 1
+ 127 1030
= 15440 15441
+ 546 1
= 15443 9588
all 15444
spec 23 112 1858
spec 15445 435 15446
spec 15442 13 15447
subst 15403 15424 15405 15439 15448
subst 15403 15405 15341 15422 15449
+ 15339 8
+ 15401 18
= 15452 15440
refl 15451
law 15454
subst 15453 8 13 9390 15455
+ 1 18
= 15334 15457
refl 15331
law 15459
subst 15458 1177 15339 15361 15460
subst 15338 15451 15400 15456 15461
subst 15338 15400 15341 15450 15462
subst 15338 15341 15342 15399 15463
subst 15337 113 17 15060 15464
subst 15335 546 127 15050 15465
mp 15332 15333 15466
intro 15467
mp 15330 1858 15468
intro 15469
gen 15470
mp 116 1858 15471
intro 15472
dne 15473
mp 15324 1858 15474
intro 15475
gen 15476
mp 131 1858 15477
intro 15478
dne 15479
intro 15480
intro 15481
gen 15482
gen 15483
gen 15484
gen 15485
mp 145 15319 15486
intro 15487
= 9599 17
spec 13896 8 1858
+ 435 18
= 15491 1
= 15491 13
= 1 6575
subst 15494 6702 112 1858 6709
refl 112
law 15496
subst 10997 112 6702 15495 15497
+ 1 14394
+ 6575 5
= 1 15500
= 15500 1
+ 6894 5
= 15503 1
+ 5 4276
spec 32 127 9448
+ 17 546
= 15507 25
spec 9355 1 9356
refl 9600
law 15510
subst 15508 128 4276 15509 15511
+ 6894 1
+ 17 1717
= 15513 15514
spec 9081 127 9082
spec 15515 1 15516
subst 15504 9600 15505 15512 15517
subst 15504 15505 15499 15506 15518
= 15500 13
spec 9355 5 9356
refl 9898
law 15522
subst 15520 6702 14394 15521 15523
subst 15502 15000 15499 15519 15524
subst 15501 9898 15499 15525 15523
+ 127 13
+ 435 9132
= 15528 1
+ 5 6575
= 15530 8
refl 15392
law 15532
subst 15531 6702 14394 15521 15533
all 15367
spec 34 127 1858
spec 15535 1 15536
spec 9590 5 15537
subst 15529 15392 15499 15534 15538
= 15491 1717
refl 9599
law 15541
subst 15540 8 13 9390 15542
subst 15492 15527 15499 15539 15543
subst 15492 15499 9898 15526 15544
subst 15493 6702 112 15498 15545
subst 15492 113 17 15060 15546
mp 15489 15490 15547
intro 15548
mp 13898 1858 15549
intro 15550
gen 15551
mp 116 1858 15552
intro 15553
dne 15554
mp 8648 1858 15555
intro 15556
gen 15557
mp 116 1858 15558
intro 15559
dne 15560
intro 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 126 15488 15566
intro 15567
= 11765 1
spec 106 0 1858
= 11767 1
subst 15571 5 1 1858 11771
mp 15569 15570 15572
intro 15573
intro 15574
gen 15575
gen 15576
mp 111 15568 15577
intro 15578
= 11792 193
spec 100 51 1858
= 1 6
subst 15582 193 302 11811 14793
subst 11796 302 193 15583 11794
mp 15580 15581 15584
intro 15585
gen 15586
mp 103 15579 15587
intro 15588
spec 95 1 1858
spec 3 1 1858
mp 3 15590 15591
intro 15592
gen 15593
mp 98 15589 15594
intro 15595
= 11797 1
spec 90 0 1858
mp 15597 15598 11801
intro 15599
gen 15600
mp 93 15596 15601
intro 15602
* 69 193
* 17 221
= 15604 15605
imp 84 15606
all 15607
* 5 1874
= 1661 15609
ind 84
* 69 0
= 15612 1
* 5 0
* 17 0
= 15615 70
= 1 15614
refl 1874
law 15618
subst 15617 1874 0 1876 15619
refl 15614
law 15621
subst 15616 0 1874 15620 15622
= 1 15615
mul0 5
law 15625
subst 15624 15614 0 15626 15622
subst 2711 15614 15609 15623 15627
mul0 59
law 15629
subst 15613 0 15609 15628 15630
mp 15610 15611 15631
* 419 6
= 15633 1
+ 82 69
* 419 5
+ 15636 419
= 15637 1
+ 83 69
+ 12468 419
= 15640 1
+ 59 5
* 17 15642
+ 69 17
* 112 15644
= 15645 324
= 1 14368
mulS 5 1
law 15648
refl 221
law 15650
subst 15647 221 15642 15649 15651
refl 15643
law 15653
subst 15646 15642 221 15652 15654
= 1 15645
+ 69 1
* 112 15657
+ 12468 324
= 15658 15659
spec 10034 59 10035
spec 15660 5 15661
subst 15656 15643 15639 15662 15654
subst 15641 15643 15605 15655 15663
= 15637 11549
refl 15635
law 15666
subst 15665 82 83 1858 15667
subst 15638 15639 15605 15664 15668
mulS 69 1
law 15670
subst 15634 15635 15605 15669 15671
intro 15672
gen 15673
mp 15608 15632 15674
gen 15675
gen 15676
mp 87 15603 15677
intro 15678
+ 112 17
* 15680 5
= 15681 1
* 1 18
* 5 15680
= 15684 1
+ 11163 64
+ 9808 2800
= 15687 1
+ 70 64
+ 148 2800
+ 148 1
= 15690 15691
spec 66 1 1858
spec 65 5 15693
refl 15689
law 15695
subst 15692 64 59 15694 15696
= 15687 14448
spec 65 17 15693
refl 15686
law 15700
subst 15698 11163 70 15699 15701
subst 15688 15689 77 15697 15702
* 5 113
+ 9808 59
= 15704 15705
spec 73 17 9228
spec 15706 5 15707
subst 15685 15686 77 15703 15708
* 15680 1
* 1 15680
= 15710 15711
spec 66 18 1858
spec 15712 1 15713
subst 15682 15683 77 15709 15714
gen 15715
gen 15716
gen 15717
mp 81 15679 15718
intro 15719
* 17 14573
+ 69 220
= 15721 15722
imp 72 15723
all 15724
* 5 11797
+ 59 15614
= 15726 15727
ind 72
* 17 11765
= 15730 1
= 69 1
+ 59 0
+ 69 0
= 15734 15657
refl 15733
law 15736
subst 15735 0 15614 15627 15737
= 1 15734
add0 59
law 15740
subst 15739 15733 59 15741 15737
subst 15732 15733 15727 15738 15742
= 15730 70
refl 15726
law 15745
subst 15744 11797 1 11801 15746
subst 15731 59 15727 15743 15747
mp 15728 15729 15748
* 112 14588
= 15750 1
* 17 9
* 112 14586
= 15753 1
+ 68 17
* 112 18
+ 15756 112
= 15757 1
+ 71 17
+ 419 148
+ 15760 112
= 15761 1
+ 70 17
+ 69 15763
+ 148 112
+ 419 15765
+ 419 1
= 15766 15767
mulS 17 1
law 15769
subst 14288 220 15763 15770 14290
refl 15764
law 15772
subst 15768 15763 220 15771 15773
+ 15760 1
+ 419 15691
= 15775 15776
+ 2360 5
+ 15778 1
+ 2360 8
= 15779 15780
all 15781
spec 23 69 1858
spec 15782 70 15783
spec 15777 17 15784
subst 15762 15764 15722 15774 15785
= 15757 6897
refl 15755
law 15788
subst 15787 68 71 1858 15789
subst 15758 15759 15722 15786 15790
mulS 17 8
law 15792
subst 15754 15755 15722 15791 15793
= 15750 324
refl 15721
law 15796
subst 15795 14573 9 14591 15797
subst 15751 15752 15722 15794 15798
intro 15799
gen 15800
mp 15725 15749 15801
gen 15802
gen 15803
mp 75 15720 15804
intro 15805
= 221 13329
imp 65 15807
all 15808
= 1874 48
ind 65
= 15614 1
* 0 5
= 1 15813
spec 49 1 1858
refl 48
law 15816
subst 15814 48 0 15815 15817
subst 15812 0 48 15818 1876
mp 15810 15811 15819
= 14368 1
= 15644 1
+ 64 5
= 1 6038
spec 62 1 1858
spec 61 5 15825
refl 13329
law 15827
subst 15824 13329 15823 15826 15828
= 15644 42
refl 15642
law 15831
subst 15830 59 64 1858 15832
subst 15822 15823 13329 15829 15833
subst 15821 15642 13329 15834 15649
intro 15835
gen 15836
mp 15809 15820 15837
gen 15838
mp 67 15806 15839
intro 15840
* 6 193
+ 221 193
= 15842 15843
imp 61 15844
all 15845
+ 1874 0
= 13452 15847
ind 61
= 13456 1
+ 15614 0
= 1 15851
add0 1874
law 15853
refl 15847
law 15855
subst 15852 15847 1874 15854 15856
subst 2711 1874 15847 15857 15620
subst 15850 0 15847 15858 13460
mp 15848 15849 15859
* 168 6
= 15861 1
+ 267 168
= 15863 1
+ 60 6
+ 69 5
+ 15866 168
= 15867 1
+ 60 5
s 15869
+ 15866 17
s 15871
= 15872 1
+ 15642 1
s 15874
+ 15644 5
s 15876
= 15877 1
+ 15642 193
+ 15644 6
= 15880 14817
refl 15879
law 15882
subst 15881 15642 221 15652 15883
= 1 15880
addS 15642 1
law 15886
subst 15885 15879 15875 15887 15883
subst 15878 15879 15843 15884 15888
= 15872 193
+ 15866 1
+ 15657 5
= 15891 15892
+ 516 1
+ 15767 5
= 15894 15895
all 15896
spec 29 59 1858
spec 15897 1 15898
spec 15893 5 15899
refl 15870
law 15901
subst 15890 15869 15874 15900 15902
subst 15873 15875 15843 15889 15903
addS 60 5
law 15905
subst 15868 15870 15843 15904 15906
= 15863 14821
subst 15908 58 60 1858 13580
subst 15864 15865 15843 15907 15909
mulS 6 1
law 15911
subst 15862 13578 15843 15910 15912
intro 15913
gen 15914
mp 15846 15860 15915
gen 15916
mp 63 15841 15917
intro 15918
* 51 193
= 15920 193
imp 56 15921
all 15922
* 51 0
= 15924 0
ind 56
mul0 51
law 15927
mp 15925 15926 15928
* 51 6
= 15930 1
+ 55 51
+ 233 51
= 15933 1
+ 55 0
s 15935
+ 233 0
s 15937
= 15938 1
s 55
= 234 193
refl 15940
law 15942
subst 15941 55 1 1858 15943
= 15938 193
add0 55
law 15946
refl 15936
law 15948
subst 15945 15935 55 15947 15949
subst 15939 15940 193 15944 15950
addS 55 0
law 15952
subst 15934 15936 193 15951 15953
mulS 51 1
law 15955
subst 15931 15932 193 15954 15956
intro 15957
gen 15958
mp 15923 15929 15959
mp 57 15919 15960
intro 15961
= 9174 1
+ 1874 1
+ 15614 5
= 15965 1
= 15965 13
refl 15964
law 15968
subst 15967 1874 0 1876 15969
subst 15966 2 1 15591 15970
mulS 1 0
law 15972
subst 15963 15964 1 15971 15973
gen 15974
mp 54 15962 15975
intro 15976
* 0 193
= 15978 0
imp 49 15979
all 15980
* 0 0
= 15982 0
ind 49
mul0 0
law 15985
mp 15983 15984 15986
* 0 6
= 15988 1
+ 48 0
+ 15813 0
= 15991 1
add0 48
law 15993
subst 15992 48 0 1858 15994
mulS 0 1
law 15996
subst 15989 15990 0 15995 15997
intro 15998
gen 15999
mp 15981 15987 16000
mp 50 15977 16001
intro 16002
= 113 25
imp 16004 2698
= 128 8
imp 16006 14301
all 16007
spec 40 17 1858
spec 16008 5 16009
spec 16005 1 16010
= 135 1
= 14874 1
spec 14 5 11793
subst 16013 13 8 16014 1858
subst 16012 42 8 16015 14910
mp 36 16011 16016
intro 16017
gen 16018
gen 16019
gen 16020
mp 47 16003 16021
intro 16022
+ 17 193
= 16024 14573
imp 16025 37
imp 38 16026
all 16027
= 11765 11797
imp 16029 104
ind 38
subst 15571 11797 1 11801 1858
subst 1873 11765 1 16032 14833
intro 16033
mp 16030 16031 16034
= 14869 9
inj 25 8
law 16037
+ 112 6
= 16039 1
subst 16040 14573 9 14591 1858
= 1 16039
addS 17 1
law 16043
refl 16024
law 16045
subst 16042 16024 14869 16044 16046
subst 14872 16024 9 16041 16047
mp 16036 16038 16048
mp 36 1858 16049
intro 16050
intro 16051
gen 16052
mp 16028 16035 16053
gen 16054
gen 16055
mp 41 16023 16056
intro 16057
+ 112 18
= 16059 1
+ 15680 5
= 16061 1
+ 9132 1
+ 17 112
+ 16064 1
= 16065 9876
spec 9081 17 9082
spec 16066 1 16067
= 16061 13
spec 6898 5 6899
refl 19
law 16071
subst 16069 18 9132 16070 16072
subst 16062 16063 31 16068 16073
= 1 16061
+ 15680 1
= 16076 9875
spec 9900 5 9901
spec 16077 1 16078
subst 16075 19 20 16079 16072
subst 16060 19 31 16074 16080
gen 16081
gen 16082
gen 16083
mp 35 16058 16084
intro 16085
+ 17 13
+ 135 17
= 1 16088
spec 9900 1 9901
spec 9080 5 16090
refl 26
law 16092
subst 16089 26 16087 16091 16093
= 16059 113
refl 20
law 16096
subst 16095 8 13 9390 16097
subst 16060 16087 26 16094 16098
subst 16062 20 26 16099 16079
gen 16100
gen 16101
gen 16102
mp 30 16086 16103
intro 16104
+ 18 193
+ 17 14573
= 16106 16107
imp 21 16108
all 16109
+ 8 0
+ 5 11797
= 16111 16112
ind 21
+ 18 0
= 16115 1
= 18 25
= 1 11765
refl 11797
law 16119
subst 16118 11797 1 11801 16120
refl 8
law 16122
subst 16117 1 11797 16121 16123
add0 8
law 16125
subst 16116 8 16112 16124 16126
mp 16113 16114 16127
+ 15680 6
= 16129 1
s 19
s 16061
= 16132 1
s 20
s 16059
= 16135 1
+ 17 9
+ 112 14586
= 16138 113
refl 16137
law 16140
subst 16139 9 14573 14594 16141
= 1 16138
addS 17 8
law 16144
subst 16143 16137 16134 16145 16141
subst 16136 16137 16107 16142 16146
= 16132 193
refl 16131
law 16149
subst 16148 19 20 1858 16150
subst 16133 16134 16107 16147 16151
addS 18 1
law 16153
subst 16130 16131 16107 16152 16154
intro 16155
gen 16156
mp 16110 16128 16157
gen 16158
gen 16159
mp 24 16105 16160
intro 16161
= 14573 11735
imp 14 16163
all 16164
= 11797 2
ind 14
+ 0 5
= 1 16168
refl 2
law 16170
subst 16169 2 1 15591 16171
subst 15569 1 2 16172 11801
mp 16166 16167 16173
s 13
= 1 11738
spec 11 1 1858
spec 10 5 16177
subst 16176 11735 16175 16178 11813
= 14586 193
refl 9
law 16181
subst 16180 8 13 1858 16182
subst 14587 16175 11735 16179 16183
subst 14829 9 11735 16184 14591
intro 16185
gen 16186
mp 16165 16174 16187
gen 16188
mp 16 16162 16189
intro 16190
+ 6 193
s 14573
= 16192 16193
imp 10 16194
all 16195
+ 193 0
= 16197 11798
ind 10
+ 6 0
= 16200 1
subst 14771 1 11797 16121 14793
add0 193
law 16203
subst 16201 193 11798 16202 16204
mp 16198 16199 16205
+ 168 6
= 16207 1
s 7
s 11741
= 16210 1
s 9
s 14586
= 16213 193
refl 16212
law 16215
subst 16214 9 14573 14594 16216
= 16210 193
refl 16209
law 16219
subst 16218 7 9 1858 16220
subst 16211 16212 16193 16217 16221
addS 6 1
law 16223
subst 16208 16209 16193 16222 16224
intro 16225
gen 16226
mp 16196 16206 16227
gen 16228
mp 12 16191 16229
intro 16230
+ 0 193
= 16232 193
imp 3 16233
all 16234
+ 0 0
= 16236 0
ind 3
add0 0
law 16239
mp 16237 16238 16240
+ 0 6
= 16242 1
s 2
s 16168
= 16245 193
refl 16244
law 16247
subst 16246 2 1 1858 16248
addS 0 1
law 16250
subst 16243 16244 193 16249 16251
intro 16252
gen 16253
mp 16235 16241 16254
mp 4 16231 16255"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (n2 = 0)))))) :=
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
