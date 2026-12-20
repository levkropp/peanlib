-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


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
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
= 42 22
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
v n4
* 40 49
s 50
= 48 51
imp 52 8
all 53
imp 54 8
v n5
* 2 51
+ 57 12
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
s 4
+ 66 2
* 41 49
s 68
= 67 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 4
= 56 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
+ 12 4
s 83
+ 84 2
s 41
* 86 49
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 83
= 56 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 82 101
imp 65 102
imp 46 103
all 104
all 105
all 106
+ 40 2
s 22
* 109 4
s 110
= 108 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 39
= 12 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
imp 124 8
imp 107 125
imp 126 8
imp 127 8
imp 38 128
imp 129 8
imp 130 8
imp 21 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
= 2 1
imp 139 140
all 141"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
+ 226 1
= 1309 570
imp 1310 89
all 1311
imp 1312 89
+ 575 225
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 566 1322
imp 1323 89
imp 1324 89
imp 373 1325
imp 1326 89
imp 1327 89
imp 356 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 224 610
imp 1337 89
all 1338
imp 1339 89
+ 615 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 607 1349
imp 1350 89
imp 1351 89
imp 373 1352
imp 1353 89
imp 1354 89
imp 356 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
s 599
= 375 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 414
all 1369
all 1370
all 1371
s 608
* 1373 5
s 1374
= 419 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 112
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1372 1389
imp 1390 89
imp 1391 89
imp 373 1392
imp 1393 89
imp 1394 89
imp 356 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 1 18
imp 1403 1404
imp 1363 1405
imp 1336 1406
all 1407
all 1408
all 1409
all 1410
imp 356 89
imp 418 1412
imp 1413 89
imp 1414 89
imp 373 1415
imp 1416 89
imp 1417 89
imp 356 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 373 89
imp 456 1427
imp 1428 89
imp 1429 89
imp 373 1430
imp 1431 89
imp 1432 89
imp 356 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
+ 0 51
hyp
spec 3 51 1443
= 375 357
imp 1445 89
all 1446
imp 1447 89
imp 1448 414
all 1449
all 1450
all 1451
s 357
* 1453 5
s 1454
= 419 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 112
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1468 89
imp 1452 1469
imp 1470 89
imp 1471 89
imp 373 1472
imp 1473 89
imp 1474 89
imp 356 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 1 1442
imp 1483 1484
imp 1441 1485
imp 1426 1486
= 224 360
imp 1488 89
all 1489
imp 1490 89
+ 365 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 456 1500
imp 1501 89
imp 1502 89
imp 373 1503
imp 1504 89
imp 1505 89
imp 356 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
+ 0 5
= 1 1515
imp 1483 1516
imp 1514 1517
imp 1426 1518
all 1519
= 1309 343
imp 1521 89
all 1522
imp 1523 89
+ 348 225
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 1532 89
imp 418 1533
imp 1534 89
imp 1535 89
imp 373 1536
imp 1537 89
imp 1538 89
imp 356 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1483 1404
imp 1514 1548
imp 1547 1549
all 1550
all 1551
spec 1410 0 1443
spec 1552 0 1553
spec 1520 51 1554
spec 1487 1 1555
mp 1426 1556 1443
mp 1441 1557 1443
mp 1483 1558 1443
subst 104 1442 51 1444 1559
intro 1560
gen 1561
intro 1562
s 1453
= 1564 349
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 347 1569
imp 1570 89
= 1564 366
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 364 1576
imp 1577 89
= 1564 314
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 312 1583
imp 1584 89
= 1564 387
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 385 1590
imp 1591 89
= 1564 405
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 403 1597
imp 1598 89
imp 1592 1599
imp 1585 1600
imp 452 1601
all 1602
all 1603
all 1604
imp 1578 89
imp 1605 1606
imp 1607 89
imp 1608 89
imp 1578 1609
imp 1610 89
imp 1611 89
imp 1571 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
spec 1439 1564 1443
* 51 51
s 1619
= 341 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 0
= 1564 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
* 357 51
s 1634
= 358 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 51
= 1564 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
* 246 51
s 1649
= 169 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 17
= 1564 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
* 374 51
s 1664
= 7 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 5
= 1564 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
* 397 51
s 1679
= 396 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 18
= 1564 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
imp 1678 1693
imp 1663 1694
imp 452 1695
all 1696
all 1697
all 1698
imp 1648 89
imp 1699 1700
imp 1701 89
imp 1702 89
imp 1648 1703
imp 1704 89
imp 1705 89
imp 1633 1706
imp 1707 89
spec 1615 51 1443
+ 51 51
= 1710 1620
spec 1622 51 1443
= 1 1620
= 1620 1
= 1 1710
= 1710 1
+ 51 0
s 1717
= 1718 193
add0 51
law 1720
refl 1718
law 1722
subst 1719 1717 51 1721 1723
addS 51 0
law 1725
subst 1716 1718 357 1724 1726
refl 1710
law 1728
subst 1715 1710 357 1727 1729
= 1620 193
spec 56 51 1443
refl 1620
law 1733
subst 1731 1619 51 1732 1734
subst 1714 357 1710 1730 1735
subst 1713 1620 1710 1736 1734
mp 1711 1712 1737
intro 1738
mp 1624 1443 1739
* 357 1620
+ 1741 0
= 1564 1742
spec 1628 357 1443
= 1564 1
+ 51 1710
+ 51 1746
= 1 1742
= 1742 1
+ 1747 0
add0 1747
law 1751
+ 1 0
= 1742 1753
= 1741 1
* 1710 1710
= 1756 1
+ 1710 1710
+ 1710 1
+ 51 341
= 1759 1760
+ 51 5
+ 1762 1
+ 51 8
= 1763 1764
all 1765
spec 23 51 1443
spec 1766 51 1767
spec 1761 1710 1768
* 51 1710
+ 1770 1770
= 1771 1
+ 1710 1770
= 1773 1759
= 1770 1
+ 1619 1619
= 1776 1
+ 51 1619
= 1778 341
refl 1778
law 1780
subst 1779 1619 51 1732 1781
+ 1 1619
= 1776 1783
refl 1776
law 1785
subst 1784 1619 51 1732 1786
subst 1777 1778 1710 1782 1787
* 51 341
+ 1619 55
= 1789 1790
* 51 8
+ 342 55
= 1792 1793
all 1794
spec 74 51 1443
spec 1795 51 1796
spec 1791 51 1797
subst 1775 1776 1710 1788 1798
refl 1773
law 1800
subst 1774 1770 1710 1799 1801
+ 1 1770
= 1771 1803
refl 1771
law 1805
subst 1804 1770 1710 1799 1806
subst 1772 1773 1758 1802 1807
* 1710 1
+ 55 55
= 1809 1810
* 1762 1
+ 55 59
= 1812 1813
all 1814
spec 80 51 1443
spec 1815 51 1816
spec 1811 1710 1817
subst 1757 1771 1758 1808 1818
subst 1757 1758 1747 1769 1819
* 1710 1620
= 1821 1809
refl 1821
law 1823
subst 1822 1620 1710 1736 1824
= 1741 1625
refl 1741
law 1827
subst 1826 357 1710 1730 1828
subst 1755 1821 1756 1825 1829
subst 1755 1756 1747 1820 1830
refl 1742
law 1832
subst 1754 1741 1747 1831 1833
subst 1749 1750 1747 1752 1834
subst 1748 1742 1747 1835 1833
+ 1746 51
= 1837 1
+ 1710 51
+ 51 1839
= 1840 341
spec 1761 51 1768
refl 1840
law 1843
subst 1841 1839 1746 1842 1844
+ 1746 1
+ 51 1759
= 1846 1847
spec 1766 1710 1767
spec 1848 51 1849
subst 1838 1840 1747 1845 1850
s 1746
= 1 1837
+ 1746 0
s 1854
= 1855 193
add0 1746
law 1857
refl 1855
law 1859
subst 1856 1854 1746 1858 1860
addS 1746 0
law 1862
subst 1838 1855 1852 1861 1863
refl 1837
law 1865
subst 1853 1837 1852 1864 1866
= 1564 193
= 1453 1
s 1710
= 1 1839
= 1839 1
+ 1710 0
s 1873
= 1874 193
add0 1710
law 1876
refl 1874
law 1878
subst 1875 1873 1710 1877 1879
addS 1710 0
law 1881
subst 1872 1874 1870 1880 1882
refl 1839
law 1884
subst 1871 1839 1870 1883 1885
= 1453 193
refl 1453
law 1888
subst 1887 357 1710 1730 1889
subst 1869 1870 1839 1886 1890
subst 1869 1839 1746 1842 1891
refl 1564
law 1893
subst 1868 1453 1746 1892 1894
subst 1745 1852 1837 1867 1895
subst 1745 1837 1747 1851 1896
subst 1745 1747 1742 1836 1897
mp 1743 1744 1898
intro 1899
mp 1630 1740 1900
intro 1901
mp 1633 1443 1902
+ 357 51
= 1904 1635
spec 1637 51 1443
= 1904 1
= 1 1635
= 1635 1
= 1635 193
= 1634 1
* 1710 51
= 1912 1
spec 1811 51 1817
subst 1913 1776 1710 1788 1914
= 1634 52
refl 1634
law 1917
subst 1916 357 1710 1730 1918
subst 1911 1912 1710 1915 1919
refl 1635
law 1921
subst 1910 1634 1710 1920 1922
subst 1909 1870 1839 1886 1923
subst 1909 1839 1746 1842 1924
subst 1908 1635 1746 1925 1922
+ 1 51
= 1904 1927
refl 1904
law 1929
subst 1928 357 1710 1730 1930
subst 1907 1839 1746 1842 1931
subst 1907 1746 1635 1926 1932
mp 1905 1906 1933
intro 1934
mp 1639 1443 1935
* 51 1635
+ 1937 51
= 1564 1938
spec 1643 51 1443
= 1 1938
= 1938 1
= 1938 1927
= 1937 1
* 51 1746
= 1945 1
+ 1619 1770
= 1947 1
+ 51 1770
= 1949 341
refl 1949
law 1951
subst 1950 1770 1710 1799 1952
= 1947 1803
refl 1947
law 1955
subst 1954 1619 51 1732 1956
subst 1948 1949 1746 1953 1957
spec 1791 1710 1797
subst 1946 1947 1746 1958 1959
= 1937 55
refl 1937
law 1962
subst 1961 1635 1746 1925 1963
subst 1944 1945 1746 1960 1964
refl 1938
law 1966
subst 1943 1937 1746 1965 1967
subst 1942 1837 1747 1851 1968
subst 1941 1938 1747 1969 1967
subst 1745 1747 1938 1970 1897
mp 1939 1940 1971
intro 1972
mp 1645 1936 1973
intro 1974
mp 1648 1443 1975
= 375 246
imp 1977 89
all 1978
imp 1979 89
spec 181 168 1443
= 341 246
imp 1982 89
all 1983
imp 1984 89
+ 526 1
= 1986 51
imp 1987 89
all 1988
imp 1989 89
= 1986 5
imp 1991 89
all 1992
imp 1993 89
imp 808 1994
imp 1990 1995
+ 734 1
= 1997 17
imp 1998 89
all 1999
imp 2000 89
= 1997 5
imp 2002 89
all 2003
imp 2004 89
imp 108 2005
imp 2001 2006
all 2007
s 168
spec 125 2009 1443
spec 2008 51 2010
spec 1996 168 2011
mp 452 2012 1443
spec 490 17 1443
mp 1985 2013 2014
mp 1980 1981 2015
intro 2016
dne 2017
intro 2018
intro 2019
intro 2020
gen 2021
gen 2022
gen 2023
mp 1699 1443 2024
mp 1648 2025 1975
intro 2026
mp 1702 1976 2027
intro 2028
mp 1705 1903 2029
intro 2030
mp 1708 1709 2031
intro 2032
mp 1617 1618 2033
intro 2034
mp 1441 1563 2035
intro 2036
imp 379 1601
all 2038
all 2039
all 2040
imp 1571 89
imp 2041 2042
imp 2043 89
imp 2044 89
imp 1578 2045
imp 2046 89
imp 2047 89
imp 1571 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
spec 1424 1564 1443
imp 379 1695
all 2055
all 2056
all 2057
imp 1633 89
imp 2058 2059
imp 2060 89
imp 2061 89
imp 1648 2062
imp 2063 89
imp 2064 89
imp 1633 2065
imp 2066 89
spec 2051 51 1443
= 2 246
imp 2069 89
all 2070
imp 2071 89
= 1986 0
imp 2073 89
all 2074
imp 2075 89
imp 97 1994
imp 2076 2077
spec 2008 0 2010
spec 2078 168 2079
mp 379 2080 1443
spec 97 168 1443
mp 2072 2081 2082
mp 1980 1981 2083
intro 2084
dne 2085
intro 2086
intro 2087
intro 2088
gen 2089
gen 2090
gen 2091
mp 2058 1443 2092
mp 1633 2093 1902
intro 2094
mp 2061 1976 2095
intro 2096
mp 2064 1903 2097
intro 2098
mp 2067 2068 2099
intro 2100
mp 2053 2054 2101
intro 2102
mp 1426 2037 2103
intro 2104
+ 225 127
s 2106
+ 2107 1
= 2108 1375
imp 2109 89
all 2110
imp 2111 89
+ 1380 2106
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2120 89
imp 1372 2121
imp 2122 89
imp 2123 89
imp 373 2124
imp 2125 89
imp 2126 89
imp 356 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
v n10
s 2136
s 2137
= 375 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 414
all 2143
all 2144
all 2145
s 517
* 2147 5
s 2148
= 224 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 127
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
imp 2162 89
imp 2146 2163
imp 2164 89
imp 2165 89
imp 373 2166
imp 2167 89
imp 2168 89
imp 356 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 419 2149
imp 2178 89
all 2179
imp 2180 89
+ 2154 112
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 2146 2190
imp 2191 89
imp 2192 89
imp 373 2193
imp 2194 89
imp 2195 89
imp 356 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 104
imp 2177 2205
v n11
s 2207
s 2208
= 375 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 414
all 2214
all 2215
all 2216
s 1222
* 2218 5
s 2219
= 224 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2217 2234
imp 2235 89
imp 2236 89
imp 373 2237
imp 2238 89
imp 2239 89
imp 356 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
= 419 2220
imp 2249 89
all 2250
imp 2251 89
+ 2225 112
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 2260 89
imp 2217 2261
imp 2262 89
imp 2263 89
imp 373 2264
imp 2265 89
imp 2266 89
imp 356 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 104
imp 2248 2276
all 2277
spec 724 374 1443
spec 2278 1 2279
spec 2206 18 2280
mp 1403 2281 1443
= 375 2136
imp 2283 89
all 2284
imp 2285 89
imp 2286 414
all 2287
all 2288
all 2289
+ 568 1
* 516 5
s 2292
= 2291 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 567
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
imp 2306 89
imp 2290 2307
imp 2308 89
imp 2309 89
imp 373 2310
imp 2311 89
imp 2312 89
imp 356 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
= 375 2137
imp 2322 89
all 2323
imp 2324 89
imp 2325 414
all 2326
all 2327
all 2328
* 517 5
s 2330
= 419 2331
imp 2332 89
all 2333
imp 2334 89
* 1 2331
+ 2336 112
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2335 2342
imp 2343 89
imp 2344 89
imp 2329 2345
imp 2346 89
imp 2347 89
imp 373 2348
imp 2349 89
imp 2350 89
imp 356 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
+ 567 112
s 2360
+ 2361 1
= 2362 2149
imp 2363 89
all 2364
imp 2365 89
+ 2154 2360
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 2146 2375
imp 2376 89
imp 2377 89
imp 373 2378
imp 2379 89
imp 2380 89
imp 356 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2359 2389
imp 2321 2390
= 375 2207
imp 2392 89
all 2393
imp 2394 89
imp 2395 414
all 2396
all 2397
all 2398
* 725 5
s 2400
= 224 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2399 2415
imp 2416 89
imp 2417 89
imp 373 2418
imp 2419 89
imp 2420 89
imp 356 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
= 375 2208
imp 2430 89
all 2431
imp 2432 89
imp 2433 414
all 2434
all 2435
all 2436
* 1222 5
s 2438
= 419 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 112
= 17 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
imp 2452 89
imp 2437 2453
imp 2454 89
imp 2455 89
imp 373 2456
imp 2457 89
imp 2458 89
imp 356 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
= 1276 2220
imp 2468 89
all 2469
imp 2470 89
+ 2225 1274
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
imp 2479 89
imp 2217 2480
imp 2481 89
imp 2482 89
imp 373 2483
imp 2484 89
imp 2485 89
imp 356 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2467 2494
imp 2429 2495
all 2496
spec 1307 112 1443
spec 2497 17 2498
spec 2391 5 2499
mp 1336 2500 1443
mp 1363 2501 1443
mp 2135 2282 2502
intro 2503
intro 2504
intro 2505
gen 2506
gen 2507
gen 2508
gen 2509
mp 1411 2105 2510
intro 2511
= 419 570
imp 2513 89
all 2514
imp 2515 89
+ 575 112
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 2524 89
imp 566 2525
imp 2526 89
imp 2527 89
imp 373 2528
imp 2529 89
imp 2530 89
imp 356 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
= 1233 1375
imp 2540 89
all 2541
imp 2542 89
+ 1380 1231
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 1372 2552
imp 2553 89
imp 2554 89
imp 373 2555
imp 2556 89
imp 2557 89
imp 356 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2539 2567
imp 2568 89
imp 2569 89
all 2570
= 419 2293
imp 2572 89
all 2573
imp 2574 89
+ 2298 112
= 17 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2575 2581
imp 2582 89
imp 2583 89
imp 2290 2584
imp 2585 89
imp 2586 89
imp 373 2587
imp 2588 89
imp 2589 89
imp 356 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 1233 2149
imp 2599 89
all 2600
imp 2601 89
+ 2154 1231
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
imp 2146 2611
imp 2612 89
imp 2613 89
imp 373 2614
imp 2615 89
imp 2616 89
imp 356 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2598 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 638 2631
spec 1272 17 1443
spec 2632 1 2633
mp 791 2634 1443
+ 112 225
s 2636
+ 2637 1
= 2638 2149
imp 2639 89
all 2640
imp 2641 89
+ 2154 2636
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 2650 89
imp 2146 2651
imp 2652 89
imp 2653 89
imp 373 2654
imp 2655 89
imp 2656 89
imp 356 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 224 2293
imp 2666 89
all 2667
imp 2668 89
+ 2298 127
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 89
imp 2290 2678
imp 2679 89
imp 2680 89
imp 373 2681
imp 2682 89
imp 2683 89
imp 356 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2598 104
imp 2692 2693
= 419 2401
imp 2695 89
all 2696
imp 2697 89
+ 2406 112
= 17 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
imp 2706 89
imp 2399 2707
imp 2708 89
imp 2709 89
imp 373 2710
imp 2711 89
imp 2712 89
imp 356 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 104
imp 2429 2722
all 2723
spec 724 112 1443
spec 2724 1 2725
spec 2694 17 2726
mp 2539 1443 1443
intro 2728
intro 2729
mp 2568 1443 2730
intro 2731
dne 2732
mp 2539 2727 2733
mp 1336 2734 1443
mp 2566 1443 1443
intro 2736
intro 2737
mp 2568 1443 2738
intro 2739
dne 2740
subst 2665 1 17 2735 2741
mp 2135 1443 2742
intro 2743
gen 2744
mp 2571 2635 2745
intro 2746
dne 2747
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
mp 1308 2512 2753
intro 2754
= 2638 1375
imp 2756 89
all 2757
imp 2758 89
+ 1380 2636
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 1372 2768
imp 2769 89
imp 2770 89
imp 373 2771
imp 2772 89
imp 2773 89
imp 356 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2539 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
+ 112 567
s 2789
+ 2790 1
= 2791 2149
imp 2792 89
all 2793
imp 2794 89
+ 2154 2789
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
imp 2803 89
imp 2146 2804
imp 2805 89
imp 2806 89
imp 373 2807
imp 2808 89
imp 2809 89
imp 356 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2598 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
* 226 17
s 2825
= 7 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 5
= 112 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
imp 2839 89
all 2840
= 225 285
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 283 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
all 2851
spec 513 5 1443
spec 2852 1 2853
spec 511 112 2854
+ 112 515
s 2856
+ 2857 1
= 2858 2220
imp 2859 89
all 2860
imp 2861 89
+ 2225 2856
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2217 2871
imp 2872 89
imp 2873 89
imp 373 2874
imp 2875 89
imp 2876 89
imp 356 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2721 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
spec 2889 1 1443
= 127 349
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 347 2897
imp 2898 89
= 127 366
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 364 2904
imp 2905 89
= 515 314
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 312 2911
imp 2912 89
= 515 387
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 385 2918
imp 2919 89
= 515 405
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 403 2925
imp 2926 89
imp 2920 2927
imp 2913 2928
imp 562 2929
all 2930
all 2931
all 2932
= 169 570
imp 2934 89
all 2935
imp 2936 89
+ 575 17
= 127 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 2945 89
imp 2933 2946
imp 2947 89
imp 2948 89
imp 2906 2949
imp 2950 89
imp 2951 89
imp 2899 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
spec 2596 17 1443
* 51 17
s 2959
= 341 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 0
= 112 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
* 357 17
s 2974
= 358 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 51
= 112 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
= 169 904
imp 2989 89
all 2990
imp 2991 89
* 1 904
+ 2993 17
= 567 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
* 374 225
s 3002
= 7 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 5
= 567 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
* 397 225
s 3017
= 396 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 18
= 567 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3016 3031
imp 3001 3032
imp 659 3033
all 3034
all 3035
all 3036
imp 3037 2840
imp 3038 89
imp 3039 89
imp 2988 3040
imp 3041 89
imp 3042 89
imp 2973 3043
imp 3044 89
spec 2955 5 1443
mp 2973 1443 1443
mp 2988 1443 1443
= 1986 599
imp 3049 89
all 3050
imp 3051 89
* 223 567
s 3053
= 419 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 112
= 515 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
* 526 567
s 3068
= 7 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 5
= 515 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
s 135
+ 3083 1
* 527 567
s 3085
= 3084 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 135
= 515 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3082 3099
imp 3067 3100
imp 3052 3101
= 1997 2137
imp 3103 89
all 3104
imp 3105 89
* 226 515
s 3107
= 169 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 17
= 655 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
* 734 515
s 3122
= 7 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 5
= 655 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
* 1234 515
s 3137
= 396 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 18
= 655 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3136 3151
imp 3121 3152
imp 3106 3153
all 3154
* 246 655
s 3156
= 169 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 17
= 558 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
* 374 655
s 3171
= 7 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 5
= 558 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
* 397 655
s 3186
= 396 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 18
= 558 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3185 3200
imp 3170 3201
imp 2433 3202
all 3203
all 3204
spec 3205 17 1443
spec 3155 5 3206
spec 3102 1 3207
+ 655 1
= 3209 725
imp 3210 89
all 3211
imp 3212 89
= 1986 558
imp 3214 89
all 3215
imp 3216 89
+ 558 1
= 3218 5
imp 3219 89
all 3220
imp 3221 89
imp 3222 1994
imp 3217 3223
spec 2008 515 2010
spec 3224 516 3225
mp 659 3226 1443
spec 102 515 1443
mp 3213 3227 3228
mp 729 3208 3229
mp 3001 3230 1443
mp 3016 3231 1443
intro 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
mp 3037 1443 3238
mp 2839 3239 1443
intro 3240
mp 3039 3048 3241
intro 3242
mp 3042 3047 3243
intro 3244
mp 3045 3046 3245
intro 3246
mp 2957 2958 3247
intro 3248
mp 2598 1443 3249
= 169 1364
imp 3251 89
all 3252
imp 3253 89
imp 1031 292
imp 3254 3255
all 3256
all 3257
imp 3258 89
imp 2803 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
= 169 2138
imp 3267 89
all 3268
imp 3269 89
imp 3270 1127
all 3271
all 3272
imp 3273 89
imp 2260 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
+ 1 112
imp 1158 292
imp 1111 3284
all 3285
all 3286
imp 3287 89
imp 1107 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
all 3296
= 2136 1119
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 1117 3302
imp 3303 89
imp 3304 292
imp 1111 3305
all 3306
all 3307
imp 3308 89
imp 1107 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
all 3317
all 3318
spec 1142 17 1443
spec 3319 5 3320
spec 3297 526 3321
spec 3282 3283 3322
+ 127 515
s 3324
+ 3325 1
= 3326 2220
imp 3327 89
all 3328
imp 3329 89
+ 2225 3324
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 89
imp 2217 3339
imp 3340 89
imp 3341 89
imp 373 3342
imp 3343 89
imp 3344 89
imp 356 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
v n12
s 3354
s 3355
= 375 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 414
all 3361
all 3362
all 3363
+ 225 655
s 3365
+ 3366 1
s 1364
* 3368 5
s 3369
= 3367 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 3365
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3364 3384
imp 3385 89
imp 3386 89
imp 373 3387
imp 3388 89
imp 3389 89
imp 356 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
= 112 349
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 347 3403
imp 3404 89
= 112 366
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 364 3410
imp 3411 89
= 567 314
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 312 3417
imp 3418 89
= 567 387
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 385 3424
imp 3425 89
= 567 405
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 403 3431
imp 3432 89
imp 3426 3433
imp 3419 3434
imp 2213 3435
all 3436
all 3437
all 3438
= 112 3331
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3330 3444
imp 3445 89
imp 3446 89
imp 3439 3447
imp 3448 89
imp 3449 89
imp 3412 3450
imp 3451 89
imp 3452 89
imp 3405 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
spec 3396 5 1443
spec 3456 1 1443
* 51 127
s 3461
= 341 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 0
= 225 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
= 341 517
imp 3476 89
all 3477
imp 3478 89
= 341 1222
imp 3480 89
all 3481
imp 3482 89
* 51 225
s 3484
= 7 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 5
= 567 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
= 7 2960
imp 3499 89
all 3500
imp 3501 89
+ 2965 5
= 112 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3498 3510
imp 3483 3511
spec 3257 0 1443
spec 3512 0 3513
spec 490 568 1443
mp 3479 3514 3515
mp 3475 3516 1443
mp 356 1443 3517
* 357 127
s 3519
= 358 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 51
= 225 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
= 358 517
imp 3534 89
all 3535
imp 3536 89
= 358 1222
imp 3538 89
all 3539
imp 3540 89
* 357 225
s 3542
= 7 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 5
= 567 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
= 7 2975
imp 3557 89
all 3558
imp 3559 89
+ 2980 5
= 112 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3556 3568
imp 3541 3569
spec 3257 51 1443
spec 3570 51 3571
= 341 516
imp 3573 89
all 3574
imp 3575 89
= 358 6
imp 3577 89
all 3578
imp 3579 89
imp 808 3580
spec 175 51 1443
spec 3581 568 3582
spec 490 567 1443
mp 3576 3583 3584
mp 3537 3572 3585
mp 3533 3586 1443
mp 373 1443 3587
= 17 558
imp 3589 89
* 397 515
s 3591
= 396 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 18
= 655 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
+ 397 1
= 3606 2138
imp 3607 89
all 3608
imp 3609 89
+ 527 1
= 3611 2209
imp 3612 89
all 3613
imp 3614 89
* 527 655
s 3616
= 7 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 5
= 558 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
* 527 225
s 3631
= 7 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 5
= 567 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3630 3645
imp 3615 3646
= 169 3356
imp 3648 89
all 3649
imp 3650 89
* 168 558
s 3652
= 7 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 5
= 2136 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 1031
imp 3651 3667
all 3668
spec 3669 2009 1443
spec 3647 8 3670
= 3611 6
imp 3672 89
all 3673
imp 3674 89
imp 1994 3675
spec 175 2009 1443
spec 3676 599 3677
mp 2325 3678 1443
mp 3610 3671 3679
* 374 515
s 3681
= 7 3682
imp 3683 89
all 3684
imp 3685 89
* 1 3682
+ 3687 5
= 655 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3686 3693
imp 3694 89
* 246 515
s 3696
= 169 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 17
= 655 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
= 1986 2208
imp 3711 89
all 3712
imp 3713 89
* 223 655
s 3715
= 419 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 112
= 558 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
* 526 655
s 3730
= 7 3731
imp 3732 89
all 3733
imp 3734 89
* 1 3731
+ 3736 5
= 558 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3735 3742
imp 3743 89
= 3084 3617
imp 3745 89
all 3746
imp 3747 89
+ 3622 135
= 558 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3744 3756
imp 3729 3757
imp 3714 3758
= 1997 3355
imp 3760 89
all 3761
imp 3762 89
* 226 558
s 3764
= 169 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 17
= 2136 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
* 734 558
s 3779
= 7 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 5
= 2136 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
* 1234 558
s 3794
= 396 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 18
= 2136 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3793 3808
imp 3778 3809
imp 3763 3810
all 3811
v n13
s 3813
= 375 3814
imp 3815 89
all 3816
imp 3817 89
* 246 2136
s 3819
= 169 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 17
= 2207 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
* 374 2136
s 3834
= 7 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 5
= 2207 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
* 397 2136
s 3849
= 396 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 18
= 2207 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
imp 3848 3863
imp 3833 3864
imp 3818 3865
all 3866
all 3867
spec 3868 17 1443
spec 3812 5 3869
spec 3759 1 3870
mp 2325 3871 1443
= 419 2138
imp 3873 89
all 3874
imp 3875 89
all 3669
s 3814
= 169 3878
imp 3879 89
all 3880
imp 3881 89
* 168 2136
s 3883
= 7 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 5
= 2207 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
imp 3897 1126
imp 3882 3898
all 3899
all 3900
= 224 2209
imp 3902 89
all 3903
imp 3904 89
* 223 225
s 3906
= 7 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 5
= 567 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
= 7 3716
imp 3921 89
all 3922
imp 3923 89
+ 3721 5
= 558 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
imp 3920 3932
imp 3905 3933
imp 3901 3934
v n14
s 3936
s 3937
= 169 3938
imp 3939 89
all 3940
imp 3941 89
* 168 2207
s 3943
= 7 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 5
= 3354 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
imp 3957 1158
imp 3942 3958
all 3959
all 3960
imp 1031 3666
imp 3651 3962
imp 3961 3963
all 3964
* 168 3354
s 3966
= 7 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 5
= 3813 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 3666
imp 1016 3981
all 3982
all 3983
imp 1126 3897
imp 1166 3985
imp 3984 3986
all 3987
all 3988
* 168 3813
s 3990
= 7 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 5
= 3936 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
= 2207 1024
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 1022 4009
imp 4010 89
imp 4004 4011
imp 1016 4012
all 4013
all 4014
= 558 1072
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 1070 4020
imp 4021 89
imp 4022 3957
imp 1166 4023
imp 4015 4024
all 4025
all 4026
all 4027
* 168 3936
s 4029
= 7 4030
imp 4031 89
all 4032
imp 4033 89
v n15
* 1 4030
+ 4036 5
= 4035 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4034 4042
imp 4043 89
imp 4044 1031
imp 1016 4045
all 4046
all 4047
imp 1173 3980
imp 1166 4049
imp 4048 4050
all 4051
all 4052
all 4053
all 4054
v n16
= 4056 1151
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 1149 4061
imp 4062 89
imp 4063 1031
imp 1016 4064
all 4065
all 4066
= 3936 1024
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 1022 4072
imp 4073 89
imp 1173 4074
imp 1166 4075
imp 4067 4076
all 4077
all 4078
all 4079
all 4080
all 4081
spec 1182 515 1443
spec 4082 567 4083
spec 4055 127 4084
spec 4028 112 4085
spec 3989 1364 4086
spec 3965 17 4087
spec 3935 5 4088
mp 3877 4089 1443
= 419 374
imp 4091 89
all 4092
imp 4093 89
= 224 526
imp 4095 89
all 4096
imp 4097 89
= 224 5
imp 4099 89
all 4100
imp 4101 89
imp 1994 4102
imp 4098 4103
= 1309 17
imp 4105 89
all 4106
imp 4107 89
= 1309 5
imp 4109 89
all 4110
imp 4111 89
imp 108 4112
imp 4108 4113
all 4114
spec 125 168 1443
spec 4115 2009 4116
spec 4104 1364 4117
spec 102 168 1443
mp 4094 4118 4119
mp 2142 4120 1443
mp 3876 4090 4121
mp 321 4122 1443
mp 3710 3872 4123
= 1986 2209
imp 4125 89
all 4126
imp 4127 89
* 526 225
s 4129
= 7 4130
imp 4131 89
all 4132
imp 4133 89
* 1 4130
+ 4135 5
= 567 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4134 4141
imp 4142 89
imp 4143 3744
imp 4128 4144
imp 3901 4145
spec 3965 168 4087
spec 4146 1 4147
mp 3877 4148 1443
mp 2142 4149 1443
mp 394 4150 1443
mp 3695 4124 4151
mp 3605 3680 4152
intro 4153
= 419 2136
imp 4155 89
all 4156
imp 4157 89
= 1986 6
imp 4159 89
all 4160
imp 4161 89
imp 4102 4162
spec 175 168 1443
spec 4163 558 4164
= 113 2136
imp 4166 89
all 4167
imp 4168 89
= 112 1
imp 4170 89
imp 4171 4102
imp 1064 4172
spec 210 17 1443
spec 4173 558 4174
= 419 2137
imp 4176 89
all 4177
imp 4178 89
= 224 6
imp 4180 89
all 4181
imp 4182 89
imp 4183 1064
spec 831 17 1443
spec 4184 558 4185
imp 4162 4102
spec 831 168 1443
spec 4187 599 4188
mp 2142 4189 1443
mp 4179 4186 4190
mp 4169 4175 4191
mp 3590 4192 1443
mp 4158 4165 4193
mp 2325 4154 4194
mp 412 1443 4195
intro 4196
+ 112 17
s 4198
+ 4199 1
s 6
s 4201
* 4202 225
s 4203
= 4200 4204
imp 4205 89
all 4206
imp 4207 89
* 1 4204
+ 4209 4198
= 567 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4208 4215
imp 4216 89
= 1 112
refl 17
law 4219
subst 4218 17 558 1443 4220
+ 5 17
s 4222
+ 4223 1
s 2209
* 4225 225
s 4226
= 4224 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 4222
= 567 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
* 2137 127
s 4241
= 169 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 17
= 225 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
= 2291 4242
imp 4256 89
all 4257
imp 4258 89
+ 4247 567
= 225 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
+ 516 1
* 2208 225
s 4269
= 4268 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 515
= 567 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
= 7 4270
imp 4284 89
all 4285
imp 4286 89
+ 4275 5
= 567 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
= 567 1
imp 4295 4296
imp 4283 4297
* 3355 567
s 4299
= 169 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 17
= 515 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
= 7 4300
imp 4314 89
all 4315
imp 4316 89
+ 4305 5
= 515 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 104
imp 4313 4326
all 4327
= 7 3697
imp 4329 89
all 4330
imp 4331 89
+ 3702 5
= 655 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 4340 104
imp 3710 4341
all 4342
all 4343
= 558 314
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 312 4349
imp 4350 89
= 558 326
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 325 4356
imp 4357 89
imp 4358 104
imp 4351 4359
all 4360
all 4361
all 4362
spec 339 127 1443
spec 4363 112 4364
spec 4344 558 4365
spec 4328 225 4366
spec 4298 5 4367
* 2137 515
s 4369
= 2291 4370
imp 4371 89
all 4372
imp 4373 89
* 1 4370
+ 4375 567
= 655 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
+ 2137 1
= 4384 2138
imp 4385 89
all 4386
imp 4387 89
+ 2208 1
= 4389 2209
imp 4390 89
all 4391
imp 4392 89
* 2208 655
s 4394
= 7 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 5
= 558 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
imp 4408 4295
imp 4393 4409
spec 3669 558 1443
spec 4410 225 4411
= 4384 2137
imp 4413 89
all 4414
imp 4415 89
= 4389 2208
imp 4417 89
all 4418
imp 4419 89
= 4389 5
imp 4421 89
all 4422
imp 4423 89
imp 4424 4424
imp 4420 4425
+ 3355 1
= 4427 17
imp 4428 89
all 4429
imp 4430 89
= 4427 5
imp 4432 89
all 4433
imp 4434 89
imp 108 4435
imp 4431 4436
all 4437
spec 125 599 1443
spec 4438 599 4439
spec 4426 1364 4440
spec 92 599 1443
mp 4416 4441 4442
spec 102 599 1443
mp 4388 4443 4444
mp 4388 4412 4445
mp 4383 4446 1443
mp 4267 4368 4447
* 6 225
s 4449
= 419 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 112
= 567 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
subst 4463 17 558 1443 1443
mp 4255 4448 4464
+ 515 5
s 4466
+ 4467 1
= 4468 4227
imp 4469 89
all 4470
imp 4471 89
+ 4232 4466
= 567 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
* 2138 127
s 4481
= 7 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 5
= 225 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
+ 599 1
= 4496 4482
imp 4497 89
all 4498
imp 4499 89
+ 4487 558
= 225 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
* 2209 225
s 4509
= 4384 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 2136
= 567 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 7 4510
imp 4524 89
all 4525
imp 4526 89
+ 4515 5
= 567 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
= 558 1
imp 4535 4536
imp 4523 4537
* 3356 567
s 4539
= 169 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 17
= 515 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 7 4540
imp 4554 89
all 4555
imp 4556 89
+ 4545 5
= 515 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 104
imp 4553 4566
all 4567
spec 4344 599 4365
spec 4568 655 4569
spec 4538 1 4570
* 2138 515
s 4572
= 4496 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 558
= 655 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
+ 2138 1
= 4587 2138
imp 4588 89
all 4589
imp 4590 89
+ 2209 1
= 4592 2209
imp 4593 89
all 4594
imp 4595 89
* 2209 655
s 4597
= 7 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 5
= 558 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
imp 4611 4535
imp 4596 4612
spec 3669 599 1443
spec 4613 655 4614
spec 92 1364 1443
mp 4591 4615 4616
mp 4586 4617 1443
mp 4508 4571 4618
* 4201 225
s 4620
= 169 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 17
= 567 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
subst 4634 17 558 1443 1443
mp 4495 4619 4635
subst 4480 655 1 4636 1443
subst 4240 225 5 4465 4637
subst 4217 558 17 4221 4638
mp 412 1443 4639
intro 4640
mp 3590 4197 4641
intro 4642
dne 4643
intro 4644
intro 4645
intro 4646
gen 4647
gen 4648
gen 4649
mp 2146 1443 4650
mp 2803 4651 1443
intro 4652
mp 2806 3588 4653
intro 4654
mp 2809 3518 4655
intro 4656
mp 2812 3460 4657
intro 4658
mp 3458 3459 4659
intro 4660
intro 4661
mp 3258 1443 1443
intro 4663
intro 4664
mp 3260 1443 4665
intro 4666
dne 4667
mp 3258 4662 4668
intro 4669
mp 2803 1443 1443
intro 4671
intro 4672
mp 3260 1443 4673
intro 4674
dne 4675
mp 2803 4670 4676
intro 4677
mp 3261 4678 1443
mp 3398 1443 4679
intro 4680
gen 4681
mp 3263 1443 4682
intro 4683
dne 4684
mp 3353 1443 4685
intro 4686
gen 4687
mp 3266 3323 4688
intro 4689
dne 4690
mp 2818 3250 4691
intro 4692
mp 2821 2892 4693
intro 4694
mp 2891 1443 4695
intro 4696
gen 4697
mp 2841 2855 4698
intro 4699
dne 4700
intro 4701
mp 1206 1443 1443
intro 4703
intro 4704
mp 1208 1443 4705
intro 4706
dne 4707
mp 1206 4702 4708
intro 4709
mp 1191 1443 1443
intro 4711
intro 4712
mp 1208 1443 4713
intro 4714
dne 4715
mp 1191 4710 4716
intro 4717
mp 1209 1443 1443
intro 4719
intro 4720
mp 1211 1443 4721
intro 4722
dne 4723
mp 1209 4718 4724
intro 4725
mp 373 1443 1443
intro 4727
intro 4728
mp 1211 1443 4729
intro 4730
dne 4731
mp 373 4726 4732
intro 4733
mp 1212 1443 1443
intro 4735
intro 4736
mp 1214 1443 4737
intro 4738
dne 4739
mp 1212 4734 4740
intro 4741
mp 356 1443 1443
intro 4743
intro 4744
mp 1214 1443 4745
intro 4746
dne 4747
mp 356 4742 4748
intro 4749
mp 1215 4750 1443
mp 2824 1443 4751
intro 4752
gen 4753
mp 1217 1443 4754
intro 4755
dne 4756
mp 2788 1443 4757
intro 4758
gen 4759
mp 1220 1443 4760
intro 4761
dne 4762
intro 4763
gen 4764
gen 4765
mp 1273 2755 4766
intro 4767
imp 4340 89
all 4769
imp 1158 89
all 4771
imp 4772 89
= 2136 285
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 283 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
all 4783
spec 513 567 1443
spec 4784 225 4785
spec 4773 5 4786
= 7 904
imp 4788 89
all 4789
imp 4790 89
+ 2993 5
= 567 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
= 169 3054
imp 4800 89
all 4801
imp 4802 89
+ 3059 17
= 515 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
= 7 3054
imp 4812 89
all 4813
imp 4814 89
+ 3059 5
= 515 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 104
imp 4811 4824
= 7 3108
imp 4826 89
all 4827
imp 4828 89
+ 3113 5
= 655 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 104
imp 3121 4838
all 4839
= 7 3157
imp 4841 89
all 4842
imp 4843 89
+ 3162 5
= 558 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4844 4850
imp 4851 89
imp 4852 104
imp 3170 4853
all 4854
all 4855
= 2136 314
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 312 4861
imp 4862 89
= 2136 326
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 325 4868
imp 4869 89
imp 4870 104
imp 4863 4871
all 4872
all 4873
all 4874
spec 339 225 1443
spec 4875 127 4876
spec 4856 17 4877
spec 4840 1 4878
spec 4825 5 4879
= 419 127
imp 4881 89
all 4882
imp 4883 89
= 224 225
imp 4885 89
all 4886
imp 4887 89
imp 3932 4823
imp 4888 4889
imp 3666 1126
imp 1111 4891
all 4892
spec 4893 17 1443
spec 4890 1 4894
mp 4884 4895 1443
mp 4340 4896 1443
mp 4799 4880 4897
mp 3001 4898 1443
subst 3932 1 5 4899 1443
mp 3710 1443 4900
intro 4901
gen 4902
mp 4770 4787 4903
intro 4904
dne 4905
intro 4906
intro 4907
intro 4908
gen 4909
gen 4910
gen 4911
gen 4912
gen 4913
gen 4914
gen 4915
mp 1183 4768 4916
intro 4917
imp 888 847
imp 808 4919
all 4920
+ 225 17
+ 4922 1
= 4923 5
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 808 4931
imp 4932 89
imp 4933 89
all 4934
+ 2360 1
= 4936 5
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 850 4941
imp 4942 89
imp 4943 89
imp 808 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
spec 860 113 1443
spec 4949 5 4950
= 169 515
imp 4952 89
all 4953
imp 4954 89
imp 4955 3284
all 4956
all 4957
imp 4958 89
imp 678 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1126 1079
imp 1111 4968
all 4969
all 4970
imp 4971 89
all 4972
+ 225 1
= 4974 5
imp 4975 89
all 4976
imp 4977 89
= 8 225
imp 4979 89
all 4980
imp 4981 89
imp 4982 847
imp 808 4983
all 4984
+ 567 1
= 4986 5
imp 4987 89
all 4988
imp 4989 89
imp 1158 1079
imp 4955 4991
all 4992
all 4993
imp 4994 89
all 4995
imp 4996 89
imp 4990 4997
imp 4985 4998
imp 808 4999
+ 515 1
= 5001 5
imp 5002 89
all 5003
imp 5004 89
imp 3666 1079
imp 1016 5006
all 5007
all 5008
imp 5009 89
all 5010
imp 5011 89
imp 5005 5012
imp 850 5013
imp 808 5014
all 5015
= 3209 5
imp 5017 89
all 5018
imp 5019 89
imp 4011 1079
imp 1016 5021
all 5022
all 5023
imp 5024 89
all 5025
imp 5026 89
imp 5020 5027
imp 850 5028
imp 808 5029
all 5030
all 5031
spec 1092 127 1443
spec 5032 112 5033
spec 5016 17 5034
spec 5000 1 5035
mp 808 5036 1443
mp 4921 5037 1443
= 4974 4922
imp 5039 89
all 5040
imp 5041 89
= 4986 2360
imp 5043 89
all 5044
imp 5045 89
imp 4940 4990
imp 5046 5047
= 5001 17
imp 5049 89
all 5050
imp 5051 89
imp 108 5005
imp 5052 5053
all 5054
+ 127 5
spec 125 127 1443
spec 5055 5056 5057
spec 5048 1 5058
= 5056 5056
spec 5040 5 1443
refl 5056
law 5062
mp 5060 5061 5063
intro 5064
mp 5042 5059 5065
mp 4927 5066 1443
mp 4978 5038 5067
= 169 655
imp 5069 89
all 5070
imp 5071 89
imp 3666 292
imp 5072 5073
all 5074
all 5075
imp 5076 89
imp 1321 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
* 226 112
s 5086
= 224 5087
imp 5088 89
all 5089
imp 5090 89
* 1 5087
+ 5092 127
= 5 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5091 5098
imp 5099 89
= 7 901
imp 5101 89
all 5102
imp 5103 89
* 1 901
+ 5105 5
= 127 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
= 112 5106
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5104 5118
imp 5119 89
imp 5113 5120
imp 4955 5121
all 5122
all 5123
imp 5124 89
imp 5100 5125
imp 5126 89
imp 5127 89
all 5128
imp 4982 936
imp 808 5130
all 5131
= 8 567
imp 5133 89
all 5134
imp 5135 89
imp 5136 1002
imp 808 5137
all 5138
* 568 127
s 5140
= 169 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 17
= 5 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
= 225 1024
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 1022 5159
imp 5160 89
imp 5161 1038
imp 5072 5162
all 5163
all 5164
imp 5165 89
imp 5154 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 843 5171
imp 5139 5172
imp 998 5173
imp 843 892
imp 808 5175
all 5176
= 5 2994
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 2992 5182
imp 5183 89
= 567 1119
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 1117 5189
imp 5190 89
= 112 1119
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 1117 5196
imp 5197 89
imp 5191 5198
imp 1016 5199
all 5200
all 5201
imp 5202 89
imp 5184 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 888 5208
imp 5177 5209
imp 884 5210
all 5211
spec 1054 1 1443
spec 1053 5 5213
spec 5212 112 5214
spec 5174 17 5215
mp 804 5216 1443
mp 5132 5217 1443
= 4936 17
imp 5219 89
all 5220
imp 5221 89
= 113 2360
imp 5223 89
all 5224
imp 5225 89
+ 515 127
= 128 5227
imp 5228 89
all 5229
imp 5230 89
+ 5227 1
= 5232 5
imp 5233 89
all 5234
imp 5235 89
imp 5236 1064
imp 5231 5237
= 4974 17
imp 5239 89
all 5240
imp 5241 89
imp 108 4978
imp 5242 5243
all 5244
spec 125 17 1443
spec 5245 4922 5246
spec 5238 5 5247
+ 17 225
= 5249 4922
spec 5224 225 1443
= 113 3283
spec 15 17 1443
spec 5252 225 5253
mp 5250 5251 5254
intro 5255
mp 5226 5248 5256
mp 5222 5257 1443
mp 117 5218 5258
= 169 558
imp 5260 89
all 5261
imp 5262 89
imp 3897 292
imp 5263 5264
all 5265
all 5266
imp 5267 89
imp 2306 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
spec 5274 1 1443
imp 1158 5120
imp 4955 5278
all 5279
all 5280
imp 5281 89
imp 5100 5282
imp 5283 89
spec 5080 17 1443
mp 5100 1443 1443
= 419 655
imp 5287 89
all 5288
imp 5289 89
* 246 567
s 5291
= 7 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 5
= 225 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
= 127 5298
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5296 5310
imp 5311 89
imp 5305 5312
imp 5290 5313
= 225 1119
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 1117 5319
imp 5320 89
imp 5191 5321
imp 5263 5322
all 5323
spec 5324 5 1443
spec 5314 1 5325
mp 4955 5326 1443
* 246 558
s 5328
= 7 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 5
= 2136 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 5305
imp 5290 5343
imp 3897 5191
imp 5263 5345
all 5346
spec 5347 5 1443
spec 5344 1 5348
mp 4955 5349 1443
mp 1158 5350 1443
mp 5113 5327 5351
intro 5352
intro 5353
gen 5354
gen 5355
mp 5281 5286 5356
intro 5357
mp 5284 5285 5358
intro 5359
mp 5082 5277 5360
intro 5361
intro 5362
mp 5124 1443 1443
intro 5364
intro 5365
mp 5126 1443 5366
intro 5367
dne 5368
mp 5124 5363 5369
intro 5370
intro 5286
intro 5372
mp 5126 1443 5373
intro 5374
dne 5375
mp 5100 5371 5376
intro 5377
mp 5127 5378 1443
mp 5276 1443 5379
intro 5380
gen 5381
mp 5129 5259 5382
intro 5383
dne 5384
mp 5085 1443 5385
intro 5386
gen 5387
mp 4973 5068 5388
intro 5389
dne 5390
intro 5391
mp 4927 1443 1443
intro 5393
intro 5394
mp 4929 1443 5395
intro 5396
dne 5397
mp 4927 5392 5398
intro 5399
mp 4921 1443 1443
intro 5401
intro 5402
mp 4929 1443 5403
intro 5404
dne 5405
mp 4921 5400 5406
intro 5407
mp 4930 1443 1443
intro 5409
intro 5410
mp 4932 1443 5411
intro 5412
dne 5413
mp 4930 5408 5414
intro 5415
mp 808 1443 1443
intro 5417
intro 5418
mp 4932 1443 5419
intro 5420
dne 5421
mp 808 5416 5422
intro 5423
mp 4933 5424 1443
mp 4967 1443 5425
intro 5426
gen 5427
mp 4935 4951 5428
intro 5429
dne 5430
gen 5431
gen 5432
gen 5433
gen 5434
mp 1143 4918 5435
intro 5436
= 169 127
imp 5438 89
all 5439
imp 5440 89
imp 1126 5120
imp 5441 5442
all 5443
all 5444
imp 5445 89
all 5446
imp 5447 89
imp 843 5448
all 5449
= 25 17
imp 5451 89
all 5452
imp 5453 89
spec 5449 5 1443
spec 92 5 1443
mp 5454 5455 5456
intro 5457
= 169 223
imp 5459 89
all 5460
imp 5461 89
imp 5462 5442
all 5463
all 5464
imp 5465 89
all 5466
imp 5467 89
imp 943 5468
imp 5449 5469
all 5470
= 2 17
imp 5472 89
all 5473
imp 5474 89
= 169 0
imp 5476 89
all 5477
imp 5478 89
imp 5479 1080
all 5480
all 5481
imp 5482 89
all 5483
imp 5484 89
imp 5475 5485
ind 5449
= 567 5106
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5104 5492
imp 5493 89
= 0 285
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 283 5499
imp 5500 89
imp 5494 5501
imp 5479 5502
all 5503
all 5504
spec 5483 0 1443
= 169 17
imp 5507 89
all 5508
imp 5509 89
spec 181 5 1443
= 419 0
imp 5512 89
all 5513
imp 5514 89
= 419 5
imp 5516 89
all 5517
imp 5518 89
imp 97 5519
imp 5515 5520
= 224 17
imp 5522 89
all 5523
imp 5524 89
imp 108 4102
imp 5525 5526
all 5527
spec 125 6 1443
spec 5528 0 5529
spec 5521 5 5530
mp 5479 5531 1443
spec 97 5 1443
mp 5475 5532 5533
mp 5510 5511 5534
intro 5535
dne 5536
intro 5537
intro 5538
gen 5539
gen 5540
mp 5505 5506 5541
intro 5542
intro 5543
mp 5486 5487 5544
mp 843 1443 1443
= 169 226
imp 5547 89
all 5548
imp 5549 89
imp 1158 1038
imp 5550 5551
all 5552
all 5553
imp 5554 89
all 5555
imp 5556 89
= 515 5298
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5296 5562
imp 5563 89
imp 5564 89
all 5565
imp 1126 89
all 5567
imp 5568 89
= 558 285
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 283 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
all 5579
spec 513 225 1443
spec 5580 127 5581
spec 5569 5 5582
= 169 568
imp 5584 89
all 5585
imp 5586 89
imp 3666 5198
imp 5587 5588
all 5589
all 5590
imp 5591 89
all 5592
imp 5593 89
= 169 3907
imp 5595 89
all 5596
imp 5597 89
+ 3912 17
= 5 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5321 5198
imp 1111 5607
all 5608
all 5609
imp 5610 89
imp 5606 5611
imp 5612 89
imp 5613 89
all 5614
= 341 225
imp 5616 89
all 5617
imp 5618 89
= 59 567
imp 5620 89
all 5621
imp 5622 89
imp 4982 5623
imp 808 5624
all 5625
* 226 567
s 5627
= 169 5628
imp 5629 89
all 5630
imp 5631 89
* 1 5628
+ 5633 17
= 5 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
= 567 1151
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 1149 5646
imp 5647 89
= 112 1151
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 1149 5653
imp 5654 89
imp 5648 5655
imp 4955 5656
all 5657
all 5658
imp 5659 89
imp 5641 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 4982 5665
imp 5626 5666
imp 5619 5667
= 341 567
imp 5669 89
all 5670
imp 5671 89
= 59 515
imp 5673 89
all 5674
imp 5675 89
imp 843 5676
imp 808 5677
all 5678
= 5 3703
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 3701 5684
imp 5685 89
= 515 3659
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 3657 5691
imp 5692 89
= 112 3659
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 3657 5698
imp 5699 89
imp 5693 5700
imp 1016 5701
all 5702
all 5703
imp 5704 89
imp 5686 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5136 5710
imp 5679 5711
imp 5672 5712
all 5713
= 655 1024
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 1022 5719
imp 5720 89
imp 5721 1038
imp 1016 5722
all 5723
all 5724
imp 5725 89
imp 1012 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 843 5731
imp 1005 5732
imp 998 5733
all 5734
all 5735
spec 1054 5 1443
spec 5736 112 5737
spec 5714 17 5738
spec 5668 1 5739
mp 884 5740 1443
= 8 515
imp 5742 89
all 5743
imp 5744 89
imp 5745 5623
imp 808 5746
spec 5747 1 1443
mp 808 5748 1443
= 128 567
imp 5750 89
all 5751
imp 5752 89
= 25 225
imp 5754 89
all 5755
imp 5756 89
imp 4978 108
imp 5757 5758
spec 125 1 1443
spec 124 112 5760
spec 5759 225 5761
mp 888 5762 1443
mp 5753 5763 1443
mp 5136 5749 5764
intro 5765
intro 5766
gen 5767
mp 895 5741 5768
= 5001 127
imp 5770 89
all 5771
imp 5772 89
= 25 655
imp 5774 89
all 5775
imp 5776 89
imp 5020 108
imp 5777 5778
spec 124 567 5760
spec 5779 112 5780
* 223 515
s 5782
= 7 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 5
= 655 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
= 8 655
imp 5797 89
all 5798
imp 5799 89
imp 5796 5800
= 8 558
imp 5802 89
all 5803
imp 5804 89
imp 1158 5805
all 5806
= 8 2136
imp 5808 89
all 5809
imp 5810 89
imp 4780 5811
all 5812
all 5813
spec 1059 567 1443
spec 5814 225 5815
spec 5807 17 5816
spec 5801 1 5817
mp 5564 5818 1443
mp 5745 5781 5819
mp 5773 5820 1443
mp 888 5769 5821
= 169 516
imp 5823 89
all 5824
imp 5825 89
imp 3897 5655
imp 5826 5827
all 5828
all 5829
imp 5830 89
all 5831
imp 5832 89
spec 5831 1 1443
= 5 225
imp 5835 89
= 419 515
imp 5837 89
all 5838
imp 5839 89
= 567 4845
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 4844 5845
imp 5846 89
= 127 4845
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 4844 5852
imp 5853 89
imp 5847 5854
imp 5840 5855
= 225 3659
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 3657 5861
imp 5862 89
imp 5693 5863
imp 5072 5864
all 5865
spec 5866 5 1443
spec 5856 1 5867
mp 1111 5868 1443
= 7 3820
imp 5870 89
all 5871
imp 5872 89
+ 3825 5
= 2207 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 5847
imp 5840 5882
imp 3957 5693
imp 5072 5884
all 5885
spec 5886 5 1443
spec 5883 1 5887
mp 1111 5888 1443
mp 3666 5889 1443
mp 5321 5869 5890
intro 5891
= 25 567
imp 5893 89
all 5894
imp 5895 89
= 17 1
imp 5897 89
imp 5898 5519
imp 121 5899
spec 210 5 1443
spec 5900 225 5901
= 419 6
imp 5903 89
all 5904
imp 5905 89
imp 5906 121
spec 831 5 1443
spec 5907 225 5908
mp 5587 5909 1443
mp 5896 5902 5910
mp 5836 5911 1443
mp 1111 5892 5912
mp 5198 1443 5913
intro 5914
* 6 655
s 5916
= 169 5917
imp 5918 89
all 5919
imp 5920 89
* 1 5917
+ 5922 17
= 127 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5921 5928
imp 5929 89
= 1 17
refl 5
law 5932
subst 5931 5 225 1443 5933
* 568 558
s 5935
= 7 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 5
= 2136 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
* 516 655
s 5950
= 7 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 5
= 127 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
= 224 5936
imp 5965 89
all 5966
imp 5967 89
+ 5941 127
= 2136 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
* 516 2136
s 5977
= 1309 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 225
= 2207 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
= 7 5978
imp 5992 89
all 5993
imp 5994 89
+ 5983 5
= 2207 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
= 127 1
imp 6003 6004
imp 5991 6005
* 725 2207
s 6007
= 169 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 17
= 3354 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
= 7 6008
imp 6022 89
all 6023
imp 6024 89
+ 6013 5
= 3354 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 6033 104
imp 6021 6034
all 6035
* 246 3354
s 6037
= 169 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 17
= 3813 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
= 7 6038
imp 6052 89
all 6053
imp 6054 89
+ 6043 5
= 3813 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 104
imp 6051 6064
all 6065
all 6066
= 3936 314
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 312 6072
imp 6073 89
= 3936 326
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 325 6079
imp 6080 89
imp 6081 104
imp 6074 6082
all 6083
all 6084
all 6085
spec 339 558 1443
spec 6086 655 6087
spec 6067 225 6088
spec 6036 112 6089
spec 6006 1 6090
mp 5976 6091 1443
mp 5949 6092 1443
subst 5964 112 1 6093 1443
intro 6094
* 6 2136
s 6096
= 169 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 17
= 2207 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
= 1 567
refl 225
law 6112
subst 6111 225 5 5934 6113
subst 6110 5 225 6114 1443
mp 5949 6095 6115
subst 5930 225 5 5934 6116
mp 5198 1443 6117
intro 6118
mp 5836 5915 6119
intro 6120
dne 6121
intro 6122
intro 6123
gen 6124
gen 6125
mp 5591 5834 6126
intro 6127
intro 6128
mp 5610 1443 1443
intro 6130
intro 6131
mp 5612 1443 6132
intro 6133
dne 6134
mp 5610 6129 6135
intro 6136
mp 5606 1443 1443
intro 6138
intro 6139
mp 5612 1443 6140
intro 6141
dne 6142
mp 5606 6137 6143
intro 6144
mp 5613 6145 1443
mp 5833 1443 6146
intro 6147
gen 6148
mp 5615 5822 6149
intro 6150
dne 6151
mp 5594 1443 6152
intro 6153
gen 6154
mp 5566 5583 6155
intro 6156
dne 6157
mp 5557 1443 6158
intro 6159
gen 6160
mp 5447 5546 6161
intro 6162
dne 6163
intro 6164
= 25 168
imp 6166 89
all 6167
imp 6168 89
imp 186 108
imp 6169 6170
spec 124 193 5760
spec 6171 17 6172
spec 102 1 1443
mp 102 6173 6174
mp 943 6175 1443
mp 843 6165 6176
intro 6177
intro 6178
gen 6179
mp 5471 5545 6180
mp 5450 5458 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
mp 1093 5437 6189
intro 6190
mp 289 1443 1443
intro 6192
intro 6193
mp 291 1443 6194
intro 6195
dne 6196
+ 5 284
= 6198 127
spec 5755 284 1443
* 5 308
+ 17 6201
= 6202 1
= 1 225
refl 127
law 6205
subst 6204 127 285 1443 6206
= 25 42
spec 15 5 1443
spec 6208 284 6209
subst 6203 285 127 6207 6210
mp 6199 6200 6211
intro 6212
mp 5757 1443 6213
intro 6214
gen 6215
mp 288 6197 6216
intro 6217
dne 6218
intro 6219
gen 6220
gen 6221
gen 6222
gen 6223
mp 1060 6191 6224
intro 6225
= 7 127
imp 6227 89
all 6228
imp 6229 89
* 4450 1
* 3907 17
s 6232
= 6231 6233
imp 6234 89
all 6235
imp 6236 89
imp 6230 6237
all 6238
imp 6239 89
all 6240
imp 204 892
imp 808 6242
all 6243
* 6 567
s 6245
* 6246 1
* 5292 17
s 6248
= 6247 6249
imp 6250 89
all 6251
imp 6252 89
imp 943 6253
all 6254
imp 6255 89
all 6256
imp 6257 89
imp 6244 6258
imp 884 6259
spec 960 17 1443
spec 6260 5 6261
mp 998 6262 1443
mp 1005 6263 1443
= 419 3907
imp 6265 89
all 6266
imp 6267 89
+ 3912 112
= 5 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
imp 1126 5198
imp 1111 6277
all 6278
all 6279
imp 6280 89
imp 6276 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
* 308 5
s 6287
* 307 225
+ 6289 17
* 6288 6290
+ 225 6291
= 6292 314
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 312 6297
imp 6298 89
* 5628 112
s 6300
* 5627 515
+ 6302 127
* 6301 6303
+ 515 6304
= 6305 1024
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 1022 6310
imp 6311 89
imp 1031 6312
imp 1016 6313
all 6314
all 6315
imp 6316 89
imp 6299 6317
imp 6318 89
s 293
* 278 127
+ 6321 5
* 6320 6322
+ 127 6323
spec 6284 6324 1443
= 25 307
imp 6326 89
all 6327
imp 6328 89
imp 121 5906
spec 175 5 1443
spec 6330 278 6331
= 128 307
imp 6333 89
all 6334
imp 6335 89
= 25 127
imp 6337 89
all 6338
imp 6339 89
= 113 225
imp 6341 89
all 6342
imp 6343 89
imp 4978 121
imp 6344 6345
= 128 17
imp 6347 89
all 6348
imp 6349 89
imp 108 1064
imp 6350 6351
all 6352
spec 125 5 1443
spec 6353 112 6354
spec 6346 278 6355
mp 6340 6356 1443
+ 3461 1
= 6358 307
imp 6359 89
all 6360
imp 6361 89
= 128 3461
imp 6363 89
all 6364
imp 6365 89
= 4974 3484
imp 6367 89
all 6368
imp 6369 89
+ 3484 1
= 6371 5
imp 6372 89
all 6373
imp 6374 89
imp 6375 4978
imp 6370 6376
= 4986 17
imp 6378 89
all 6379
imp 6380 89
imp 108 4990
imp 6381 6382
all 6383
* 51 112
spec 125 112 1443
spec 6384 6385 6386
spec 6377 278 6387
= 112 6385
imp 6004 4978
spec 110 112 1443
spec 6390 6385 6391
= 1 3461
spec 56 112 1443
refl 6385
law 6395
subst 6393 6385 112 6394 6396
mp 6389 6392 6397
mp 6366 6388 6398
= 128 127
imp 6400 89
all 6401
imp 6402 89
= 341 223
imp 6404 89
all 6405
imp 6406 89
= 6371 231
imp 6408 89
all 6409
imp 6410 89
imp 4978 6411
imp 6407 6412
= 341 226
imp 6414 89
all 6415
imp 6416 89
+ 2959 1
= 6418 664
imp 6419 89
all 6420
imp 6421 89
imp 108 6422
imp 6417 6423
all 6424
= 6418 148
imp 6426 89
all 6427
imp 6428 89
imp 108 6429
imp 998 6430
all 6431
all 6432
spec 157 51 1443
spec 6433 168 6434
spec 6425 112 6435
spec 6413 112 6436
mp 1985 6437 2014
spec 92 112 1443
mp 6403 6438 6439
mp 6362 6399 6440
mp 6336 6357 6441
mp 6329 6332 6442
mp 312 1443 6443
* 1 6322
+ 6445 127
* 6446 279
+ 6447 5
= 6324 6448
spec 6294 6446 1443
s 975
* 6451 6290
+ 225 6452
* 1 6290
+ 6454 225
* 6455 308
+ 6456 17
= 6453 6457
* 3907 1
s 6459
* 3906 567
+ 6461 5
* 6460 6462
+ 567 6463
* 1 6462
+ 6465 567
* 6466 3907
+ 6467 5
= 6464 6468
all 6469
* 5628 1
s 6471
* 5627 17
+ 6473 5
* 6472 6474
+ 17 6475
* 1 6474
+ 6477 17
* 6478 5628
+ 6479 5
= 6476 6480
all 6481
all 6482
spec 973 278 1443
spec 6483 127 6484
spec 6470 5 6485
spec 6458 1 6486
mp 6449 6450 6487
intro 6488
mp 6296 6444 6489
intro 6490
mp 6299 1443 6491
* 1018 1
= 6493 6304
imp 6494 89
all 6495
imp 6496 89
* 3697 1
= 6498 5
imp 6499 89
all 6500
imp 6501 89
+ 655 5
= 6503 3703
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 3701 6508
imp 6509 89
imp 6502 6510
imp 3710 6511
+ 6461 112
* 6233 6513
= 169 3716
imp 6515 89
all 6516
imp 6517 89
+ 3721 17
= 558 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
* 3716 1
= 6527 5
imp 6528 89
all 6529
imp 6530 89
+ 558 5
= 6532 6519
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6518 6537
imp 6538 89
imp 6531 6539
imp 6526 6540
all 6541
= 169 5329
imp 6543 89
all 6544
imp 6545 89
+ 5334 17
= 2136 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
* 5329 1
= 6555 5
imp 6556 89
all 6557
imp 6558 89
+ 2136 5
= 6560 6547
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6546 6565
imp 6566 89
imp 6559 6567
imp 6554 6568
all 6569
all 6570
= 2207 314
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 312 6576
imp 6577 89
+ 2207 5
= 6579 314
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 312 6584
imp 6585 89
imp 979 6586
imp 6578 6587
all 6588
all 6589
all 6590
spec 993 567 1443
spec 6591 225 6592
spec 6571 5 6593
spec 6542 1 6594
spec 6512 6514 6595
mp 1031 6596 1443
= 6493 6301
imp 6598 89
all 6599
imp 6600 89
* 568 515
s 6602
* 6603 127
s 6604
= 6498 6605
imp 6606 89
all 6607
imp 6608 89
* 6605 5
= 6498 6610
imp 6611 89
all 6612
imp 6613 89
imp 6609 6614
= 6527 17
imp 6616 89
all 6617
imp 6618 89
= 6527 69
imp 6620 89
all 6621
imp 6622 89
imp 6619 6623
all 6624
spec 828 4450 1443
spec 6625 6233 6626
spec 6615 6513 6627
= 7 567
imp 6629 89
all 6630
imp 6631 89
* 6 515
s 6633
* 6634 1
= 6635 6605
imp 6636 89
all 6637
imp 6638 89
imp 6632 6639
spec 6640 5 1443
mp 1016 6641 1443
mp 6601 6628 6642
mp 6497 6597 6643
intro 6644
intro 6645
gen 6646
gen 6647
mp 6316 6492 6648
intro 6649
mp 6319 6325 6650
intro 6651
mp 6286 1443 6652
intro 6653
gen 6654
mp 6241 6264 6655
intro 6656
dne 6657
intro 6658
intro 6659
intro 6660
gen 6661
gen 6662
gen 6663
gen 6664
mp 1055 6226 6665
intro 6666
mp 312 1443 1443
intro 6668
intro 6669
mp 320 1443 6670
intro 6671
dne 6672
mp 312 1443 6673
mp 318 1443 1443
intro 6675
intro 6676
mp 320 1443 6677
intro 6678
dne 6679
+ 567 17
= 6681 6269
imp 6682 89
all 6683
imp 6684 89
= 6459 17
imp 6686 89
all 6687
+ 515 112
+ 5633 127
= 6689 6690
imp 6691 89
all 6692
imp 6693 89
* 8 3907
+ 6695 112
= 6681 6696
spec 6692 8 1443
* 18 5628
+ 6699 127
= 3283 6700
* 5 3907
+ 6702 112
= 1 515
refl 567
law 6705
subst 6704 567 6703 1443 6706
* 17 5628
+ 6708 127
+ 6709 1
= 6710 6700
* 5628 5
= 1 6712
refl 6459
law 6714
subst 6713 6459 17 1443 6715
subst 4218 17 6459 6716 4220
+ 6709 6712
= 6718 1
* 127 225
* 1 6720
* 1 225
* 5 6720
* 5 225
+ 6724 112
+ 6723 6725
+ 5 6726
+ 6722 6727
+ 6721 6728
+ 1 6729
= 1 6700
= 6700 1
+ 6723 6724
+ 5 6733
+ 6722 6734
+ 6721 6735
+ 1 6736
+ 6737 112
* 225 567
* 5 6739
* 5 567
* 17 6739
* 17 567
+ 6742 6743
+ 17 6744
+ 6741 6745
+ 6740 6746
+ 5 6747
+ 6748 127
= 6749 1
+ 6736 112
+ 1 6751
+ 6747 127
+ 5 6753
= 6754 8
= 6753 1
+ 6735 112
+ 6721 6757
+ 6746 127
+ 6740 6759
+ 6740 1
= 6760 6761
= 6759 1
+ 6734 112
+ 6722 6764
+ 6745 127
+ 6741 6766
+ 6741 1
= 6767 6768
= 6766 1
+ 6733 112
+ 5 6771
+ 6744 127
+ 17 6773
= 6774 25
+ 6744 1
+ 6743 1
+ 6742 6777
= 6776 6778
* 567 515
* 112 6780
+ 6781 5
+ 6782 1
+ 6781 8
= 6783 6784
all 6785
spec 23 6723 1443
spec 6786 6724 6787
spec 6779 112 6788
refl 6772
law 6790
subst 6775 6771 6726 6789 6791
+ 6745 1
+ 17 6776
= 6793 6794
+ 112 8
= 159 6796
all 6797
spec 23 5 1443
spec 6798 6733 6799
spec 6795 112 6800
subst 6770 6772 6727 6792 6801
refl 6765
law 6803
subst 6769 6764 6727 6802 6804
+ 6746 1
+ 6741 6793
= 6806 6807
* 17 515
+ 6809 5
+ 6810 1
+ 6809 8
= 6811 6812
all 6813
spec 23 6722 1443
spec 6814 6734 6815
spec 6808 112 6816
subst 6763 6765 6728 6805 6817
refl 6758
law 6819
subst 6762 6757 6728 6818 6820
+ 6747 1
+ 6740 6806
= 6822 6823
* 17 6780
+ 6825 5
+ 6826 1
+ 6825 8
= 6827 6828
all 6829
spec 23 6721 1443
spec 6830 6735 6831
spec 6824 112 6832
subst 6756 6758 6729 6821 6833
refl 6752
law 6835
subst 6755 6751 6729 6834 6836
+ 6748 1
+ 5 6822
= 6838 6839
spec 23 1 1443
spec 22 6736 6841
spec 6840 112 6842
subst 6750 6752 6730 6837 6843
+ 1 127
= 6700 6845
= 6699 1
+ 6720 225
+ 51 6848
* 13 6849
+ 6739 567
+ 51 6851
* 4222 6852
= 6853 1
+ 6721 6722
+ 1 6855
+ 6856 6734
+ 6740 6741
+ 5 6858
+ 6859 6745
= 6860 1
+ 6855 6734
+ 1 6862
+ 6858 6745
+ 5 6864
= 6865 8
+ 6858 1
+ 6740 6768
= 6867 6868
spec 6830 6722 6831
spec 6869 6734 6870
refl 6863
law 6872
subst 6866 6862 6736 6871 6873
+ 6859 1
+ 5 6867
= 6875 6876
spec 22 6855 6841
spec 6877 6734 6878
subst 6861 6863 6737 6874 6879
* 1 6849
* 5 6849
+ 6881 6882
* 5 6852
* 17 6852
+ 6884 6885
= 6886 1
+ 6856 6882
+ 6859 6885
= 6889 6875
= 6885 1
* 5 51
* 5 6848
+ 6892 6893
* 17 51
* 17 6851
+ 6895 6896
= 6897 1
+ 5 6893
+ 17 6896
= 6900 25
+ 6739 1
* 17 6902
+ 6742 70
= 6903 6904
* 112 8
+ 148 817
= 6906 6907
all 6908
spec 74 5 1443
spec 6909 6720 6910
spec 6905 225 6911
refl 6899
law 6913
subst 6901 6893 6733 6912 6914
+ 1 6896
= 6897 6916
spec 53 5 1443
refl 6894
law 6919
subst 6917 6892 5 6918 6920
subst 6898 6899 6734 6915 6921
* 17 341
+ 6895 70
= 6923 6924
spec 6909 51 6910
spec 6925 6848 6926
subst 6891 6894 6734 6922 6927
refl 6888
law 6929
subst 6890 6882 6734 6928 6930
+ 1 6885
= 6886 6932
= 6884 1
* 1 6848
+ 52 6935
* 5 6851
+ 6892 6937
= 6938 1
+ 1 6935
+ 5 6937
= 6941 8
* 5 6902
+ 6740 59
= 6943 6944
spec 74 1 1443
spec 73 6720 6946
spec 6945 225 6947
refl 6940
law 6949
subst 6942 6935 6855 6948 6950
+ 1 6937
= 6938 6952
spec 53 1 1443
refl 6936
law 6955
subst 6953 52 1 6954 6956
subst 6939 6940 6856 6951 6957
* 5 341
+ 6892 59
= 6959 6960
spec 73 51 6946
spec 6961 6848 6962
subst 6934 6936 6856 6958 6963
refl 6883
law 6965
subst 6933 6881 6856 6964 6966
subst 6887 6888 6857 6931 6967
* 4222 1
+ 59 70
= 6969 6970
spec 80 1 1443
spec 79 5 6972
spec 6971 6849 6973
subst 6854 6883 6857 6968 6974
subst 6854 6857 6737 6880 6975
* 13 3907
* 4222 5628
= 6978 6969
= 5628 1
+ 6848 51
+ 6851 51
= 6982 1
+ 51 225
+ 6720 6984
+ 6739 341
+ 51 6902
= 6986 6987
+ 6780 8
+ 6780 1
+ 5 6990
= 6989 6991
all 6992
spec 34 6720 1443
spec 6993 51 6994
spec 6988 225 6995
+ 225 51
+ 6720 6997
+ 567 51
+ 6739 6999
= 7000 6902
+ 1 567
= 4986 7002
spec 15 225 1443
spec 7003 51 7004
refl 6998
law 7006
subst 7001 6997 6984 7005 7007
+ 6851 1
+ 6739 4986
= 7009 7010
+ 6780 5
+ 7012 1
= 7013 6989
all 7014
spec 23 6720 1443
spec 7015 225 7016
spec 7011 51 7017
subst 6983 6998 6985 7008 7018
subst 6983 6985 6849 6996 7019
s 6848
= 1 6982
+ 6848 0
s 7023
+ 6851 0
s 7025
= 7026 193
add0 6848
law 7028
refl 7024
law 7030
subst 7027 7023 6848 7029 7031
addS 6848 0
law 7033
subst 6983 7024 7021 7032 7034
refl 6981
law 7036
subst 7022 6981 7021 7035 7037
= 5628 193
= 5627 1
+ 51 127
* 7041 225
* 6984 567
= 7043 1
+ 225 6720
spec 7003 6720 7004
+ 3484 6720
* 51 567
+ 7048 6739
+ 1 6739
= 7049 7050
spec 56 225 1443
refl 7047
law 7053
subst 7051 3484 225 7052 7054
* 6984 1
* 225 1
+ 55 7057
= 7056 7058
spec 1815 127 1816
spec 7059 225 7060
subst 7044 7047 7045 7055 7061
subst 7044 7045 6848 7046 7062
* 1 567
= 5627 7064
= 226 1
+ 127 51
+ 1 225
= 4974 7068
spec 15 127 1443
spec 7069 51 7070
= 1 6997
= 6997 1
+ 127 0
s 7074
+ 225 0
s 7076
= 7077 193
add0 127
law 7079
refl 7075
law 7081
subst 7078 7074 127 7080 7082
addS 127 0
law 7084
subst 7073 7075 223 7083 7085
refl 7067
law 7087
subst 7072 7067 223 7086 7088
subst 7066 7067 7041 7071 7089
refl 3906
law 7091
subst 7065 223 7041 7090 7092
subst 7040 7042 6848 7063 7093
refl 3907
law 7095
subst 7039 3906 6848 7094 7096
subst 6980 7021 6981 7038 7097
subst 6980 6981 6849 7020 7098
refl 6977
law 7100
subst 6979 3907 6849 7099 7101
= 6699 5633
spec 6208 1 6209
refl 6695
law 7105
subst 7103 8 13 7104 7106
subst 6847 6977 6850 7102 7107
subst 6847 6850 6737 6976 7108
refl 6696
law 7110
subst 6846 6695 6737 7109 7111
subst 6732 6738 6730 6844 7112
subst 6731 6696 6730 7113 7111
+ 6727 6856
+ 6743 127
+ 6742 7116
+ 17 7117
+ 7118 6859
= 7119 1
+ 6722 6726
+ 6721 7121
+ 1 7122
+ 5 7123
+ 6741 7117
+ 6740 7125
+ 5 7126
+ 17 7127
= 7128 1
+ 5 7122
+ 1 7130
+ 17 7126
+ 5 7132
= 7133 8
= 7132 1
+ 5 7121
+ 6721 7136
+ 17 7125
+ 6740 7138
= 7139 6761
+ 17 6768
+ 6741 25
= 7141 7142
+ 5 113
= 6796 7144
all 7145
spec 34 5 1443
spec 7146 6722 7147
spec 7143 6726 7148
refl 7137
law 7150
subst 7140 7136 6728 7149 7151
+ 17 6761
+ 6740 25
= 7153 7154
spec 7146 6721 7147
spec 7155 7121 7156
subst 7135 7137 6729 7152 7157
refl 7131
law 7159
subst 7134 7130 6729 7158 7160
spec 7146 1 7147
spec 32 7122 7162
subst 7129 7131 6730 7161 7163
+ 6726 6856
+ 5 7165
+ 7117 6859
+ 17 7167
= 7168 25
= 7167 1
+ 6722 6725
+ 6721 7171
+ 1 7172
+ 6723 7173
+ 6741 7116
+ 6740 7175
+ 5 7176
+ 6742 7177
= 7178 1
+ 6723 7172
+ 1 7180
+ 6742 7176
+ 5 7182
= 7183 8
= 7182 1
+ 6723 7171
+ 6721 7186
+ 6742 7175
+ 6740 7188
= 7189 6761
+ 6742 6768
+ 6742 1
+ 6741 7192
= 7191 7193
+ 6781 1
+ 5 7195
= 6784 7196
all 7197
spec 34 6723 1443
spec 7198 6722 7199
spec 7194 6725 7200
refl 7187
law 7202
subst 7190 7186 7121 7201 7203
+ 6742 6761
+ 6740 7192
= 7205 7206
spec 7198 6721 7199
spec 7207 7171 7208
subst 7185 7187 7122 7204 7209
refl 7181
law 7211
subst 7184 7180 7122 7210 7212
+ 6742 8
+ 5 7192
= 7214 7215
spec 7198 1 7199
spec 7216 7172 7217
subst 7179 7181 7123 7213 7218
+ 6725 6856
+ 6723 7220
+ 7116 6859
+ 6742 7222
= 7223 7192
= 7222 1
+ 6722 112
+ 6721 7226
+ 1 7227
+ 6724 7228
+ 6741 127
+ 6740 7230
+ 5 7231
+ 6743 7232
= 7233 1
+ 6724 7227
+ 1 7235
+ 6743 7231
+ 5 7237
= 7238 8
= 7237 1
+ 6724 7226
+ 6721 7241
+ 6743 7230
+ 6740 7243
= 7244 6761
+ 6743 6768
+ 6741 6777
= 7246 7247
* 112 515
+ 7249 8
+ 7249 1
+ 5 7251
= 7250 7252
all 7253
spec 34 6724 1443
spec 7254 6722 7255
spec 7248 112 7256
refl 7242
law 7258
subst 7245 7241 7171 7257 7259
+ 6743 6761
+ 6740 6777
= 7261 7262
spec 7254 6721 7255
spec 7263 7226 7264
subst 7240 7242 7172 7260 7265
refl 7236
law 7267
subst 7239 7235 7172 7266 7268
+ 6743 8
+ 5 6777
= 7270 7271
spec 7254 1 7255
spec 7272 7227 7273
subst 7234 7236 7173 7269 7274
+ 112 6856
+ 6724 7276
+ 127 6859
+ 6743 7278
= 7279 6777
= 7278 1
+ 112 6855
+ 1 7282
+ 127 6858
+ 5 7284
= 7285 8
= 7284 1
+ 112 6722
+ 6721 7288
+ 127 6741
+ 6740 7290
= 7291 6761
= 128 6845
spec 15 112 1443
spec 7293 6722 7294
refl 7289
law 7296
subst 7292 7288 7226 7295 7297
+ 127 6761
+ 6740 128
= 7299 7300
+ 225 8
+ 5 4974
= 7302 7303
all 7304
spec 34 112 1443
spec 7305 6721 7306
spec 7301 6722 7307
subst 7287 7289 7227 7298 7308
refl 7283
law 7310
subst 7286 7282 7227 7309 7311
+ 127 8
+ 5 128
= 7313 7314
spec 7305 1 7306
spec 7315 6855 7316
subst 7281 7283 7228 7312 7317
refl 7277
law 7319
subst 7280 7276 7228 7318 7320
+ 7116 1
+ 6743 128
= 7322 7323
+ 7249 5
+ 7325 1
= 7326 7250
all 7327
spec 23 6724 1443
spec 7328 112 7329
spec 7324 6856 7330
subst 7225 7277 7229 7321 7331
subst 7225 7229 7173 7275 7332
refl 7221
law 7334
subst 7224 7220 7173 7333 7335
+ 7117 1
+ 6742 7322
= 7337 7338
spec 6786 6725 6787
spec 7339 6856 7340
subst 7170 7221 7174 7336 7341
subst 7170 7174 7123 7219 7342
refl 7166
law 7344
subst 7169 7165 7123 7343 7345
+ 7118 1
+ 17 7337
= 7347 7348
spec 6798 6726 6799
spec 7349 6856 7350
subst 7120 7166 7124 7346 7351
subst 7120 7124 6730 7164 7352
+ 6727 6459
+ 7118 6712
= 7355 7347
= 6712 1
* 6849 1
* 6852 5
= 7359 1
* 6848 1
+ 55 7361
* 6851 5
+ 342 7363
= 7364 1
+ 1 7361
+ 5 7363
= 7367 8
= 7363 1
* 6720 1
+ 7370 7057
* 6739 5
* 567 5
+ 7372 7373
= 7374 1
+ 6721 7057
+ 6740 7373
= 7377 6761
* 567 1
= 7379 7064
spec 66 225 1443
spec 7380 1 7381
refl 7376
law 7383
subst 7378 7057 6722 7382 7384
+ 1 7373
= 7374 7386
= 7372 1
* 127 6722
* 225 6741
= 7390 1
* 1 127
* 7392 225
* 6724 1
* 5 7057
= 7394 7395
spec 86 1 1443
spec 85 127 7397
spec 7396 225 7398
* 127 1
* 7400 225
* 225 5
* 7402 567
= 7403 7064
= 7057 6722
spec 66 127 1443
spec 7405 1 7406
refl 7401
law 7408
subst 7404 7400 7392 7407 7409
= 1 7403
* 7402 1
* 225 59
= 7412 7413
* 7373 1
* 567 59
= 7415 7416
all 7417
spec 86 127 1443
spec 7418 1 7419
spec 7414 225 7420
subst 7411 7401 7389 7421 7409
subst 7391 7401 7393 7410 7422
subst 7391 7393 6721 7399 7423
* 127 7057
* 225 7373
= 7426 7057
refl 7425
law 7428
subst 7427 7057 6722 7382 7429
* 6739 1
* 225 7379
= 7431 7432
spec 7418 225 7419
spec 7433 1 7434
subst 7388 7425 7389 7430 7435
subst 7388 7389 6721 7424 7436
refl 7371
law 7438
subst 7387 7370 6721 7437 7439
subst 7375 7376 6855 7385 7440
* 6851 1
+ 7431 7379
= 7442 7443
* 7012 1
* 6780 1
+ 7446 59
= 7445 7447
all 7448
spec 80 6720 1443
spec 7449 225 7450
spec 7444 1 7451
subst 7369 7371 6855 7441 7452
refl 7366
law 7454
subst 7368 7361 6855 7453 7455
+ 1 7363
= 7364 7457
spec 56 1 1443
refl 7362
law 7460
subst 7458 55 1 7459 7461
subst 7365 7366 6856 7456 7462
* 6852 1
+ 55 7442
= 7464 7465
spec 1815 6848 1816
spec 7466 1 7467
subst 7360 7362 6856 7463 7468
= 6712 64
subst 7470 3907 6849 7099 6715
subst 7357 7358 6856 7469 7471
refl 7354
law 7473
subst 7356 6459 6856 7472 7474
+ 1 6712
= 6718 7476
= 6709 1
= 6709 6845
= 6708 1
= 6708 70
refl 6702
law 7482
subst 7481 3907 6849 7099 7483
subst 7480 6882 6734 6928 7484
refl 6703
law 7486
subst 7479 6702 6734 7485 7487
subst 7478 6764 6727 6802 7488
+ 6703 6459
refl 7490
law 7491
subst 7477 6703 6727 7489 7492
subst 6719 7354 7115 7475 7493
subst 6719 7115 6730 7353 7494
subst 6719 6730 6696 7114 7495
subst 6711 6459 17 6717 7496
subst 6701 6703 567 6707 7497
mp 6697 6698 7498
intro 7499
mp 6694 1443 7500
intro 7501
gen 7502
mp 6688 1443 7503
intro 7504
dne 7505
mp 6685 1443 7506
intro 7507
gen 7508
mp 317 6680 7509
intro 7510
dne 7511
mp 984 6674 7512
intro 7513
intro 7514
intro 7515
gen 7516
gen 7517
gen 7518
gen 7519
gen 7520
mp 994 6667 7521
intro 7522
* 127 112
+ 7524 17
* 1094 7525
+ 112 7526
= 7527 1
* 5 112
* 1 7529
* 17 112
* 1 7531
* 112 112
* 17 7533
* 1 7534
+ 17 7531
+ 5 7536
+ 7535 7537
+ 7532 7538
+ 7530 7539
+ 64 7540
* 5 7525
+ 7542 112
* 7543 223
+ 7544 17
= 1 7545
= 7545 1
+ 7535 7536
+ 7532 7548
+ 7530 7549
+ 64 7550
+ 7551 5
* 5 17
* 17 127
* 5 7554
* 112 127
* 5 7556
* 127 127
* 112 7558
* 5 7559
+ 112 7556
+ 7560 7561
+ 7557 7562
+ 7555 7563
+ 7553 7564
+ 7565 17
= 7566 1
+ 7550 5
+ 64 7568
+ 7564 17
+ 7553 7570
+ 7553 1
= 7571 7572
= 7570 1
+ 7549 5
+ 7530 7575
+ 7563 17
+ 7555 7577
+ 7555 1
= 7578 7579
= 7577 1
+ 7548 5
+ 7532 7582
+ 7562 17
+ 7557 7584
+ 7557 1
= 7585 7586
= 7584 1
+ 7536 5
+ 7535 7589
+ 7561 17
+ 7560 7591
+ 7560 1
= 7592 7593
= 7591 1
+ 5 7531
+ 17 7596
+ 112 25
+ 17 113
= 7598 7599
all 7315
spec 34 17 1443
spec 7601 5 7602
spec 7600 7531 7603
+ 7531 5
+ 17 7605
+ 7556 17
+ 112 7607
= 7608 113
+ 7556 1
+ 1 7556
= 7610 7611
spec 15 7531 1443
spec 7612 5 7613
refl 7606
law 7615
subst 7609 7605 7596 7614 7616
+ 7561 1
+ 112 7610
= 7618 7619
+ 5056 1
= 7621 7313
all 7622
spec 23 17 1443
spec 7623 7531 7624
spec 7620 5 7625
subst 7595 7606 7597 7617 7626
subst 7595 7597 7537 7604 7627
refl 7590
law 7629
subst 7594 7589 7537 7628 7630
+ 7562 1
+ 7560 7618
= 7632 7633
* 225 225
* 127 7635
* 17 7636
+ 7637 5
+ 7638 1
+ 7637 8
= 7639 7640
all 7641
spec 23 7535 1443
spec 7642 7536 7643
spec 7634 5 7644
subst 7588 7590 7538 7631 7645
refl 7583
law 7647
subst 7587 7582 7538 7646 7648
+ 7563 1
+ 7557 7632
= 7650 7651
* 17 6720
+ 7653 5
+ 7654 1
+ 7653 8
= 7655 7656
all 7657
spec 23 7532 1443
spec 7658 7548 7659
spec 7652 5 7660
subst 7581 7583 7539 7649 7661
refl 7576
law 7663
subst 7580 7575 7539 7662 7664
+ 7564 1
+ 7555 7650
= 7666 7667
* 112 225
* 17 7669
+ 7670 5
+ 7671 1
+ 7670 8
= 7672 7673
all 7674
spec 23 7530 1443
spec 7675 7549 7676
spec 7668 5 7677
subst 7574 7576 7540 7665 7678
refl 7569
law 7680
subst 7573 7568 7540 7679 7681
+ 7565 1
+ 7553 7666
= 7683 7684
+ 7605 1
+ 7531 8
= 7686 7687
all 7688
spec 23 64 1443
spec 7689 7550 7690
spec 7685 5 7691
subst 7567 7569 7541 7682 7692
= 7545 42
= 7544 1
+ 7532 17
+ 64 7696
+ 51 112
* 7697 7698
+ 7557 112
+ 7553 7700
* 7701 7041
= 7702 1
+ 64 7530
+ 7704 7549
+ 7553 7555
+ 7706 1
+ 7553 7579
= 7707 7708
spec 7689 7530 7690
spec 7709 7549 7710
* 64 7698
* 7696 7698
+ 7712 7713
* 7553 7041
* 7700 7041
+ 7715 7716
= 7717 1
+ 7704 7713
+ 7706 7716
= 7720 7707
= 7716 1
+ 7532 7535
+ 7723 7536
+ 7557 7560
+ 7725 1
+ 7557 7593
= 7726 7727
spec 7658 7535 7659
spec 7728 7536 7729
* 7532 7698
* 17 7698
+ 7731 7732
* 7557 7041
* 112 7041
+ 7734 7735
= 7736 1
+ 7723 7732
+ 7725 7735
= 7739 7726
= 7735 1
+ 6895 7531
* 112 51
+ 7743 7556
= 7744 7611
spec 53 17 1443
refl 7742
law 7747
subst 7745 6895 17 7746 7748
* 112 341
+ 7743 817
= 7750 7751
* 127 8
* 127 5
+ 7754 7400
= 7753 7755
all 7756
spec 74 17 1443
spec 7757 51 7758
spec 7752 112 7759
subst 7741 7742 7536 7749 7760
refl 7738
law 7762
subst 7740 7732 7536 7761 7763
+ 1 7735
= 7736 7765
= 7734 1
* 7532 51
* 7532 112
+ 7768 7769
* 7557 51
* 7557 127
+ 7771 7772
= 7773 1
+ 7532 7769
+ 7557 7772
= 7776 7586
= 7772 1
* 7531 112
* 1 7779
* 7556 127
* 5 7781
= 7782 59
* 7556 1
* 112 7400
= 7784 7785
* 7754 1
* 127 59
= 7787 7788
all 7789
spec 86 17 1443
spec 7790 112 7791
spec 7786 112 7792
refl 7780
law 7794
subst 7783 7779 7534 7793 7795
* 7557 1
* 5 7784
= 7797 7798
spec 85 7531 7397
spec 7799 112 7800
subst 7778 7780 7535 7796 7801
refl 7775
law 7803
subst 7777 7769 7535 7802 7804
+ 1 7772
= 7773 7806
spec 53 7532 1443
refl 7770
law 7809
subst 7807 7768 7532 7808 7810
subst 7774 7775 7723 7805 7811
* 7557 341
+ 7771 7797
= 7813 7814
* 7653 8
* 7653 5
* 7653 1
+ 7817 7818
= 7816 7819
all 7820
spec 74 7532 1443
spec 7821 51 7822
spec 7815 112 7823
subst 7767 7770 7723 7812 7824
refl 7733
law 7826
subst 7766 7731 7723 7825 7827
subst 7737 7738 7724 7764 7828
* 7700 1
+ 7797 817
= 7830 7831
* 7654 1
+ 7818 59
= 7833 7834
all 7835
spec 80 7532 1443
spec 7836 17 7837
spec 7832 7698 7838
subst 7722 7733 7724 7829 7839
subst 7722 7724 7549 7730 7840
refl 7719
law 7842
subst 7721 7713 7549 7841 7843
+ 1 7716
= 7717 7845
= 7715 1
* 64 51
* 64 112
+ 7848 7849
* 7553 51
* 7553 127
+ 7851 7852
= 7853 1
+ 64 7849
+ 7553 7852
= 7856 7572
* 7553 1
* 5 70
= 7858 7859
spec 85 5 7397
spec 7860 112 7861
refl 7855
law 7863
subst 7857 7849 7530 7862 7864
+ 1 7852
= 7853 7866
spec 53 64 1443
refl 7850
law 7869
subst 7867 7848 64 7868 7870
subst 7854 7855 7704 7865 7871
* 7553 341
+ 7851 7858
= 7873 7874
* 7531 8
* 7531 5
* 7531 1
+ 7877 7878
= 7876 7879
all 7880
spec 74 64 1443
spec 7881 51 7882
spec 7875 112 7883
subst 7847 7850 7704 7872 7884
refl 7714
law 7886
subst 7846 7712 7704 7885 7887
subst 7718 7719 7705 7844 7888
* 7701 1
+ 7858 7830
= 7890 7891
* 7605 1
+ 7878 59
= 7893 7894
all 7895
spec 80 64 1443
spec 7896 7696 7897
spec 7892 7698 7898
subst 7703 7714 7705 7889 7899
subst 7703 7705 7551 7711 7900
* 7697 246
* 7701 223
= 7903 7890
= 223 1
+ 112 51
spec 7293 51 7294
= 1 7067
= 7067 1
+ 112 0
s 7910
= 7075 193
add0 112
law 7913
refl 7911
law 7915
subst 7912 7910 112 7914 7916
addS 112 0
law 7918
subst 7909 7911 246 7917 7919
refl 7906
law 7921
subst 7908 7906 246 7920 7922
subst 7905 7906 7698 7907 7923
refl 7902
law 7925
subst 7904 246 7698 7924 7926
* 1 223
= 7544 7928
= 7543 1
+ 64 7532
+ 7931 17
+ 7553 7557
+ 7933 1
+ 7553 7586
= 7934 7935
spec 7689 7532 7690
spec 7936 17 7937
= 7543 3283
= 7542 1
* 1 7596
* 5 25
+ 7553 59
= 7942 7943
spec 73 5 6946
spec 7944 7531 7945
= 7542 59
= 7525 1
= 7525 42
= 7400 7392
spec 66 112 1443
spec 7950 17 7951
refl 963
law 7953
subst 7949 873 7531 7952 7954
subst 7948 7605 7596 7614 7955
refl 966
law 7957
subst 7947 963 7596 7956 7958
subst 7940 7941 7931 7946 7959
refl 967
law 7961
subst 7939 966 7931 7960 7962
subst 7930 7932 7697 7938 7963
refl 968
law 7965
subst 7929 967 7697 7964 7966
subst 7695 7902 7699 7927 7967
subst 7695 7699 7551 7901 7968
refl 969
law 7970
subst 7694 968 7551 7969 7971
subst 7547 7552 7541 7693 7972
subst 7546 969 7541 7973 7971
+ 7535 7596
+ 7532 7975
+ 7530 7976
+ 64 7977
+ 17 7978
+ 17 7556
+ 7560 7980
+ 7557 7981
+ 7555 7982
+ 7553 7983
+ 112 7984
= 7985 1
+ 17 7977
+ 64 7987
+ 112 7983
+ 7553 7989
= 7990 7572
= 7989 1
+ 17 7976
+ 7530 7993
+ 112 7982
+ 7555 7995
= 7996 7579
= 7995 1
+ 17 7975
+ 7532 7999
+ 112 7981
+ 7557 8001
= 8002 7586
= 8001 1
+ 7535 7597
+ 112 7980
+ 7560 8006
= 8007 7593
refl 8005
law 8009
subst 8008 7597 7537 7604 8010
+ 112 7593
+ 7560 113
= 8012 8013
spec 7601 7535 7602
spec 8014 7596 8015
subst 8004 8005 7538 8011 8016
refl 8000
law 8018
subst 8003 7999 7538 8017 8019
+ 112 7586
+ 7557 113
= 8021 8022
spec 7601 7532 7602
spec 8023 7975 8024
subst 7998 8000 7539 8020 8025
refl 7994
law 8027
subst 7997 7993 7539 8026 8028
+ 112 7579
+ 7555 113
= 8030 8031
spec 7601 7530 7602
spec 8032 7976 8033
subst 7992 7994 7540 8029 8034
refl 7988
law 8036
subst 7991 7987 7540 8035 8037
+ 112 7572
+ 7553 113
= 8039 8040
spec 7601 64 7602
spec 8041 7977 8042
subst 7986 7988 7541 8038 8043
= 7527 113
= 7526 1
* 1 112
+ 1 8047
+ 51 8048
* 8049 7596
* 5 127
+ 5 8051
+ 51 8052
* 8053 7980
= 8054 1
+ 7530 7723
+ 64 8056
+ 7596 8057
+ 7555 7725
+ 7553 8059
+ 7980 8060
= 8061 1
+ 7535 7531
+ 7532 8063
+ 7530 8064
+ 64 8065
+ 5 8066
+ 7560 7556
+ 7557 8068
+ 7555 8069
+ 7553 8070
+ 17 8071
= 8072 1
+ 5 8065
+ 64 8074
+ 17 8070
+ 7553 8076
= 8077 7572
= 8076 1
+ 5 8064
+ 7530 8080
+ 17 8069
+ 7555 8082
= 8083 7579
= 8082 1
+ 5 8063
+ 7532 8086
+ 17 8068
+ 7557 8088
= 8089 7586
+ 17 7593
+ 7560 25
= 8091 8092
spec 7146 7535 7147
spec 8093 7531 8094
refl 8087
law 8096
subst 8090 8086 7975 8095 8097
+ 17 7586
+ 7557 25
= 8099 8100
spec 7146 7532 7147
spec 8101 8063 8102
subst 8085 8087 7976 8098 8103
refl 8081
law 8105
subst 8084 8080 7976 8104 8106
+ 17 7579
+ 7555 25
= 8108 8109
spec 7146 7530 7147
spec 8110 8064 8111
subst 8079 8081 7977 8107 8112
refl 8075
law 8114
subst 8078 8074 7977 8113 8115
+ 17 7572
+ 7553 25
= 8117 8118
spec 7146 64 7147
spec 8119 8065 8120
subst 8073 8075 7978 8116 8121
+ 7531 8057
+ 5 8123
+ 7556 8060
+ 17 8125
= 8126 25
= 8125 1
+ 7531 8056
+ 64 8129
+ 7556 8059
+ 7553 8131
= 8132 7572
= 8131 1
+ 7531 7723
+ 7530 8135
+ 7556 7725
+ 7555 8137
= 8138 7579
= 8137 1
+ 7531 7535
+ 7532 8141
+ 7556 7560
+ 7557 8143
= 8144 7586
spec 7612 7535 7613
refl 8142
law 8147
subst 8145 8141 8063 8146 8148
+ 7556 7586
+ 7557 7610
= 8150 8151
+ 6720 8
+ 6720 1
+ 5 8154
= 8153 8155
all 8156
spec 34 7531 1443
spec 8157 7532 8158
spec 8152 7535 8159
subst 8140 8142 8064 8149 8160
refl 8136
law 8162
subst 8139 8135 8064 8161 8163
+ 7556 7579
+ 7555 7610
= 8165 8166
spec 8157 7530 8158
spec 8167 7723 8168
subst 8134 8136 8065 8164 8169
refl 8130
law 8171
subst 8133 8129 8065 8170 8172
+ 7556 7572
+ 7553 7610
= 8174 8175
spec 8157 64 8158
spec 8176 8056 8177
subst 8128 8130 8066 8173 8178
refl 8124
law 8180
subst 8127 8123 8066 8179 8181
+ 7980 1
+ 17 7610
= 8183 8184
spec 6798 7531 6799
spec 8185 8057 8186
subst 8062 8124 8067 8182 8187
subst 8062 8067 7978 8122 8188
* 51 7596
* 8048 7596
+ 8190 8191
* 51 7980
* 8052 7980
+ 8193 8194
= 8195 1
+ 7596 8191
+ 7980 8194
= 8198 8183
= 8194 1
+ 7530 7535
+ 7931 8201
+ 7555 7560
+ 7933 8203
= 8204 1
+ 7532 8201
+ 64 8206
+ 7557 8203
+ 7553 8208
= 8209 7572
+ 7557 7579
+ 7555 7586
= 8211 8212
+ 7653 1
+ 5 8214
= 7656 8215
all 8216
spec 34 7532 1443
spec 8217 7530 8218
spec 8213 7535 8219
refl 8207
law 8221
subst 8210 8206 8056 8220 8222
spec 7936 8201 7937
subst 8205 8207 8057 8223 8224
* 8047 7596
+ 7941 8226
* 5 7980
* 8051 7980
+ 8228 8229
= 8230 1
+ 7931 8226
+ 7933 8229
= 8233 7934
= 8229 1
* 8047 5
* 8047 7531
+ 8236 8237
* 8051 17
* 8051 7556
+ 8239 8240
= 8241 1
+ 7530 8237
+ 7555 8240
= 8244 7579
= 8240 1
* 112 7531
* 1 8247
* 127 7556
* 5 8249
= 8250 59
= 8249 1
* 873 112
* 7524 127
= 8254 7392
refl 8253
law 8256
subst 8255 873 7531 7952 8257
= 1 8254
* 7524 1
* 127 817
= 8260 8261
all 7414
spec 86 112 1443
spec 8263 17 8264
spec 8262 112 8265
subst 8259 8253 8247 8266 8257
subst 8252 8253 7779 8258 8267
subst 8252 7779 7534 7793 8268
refl 8248
law 8270
subst 8251 8247 7534 8269 8271
* 8051 1
* 5 7400
= 8273 8274
spec 85 112 7397
spec 8275 7531 8276
subst 8246 8248 7535 8272 8277
refl 8243
law 8279
subst 8245 8237 7535 8278 8280
+ 1 8240
= 8241 8282
= 8239 1
* 1 148
* 5 146
= 8286 59
spec 7950 5 7951
refl 8285
law 8289
subst 8287 148 7529 8288 8290
spec 8275 5 8276
subst 8284 8285 7530 8291 8292
refl 8238
law 8294
subst 8283 8236 7530 8293 8295
subst 8242 8243 8201 8281 8296
* 8051 25
+ 8239 8273
= 8298 8299
* 17 225
* 8301 8
* 8301 5
* 8301 1
+ 8303 8304
= 8302 8305
all 8306
spec 74 8047 1443
spec 8307 5 8308
spec 8300 7531 8309
subst 8235 8238 8201 8297 8310
refl 8232
law 8312
subst 8234 8226 8201 8311 8313
+ 1 8229
= 8230 8315
refl 8227
law 8317
subst 8316 7941 7931 7946 8318
subst 8231 8232 8202 8314 8319
* 8052 1
+ 59 8273
= 8321 8322
spec 79 8047 6972
spec 8323 7596 8324
subst 8200 8227 8202 8320 8325
subst 8200 8202 8057 8225 8326
refl 8197
law 8328
subst 8199 8191 8057 8327 8329
+ 1 8194
= 8195 8331
= 8193 1
* 51 7531
+ 342 8334
* 51 7556
+ 2959 8336
= 8337 1
+ 5 8334
+ 17 8336
= 8340 25
spec 56 7531 1443
refl 8339
law 8343
subst 8341 8334 7531 8342 8344
+ 1 8336
= 8337 8346
spec 56 5 1443
refl 8335
law 8349
subst 8347 342 5 8348 8350
subst 8338 8339 7596 8345 8351
* 51 25
+ 2959 55
= 8353 8354
spec 1795 5 1796
spec 8355 7531 8356
subst 8333 8335 7596 8352 8357
refl 8192
law 8359
subst 8332 8190 7596 8358 8360
subst 8196 8197 8058 8330 8361
* 8053 1
+ 55 8321
= 8363 8364
spec 1815 8048 1816
spec 8365 7596 8366
subst 8055 8192 8058 8362 8367
subst 8055 8058 7978 8189 8368
* 8049 963
* 8053 7525
= 8371 8363
refl 8370
law 8373
subst 8372 963 7596 7956 8374
* 1 7525
= 7526 8376
= 1094 1
+ 8048 51
+ 8052 51
= 8380 1
+ 51 8047
+ 1 8382
+ 5 341
= 8384 1764
spec 34 1 1443
spec 33 51 8386
spec 8385 8047 8387
+ 8047 51
+ 1 8389
+ 8051 51
+ 5 8391
= 8392 8
+ 8051 1
+ 1 8051
= 8394 8395
spec 15 8047 1443
spec 8396 51 8397
refl 8390
law 8399
subst 8393 8389 8382 8398 8400
+ 8052 1
+ 5 8394
= 8402 8403
spec 22 8047 6841
spec 8404 51 8405
subst 8381 8390 8383 8401 8406
subst 8381 8383 8049 8388 8407
s 8048
= 1 8380
+ 8048 0
s 8411
+ 8052 0
s 8413
= 8414 193
add0 8048
law 8416
refl 8412
law 8418
subst 8415 8411 8048 8417 8419
addS 8048 0
law 8421
subst 8381 8412 8409 8420 8422
refl 8379
law 8424
subst 8410 8379 8409 8423 8425
= 1094 193
= 231 1
* 7698 1
* 7041 5
= 8430 1
+ 55 817
+ 342 7754
= 8433 1
+ 1 817
+ 5 7754
= 8436 8
spec 7950 1 7951
refl 8435
law 8439
subst 8437 817 8047 8438 8440
+ 1 7754
= 8433 8442
refl 8432
law 8444
subst 8443 55 1 7459 8445
subst 8434 8435 8048 8441 8446
* 7041 1
+ 55 7400
= 8448 8449
spec 1815 112 1816
spec 8450 1 8451
subst 8431 8432 8048 8447 8452
= 231 64
refl 251
law 8455
subst 8454 246 7698 7924 8456
subst 8428 8429 8048 8453 8457
refl 962
law 8459
subst 8427 251 8048 8458 8460
subst 8378 8409 8379 8426 8461
subst 8378 8379 8049 8408 8462
refl 964
law 8464
subst 8377 962 8049 8463 8465
subst 8046 8370 8050 8375 8466
subst 8046 8050 7978 8369 8467
refl 965
law 8469
subst 8045 964 7978 8468 8470
subst 7528 7979 7541 8044 8471
subst 7528 7541 969 7974 8472
gen 8473
gen 8474
gen 8475
gen 8476
mp 974 7523 8477
intro 8478
imp 943 6237
all 8480
imp 8481 89
all 8482
imp 8483 89
imp 204 8484
all 8485
spec 8485 1 1443
spec 92 1 1443
mp 92 8487 8488
intro 8489
imp 263 6237
all 8491
imp 8492 89
all 8493
imp 8494 89
imp 219 8495
imp 8485 8496
all 8497
= 7 0
imp 8499 89
all 8500
imp 8501 89
imp 8502 952
all 8503
imp 8504 89
all 8505
imp 8506 89
imp 97 8507
ind 8485
* 6 112
s 8510
* 8511 1
* 279 0
s 8513
= 8512 8514
imp 8515 89
all 8516
imp 8517 89
imp 8502 8518
all 8519
spec 8505 0 1443
spec 181 1 1443
imp 97 186
imp 5479 8523
= 419 17
imp 8525 89
all 8526
imp 8527 89
imp 108 5519
imp 8528 8529
all 8530
spec 125 193 1443
spec 8531 0 8532
spec 8524 1 8533
mp 8502 8534 1443
spec 97 1 1443
mp 97 8535 8536
mp 180 8522 8537
intro 8538
dne 8539
intro 8540
gen 8541
mp 8520 8521 8542
intro 8543
intro 8544
mp 8508 8509 8545
spec 6171 5 6172
mp 102 8547 6174
mp 219 8548 1443
mp 204 1443 8549
= 7 223
imp 8551 89
all 8552
imp 8553 89
* 5628 17
s 8555
= 6247 8556
imp 8557 89
all 8558
imp 8559 89
imp 8554 8560
all 8561
imp 8562 89
all 8563
imp 8564 89
* 904 5
= 8566 6460
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
= 113 112
imp 8573 89
all 8574
imp 8575 89
* 1018 5
= 8577 6472
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 6230 8584
imp 6403 8585
imp 5626 8586
imp 5619 8587
imp 5136 5676
imp 808 8589
all 8590
* 1113 5
s 6498
= 8592 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 219 8600
imp 5757 8601
imp 8591 8602
imp 5672 8603
all 8604
= 341 515
imp 8606 89
all 8607
imp 8608 89
= 59 655
imp 8610 89
all 8611
imp 8612 89
imp 888 8613
imp 808 8614
all 8615
* 1145 5
* 3157 1
s 8618
= 8617 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 219 8626
imp 899 8627
imp 8616 8628
imp 8609 8629
all 8630
all 8631
spec 920 112 1443
spec 8632 17 8633
spec 8605 17 8634
spec 8588 5 8635
mp 884 8636 1443
mp 895 8637 1443
spec 92 17 1443
mp 8576 8638 8639
mp 1166 8640 1443
= 7 226
imp 8642 89
all 8643
imp 8644 89
* 6603 17
s 8646
= 6635 8647
imp 8648 89
all 8649
imp 8650 89
imp 8645 8651
all 8652
imp 8653 89
all 8654
imp 8655 89
= 7 568
imp 8657 89
all 8658
imp 8659 89
* 5917 1
* 5951 17
s 8662
= 8661 8663
imp 8664 89
all 8665
imp 8666 89
imp 8660 8667
all 8668
imp 8669 89
all 8670
imp 8671 89
* 127 8647
+ 8673 17
* 6603 8674
s 8675
= 6635 8676
imp 8677 89
all 8678
imp 8679 89
imp 8645 8680
all 8681
* 17 6460
+ 8683 1
spec 8670 8684 1443
* 1145 1
= 8686 5
imp 8687 89
all 8688
imp 8689 89
s 6712
* 6301 8691
* 112 8691
+ 8693 5
* 5628 8694
s 8695
= 1 8676
* 6603 1
s 8698
* 127 8699
+ 8700 1
* 6603 8701
s 8702
* 6605 8699
= 8703 8704
* 5951 1
s 8706
* 5 8707
+ 8708 1
* 5951 8709
s 8710
* 5951 5
s 8712
* 8713 8707
= 8711 8714
all 8715
spec 931 5628 1443
spec 8716 112 8717
spec 8705 5 8718
refl 8696
law 8720
subst 8697 8696 8692 8719 8721
= 1 127
imp 8723 89
* 6605 8647
= 6635 8725
imp 8726 89
all 8727
imp 8728 89
* 5951 225
s 8730
= 8686 8731
imp 8732 89
all 8733
imp 8734 89
* 8731 5
= 8686 8736
imp 8737 89
all 8738
imp 8739 89
imp 8735 8740
= 6555 17
imp 8742 89
all 8743
imp 8744 89
= 6555 69
imp 8746 89
all 8747
imp 8748 89
imp 8745 8749
all 8750
* 193 567
s 8752
spec 828 8753 1443
spec 8751 6301 8754
spec 8741 8691 8755
= 7 225
imp 8757 89
all 8758
imp 8759 89
= 8661 8731
imp 8761 89
all 8762
imp 8763 89
imp 6632 8764
spec 8765 1 1443
spec 210 1 1443
spec 209 127 8767
spec 831 1 1443
spec 830 127 8769
mp 8645 8770 1443
mp 4982 8768 8771
mp 8724 8772 1443
mp 8760 8766 8773
mp 6639 8756 8774
mp 8729 1443 8775
intro 8776
* 5951 112
s 8778
* 8731 8779
= 8661 8780
imp 8781 89
all 8782
imp 8783 89
= 1 5
refl 1
law 8786
subst 8785 1 127 1443 8787
* 568 655
s 8789
* 8790 1
= 8791 5
imp 8792 89
all 8793
imp 8794 89
* 8691 6301
= 1 8725
* 6605 1
* 1 6605
= 8798 8799
spec 66 6301 1443
spec 8800 8691 8801
refl 8692
law 8803
subst 8797 8692 8796 8802 8804
* 3108 1
= 8806 8647
imp 8807 89
all 8808
imp 8809 89
= 8791 8779
imp 8811 89
all 8812
imp 8813 89
* 8779 5
= 8791 8815
imp 8816 89
all 8817
imp 8818 89
imp 8814 8819
* 516 558
s 8821
* 8822 1
= 8823 17
imp 8824 89
all 8825
imp 8826 89
= 8823 69
imp 8828 89
all 8829
imp 8830 89
imp 8827 8831
all 8832
spec 828 3054 1443
spec 8833 8691 8834
spec 8820 6301 8835
* 3054 17
= 8837 8691
spec 8808 17 1443
mp 8838 8839 1443
intro 8840
mp 8810 8836 8841
subst 8795 8796 8692 8805 8842
subst 8784 127 1 8788 8843
mp 8729 1443 8844
intro 8845
mp 8724 8777 8846
intro 8847
dne 8848
subst 8690 8692 8696 8722 8849
intro 8850
gen 8851
mp 8682 8685 8852
intro 8853
mp 8672 1443 8854
intro 8855
gen 8856
mp 8569 1443 8857
intro 8858
dne 8859
mp 8656 1443 8860
intro 8861
gen 8862
mp 8572 8641 8863
intro 8864
dne 8865
mp 8565 1443 8866
intro 8867
gen 8868
mp 8483 8550 8869
intro 8870
dne 8871
intro 8872
intro 8873
gen 8874
mp 8498 8546 8875
mp 8486 8490 8876
intro 8877
intro 8878
gen 8879
gen 8880
mp 961 8479 8881
intro 8882
s 148
* 17 8884
+ 8885 5
* 112 8886
s 8887
= 8888 1
* 17 17
* 5 8890
* 1 8891
* 1 17
+ 8893 7553
+ 8892 8894
+ 51 8895
s 873
* 8897 8884
= 1 8898
= 8898 1
+ 51 7553
+ 51 8893
* 8901 8902
+ 51 7531
+ 51 7529
* 8904 8905
= 8906 1
+ 8892 7553
+ 8902 8908
* 5 7534
+ 8910 7531
+ 8905 8911
= 8912 1
+ 8893 8908
+ 51 8914
+ 7529 8911
+ 51 8916
= 8917 341
+ 8910 1
+ 7529 8919
+ 7529 1
+ 8910 8921
= 8920 8922
+ 7554 8
+ 7554 1
+ 5 8925
= 8924 8926
all 8927
spec 34 8893 1443
spec 8928 8892 8929
spec 8923 7553 8930
refl 8915
law 8932
subst 8918 8914 8895 8931 8933
+ 8905 1
+ 51 8921
= 8935 8936
spec 1766 8893 1767
spec 8937 8908 8938
subst 8913 8915 8896 8934 8939
* 51 8902
* 7553 8902
+ 8941 8942
* 51 8905
* 7531 8905
+ 8944 8945
= 8946 1
+ 8902 8942
+ 8905 8945
= 8949 8935
= 8945 1
+ 7553 8892
+ 7531 1
+ 1 7531
= 8953 8954
spec 15 7553 1443
spec 8955 8892 8956
* 7553 8893
+ 7851 8958
* 7531 51
* 7531 7529
+ 8960 8961
= 8962 1
+ 7553 8958
+ 7531 8961
= 8965 8953
= 8961 1
* 1 8890
* 5 8968
* 5 7533
* 17 8970
= 8971 1
* 64 8890
spec 7860 8890 7861
* 59 8890
* 69 7533
* 1 7533
= 8976 8977
= 70 8893
spec 66 5 1443
spec 8979 1 8980
refl 8975
law 8982
subst 8978 59 64 8981 8983
= 1 8976
* 148 1
* 112 59
= 8986 8987
all 8988
spec 86 5 1443
spec 8989 1 8990
spec 84 8890 8991
subst 8985 8975 8969 8992 8983
subst 8972 8975 8973 8984 8993
subst 8972 8973 8892 8974 8994
* 17 8893
* 5 8996
* 112 7529
* 17 8998
= 8999 70
= 8998 1
* 8893 17
* 7529 1
* 5 817
= 9003 9004
spec 85 17 7397
spec 9005 17 9006
* 70 17
* 148 112
= 9009 8047
= 817 8047
spec 66 17 1443
spec 9011 1 9012
refl 9008
law 9014
subst 9010 70 8893 9013 9015
= 1 9009
spec 7790 1 7791
spec 8988 17 9018
subst 9017 9008 8996 9019 9015
subst 9001 9008 9002 9016 9020
subst 9001 9002 8968 9007 9021
refl 8997
law 9023
subst 9000 8996 8968 9022 9024
* 17 817
= 7878 9026
spec 8989 17 8990
spec 9027 8893 9028
subst 8967 8997 8969 9025 9029
subst 8967 8969 8892 8995 9030
refl 8964
law 9032
subst 8966 8958 8892 9031 9033
+ 1 8961
= 8962 9035
spec 53 7553 1443
refl 8959
law 9038
subst 9036 7851 7553 9037 9039
subst 8963 8964 8952 9034 9040
* 7531 341
+ 8960 7878
= 9042 9043
* 7556 8
* 7556 5
+ 9046 7784
= 9045 9047
all 9048
spec 74 7553 1443
spec 9049 51 9050
spec 9044 8893 9051
subst 8951 8959 8952 9041 9052
subst 8951 8952 8908 8957 9053
refl 8948
law 9055
subst 8950 8942 8908 9054 9056
+ 1 8945
= 8946 9058
= 8944 1
* 51 8893
+ 1619 9061
* 51 7529
+ 1619 9063
= 9064 1
+ 51 9061
+ 51 9063
= 9067 341
spec 56 8893 1443
refl 9066
law 9070
subst 9068 9061 8893 9069 9071
+ 1 9063
= 9064 9073
refl 9062
law 9075
subst 9074 1619 51 1732 9076
subst 9065 9066 8902 9072 9077
spec 1791 8893 1797
subst 9060 9062 8902 9078 9079
refl 8943
law 9081
subst 9059 8941 8902 9080 9082
subst 8947 8948 8909 9057 9083
* 8904 1
+ 55 7878
= 9085 9086
spec 1815 7553 1816
spec 9087 8902 9088
subst 8907 8943 8909 9084 9089
subst 8907 8909 8896 8940 9090
* 8901 922
* 8904 8884
= 9093 9085
= 8884 1
+ 8893 51
+ 1 7529
= 8921 9097
spec 15 8893 1443
spec 9098 51 9099
s 8893
+ 7529 51
= 1 9102
= 9102 1
+ 8893 0
s 9105
+ 7529 0
s 9107
= 9108 193
add0 8893
law 9110
refl 9106
law 9112
subst 9109 9105 8893 9111 9113
addS 8893 0
law 9115
subst 9104 9106 9101 9114 9116
refl 9096
law 9118
subst 9103 9096 9101 9117 9119
= 8884 193
refl 922
law 9122
subst 9121 70 8893 9013 9123
subst 9095 9101 9096 9120 9124
subst 9095 9096 8902 9100 9125
refl 9092
law 9127
subst 9094 922 8902 9126 9128
* 1 8884
= 8898 9130
= 8897 1
+ 7553 51
spec 8955 51 8956
s 7553
+ 7531 51
= 1 9136
= 9136 1
+ 7553 0
s 9139
+ 7531 0
s 9141
= 9142 193
add0 7553
law 9144
refl 9140
law 9146
subst 9143 9139 7553 9145 9147
addS 7553 0
law 9149
subst 9138 9140 9135 9148 9150
refl 9133
law 9152
subst 9137 9133 9135 9151 9153
= 8897 193
spec 9011 5 9012
refl 927
law 9157
subst 9155 69 7553 9156 9158
subst 9132 9135 9133 9154 9159
subst 9132 9133 8901 9134 9160
refl 928
law 9162
subst 9131 927 8901 9161 9163
subst 8900 9092 8903 9129 9164
subst 8900 8903 8896 9091 9165
subst 8899 928 8896 9166 9163
+ 8895 51
+ 7529 7531
+ 8910 9169
+ 9170 51
= 9171 1
+ 51 8894
+ 8892 9173
+ 8910 341
+ 51 8919
= 9175 9176
* 17 7559
+ 9178 8
+ 9178 1
+ 5 9180
= 9179 9181
all 9182
spec 34 8892 1443
spec 9183 51 9184
spec 9177 8894 9185
+ 8894 51
+ 8892 9187
+ 9169 51
+ 8910 9189
= 9190 8919
= 9189 1
+ 8893 8901
+ 7529 341
= 9194 8936
spec 8928 51 8929
spec 9195 7553 9196
+ 8893 9133
+ 7529 9136
= 9199 8921
refl 9198
law 9201
subst 9200 9133 8901 9134 9202
+ 9169 1
+ 7529 8953
= 9204 9205
+ 7554 5
+ 9207 1
= 9208 8924
all 9209
spec 23 8893 1443
spec 9210 7553 9211
spec 9206 51 9212
subst 9192 9198 9193 9203 9213
subst 9192 9193 9173 9197 9214
refl 9188
law 9216
subst 9191 9187 9173 9215 9217
+ 9170 1
+ 8910 9204
= 9219 9220
+ 9178 5
+ 9222 1
= 9223 9179
all 9224
spec 23 8892 1443
spec 9225 8894 9226
spec 9221 51 9227
subst 9172 9188 9174 9218 9228
subst 9172 9174 8896 9186 9229
s 8895
= 1 9171
+ 8895 0
s 9233
+ 9170 0
s 9235
= 9236 193
add0 8895
law 9238
refl 9234
law 9240
subst 9237 9233 8895 9239 9241
addS 8895 0
law 9243
subst 9172 9234 9231 9242 9244
refl 9168
law 9246
subst 9232 9168 9231 9245 9247
= 8888 193
= 8887 1
* 1 7553
+ 9251 5
+ 1 9252
* 17 9253
* 5 7531
+ 9255 17
+ 5 9256
* 112 9257
= 9258 1
* 17 9252
+ 70 9260
* 112 9256
+ 148 9262
= 9263 1
+ 8893 9260
+ 7529 9262
= 9266 8921
= 9262 1
* 17 9251
+ 9269 69
* 112 9255
+ 9271 873
= 9272 1
+ 8892 69
+ 8910 873
= 9275 8919
refl 9274
law 9277
subst 9276 69 7553 9156 9278
+ 1 873
= 9272 9280
= 9271 1
* 17 7553
* 1 9283
* 5 8247
= 9285 59
= 8247 1
* 7553 17
spec 9027 17 9028
* 69 17
= 8253 8047
refl 9290
law 9292
subst 9291 69 7553 9156 9293
= 1 8253
* 873 1
* 112 70
= 9296 9297
spec 7790 5 7791
spec 9298 17 9299
subst 9295 9290 9283 9300 9293
subst 9287 9290 9288 9294 9301
subst 9287 9288 8891 9289 9302
refl 9284
law 9304
subst 9286 9283 8891 9303 9305
* 8893 7553
spec 9005 7553 9006
* 70 7553
* 148 7531
= 9310 7532
refl 9309
law 9312
subst 9311 70 8893 9013 9313
= 1 9310
spec 8988 7553 9018
subst 9315 9309 9269 9316 9313
subst 9282 9309 9307 9314 9317
subst 9282 9307 9284 9308 9318
subst 9282 9284 8892 9306 9319
refl 9270
law 9321
subst 9281 9269 8892 9320 9322
subst 9273 9274 8908 9279 9323
+ 9255 1
* 112 9325
+ 9271 817
= 9326 9327
spec 7757 9251 7758
spec 9328 5 9329
subst 9268 9270 8908 9324 9330
refl 9265
law 9332
subst 9267 9260 8908 9331 9333
+ 1 9262
= 9263 9335
refl 9261
law 9337
subst 9336 70 8893 9013 9338
subst 9264 9265 8914 9334 9339
spec 7757 1 7758
spec 6908 9252 9341
subst 9259 9261 8914 9340 9342
subst 9259 8914 8895 8931 9343
= 8887 817
= 8886 1
+ 9252 1
+ 9256 5
= 9348 1
+ 9251 13
+ 9255 8
+ 5 9325
= 9351 9352
* 17 7556
+ 9354 8
+ 9354 1
+ 5 9356
= 9355 9357
all 9358
spec 34 9251 1443
spec 9359 1 9360
spec 9353 5 9361
+ 9251 8
+ 9255 18
= 9364 9325
refl 9363
law 9366
subst 9365 8 13 7104 9367
+ 9256 1
+ 9255 25
= 9369 9370
+ 9354 5
+ 9372 1
= 9373 9355
all 9374
spec 23 9251 1443
spec 9375 5 9376
spec 9371 1 9377
subst 9349 9363 9350 9368 9378
subst 9349 9350 9253 9362 9379
= 8886 13
= 8885 1
* 5 8902
* 17 8905
= 9384 1
+ 5 9251
spec 6208 9251 6209
* 5 8893
+ 6892 9388
* 17 7529
+ 6895 9390
= 9391 1
+ 5 9388
+ 17 9390
= 9394 25
= 9390 1
* 64 17
spec 7860 17 7861
* 59 17
* 69 112
= 9400 8047
refl 9399
law 9402
subst 9401 59 64 8981 9403
= 1 9400
spec 84 17 8991
subst 9405 9399 9388 9406 9403
subst 9396 9399 9397 9404 9407
subst 9396 9397 9251 9398 9408
refl 9393
law 9410
subst 9395 9388 9251 9409 9411
+ 1 9390
= 9391 9413
refl 9389
law 9415
subst 9414 6892 5 6918 9416
subst 9392 9393 9386 9412 9417
spec 6925 8893 6926
subst 9385 9389 9386 9418 9419
subst 9385 9386 9252 9387 9420
= 8885 70
refl 923
law 9423
subst 9422 922 8902 9126 9424
subst 9382 9383 9252 9421 9425
refl 924
law 9427
subst 9381 923 9252 9426 9428
subst 9346 9347 9253 9380 9429
refl 925
law 9431
subst 9345 924 9253 9430 9432
subst 9250 9254 8895 9344 9433
refl 926
law 9435
subst 9249 925 8895 9434 9436
subst 8889 9231 9168 9248 9437
subst 8889 9168 8896 9230 9438
subst 8889 8896 928 9167 9439
gen 9440
gen 9441
gen 9442
mp 932 8883 9443
intro 9444
* 5292 5
* 3054 1
s 9447
= 9446 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 58 225
imp 9456 89
all 9457
spec 5625 193 1443
spec 490 1 1443
mp 490 9459 9460
= 113 127
imp 9462 89
all 9463
imp 9464 89
imp 1064 186
imp 5441 9466
spec 8531 17 8532
spec 9467 112 9468
+ 193 5
= 9470 17
spec 941 5 1443
+ 6 17
= 9473 1
+ 51 13
+ 168 5
= 1 9476
= 9476 1
+ 51 17
+ 9479 5
= 9480 1
+ 51 18
= 9482 341
refl 1764
law 9484
subst 9483 8 13 7104 9485
+ 9479 1
+ 51 25
= 9487 9488
spec 1766 5 1767
spec 9489 1 9490
subst 9481 1764 9475 9486 9491
= 9476 13
= 168 1
+ 5 51
spec 6208 51 6209
+ 17 51
= 1 9497
= 9497 1
+ 5 0
s 9500
+ 17 0
s 9502
= 9503 193
add0 5
law 9505
refl 9501
law 9507
subst 9504 9500 5 9506 9508
addS 5 0
law 9510
subst 9499 9501 6 9509 9511
refl 9495
law 9513
subst 9498 9495 6 9512 9514
subst 9494 9495 1762 9496 9515
refl 7
law 9517
subst 9493 6 1762 9516 9518
subst 9478 1763 9475 9492 9519
subst 9477 7 9475 9520 9518
+ 341 5
spec 1766 1 1767
spec 1765 5 9523
= 9473 42
= 6 1
spec 15 1 1443
spec 14 51 9527
= 1 9495
= 9495 1
s 1753
= 9501 193
add0 1
law 9533
refl 9531
law 9535
subst 9532 1753 1 9534 9536
addS 1 0
law 9538
subst 9530 9531 193 9537 9539
refl 1927
law 9541
subst 9529 1927 193 9540 9542
subst 9526 1927 341 9528 9543
refl 9470
law 9545
subst 9525 193 341 9544 9546
subst 9474 9522 9475 9524 9547
subst 9474 9475 7 9521 9548
subst 9474 7 17 1443 9549
mp 9471 9472 9550
intro 9551
mp 943 9469 9552
mp 9465 9553 1443
mp 6230 9461 9554
* 5783 5
s 8806
= 9556 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
* 5292 1
* 5291 5291
* 5291 9566
s 9567
= 9565 9568
imp 9569 89
all 9570
= 341 5291
imp 9572 89
all 9573
imp 9574 89
spec 871 900 1443
= 341 231
imp 9577 89
all 9578
imp 9579 89
imp 808 9580
imp 6407 9581
spec 815 168 1443
spec 9582 225 9583
mp 1985 9584 2014
mp 5672 9585 1443
mp 9575 9576 9586
* 226 655
s 9588
* 9589 5
s 8791
= 9590 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
* 223 17
* 223 5782
* 9599 9600
+ 9601 5
* 5783 9602
= 9603 9557
imp 9604 89
all 9605
imp 9606 89
* 246 5
* 246 5291
* 9608 9609
+ 9610 1
spec 9596 9611 1443
* 5292 9611
* 3054 9610
s 9614
= 9613 9615
spec 9605 9610 1443
= 9603 1
* 5292 9610
+ 9619 9565
* 5783 9601
+ 9621 9556
= 9622 1
+ 9619 9568
* 5782 5782
* 5782 9625
s 9626
+ 9621 9627
= 9628 1
* 1017 9610
s 9630
+ 9619 9631
* 3696 9601
s 9633
+ 9621 9634
= 9635 1
+ 5292 1017
* 9637 9610
s 9638
+ 5783 3696
* 9640 9601
s 9641
* 1 9601
s 9643
= 9642 9644
= 1 3108
= 3108 1
+ 246 168
* 9648 567
s 9649
+ 223 246
* 9651 515
s 9652
= 9653 1
+ 5291 1017
s 9655
= 1 9640
+ 5783 1
+ 5782 1
s 9659
= 9658 9660
spec 11 5291 1443
spec 9661 1017 9662
refl 9637
law 9664
subst 9657 9637 9656 9663 9665
= 9653 193
* 9651 1
+ 234 251
= 9668 9669
+ 226 5
* 9671 1
* 226 1
+ 9673 59
= 9672 9674
all 9675
spec 80 246 1443
spec 9676 168 9677
spec 9670 567 9678
refl 9650
law 9680
subst 9667 9649 9655 9679 9681
subst 9654 9656 9637 9666 9682
* 1 515
s 9684
= 3108 9685
+ 246 17
s 9687
= 1 9651
addS 246 17
law 9690
refl 9648
law 9692
subst 9689 9648 9688 9691 9693
= 226 193
+ 223 112
= 1 9696
refl 9687
law 9698
subst 9697 9687 127 1443 9699
refl 223
law 9701
subst 9695 127 9687 9700 9702
subst 7066 9688 9648 9694 9703
refl 3054
law 9705
subst 9686 223 9648 9704 9706
subst 9647 9650 9637 9683 9707
subst 9646 3054 9637 9708 9706
refl 9639
law 9710
subst 9645 9637 3054 9709 9711
+ 9619 9630
s 9713
+ 9621 9633
s 9715
= 9716 193
= 1 9641
* 9640 1
* 5783 1
* 3696 1
+ 9720 9721
= 9719 9722
+ 9589 5
* 9724 1
* 9589 1
+ 9726 59
= 9725 9727
all 9728
spec 80 5292 1443
spec 9729 1017 9730
spec 9723 9610 9731
refl 9638
law 9733
subst 9718 9638 9713 9732 9734
refl 9714
law 9736
subst 9717 9713 9638 9735 9737
addS 9619 9630
law 9739
subst 9636 9714 9639 9738 9740
subst 9636 9639 9615 9712 9741
+ 9621 193
= 9628 9743
= 1 9633
= 9633 1
* 168 9608
* 567 9609
* 9747 9748
* 515 9600
* 1 9750
= 9751 9626
* 246 9599
= 1 9753
= 9753 1
* 168 5
* 246 9756
* 246 17
* 223 9758
= 9759 234
refl 9757
law 9761
subst 9760 9756 567 1443 9762
+ 9255 7529
+ 7553 9764
+ 5 9765
= 1 9759
= 9759 1
+ 5 7553
* 7698 9769
* 7041 7536
= 9771 1
+ 9769 9764
+ 7536 1
+ 17 8953
= 9774 9775
spec 6798 7553 6799
spec 9776 9764 9777
* 51 9769
* 112 9769
+ 9779 9780
* 51 7536
* 127 7536
+ 9782 9783
= 9784 1
+ 9769 9780
+ 7536 9783
= 9787 9774
= 9783 1
+ 7529 9255
+ 1 7554
= 8925 9791
spec 15 7529 1443
spec 9792 9255 9793
* 112 7553
+ 148 9795
* 127 7531
+ 146 9797
= 9798 1
+ 7529 9795
+ 7554 9797
= 9801 8925
= 9797 1
* 5 873
* 17 7524
= 9805 70
refl 9804
law 9807
subst 9806 873 7531 7952 9808
* 7529 17
* 7554 1
* 17 7400
= 9811 9812
spec 8989 112 8990
spec 9813 17 9814
* 148 17
* 146 112
= 9817 8047
refl 9816
law 9819
subst 9818 148 7529 8288 9820
= 1 9817
* 146 1
* 127 70
= 9823 9824
spec 8263 5 8264
spec 9825 17 9826
subst 9822 9816 9795 9827 9820
subst 9803 9816 9810 9821 9828
subst 9803 9810 9804 9815 9829
subst 9803 9804 9255 9809 9830
refl 9800
law 9832
subst 9802 9795 9255 9831 9833
+ 1 9797
= 9798 9835
refl 9796
law 9837
subst 9836 148 7529 8288 9838
subst 9799 9800 9790 9834 9839
* 127 25
+ 146 7400
= 9841 9842
* 225 8
+ 7402 7057
= 9844 9845
all 9846
spec 74 112 1443
spec 9847 5 9848
spec 9843 7553 9849
subst 9789 9796 9790 9840 9850
subst 9789 9790 9764 9794 9851
refl 9786
law 9853
subst 9788 9780 9764 9852 9854
+ 1 9783
= 9784 9856
= 9782 1
* 51 7553
+ 342 9859
+ 2959 8334
= 9861 1
+ 5 9859
+ 17 8334
= 9864 25
spec 56 7553 1443
refl 9863
law 9867
subst 9865 9859 7553 9866 9868
+ 1 8334
= 9861 9870
refl 9860
law 9872
subst 9871 342 5 8348 9873
subst 9862 9863 9769 9869 9874
spec 8355 7553 8356
subst 9858 9860 9769 9875 9876
refl 9781
law 9878
subst 9857 9779 9769 9877 9879
subst 9785 9786 9773 9855 9880
spec 8450 9769 8451
subst 9772 9781 9773 9881 9882
subst 9772 9773 9766 9778 9883
* 7698 9756
* 7041 9758
= 9886 8448
= 9758 1
* 9479 5
* 7698 17
= 9890 1
+ 342 69
+ 2959 873
= 9893 1
+ 5 69
+ 17 873
= 9896 25
refl 9895
law 9898
subst 9897 69 7553 9156 9899
= 9893 9280
refl 9892
law 9902
subst 9901 342 5 8348 9903
subst 9894 9895 9769 9900 9904
= 8429 8432
spec 1815 17 1816
spec 9906 5 9907
subst 9891 9892 9769 9905 9908
= 9758 8893
= 246 1
spec 5252 51 5253
= 1 7906
= 7906 1
= 7911 193
add0 17
law 9916
refl 9503
law 9918
subst 9915 9502 17 9917 9919
addS 17 0
law 9921
subst 9914 9503 168 9920 9922
refl 9497
law 9924
subst 9913 9497 168 9923 9925
subst 9911 9497 9479 9912 9926
refl 9756
law 9928
subst 9910 168 9479 9927 9929
subst 9888 9889 9769 9909 9930
refl 9885
law 9932
subst 9887 9756 9769 9931 9933
* 1 9758
= 9759 9935
subst 9936 246 7698 7924 9762
subst 9768 9885 9770 9934 9937
subst 9768 9770 9766 9884 9938
subst 9767 9757 9766 9939 9762
+ 5 7529
* 9479 9941
+ 17 7554
* 7698 9943
= 9944 1
+ 7553 9255
+ 9941 9946
+ 7531 9354
+ 9943 9948
= 9949 1
+ 7529 9946
+ 5 9951
+ 7554 9948
+ 17 9953
= 9954 25
= 9953 1
+ 7553 9790
+ 7554 9354
+ 7531 9958
= 9959 8953
refl 9957
law 9961
subst 9960 9790 9764 9794 9962
+ 7554 8953
+ 7531 8925
= 9964 9965
+ 7669 8
+ 7669 1
+ 5 9968
= 9967 9969
all 9970
spec 34 7529 1443
spec 9971 7553 9972
spec 9966 9255 9973
subst 9956 9957 9765 9963 9974
refl 9952
law 9976
subst 9955 9951 9765 9975 9977
+ 9943 1
+ 17 8925
= 9979 9980
spec 6798 7529 6799
spec 9981 9946 9982
subst 9950 9952 9766 9978 9983
* 51 9941
* 17 9941
+ 9985 9986
* 51 9943
* 112 9943
+ 9988 9989
= 9990 1
+ 9941 9986
+ 9943 9989
= 9993 9979
= 9989 1
+ 69 9390
* 112 7554
+ 873 9997
= 9998 1
+ 7553 9390
+ 7531 9997
= 10001 8953
= 9997 1
* 7553 112
spec 9027 112 9028
* 873 127
= 10006 7392
refl 9400
law 10008
subst 10007 69 7553 9156 10009
= 1 10006
spec 9298 112 9299
subst 10011 9400 9390 10012 10009
subst 10003 9400 10004 10010 10013
subst 10003 10004 9255 10005 10014
refl 10000
law 10016
subst 10002 9390 9255 10015 10017
+ 1 9997
= 9998 10019
refl 9996
law 10021
subst 10020 69 7553 9156 10022
subst 9999 10000 9946 10018 10023
* 112 25
+ 873 817
= 10025 10026
spec 7757 5 7758
spec 10027 7529 10028
subst 9995 9996 9946 10024 10029
refl 9992
law 10031
subst 9994 9986 9946 10030 10032
+ 1 9989
= 9990 10034
= 9988 1
+ 342 9063
* 51 7554
+ 2959 10038
= 10039 1
+ 5 9063
+ 17 10038
= 10042 25
spec 56 7529 1443
refl 10041
law 10045
subst 10043 9063 7529 10044 10046
+ 1 10038
= 10039 10048
refl 10037
law 10050
subst 10049 342 5 8348 10051
subst 10040 10041 9941 10047 10052
spec 8355 7529 8356
subst 10036 10037 9941 10053 10054
refl 9987
law 10056
subst 10035 9985 9941 10055 10057
subst 9991 9992 9947 10033 10058
spec 9906 9941 9907
subst 9945 9987 9947 10059 10060
subst 9945 9947 9766 9984 10061
* 9479 9608
* 7698 9599
= 10064 8429
= 9599 1
* 7698 5
* 7041 17
= 10068 1
+ 342 148
+ 2959 146
= 10071 1
+ 5 148
+ 17 146
= 10074 25
refl 10073
law 10076
subst 10075 148 7529 8288 10077
+ 1 146
= 10071 10079
refl 10070
law 10081
subst 10080 342 5 8348 10082
subst 10072 10073 9941 10078 10083
spec 8450 5 8451
subst 10069 10070 9941 10084 10085
= 9599 8893
refl 9608
law 10088
subst 10087 246 7698 7924 10089
subst 10066 10067 9941 10086 10090
refl 10063
law 10092
subst 10065 9608 9941 10091 10093
* 1 9599
= 9753 10095
refl 9747
law 10097
subst 10096 168 9479 9927 10098
subst 9755 10063 9942 10094 10099
subst 9755 9942 9766 10062 10100
subst 9755 9766 9757 9940 10101
subst 9755 9757 5291 9763 10102
subst 9754 9747 5291 10103 10098
* 5782 1
= 10105 9626
= 1 9750
= 9750 1
* 567 246
* 10109 5291
* 515 223
* 10111 5782
* 1 5782
= 10112 10113
* 515 1
= 10115 9684
spec 66 567 1443
spec 10116 246 10117
refl 10110
law 10119
subst 10114 10109 5291 10118 10120
= 1 10112
* 10111 1
* 515 234
= 10123 10124
* 655 5
* 10126 1
* 655 59
= 10127 10128
all 10129
spec 86 567 1443
spec 10130 246 10131
spec 10125 5291 10132
subst 10122 10110 9748 10133 10120
subst 10108 10110 9566 10121 10134
refl 9748
law 10136
subst 10107 9748 9566 10135 10137
refl 9567
law 10139
subst 10106 9566 9748 10138 10140
subst 9752 5291 9747 10104 10141
* 9599 1
* 3696 10143
* 9753 10115
= 10144 10145
* 3715 59
* 655 1
* 231 10148
= 10147 10149
all 10150
* 2825 59
* 664 70
= 10152 10153
all 10154
all 10155
spec 879 168 1443
spec 10156 567 10157
spec 10151 9608 10158
spec 10146 9609 10159
subst 9746 9749 9567 10142 10160
refl 9630
law 10162
subst 9745 9630 9567 10161 10163
refl 9624
law 10165
subst 9744 9567 9630 10164 10166
subst 9629 9632 9615 9742 10167
+ 9621 1
= 9622 10169
refl 9620
law 10171
subst 10170 9565 9568 1443 10172
subst 9623 9624 9615 10168 10173
+ 9601 1
* 5783 10175
+ 9621 9720
= 10176 10177
* 9589 8
+ 9590 9726
= 10179 10180
all 10181
spec 74 5292 1443
spec 10182 9610 10183
spec 10178 1 10184
subst 9618 9620 9615 10174 10185
mp 9616 9617 10186
intro 10187
mp 9607 9612 10188
intro 10189
mp 9598 1443 10190
intro 10191
gen 10192
mp 9571 9587 10193
intro 10194
dne 10195
mp 9564 1443 10196
intro 10197
gen 10198
mp 9458 9555 10199
intro 10200
dne 10201
mp 9455 1443 10202
intro 10203
gen 10204
mp 218 1443 10205
intro 10206
dne 10207
intro 10208
intro 10209
intro 10210
intro 10211
gen 10212
gen 10213
gen 10214
gen 10215
mp 921 9445 10216
intro 10217
* 7524 69
= 10219 1
* 112 83
* 112 69
* 127 10222
= 10223 1
* 112 7859
* 146 148
= 1 10226
spec 9825 70 9826
refl 875
law 10229
subst 10227 875 10225 10228 10230
= 10223 7400
= 10222 1
* 17 148
= 1 10234
= 10234 1
= 10234 70
refl 7859
law 10238
subst 10237 70 8893 9013 10239
subst 10236 9388 9251 9409 10240
subst 10235 7859 9251 10241 10239
* 17 64
= 9795 1
* 1 69
= 9804 59
refl 10245
law 10247
subst 10246 69 7553 9156 10248
* 8893 5
spec 9005 5 9006
* 70 5
= 9816 8893
refl 10252
law 10254
subst 10253 70 8893 9013 10255
= 1 9816
spec 8988 5 9018
subst 10257 10252 10243 10258 10255
subst 10244 10252 10250 10256 10259
subst 10244 10250 10245 10251 10260
subst 10244 10245 9251 10249 10261
= 10222 817
refl 83
law 10264
subst 10263 59 64 8981 10265
subst 10233 10243 9251 10262 10266
subst 10233 9251 7859 10242 10267
refl 10221
law 10269
subst 10232 83 7859 10268 10270
subst 10224 10225 875 10231 10271
spec 8262 59 8265
subst 10220 10221 875 10272 10273
gen 10274
gen 10275
gen 10276
gen 10277
mp 880 10218 10278
intro 10279
spec 862 1 1443
mp 808 10281 1443
* 168 1
* 17 8890
s 10284
= 10283 10285
imp 10286 89
all 10287
imp 10288 89
s 59
* 6 10290
= 10291 866
spec 10287 10290 1443
s 64
* 193 10294
* 1 1
* 1 10296
s 10297
= 10295 10298
subst 5931 5 193 1443 5933
* 6 5
s 10301
* 4201 10302
= 10303 1
+ 10296 10297
+ 10296 10305
+ 10296 10306
+ 1 10307
+ 1 10308
+ 1 10309
+ 51 10310
+ 51 10311
* 193 193
* 193 10313
s 10314
* 6 6
* 6 10316
s 10317
= 1 10318
= 10318 1
+ 10311 51
+ 864 865
+ 864 10322
+ 864 10323
+ 5 10324
+ 5 10325
+ 5 10326
+ 51 10327
+ 10328 51
= 10329 1
+ 10310 51
+ 51 10331
+ 10327 51
+ 51 10333
= 10334 341
= 10333 1
+ 51 10309
+ 1 10337
spec 8385 10309 8387
+ 10309 51
+ 1 10340
+ 10326 51
+ 5 10342
= 10343 8
= 10342 1
+ 51 10308
+ 1 10346
spec 8385 10308 8387
+ 10308 51
+ 1 10349
+ 10325 51
+ 5 10351
= 10352 8
= 10351 1
+ 51 10307
+ 1 10355
spec 8385 10307 8387
+ 10307 51
+ 1 10358
+ 10324 51
+ 5 10360
= 10361 8
= 10360 1
+ 51 10306
+ 10296 10364
+ 864 341
+ 864 1
+ 51 10367
= 10366 10368
+ 8890 8
+ 8890 1
+ 5 10371
= 10370 10372
all 10373
spec 34 10296 1443
spec 10374 51 10375
spec 10369 10306 10376
+ 10306 51
+ 10296 10378
+ 10323 51
+ 864 10380
= 10381 10367
= 10380 1
+ 51 10305
+ 10296 10384
spec 10369 10305 10376
+ 10305 51
+ 10296 10387
+ 10322 51
+ 864 10389
= 10390 10367
= 10389 1
+ 51 10297
+ 10296 10393
spec 10369 10297 10376
+ 10297 51
+ 10296 10396
+ 865 51
+ 864 10398
= 10399 10367
+ 865 1
+ 1 865
= 10401 10402
spec 15 10297 1443
spec 10403 51 10404
refl 10397
law 10406
subst 10400 10396 10393 10405 10407
+ 10322 1
+ 864 10401
= 10409 10410
+ 8890 5
+ 10412 1
= 10413 10370
all 10414
spec 23 10296 1443
spec 10415 10297 10416
spec 10411 51 10417
subst 10392 10397 10394 10408 10418
subst 10392 10394 10384 10395 10419
refl 10388
law 10421
subst 10391 10387 10384 10420 10422
+ 10323 1
+ 864 10409
= 10424 10425
spec 10415 10305 10416
spec 10426 51 10427
subst 10383 10388 10385 10423 10428
subst 10383 10385 10364 10386 10429
refl 10379
law 10431
subst 10382 10378 10364 10430 10432
+ 10324 1
+ 864 10424
= 10434 10435
spec 10415 10306 10416
spec 10436 51 10437
subst 10363 10379 10365 10433 10438
subst 10363 10365 10355 10377 10439
refl 10359
law 10441
subst 10362 10358 10355 10440 10442
+ 10325 1
+ 5 10434
= 10444 10445
spec 22 10307 6841
spec 10446 51 10447
subst 10354 10359 10356 10443 10448
subst 10354 10356 10346 10357 10449
refl 10350
law 10451
subst 10353 10349 10346 10450 10452
+ 10326 1
+ 5 10444
= 10454 10455
spec 22 10308 6841
spec 10456 51 10457
subst 10345 10350 10347 10453 10458
subst 10345 10347 10337 10348 10459
refl 10341
law 10461
subst 10344 10340 10337 10460 10462
+ 10327 1
+ 5 10454
= 10464 10465
spec 22 10309 6841
spec 10466 51 10467
subst 10336 10341 10338 10463 10468
subst 10336 10338 10311 10339 10469
refl 10332
law 10471
subst 10335 10331 10311 10470 10472
+ 10328 1
+ 51 10464
= 10474 10475
spec 1766 10310 1767
spec 10476 51 10477
subst 10330 10332 10312 10473 10478
s 10311
= 1 10329
+ 10311 0
s 10482
+ 10328 0
s 10484
= 10485 193
add0 10311
law 10487
refl 10483
law 10489
subst 10486 10482 10311 10488 10490
addS 10311 0
law 10492
subst 10330 10483 10480 10491 10493
refl 10321
law 10495
subst 10481 10321 10480 10494 10496
= 10318 193
= 10317 1
+ 1 10296
+ 1 10500
+ 51 10501
* 341 10502
+ 5 864
+ 5 10504
+ 51 10505
* 1762 10506
= 10507 1
+ 1 10306
+ 10502 10509
+ 5 10323
+ 10506 10511
= 10512 1
+ 10501 10509
+ 51 10514
+ 10505 10511
+ 51 10516
= 10517 341
= 10516 1
+ 10500 10509
+ 1 10520
+ 10504 10511
+ 5 10522
= 10523 8
= 10522 1
+ 10296 10509
+ 1 10526
+ 864 10511
+ 5 10528
= 10529 8
+ 864 8
+ 5 10367
= 10531 10532
spec 10374 1 10375
spec 10533 10306 10534
refl 10527
law 10536
subst 10530 10526 10308 10535 10537
+ 10504 1
= 10539 10532
spec 22 10296 6841
spec 10540 10509 10541
subst 10525 10527 10309 10538 10542
refl 10521
law 10544
subst 10524 10520 10309 10543 10545
+ 10505 1
+ 5 10539
= 10547 10548
spec 22 10500 6841
spec 10549 10509 10550
subst 10519 10521 10310 10546 10551
refl 10515
law 10553
subst 10518 10514 10310 10552 10554
+ 10506 1
+ 51 10547
= 10556 10557
spec 1766 10501 1767
spec 10558 10509 10559
subst 10513 10515 10311 10555 10560
* 51 10502
* 1 10502
+ 10562 10563
* 51 10506
* 5 10506
+ 10565 10566
= 10567 1
+ 10502 10563
+ 10506 10566
= 10570 10556
= 10566 1
* 1 10501
+ 52 10573
* 5 10505
+ 6892 10575
= 10576 1
+ 1 10573
+ 5 10575
= 10579 8
= 10575 1
* 1 10500
+ 10296 10582
* 5 10504
+ 864 10584
= 10585 10367
* 5 8
+ 864 59
= 10587 10588
spec 73 1 6946
spec 10589 10296 10590
refl 10583
law 10592
subst 10586 10582 10305 10591 10593
spec 10589 10500 10590
subst 10581 10583 10306 10594 10595
refl 10578
law 10597
subst 10580 10573 10306 10596 10598
+ 1 10575
= 10576 10600
refl 10574
law 10602
subst 10601 52 1 6954 10603
subst 10577 10578 10509 10599 10604
spec 6961 10501 6962
subst 10572 10574 10509 10605 10606
refl 10569
law 10608
subst 10571 10563 10509 10607 10609
+ 1 10566
= 10567 10611
= 10565 1
* 51 10501
+ 1619 10614
* 51 10505
+ 1619 10616
= 10617 1
+ 51 10614
+ 51 10616
= 10620 341
= 10616 1
* 51 10500
+ 55 10623
* 51 10504
+ 342 10625
= 10626 1
+ 1 10623
+ 5 10625
= 10629 8
= 10625 1
* 51 10296
+ 55 10632
* 51 864
+ 342 10634
= 10635 1
+ 1 10632
+ 5 10634
= 10638 8
spec 56 10296 1443
refl 10637
law 10641
subst 10639 10632 10296 10640 10642
+ 1 10634
= 10635 10644
refl 10633
law 10646
subst 10645 55 1 7459 10647
subst 10636 10637 10500 10643 10648
spec 1795 1 1796
spec 1794 10296 10650
subst 10631 10633 10500 10649 10651
refl 10628
law 10653
subst 10630 10623 10500 10652 10654
+ 1 10625
= 10626 10656
refl 10624
law 10658
subst 10657 55 1 7459 10659
subst 10627 10628 10501 10655 10660
spec 1794 10500 10650
subst 10622 10624 10501 10661 10662
refl 10619
law 10664
subst 10621 10614 10501 10663 10665
+ 1 10616
= 10617 10667
refl 10615
law 10669
subst 10668 1619 51 1732 10670
subst 10618 10619 10502 10666 10671
spec 1791 10501 1797
subst 10613 10615 10502 10672 10673
refl 10564
law 10675
subst 10612 10562 10502 10674 10676
subst 10568 10569 10510 10610 10677
spec 1815 1 1816
spec 1814 10502 10679
subst 10508 10564 10510 10678 10680
subst 10508 10510 10311 10561 10681
* 341 10313
* 1762 10316
= 10684 1812
= 10316 1
* 341 341
* 1762 1762
= 10688 1
+ 341 10500
spec 1765 10500 9523
* 1 341
+ 1789 10692
* 51 1762
* 5 1762
+ 10694 10695
= 10696 1
+ 341 10692
+ 1762 10695
= 10699 1763
= 10695 1
+ 52 10296
+ 6892 864
+ 1 864
= 10703 10704
refl 10702
law 10706
subst 10705 52 1 6954 10707
spec 6961 1 6962
subst 10701 10702 10500 10708 10709
refl 10698
law 10711
subst 10700 10692 10500 10710 10712
+ 1 10695
= 10696 10714
= 10694 1
+ 1619 342
= 10717 1
+ 51 55
+ 51 342
= 10720 341
refl 10719
law 10722
subst 10721 55 1 7459 10723
+ 1 342
= 10717 10725
refl 1790
law 10727
subst 10726 1619 51 1732 10728
subst 10718 10719 341 10724 10729
spec 1791 1 1797
subst 10716 1790 341 10730 10731
refl 10693
law 10733
subst 10715 1789 341 10732 10734
subst 10697 10698 10690 10713 10735
spec 1814 341 10679
subst 10689 10693 10690 10736 10737
subst 10689 10690 10502 10691 10738
* 341 193
* 1762 6
= 10741 1812
refl 10740
law 10743
subst 10742 193 341 9544 10744
* 1 6
= 10316 10746
refl 10313
law 10748
subst 10747 193 341 9544 10749
subst 10686 10740 10687 10745 10750
subst 10686 10687 10502 10739 10751
refl 10683
law 10753
subst 10685 10313 10502 10752 10754
* 1 10316
= 10317 10756
refl 10314
law 10758
subst 10757 193 341 9544 10759
subst 10499 10683 10503 10755 10760
subst 10499 10503 10311 10682 10761
refl 10315
law 10763
subst 10498 10314 10311 10762 10764
subst 10320 10480 10321 10497 10765
subst 10320 10321 10312 10479 10766
subst 10319 10315 10312 10767 10764
+ 51 10500
* 1760 10769
+ 51 1762
+ 51 10504
* 10771 10772
= 10773 1
+ 1 10509
+ 51 10775
+ 10769 10776
+ 5 10511
+ 51 10778
+ 10772 10779
= 10780 1
+ 10500 10776
+ 51 10782
+ 10504 10779
+ 51 10784
= 10785 341
= 10784 1
+ 10296 10776
+ 1 10788
+ 864 10779
+ 5 10790
= 10791 8
= 10790 1
+ 10296 10775
+ 51 10794
+ 864 10778
+ 51 10796
= 10797 341
= 10796 1
spec 10533 10509 10534
subst 10799 10527 10309 10538 10800
refl 10795
law 10802
subst 10798 10794 10309 10801 10803
spec 10369 10775 10376
subst 10793 10795 10337 10804 10805
refl 10789
law 10807
subst 10792 10788 10337 10806 10808
spec 10540 10776 10541
subst 10787 10789 10338 10809 10810
subst 10787 10338 10311 10339 10811
refl 10783
law 10813
subst 10786 10782 10311 10812 10814
+ 10772 1
+ 51 10539
= 10816 10817
spec 1766 10500 1767
spec 10818 10776 10819
subst 10781 10783 10312 10815 10820
* 51 10769
* 341 10769
+ 10822 10823
* 51 10772
* 1762 10772
+ 10825 10826
= 10827 1
+ 10769 10823
+ 10772 10826
= 10830 10816
= 10826 1
+ 1 10305
+ 10769 10833
+ 5 10322
+ 10772 10835
= 10836 1
+ 10500 10833
+ 51 10838
+ 10504 10835
+ 51 10840
= 10841 341
= 10840 1
+ 10296 10833
+ 1 10844
+ 864 10835
+ 5 10846
= 10847 8
spec 10533 10305 10534
refl 10845
law 10850
subst 10848 10844 10509 10849 10851
spec 10540 10833 10541
subst 10843 10845 10775 10852 10853
refl 10839
law 10855
subst 10842 10838 10775 10854 10856
spec 10818 10833 10819
subst 10837 10839 10776 10857 10858
* 1 10769
+ 10822 10860
* 5 10772
+ 10825 10862
= 10863 1
+ 10769 10860
+ 10772 10862
= 10866 10816
= 10862 1
+ 52 10582
+ 6892 10584
= 10870 1
+ 1 10582
+ 5 10584
= 10873 8
refl 10872
law 10875
subst 10874 10582 10305 10591 10876
+ 1 10584
= 10870 10878
refl 10869
law 10880
subst 10879 52 1 6954 10881
subst 10871 10872 10833 10877 10882
spec 6961 10500 6962
subst 10868 10869 10833 10883 10884
refl 10865
law 10886
subst 10867 10860 10833 10885 10887
+ 1 10862
= 10863 10889
= 10825 1
+ 1619 10623
+ 1619 10625
= 10893 1
+ 51 10623
+ 51 10625
= 10896 341
refl 10895
law 10898
subst 10897 10623 10500 10652 10899
= 10893 10656
refl 10892
law 10902
subst 10901 1619 51 1732 10903
subst 10894 10895 10769 10900 10904
spec 1791 10500 1797
subst 10891 10892 10769 10905 10906
refl 10861
law 10908
subst 10890 10822 10769 10907 10909
subst 10864 10865 10834 10888 10910
spec 1814 10769 10679
subst 10832 10861 10834 10911 10912
subst 10832 10834 10776 10859 10913
refl 10829
law 10915
subst 10831 10823 10776 10914 10916
+ 1 10826
= 10827 10918
refl 10824
law 10920
subst 10919 10822 10769 10907 10921
subst 10828 10829 10777 10917 10922
* 10771 1
+ 55 1812
= 10924 10925
spec 1815 341 1816
spec 10926 10769 10927
subst 10774 10824 10777 10923 10928
subst 10774 10777 10312 10821 10929
* 193 1
s 10931
* 1760 10932
* 10771 10302
= 10934 10924
= 10302 1
+ 10500 51
+ 10504 51
= 10938 1
+ 51 10296
+ 1 10940
spec 8385 10296 8387
+ 10296 51
+ 1 10943
+ 864 51
+ 5 10945
= 10946 8
= 10367 10704
spec 15 10296 1443
spec 10948 51 10949
refl 10944
law 10951
subst 10947 10943 10940 10950 10952
spec 10540 51 10541
subst 10939 10944 10941 10953 10954
subst 10939 10941 10769 10942 10955
s 10500
= 1 10938
+ 10500 0
s 10959
+ 10504 0
s 10961
= 10962 193
add0 10500
law 10964
refl 10960
law 10966
subst 10963 10959 10500 10965 10967
addS 10500 0
law 10969
subst 10939 10960 10957 10968 10970
refl 10937
law 10972
subst 10958 10937 10957 10971 10973
= 10302 193
= 10301 1
* 341 1
* 1762 5
= 10978 1
+ 55 10296
+ 342 864
= 10981 10704
refl 10980
law 10983
subst 10982 55 1 7459 10984
spec 1814 1 10679
subst 10979 10980 10500 10985 10986
= 10301 64
refl 10931
law 10989
subst 10988 193 341 9544 10990
subst 10976 10977 10500 10987 10991
refl 10932
law 10993
subst 10975 10931 10500 10992 10994
subst 10936 10957 10937 10974 10995
subst 10936 10937 10769 10956 10996
refl 10933
law 10998
subst 10935 10932 10769 10997 10999
* 1 10302
= 10303 11001
s 193
= 4201 1
+ 341 51
+ 1762 51
= 11006 1
+ 51 1927
+ 51 9495
= 11009 341
refl 11008
law 11011
subst 11010 1927 341 9528 11012
spec 1765 51 9523
subst 11007 11008 1760 11013 11014
s 341
= 1 11006
+ 341 0
s 11018
+ 1762 0
s 11020
= 11021 193
add0 341
law 11023
refl 11019
law 11025
subst 11022 11018 341 11024 11026
addS 341 0
law 11028
subst 11007 11019 11016 11027 11029
refl 11005
law 11031
subst 11017 11005 11016 11030 11032
= 4201 193
refl 11003
law 11035
subst 11034 193 341 9544 11036
subst 11004 11016 11005 11033 11037
subst 11004 11005 1760 11015 11038
* 11003 10932
refl 11040
law 11041
subst 11002 11003 1760 11039 11042
subst 10304 10933 10770 11000 11043
subst 10304 10770 10312 10930 11044
subst 10304 10312 10315 10768 11045
subst 10299 193 5 10300 11046
mp 10292 10293 11047
intro 11048
mp 10289 1443 11049
intro 11050
gen 11051
mp 196 10282 11052
intro 11053
dne 11054
intro 11055
gen 11056
mp 872 10280 11057
intro 11058
spec 198 1 1443
= 0 1
imp 11061 89
imp 808 11062
spec 189 0 1443
spec 11063 1 11064
mp 808 11065 1443
subst 8785 1 0 1443 8787
mp 11061 11066 11067
intro 11068
mp 192 11060 11069
intro 11070
gen 11071
mp 863 11059 11072
intro 11073
= 8 246
imp 11075 89
all 11076
imp 11077 89
imp 11078 847
imp 808 11079
all 11080
imp 11081 851
imp 11082 89
imp 11083 89
imp 808 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 859 11089
all 11090
= 8 0
imp 11092 89
all 11093
imp 11094 89
imp 11095 847
imp 808 11096
all 11097
imp 11098 200
imp 11099 89
imp 11100 89
imp 808 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
ind 859
= 59 168
imp 11108 89
all 11109
imp 11110 89
imp 11095 11111
imp 808 11112
all 11113
imp 102 89
imp 11114 11115
imp 11116 89
imp 11117 89
imp 490 11118
imp 11119 89
spec 11104 193 1443
mp 490 1443 9460
= 341 0
imp 11123 89
all 11124
imp 11125 89
spec 181 0 1443
imp 108 808
imp 804 11128
all 11129
spec 125 51 1443
spec 11130 1 11131
spec 11129 0 11132
mp 808 11133 1443
mp 11095 11134 1443
mp 11126 11127 11135
intro 11136
dne 11137
intro 11138
intro 11139
gen 11140
mp 11114 1443 11141
mp 102 11142 6174
intro 11143
mp 11117 11122 11144
intro 11145
mp 11120 11121 11146
intro 11147
mp 11106 11107 11148
= 8 223
imp 11150 89
all 11151
imp 11152 89
imp 11153 847
imp 808 11154
all 11155
imp 1064 89
imp 11156 11157
imp 11158 89
imp 11159 89
imp 808 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
* 5 168
= 341 11166
imp 11167 89
all 11168
imp 11169 89
* 17 246
= 59 11171
imp 11172 89
all 11173
imp 11174 89
imp 11078 11175
imp 808 11176
all 11177
= 113 11166
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11178 11183
imp 11184 89
imp 11185 89
imp 11170 11186
imp 11187 89
spec 11163 10746 1443
= 341 168
imp 11190 89
all 11191
imp 11192 89
spec 815 1 1443
spec 814 6 11194
mp 808 11195 1443
spec 490 5 1443
mp 11193 11196 11197
mp 11170 1443 11198
= 1 168
imp 11200 89
= 70 112
imp 11202 89
all 11203
imp 11204 89
= 70 148
imp 11206 89
all 11207
imp 11208 89
imp 11205 11209
spec 828 1 1443
spec 827 5 11211
spec 11210 168 11212
imp 888 936
imp 808 11214
spec 11215 1 1443
mp 808 11216 1443
spec 830 17 8769
spec 209 168 8767
mp 11078 11219 1443
mp 11201 11220 1443
mp 263 11218 11221
mp 843 11217 11222
mp 847 11213 11223
mp 11175 1443 11224
intro 11225
= 64 11166
spec 11173 5 1443
= 8893 11171
subst 8785 1 168 1443 8787
* 1 246
= 251 11231
spec 66 168 1443
spec 11232 5 11233
subst 11229 168 1 11230 11234
mp 11227 11228 11235
intro 11236
mp 11175 1443 11237
intro 11238
mp 11201 11226 11239
intro 11240
dne 11241
intro 11242
intro 11243
gen 11244
mp 11178 1443 11245
= 8 11166
imp 11247 89
all 11248
imp 11249 89
spec 5245 1 5246
spec 6352 10746 11251
mp 121 11252 1443
spec 838 1 1443
spec 837 6 11254
mp 11193 11255 11197
mp 11250 11253 11256
mp 11182 11246 11257
intro 11258
mp 11185 11199 11259
intro 11260
mp 11188 11189 11261
intro 11262
intro 11263
mp 121 1443 1443
intro 11265
intro 11266
mp 852 1443 11267
intro 11268
dne 11269
mp 121 11264 11270
intro 11271
mp 850 1443 1443
intro 11273
intro 11274
mp 852 1443 11275
intro 11276
dne 11277
mp 850 11272 11278
intro 11279
mp 853 1443 1443
intro 11281
intro 11282
mp 855 1443 11283
intro 11284
dne 11285
mp 853 11280 11286
intro 11287
mp 855 1443 5419
intro 11289
dne 11290
mp 808 11288 11291
intro 11292
mp 856 11293 1443
mp 11165 1443 11294
intro 11295
gen 11296
mp 858 1443 11297
intro 11298
dne 11299
intro 11300
gen 11301
mp 11091 11149 11302
gen 11303
mp 861 11074 11304
intro 11305
+ 6895 1
= 11307 69
imp 11308 89
all 11309
imp 11310 89
= 25 6895
imp 11312 89
all 11313
imp 11314 89
= 113 7743
imp 11316 89
all 11317
imp 11318 89
+ 7743 1
= 11320 5
imp 11321 89
all 11322
imp 11323 89
imp 11324 121
imp 11319 11325
spec 6353 6892 6354
spec 11326 59 11327
= 5 6892
imp 5897 121
spec 110 5 1443
spec 11330 6892 11331
= 1 6895
refl 6892
law 11334
subst 11333 6892 5 6918 11335
mp 11329 11332 11336
mp 11315 11328 11337
= 11320 148
imp 11339 89
all 11340
imp 11341 89
imp 808 11342
imp 8576 11343
= 147 7754
imp 11345 89
all 11346
imp 11347 89
imp 108 11348
imp 6403 11349
all 11350
= 4974 112
imp 11352 89
all 11353
imp 11354 89
* 225 17
+ 11356 1
= 11357 148
imp 11358 89
all 11359
imp 11360 89
imp 108 11361
imp 11355 11362
all 11363
all 11364
spec 157 5 1443
spec 11365 5 11366
spec 11351 51 11367
spec 11344 1 11368
mp 5454 11369 5456
mp 808 11370 1443
mp 11311 11338 11371
intro 11372
gen 11373
gen 11374
mp 839 11306 11375
intro 11376
+ 9497 1
= 11378 9495
imp 11379 89
all 11380
imp 11381 89
= 7621 18
imp 11383 89
all 11384
imp 11385 89
imp 11386 6350
all 11387
spec 166 5 1443
spec 11388 1 11389
spec 164 51 11390
= 169 9495
imp 11392 89
all 11393
imp 11394 89
= 11378 168
imp 11396 89
all 11397
imp 11398 89
+ 7906 1
= 11400 246
imp 11401 89
all 11402
imp 11403 89
= 11400 5
imp 11405 89
all 11406
imp 11407 89
imp 5519 11408
imp 11404 11409
+ 7067 1
= 11411 17
imp 11412 89
all 11413
imp 11414 89
= 11411 5
imp 11416 89
all 11417
imp 11418 89
imp 108 11419
imp 11415 11420
all 11421
spec 125 9495 1443
spec 11422 6 11423
spec 11410 1927 11424
= 9495 6
imp 9499 11408
spec 110 9495 1443
spec 11427 6 11428
refl 6
law 11430
subst 11200 6 1762 9516 11431
subst 9499 1762 6 11432 9496
mp 11426 11429 11433
mp 11399 11425 11434
= 7 9495
imp 11436 89
all 11437
imp 11438 89
= 419 168
imp 11440 89
all 11441
imp 11442 89
imp 186 5519
imp 11443 11444
spec 5528 193 5529
spec 11445 1927 11446
mp 173 11447 1443
= 193 1927
imp 9526 186
spec 110 193 1443
spec 11450 1927 11451
subst 9529 1927 341 9528 9542
subst 9526 341 1927 11453 9544
mp 11449 11452 11454
mp 11439 11448 11455
mp 11395 11435 11456
mp 11382 11391 11457
intro 11458
gen 11459
gen 11460
mp 832 11377 11461
intro 11462
= 7400 873
imp 11464 89
all 11465
imp 11466 89
* 112 64
= 11468 69
spec 11465 64 1443
* 127 7553
= 11471 1
* 817 5
* 7754 17
= 11474 8893
refl 11473
law 11476
subst 11475 817 17 1443 11477
= 1 11474
spec 8263 1 8264
spec 7789 5 11480
subst 11479 11473 11468 11481 11477
subst 11472 11473 69 11478 11482
mp 11469 11470 11483
intro 11484
mp 11467 1443 11485
intro 11486
gen 11487
mp 820 1443 11488
intro 11489
dne 11490
intro 11491
gen 11492
gen 11493
gen 11494
mp 829 11463 11495
intro 11496
+ 1619 1
= 11498 69
imp 11499 89
all 11500
imp 11501 89
= 341 1619
imp 11503 89
all 11504
imp 11505 89
= 11498 5
imp 11507 89
all 11508
imp 11509 89
imp 11510 808
imp 11506 11511
spec 11130 1619 11131
spec 11512 59 11513
= 51 1619
= 51 1
imp 11516 808
spec 110 51 1443
spec 11517 1619 11518
= 1 1619
refl 1619
law 11521
subst 11520 1619 51 1732 11522
mp 11515 11519 11523
mp 11506 11514 11524
= 11498 148
imp 11526 89
all 11527
imp 11528 89
imp 808 11529
imp 998 11530
= 6418 7754
imp 11532 89
all 11533
imp 11534 89
imp 108 11535
imp 884 11536
all 11537
spec 6433 5 6434
spec 11538 51 11539
spec 11531 1 11540
mp 804 11541 1443
mp 808 11542 1443
mp 11502 11525 11543
intro 11544
intro 11545
gen 11546
gen 11547
mp 816 11497 11548
intro 11549
spec 798 1 1443
mp 724 1443 1443
intro 11552
intro 11553
mp 797 11551 11554
intro 11555
dne 11556
gen 11557
mp 800 11550 11558
intro 11559
= 224 1236
imp 11561 89
all 11562
imp 11563 89
+ 1241 127
= 17 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 89
imp 1230 11573
imp 11574 89
imp 11575 89
imp 373 11576
imp 11577 89
imp 11578 89
imp 356 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
= 419 1236
imp 11588 89
all 11589
imp 11590 89
+ 1241 112
= 17 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
imp 11599 89
imp 1230 11600
imp 11601 89
imp 11602 89
imp 373 11603
imp 11604 89
imp 11605 89
imp 356 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 104
imp 11587 11615
all 11616
all 11617
imp 11618 89
imp 795 11619
imp 11620 89
imp 798 11621
all 11622
= 224 343
imp 11624 89
all 11625
imp 11626 89
+ 348 127
= 17 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11627 11633
imp 11634 89
imp 11635 89
imp 418 11636
imp 11637 89
imp 11638 89
imp 373 11639
imp 11640 89
imp 11641 89
imp 356 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 446 104
imp 11650 11651
all 11652
all 11653
imp 483 104
imp 1514 11655
all 11656
all 11657
imp 11658 89
imp 11654 11659
imp 11660 89
ind 798
spec 447 1 1443
mp 446 11663 1443
subst 8785 1 0 11664 8787
spec 447 5 1443
mp 11650 11666 1443
subst 5897 0 1 11665 11667
intro 11668
intro 11669
gen 11670
gen 11671
mp 11654 1443 11672
spec 485 1 1443
mp 483 11674 1443
subst 8785 1 51 11675 8787
spec 485 5 1443
mp 1514 11677 1443
subst 5897 51 1 11676 11678
intro 11679
intro 11680
gen 11681
gen 11682
mp 11658 11673 11683
intro 11684
mp 11661 11662 11685
mp 795 1443 1443
intro 11687
intro 11688
mp 797 1443 11689
intro 11690
dne 11691
mp 795 1443 11692
= 112 8
imp 11694 89
imp 2359 11695
imp 11696 89
imp 11697 89
imp 2692 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 2467 640
imp 11706 89
imp 11707 89
imp 2429 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 1403 11716
spec 653 17 1443
spec 11717 5 11718
mp 11587 11719 1443
= 112 17
= 375 3354
imp 11722 89
all 11723
imp 11724 89
imp 11725 414
all 11726
all 11727
all 11728
* 599 5
s 11730
= 224 11731
imp 11732 89
all 11733
imp 11734 89
* 1 11731
+ 11736 127
= 17 11737
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 11735 11742
imp 11743 89
imp 11744 89
imp 11729 11745
imp 11746 89
imp 11747 89
imp 373 11748
imp 11749 89
imp 11750 89
imp 356 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
= 375 3355
imp 11760 89
all 11761
imp 11762 89
imp 11763 414
all 11764
all 11765
all 11766
* 1364 5
s 11768
= 419 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 112
= 17 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
imp 11782 89
imp 11767 11783
imp 11784 89
imp 11785 89
imp 373 11786
imp 11787 89
imp 11788 89
imp 356 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
= 127 8
imp 11798 89
imp 11797 11799
imp 11800 89
imp 11801 89
imp 11759 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
= 1309 2149
imp 11810 89
all 11811
imp 11812 89
+ 2154 225
= 17 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 89
imp 2146 11822
imp 11823 89
imp 11824 89
imp 373 11825
imp 11826 89
imp 11827 89
imp 356 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
= 375 3813
imp 11837 89
all 11838
imp 11839 89
imp 11840 414
all 11841
all 11842
all 11843
* 2137 5
s 11845
= 224 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 127
= 17 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
imp 11859 89
imp 11844 11860
imp 11861 89
imp 11862 89
imp 373 11863
imp 11864 89
imp 11865 89
imp 356 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 3818 414
all 11875
all 11876
all 11877
* 2138 5
s 11879
= 419 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 112
= 17 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
imp 11893 89
imp 11878 11894
imp 11895 89
imp 11896 89
imp 373 11897
imp 11898 89
imp 11899 89
imp 356 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 640
imp 11909 89
imp 11910 89
imp 11874 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 2275 11919
spec 653 127 1443
spec 11920 17 11921
mp 11836 11922 1443
= 127 112
= 225 127
= 1274 1
subst 6204 127 8 1443 6206
= 3283 18
= 2291 11731
imp 11929 89
all 11930
imp 11931 89
+ 11736 567
= 17 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11932 11938
imp 11939 89
imp 11940 89
imp 11729 11941
imp 11942 89
imp 11943 89
imp 373 11944
imp 11945 89
imp 11946 89
imp 356 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
= 4268 11846
imp 11956 89
all 11957
imp 11958 89
+ 11851 515
= 17 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 11959 11965
imp 11966 89
imp 11967 89
imp 11844 11968
imp 11969 89
imp 11970 89
imp 373 11971
imp 11972 89
imp 11973 89
imp 356 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
= 419 11846
imp 11983 89
all 11984
imp 11985 89
+ 11851 112
= 17 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
imp 11994 89
imp 11844 11995
imp 11996 89
imp 11997 89
imp 373 11998
imp 11999 89
imp 12000 89
imp 356 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 6004
imp 11982 12010
= 375 3936
imp 12012 89
all 12013
imp 12014 89
imp 12015 414
all 12016
all 12017
all 12018
* 2208 5
s 12020
= 224 12021
imp 12022 89
all 12023
imp 12024 89
* 1 12021
+ 12026 127
= 17 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 12025 12032
imp 12033 89
imp 12034 89
imp 12019 12035
imp 12036 89
imp 12037 89
imp 373 12038
imp 12039 89
imp 12040 89
imp 356 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
= 419 12021
imp 12050 89
all 12051
imp 12052 89
+ 12026 112
= 17 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12053 12059
imp 12060 89
imp 12061 89
imp 12019 12062
imp 12063 89
imp 12064 89
imp 373 12065
imp 12066 89
imp 12067 89
imp 356 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 104
imp 12049 12077
all 12078
all 12079
= 375 3937
imp 12081 89
all 12082
imp 12083 89
imp 12084 414
all 12085
all 12086
all 12087
* 2209 5
s 12089
= 224 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 127
= 17 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 12103 89
imp 12088 12104
imp 12105 89
imp 12106 89
imp 373 12107
imp 12108 89
imp 12109 89
imp 356 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
= 419 12090
imp 12119 89
all 12120
imp 12121 89
+ 12095 112
= 17 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 12122 12128
imp 12129 89
imp 12130 89
imp 12088 12131
imp 12132 89
imp 12133 89
imp 373 12134
imp 12135 89
imp 12136 89
imp 356 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 104
imp 12118 12146
all 12147
all 12148
imp 12149 89
imp 12080 12150
mp 12080 1443 1443
intro 12152
intro 12153
mp 12151 1443 12154
intro 12155
dne 12156
spec 12079 112 12157
spec 12011 5 12158
mp 11955 12159 1443
mp 11759 12160 1443
refl 112
law 12162
subst 8723 112 5 12161 12163
= 25 18
= 1309 11769
imp 12166 89
all 12167
imp 12168 89
+ 11774 225
= 17 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
imp 12177 89
imp 11767 12178
imp 12179 89
imp 12180 89
imp 373 12181
imp 12182 89
imp 12183 89
imp 356 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
= 2291 11880
imp 12193 89
all 12194
imp 12195 89
+ 11885 567
= 17 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
imp 12204 89
imp 11878 12205
imp 12206 89
imp 12207 89
imp 373 12208
imp 12209 89
imp 12210 89
imp 356 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 11908 4170
imp 12219 12220
mp 12149 1443 1443
intro 12222
intro 12223
mp 12151 1443 12224
intro 12225
dne 12226
spec 12148 17 12227
spec 12221 1 12228
mp 12192 12229 1443
mp 11797 12230 1443
subst 4218 17 1 12231 4220
refl 8
law 12233
subst 12165 1 17 12232 12234
subst 11928 5 112 12164 12235
subst 11926 8 127 11927 12236
subst 4296 4198 127 12237 1443
intro 12238
mp 11798 1443 1443
intro 12240
intro 12241
mp 11800 1443 12242
intro 12243
dne 12244
mp 11798 12239 12245
intro 12246
mp 11797 1443 1443
intro 12248
intro 12249
mp 11800 1443 12250
intro 12251
dne 12252
mp 11797 12247 12253
intro 12254
mp 11801 1443 1443
intro 12256
intro 12257
mp 11803 1443 12258
intro 12259
dne 12260
mp 11801 12255 12261
intro 12262
mp 11759 1443 1443
intro 12264
intro 12265
mp 11803 1443 12266
intro 12267
dne 12268
mp 11759 12263 12269
intro 12270
mp 11804 12271 1443
mp 11925 1443 12272
intro 12273
gen 12274
mp 11806 1443 12275
intro 12276
dne 12277
mp 11924 1443 12278
intro 12279
gen 12280
mp 11809 11923 12281
intro 12282
dne 12283
intro 12284
mp 11694 1443 1443
intro 12286
intro 12287
mp 11696 1443 12288
intro 12289
dne 12290
mp 11694 12285 12291
intro 12292
mp 2359 1443 1443
intro 12294
intro 12295
mp 11696 1443 12296
intro 12297
dne 12298
mp 2359 12293 12299
intro 12300
mp 11697 1443 1443
intro 12302
intro 12303
mp 11699 1443 12304
intro 12305
dne 12306
mp 11697 12301 12307
intro 12308
mp 2692 1443 1443
intro 12310
intro 12311
mp 11699 1443 12312
intro 12313
dne 12314
mp 2692 12309 12315
intro 12316
mp 11700 12317 1443
mp 11721 1443 12318
intro 12319
gen 12320
mp 11702 1443 12321
intro 12322
dne 12323
mp 37 1443 12324
intro 12325
gen 12326
mp 11705 11720 12327
intro 12328
dne 12329
intro 12330
intro 12331
gen 12332
gen 12333
mp 11618 11693 12334
intro 12335
intro 12336
gen 12337
mp 11623 11686 12338
mp 799 11560 12339
intro 12340
imp 11705 89
imp 2467 11799
imp 12343 89
imp 12344 89
imp 2429 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
= 225 8
imp 12354 89
imp 11797 12355
imp 12356 89
imp 12357 89
imp 11759 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
* 608 112
s 12367
= 7 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 5
= 127 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
imp 12381 89
all 12382
imp 1173 89
all 12384
imp 12385 89
= 567 285
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 283 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
all 12396
spec 513 17 1443
spec 12397 5 12398
spec 12386 223 12399
= 567 8
imp 12401 89
imp 11908 12402
imp 12403 89
imp 12404 89
imp 11874 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
= 1309 11731
imp 12414 89
all 12415
imp 12416 89
+ 11736 225
= 17 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 89
imp 11729 12426
imp 12427 89
imp 12428 89
imp 373 12429
imp 12430 89
imp 12431 89
imp 356 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
= 225 25
imp 12441 89
imp 11797 12442
imp 12443 89
imp 12444 89
imp 12440 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
spec 12411 5 1443
spec 12448 1 1443
= 225 349
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 347 12457
imp 12458 89
= 225 366
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 364 12464
imp 12465 89
= 655 314
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 312 12471
imp 12472 89
= 655 387
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 385 12478
imp 12479 89
= 655 405
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 403 12485
imp 12486 89
imp 12480 12487
imp 12473 12488
imp 2286 12489
all 12490
all 12491
all 12492
= 225 2576
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 2575 12498
imp 12499 89
imp 12500 89
imp 12493 12501
imp 12502 89
imp 12503 89
imp 12466 12504
imp 12505 89
imp 12506 89
imp 12459 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
spec 2427 112 1443
s 6385
= 341 12514
imp 12515 89
all 12516
imp 12517 89
* 1 12514
+ 12519 0
= 127 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12518 12525
imp 12526 89
* 357 112
s 12528
= 358 12529
imp 12530 89
all 12531
imp 12532 89
* 1 12529
+ 12534 51
= 127 12535
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 12533 12540
imp 12541 89
= 169 5292
imp 12543 89
all 12544
imp 12545 89
+ 5297 17
= 515 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
* 374 567
s 12555
= 7 12556
imp 12557 89
all 12558
imp 12559 89
* 1 12556
+ 12561 5
= 515 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12560 12567
imp 12568 89
* 397 567
s 12570
= 396 12571
imp 12572 89
all 12573
imp 12574 89
* 1 12571
+ 12576 18
= 515 12577
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
imp 12575 12582
imp 12583 89
imp 12569 12584
imp 12554 12585
imp 562 12586
all 12587
all 12588
all 12589
* 568 112
s 12591
= 169 12592
imp 12593 89
all 12594
imp 12595 89
* 1 12592
+ 12597 17
= 127 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12596 12603
imp 12604 89
imp 12605 89
imp 12590 12606
imp 12607 89
imp 12608 89
imp 12542 12609
imp 12610 89
imp 12611 89
imp 12527 12612
imp 12613 89
spec 12510 17 1443
mp 12527 1443 1443
mp 12542 1443 1443
= 1986 2138
imp 12618 89
all 12619
imp 12620 89
= 419 5783
imp 12622 89
all 12623
imp 12624 89
+ 5788 112
= 655 12626
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 12625 12631
imp 12632 89
* 526 515
s 12634
= 7 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 5
= 655 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
* 527 515
s 12649
= 3084 12650
imp 12651 89
all 12652
imp 12653 89
* 1 12650
+ 12655 135
= 655 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12654 12661
imp 12662 89
imp 12648 12663
imp 12633 12664
imp 12621 12665
= 1997 2209
imp 12667 89
all 12668
imp 12669 89
= 169 9589
imp 12671 89
all 12672
imp 12673 89
* 1 9589
+ 12675 17
= 558 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12674 12681
imp 12682 89
* 734 655
s 12684
= 7 12685
imp 12686 89
all 12687
imp 12688 89
* 1 12685
+ 12690 5
= 558 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12689 12696
imp 12697 89
* 1234 655
s 12699
= 396 12700
imp 12701 89
all 12702
imp 12703 89
* 1 12700
+ 12705 18
= 558 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12704 12711
imp 12712 89
imp 12698 12713
imp 12683 12714
imp 12670 12715
all 12716
* 374 558
s 12718
= 7 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 5
= 2136 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
* 397 558
s 12733
= 396 12734
imp 12735 89
all 12736
imp 12737 89
* 1 12734
+ 12739 18
= 2136 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
imp 12732 12747
imp 6554 12748
imp 3360 12749
all 12750
all 12751
spec 12752 17 1443
spec 12717 5 12753
spec 12666 1 12754
= 3218 1364
imp 12756 89
all 12757
imp 12758 89
= 1986 2136
imp 12760 89
all 12761
imp 12762 89
+ 2136 1
= 12764 5
imp 12765 89
all 12766
imp 12767 89
imp 12768 1994
imp 12763 12769
spec 2008 655 2010
spec 12770 1222 12771
mp 562 12772 1443
= 4496 1364
imp 12774 89
all 12775
imp 12776 89
= 3218 599
imp 12778 89
all 12779
imp 12780 89
= 12764 2137
imp 12782 89
all 12783
imp 12784 89
= 4384 5
imp 12786 89
all 12787
imp 12788 89
imp 12789 12768
imp 12785 12790
+ 2207 1
= 12792 17
imp 12793 89
all 12794
imp 12795 89
= 12792 5
imp 12797 89
all 12798
imp 12799 89
imp 108 12800
imp 12796 12801
all 12802
spec 125 655 1443
spec 12803 725 12804
spec 12791 1222 12805
spec 102 655 1443
mp 12781 12806 12807
= 4496 599
imp 12809 89
all 12810
imp 12811 89
imp 12789 12789
imp 4416 12813
= 4389 17
imp 12815 89
all 12816
imp 12817 89
imp 108 4424
imp 12818 12819
all 12820
spec 125 725 1443
spec 12821 725 12822
spec 12814 1222 12823
spec 92 725 1443
mp 12812 12824 12825
spec 102 725 1443
mp 12777 12826 12827
mp 12777 12808 12828
mp 12759 12773 12829
mp 1368 12755 12830
mp 12554 12831 1443
mp 12569 12832 1443
intro 12833
intro 12834
intro 12835
gen 12836
gen 12837
gen 12838
mp 12590 1443 12839
mp 12605 12840 1443
intro 12841
mp 12608 12617 12842
intro 12843
mp 12611 12616 12844
intro 12845
mp 12614 12615 12846
intro 12847
mp 12512 12513 12848
intro 12849
mp 2429 1443 12850
imp 2325 12489
all 12852
all 12853
all 12854
= 169 2331
imp 12856 89
all 12857
imp 12858 89
+ 2336 17
= 225 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12859 12865
imp 12866 89
imp 12867 89
imp 12855 12868
imp 12869 89
imp 12870 89
imp 12466 12871
imp 12872 89
imp 12873 89
imp 12459 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
spec 2465 112 1443
imp 603 12586
all 12881
all 12882
all 12883
imp 12884 12382
imp 12885 89
imp 12886 89
imp 12542 12887
imp 12888 89
imp 12889 89
imp 12527 12890
imp 12891 89
spec 12877 17 1443
= 1986 2137
imp 12894 89
all 12895
imp 12896 89
imp 12789 1994
imp 12897 12898
spec 2008 725 2010
spec 12899 1222 12900
mp 603 12901 1443
mp 12777 12902 12827
mp 1368 12755 12903
mp 12554 12904 1443
mp 12569 12905 1443
intro 12906
intro 12907
intro 12908
gen 12909
gen 12910
gen 12911
mp 12884 1443 12912
mp 12381 12913 1443
intro 12914
mp 12886 12617 12915
intro 12916
mp 12889 12616 12917
intro 12918
mp 12892 12893 12919
intro 12920
mp 12879 12880 12921
intro 12922
mp 2467 1443 12923
* 1373 112
s 12925
= 396 12926
imp 12927 89
all 12928
imp 12929 89
* 1 12926
+ 12931 18
= 127 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12930 12937
imp 12938 89
= 1309 12926
imp 12940 89
all 12941
imp 12942 89
+ 12931 225
= 127 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12943 12949
imp 12950 89
* 2147 127
s 12952
= 2291 12953
imp 12954 89
all 12955
imp 12956 89
* 1 12953
+ 12958 567
= 225 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12957 12964
imp 12965 89
= 7 12953
imp 12967 89
all 12968
imp 12969 89
+ 12958 5
= 225 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12970 12976
imp 12977 89
= 225 1
imp 12978 12979
imp 12966 12980
* 2218 225
s 12982
= 169 12983
imp 12984 89
all 12985
imp 12986 89
* 1 12983
+ 12988 17
= 567 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12987 12994
imp 12995 89
= 7 12983
imp 12997 89
all 12998
imp 12999 89
+ 12988 5
= 567 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 13000 13006
imp 13007 89
imp 13008 104
imp 12996 13009
all 13010
imp 5564 104
imp 12554 13012
all 13013
all 13014
= 655 326
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 325 13020
imp 13021 89
imp 13022 104
imp 12473 13023
all 13024
all 13025
all 13026
spec 339 112 1443
spec 13027 17 13028
spec 13015 734 13029
spec 13011 127 13030
spec 12981 8 13031
mp 12951 13032 1443
+ 608 1
= 13034 608
imp 13035 89
all 13036
imp 13037 89
+ 517 1
= 13039 517
imp 13040 89
all 13041
imp 13042 89
* 516 127
s 13044
= 419 13045
imp 13046 89
all 13047
imp 13048 89
* 1 13045
+ 13050 112
= 225 13051
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 13049 13056
imp 13057 89
* 517 127
s 13059
= 7 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 5
= 225 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
= 3084 12953
imp 13074 89
all 13075
imp 13076 89
+ 12958 135
= 225 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13077 13083
imp 13084 89
imp 13073 13085
imp 13058 13086
imp 13043 13087
+ 1222 1
= 13089 1222
imp 13090 89
all 13091
imp 13092 89
* 725 225
s 13094
= 169 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 17
= 567 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
* 1222 225
s 13109
= 7 13110
imp 13111 89
all 13112
imp 13113 89
* 1 13110
+ 13115 5
= 567 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13114 13121
imp 13122 89
= 396 12983
imp 13124 89
all 13125
imp 13126 89
+ 12988 18
= 567 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
imp 13123 13135
imp 13108 13136
imp 13093 13137
all 13138
imp 1368 12586
all 13140
all 13141
spec 13142 225 1443
spec 13139 5 13143
spec 13088 1 13144
spec 92 734 1443
mp 13038 13145 13146
mp 12605 13147 1443
mp 12381 13148 1443
mp 12939 13033 13149
mp 11798 12924 13150
intro 13151
mp 12344 12851 13152
intro 13153
mp 12347 12452 13154
intro 13155
mp 12450 12451 13156
intro 13157
mp 12413 1443 13158
intro 13159
gen 13160
mp 12383 12400 13161
intro 13162
dne 13163
mp 12366 1443 13164
intro 13165
gen 13166
mp 2841 2855 13167
intro 13168
dne 13169
intro 13170
mp 542 1443 1443
intro 13172
intro 13173
mp 544 1443 13174
intro 13175
dne 13176
mp 542 13171 13177
intro 13178
mp 525 1443 1443
intro 13180
intro 13181
mp 544 1443 13182
intro 13183
dne 13184
mp 525 13179 13185
intro 13186
mp 545 1443 1443
intro 13188
intro 13189
mp 547 1443 13190
intro 13191
dne 13192
mp 545 13187 13193
intro 13194
mp 547 1443 4729
intro 13196
dne 13197
mp 373 13195 13198
intro 13199
mp 548 1443 1443
intro 13201
intro 13202
mp 550 1443 13203
intro 13204
dne 13205
mp 548 13200 13206
intro 13207
mp 550 1443 4745
intro 13209
dne 13210
mp 356 13208 13211
intro 13212
mp 551 13213 1443
mp 12353 1443 13214
intro 13215
gen 13216
mp 553 1443 13217
intro 13218
dne 13219
mp 12342 1443 13220
intro 13221
gen 13222
mp 556 1443 13223
intro 13224
dne 13225
intro 13226
gen 13227
gen 13228
mp 654 12341 13229
intro 13230
imp 301 89
all 13232
+ 975 5
= 13234 17
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 325 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
* 193 5
spec 502 13245 1443
spec 13244 17 13246
imp 333 89
all 13248
imp 13249 89
spec 13248 1 1443
= 13234 225
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 325 13256
imp 13257 89
imp 13258 333
* 901 1
+ 13260 5
= 13261 567
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 5104 13266
imp 13267 89
imp 13268 5494
all 13269
= 294 515
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 283 13275
imp 13276 89
= 515 285
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 283 13282
imp 13283 89
imp 13277 13284
all 13285
all 13286
spec 507 112 1443
spec 13287 17 13288
spec 13270 5 13289
spec 13259 1 13290
mp 301 13291 1443
mp 292 13251 13292
intro 13293
mp 13250 1443 13294
intro 13295
gen 13296
mp 13233 13247 13297
intro 13298
dne 13299
gen 13300
gen 13301
gen 13302
mp 514 13231 13303
intro 13304
mp 283 1443 1443
intro 13306
intro 13307
mp 300 1443 13308
intro 13309
dne 13310
mp 283 1443 13311
mp 298 1443 1443
intro 13313
intro 13314
mp 300 1443 13315
intro 13316
dne 13317
spec 316 1 1443
+ 6287 17
= 13320 42
= 975 313
spec 66 279 1443
spec 13322 1 13323
refl 294
law 13325
subst 13321 293 284 13324 13326
= 1 13320
subst 13328 294 127 1443 13326
subst 12979 294 285 13327 13329
mp 286 13319 13330
intro 13331
mp 318 1443 13332
intro 13333
gen 13334
mp 297 13318 13335
intro 13336
dne 13337
mp 289 13312 13338
intro 13339
intro 13340
gen 13341
gen 13342
gen 13343
gen 13344
mp 508 13305 13345
intro 13346
= 264 168
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 263 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 501 13357
all 13358
= 7 168
imp 13360 89
all 13361
imp 13362 89
+ 10283 5
= 13364 0
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13363 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
ind 501
+ 58 0
= 13376 0
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 490 13381
imp 13382 89
spec 13372 0 1443
* 193 0
+ 13385 0
= 13386 0
spec 13378 0 1443
* 6 0
+ 13389 0
= 13390 1
mul0 193
law 13392
add0 13385
law 13394
subst 13391 13385 0 13393 13395
mp 13387 13388 13396
intro 13397
mp 13380 11122 13398
intro 13399
mp 13383 13384 13400
intro 13401
mp 13374 13375 13402
+ 234 5
= 13404 246
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 8554 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
mp 495 1443 1443
intro 13415
intro 13416
mp 497 1443 13417
intro 13418
dne 13419
+ 9673 5
= 13421 223
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 8645 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
= 6 246
imp 13432 89
+ 2009 1
= 13434 223
imp 13435 89
all 13436
imp 13437 89
+ 234 168
= 13439 246
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13438 13444
imp 13445 89
spec 13429 6 1443
imp 9494 89
= 375 5
imp 13449 89
all 13450
imp 13451 89
imp 13448 13452
imp 5519 13453
spec 210 6 1443
spec 13454 246 13455
mp 5462 13456 1443
mp 13433 13457 1443
mp 13438 1443 13458
+ 251 6
= 13460 168
spec 13441 1 1443
+ 231 168
= 13463 1
s 264
+ 231 17
s 13466
= 13467 193
refl 13465
law 13469
subst 13468 264 17 1443 13470
addS 251 5
law 13472
subst 13464 13465 168 13471 13473
mp 13461 13462 13474
intro 13475
mp 13443 13459 13476
intro 13477
mp 13446 13447 13478
intro 13479
mp 13431 1443 13480
intro 13481
+ 234 0
= 13483 246
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 6407 13488
imp 13489 89
spec 13429 0 1443
spec 490 112 1443
mp 6407 1443 13492
* 246 193
+ 13494 0
= 13495 168
spec 13485 193 1443
* 223 6
+ 13498 0
= 13499 1
+ 251 246
+ 231 223
= 13502 1
+ 64 1
+ 64 168
= 13504 13505
= 1 223
subst 11200 6 246 1443 11431
refl 246
law 13509
subst 13507 246 6 13508 13510
+ 58 6
refl 13512
law 13513
subst 13506 6 246 13511 13514
subst 13503 13460 168 13474 13515
mulS 246 1
law 13517
add0 13494
law 13519
subst 13500 13494 13501 13518 13520
subst 13500 13501 168 13516 13521
mp 13496 13497 13522
intro 13523
mp 13487 13493 13524
intro 13525
mp 13490 13491 13526
intro 13527
mp 13431 1443 13528
intro 13529
mp 13433 13482 13530
intro 13531
dne 13532
mp 13431 1443 13533
intro 13534
gen 13535
mp 494 13420 13536
intro 13537
dne 13538
intro 13539
mp 263 1443 1443
intro 13541
intro 13542
mp 497 1443 13543
intro 13544
dne 13545
mp 263 13540 13546
mp 13414 1443 13547
intro 13548
gen 13549
mp 500 1443 13550
intro 13551
dne 13552
intro 13553
gen 13554
mp 13359 13403 13555
gen 13556
mp 503 13347 13557
intro 13558
imp 97 490
spec 175 0 1443
spec 13560 1 13561
mp 97 13562 8536
gen 13563
mp 491 13559 13564
intro 13565
= 5 51
= 17 51
= 224 2975
imp 13569 89
all 13570
imp 13571 89
+ 2980 127
= 112 13573
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 13572 13578
imp 13579 89
imp 3568 4170
imp 13580 13581
= 169 12529
imp 13583 89
all 13584
imp 13585 89
+ 12534 17
= 127 13587
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13586 13592
imp 13593 89
= 7 12529
imp 13595 89
all 13596
imp 13597 89
+ 12534 5
= 127 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 104
imp 13594 13607
all 13608
= 567 326
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 325 13614
imp 13615 89
imp 13616 104
imp 3419 13617
all 13618
all 13619
all 13620
spec 339 5 1443
spec 13621 1 13622
spec 337 51 13623
spec 13609 17 13624
spec 13582 51 13625
mp 468 13626 1443
mp 373 13627 1443
intro 13628
mp 468 1443 1443
intro 13630
intro 13631
mp 470 1443 13632
intro 13633
dne 13634
mp 468 13629 13635
intro 13636
mp 456 1443 1443
intro 13638
intro 13639
mp 470 1443 13640
intro 13641
dne 13642
mp 456 13637 13643
intro 13644
mp 471 1443 1443
intro 13646
intro 13647
mp 473 1443 13648
intro 13649
dne 13650
mp 471 13645 13651
intro 13652
mp 473 1443 4729
intro 13654
dne 13655
mp 373 13653 13656
intro 13657
mp 474 1443 1443
intro 13659
intro 13660
mp 476 1443 13661
intro 13662
dne 13663
mp 474 13658 13664
intro 13665
mp 476 1443 4745
intro 13667
dne 13668
mp 356 13666 13669
intro 13670
mp 477 13671 1443
mp 13568 1443 13672
intro 13673
gen 13674
mp 479 1443 13675
intro 13676
dne 13677
mp 13567 1443 13678
intro 13679
gen 13680
mp 482 1443 13681
intro 13682
dne 13683
intro 13684
gen 13685
mp 486 13566 13686
intro 13687
= 5 0
= 17 0
= 224 2960
imp 13691 89
all 13692
imp 13693 89
+ 2965 127
= 112 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13694 13700
imp 13701 89
imp 3510 4170
imp 13702 13703
= 169 12514
imp 13705 89
all 13706
imp 13707 89
+ 12519 17
= 127 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
= 7 12514
imp 13717 89
all 13718
imp 13719 89
+ 12519 5
= 127 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13720 13726
imp 13727 89
imp 13728 104
imp 13716 13729
all 13730
spec 337 0 13623
spec 13731 17 13732
spec 13704 0 13733
mp 431 13734 1443
mp 356 13735 1443
intro 13736
mp 431 1443 1443
intro 13738
intro 13739
mp 433 1443 13740
intro 13741
dne 13742
mp 431 13737 13743
intro 13744
mp 418 1443 1443
intro 13746
intro 13747
mp 433 1443 13748
intro 13749
dne 13750
mp 418 13745 13751
intro 13752
mp 434 1443 1443
intro 13754
intro 13755
mp 436 1443 13756
intro 13757
dne 13758
mp 434 13753 13759
intro 13760
mp 436 1443 4729
intro 13762
dne 13763
mp 373 13761 13764
intro 13765
mp 437 1443 1443
intro 13767
intro 13768
mp 439 1443 13769
intro 13770
dne 13771
mp 437 13766 13772
intro 13773
mp 439 1443 4745
intro 13775
dne 13776
mp 356 13774 13777
intro 13778
mp 440 13779 1443
mp 13690 1443 13780
intro 13781
gen 13782
mp 442 1443 13783
intro 13784
dne 13785
mp 13689 1443 13786
intro 13787
gen 13788
mp 445 1443 13789
intro 13790
dne 13791
intro 13792
gen 13793
mp 448 13688 13794
intro 13795
+ 975 17
= 13797 225
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 312 13802
imp 13803 89
+ 6459 112
= 13805 567
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 6268 13810
imp 13811 89
+ 6459 5
= 13813 567
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 3911 13818
imp 13819 89
imp 13820 5897
imp 13812 13821
+ 6471 17
= 13823 515
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 5632 13828
imp 13829 89
= 7 5628
imp 13831 89
all 13832
imp 13833 89
+ 6471 5
= 13835 515
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 13834 13840
imp 13841 89
imp 13842 104
imp 13830 13843
all 13844
= 252 655
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 250 13850
imp 13851 89
= 264 655
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 263 13857
imp 13858 89
imp 13859 104
imp 13852 13860
all 13861
all 13862
spec 276 127 1443
spec 13863 278 13864
spec 13845 5 13865
spec 13822 1 13866
imp 3920 13820
+ 6493 5
= 13869 515
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 1022 13874
imp 13875 89
imp 1031 13876
all 13877
= 655 285
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 283 13883
imp 13884 89
= 294 655
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 283 13890
imp 13891 89
imp 13885 13892
all 13893
all 13894
spec 305 127 1443
spec 13895 112 13896
spec 13878 17 13897
spec 13868 5 13898
mp 321 13899 1443
mp 13804 13867 13900
spec 13868 1 13898
mp 333 13902 1443
mp 13258 13901 13903
intro 13904
intro 13905
gen 13906
gen 13907
gen 13908
gen 13909
gen 13910
mp 340 13796 13911
intro 13912
mp 291 1443 13308
intro 13914
dne 13915
mp 283 1443 13916
spec 13799 1 1443
= 13320 1
subst 13919 285 127 6207 13327
mp 295 13918 13920
intro 13921
mp 13801 1443 13922
intro 13923
gen 13924
mp 288 6197 13925
intro 13926
dne 13927
mp 298 13917 13928
intro 13929
intro 13930
gen 13931
gen 13932
gen 13933
gen 13934
mp 306 13913 13935
intro 13936
imp 236 89
all 13938
= 232 13466
= 6845 3283
imp 13941 11924
= 7068 13
= 225 5
imp 13943 13944
all 13945
spec 46 112 1443
spec 13946 17 13947
spec 13942 231 13948
+ 2825 127
= 13950 1
+ 9673 112
+ 2825 112
= 13952 13953
imp 843 5897
imp 121 13955
spec 214 5 1443
spec 13956 1 13957
= 419 226
imp 13959 89
all 13960
imp 13961 89
= 224 568
imp 13963 89
all 13964
imp 13965 89
+ 664 112
= 13967 567
+ 9673 127
= 13969 567
imp 13970 204
imp 13968 13971
imp 13966 13972
= 1309 516
imp 13974 89
all 13975
imp 13976 89
+ 569 127
= 13978 515
* 568 1
+ 13980 225
= 13981 515
imp 13982 204
imp 13979 13983
imp 13977 13984
all 13985
= 2291 725
imp 13987 89
all 13988
imp 13989 89
+ 2292 225
= 13991 655
* 516 1
+ 13993 17
= 13994 655
imp 13995 204
imp 13992 13996
imp 13990 13997
all 13998
all 13999
= 224 599
imp 14001 89
all 14002
imp 14003 89
+ 2400 112
= 14005 558
* 725 1
+ 14007 17
= 14008 558
imp 14009 204
imp 14006 14010
imp 14004 14011
all 14012
all 14013
all 14014
= 232 2136
= 235 2136
imp 14017 204
imp 14016 14018
imp 230 14019
all 14020
all 14021
all 14022
all 14023
spec 244 225 1443
spec 14024 127 14025
spec 14015 17 14026
spec 14000 112 14027
spec 13986 1 14028
spec 13973 5 14029
mp 13962 14030 1443
mp 236 14031 1443
mp 233 14032 1443
mp 108 13958 14033
= 1309 568
imp 14035 89
all 14036
imp 14037 89
= 13950 567
= 13952 567
imp 14040 843
imp 14039 14041
imp 14038 14042
= 2291 516
imp 14044 89
all 14045
imp 14046 89
+ 569 225
= 14048 515
+ 13980 127
= 14050 515
imp 14051 204
imp 14049 14052
imp 14047 14053
all 14054
= 4268 725
imp 14056 89
all 14057
imp 14058 89
+ 2292 567
= 14060 655
imp 14061 13996
imp 14059 14062
all 14063
all 14064
spec 14015 112 14026
spec 14065 17 14066
spec 14055 5 14067
spec 14043 1 14068
mp 230 14069 1443
mp 233 14070 1443
mp 236 14071 1443
mp 204 14034 14072
subst 5931 5 1 14073 5933
subst 8785 1 5 14074 8787
refl 13466
law 14076
subst 13954 5 1 14075 14077
= 1 13967
refl 235
law 14080
subst 14079 235 225 1443 14081
subst 4296 235 13466 14078 14082
subst 13951 225 13466 14083 1443
mp 13940 13949 14084
mp 11721 1443 14085
intro 14086
gen 14087
mp 13939 1443 14088
intro 14089
dne 14090
mp 37 1443 14091
intro 14092
gen 14093
mp 255 1443 14094
intro 14095
dne 14096
intro 14097
mp 268 1443 1443
intro 14099
intro 14100
mp 270 1443 14101
intro 14102
dne 14103
mp 268 14098 14104
intro 14105
mp 270 1443 13543
intro 14107
dne 14108
mp 263 14106 14109
intro 14110
mp 271 14111 1443
intro 14112
mp 256 1443 1443
intro 14114
intro 14115
mp 258 1443 14116
intro 14117
dne 14118
mp 256 14113 14119
intro 14120
mp 250 1443 1443
intro 14122
intro 14123
mp 258 1443 14124
intro 14125
dne 14126
mp 250 14121 14127
intro 14128
mp 259 14129 1443
intro 14130
intro 14131
gen 14132
gen 14133
gen 14134
gen 14135
mp 277 13937 14136
intro 14137
s 13950
+ 14139 1
= 14140 13950
imp 14141 89
all 14142
imp 14143 89
spec 181 232 1443
+ 13967 1
= 14146 13950
imp 14147 89
all 14148
imp 14149 89
= 14140 13967
imp 14151 89
all 14152
imp 14153 89
+ 12591 225
s 14155
+ 14156 1
* 568 17
+ 14158 127
= 14157 14159
imp 14160 89
all 14161
imp 14162 89
+ 14159 1
= 14164 5
imp 14165 89
all 14166
imp 14167 89
= 14157 5
imp 14169 89
all 14170
imp 14171 89
imp 14168 14172
imp 14163 14173
+ 13044 567
s 14175
+ 14176 1
= 14177 17
imp 14178 89
all 14179
imp 14180 89
= 14177 5
imp 14182 89
all 14183
imp 14184 89
imp 108 14185
imp 14181 14186
all 14187
s 232
spec 125 14189 1443
spec 14188 235 14190
spec 14174 232 14191
+ 2825 226
+ 14193 1
= 14194 13967
imp 14195 89
all 14196
imp 14197 89
= 14140 14193
imp 14199 89
all 14200
imp 14201 89
+ 12591 568
= 14157 14203
imp 14204 89
all 14205
imp 14206 89
+ 14203 1
= 14208 5
imp 14209 89
all 14210
imp 14211 89
imp 14212 14172
imp 14207 14213
spec 14188 13502 14190
spec 14214 235 14215
+ 2825 223
+ 14217 1
= 14218 14193
imp 14219 89
all 14220
imp 14221 89
= 14140 14217
imp 14223 89
all 14224
imp 14225 89
+ 12591 226
= 14157 14227
imp 14228 89
all 14229
imp 14230 89
+ 14227 1
= 14232 5
imp 14233 89
all 14234
imp 14235 89
imp 14236 14172
imp 14231 14237
+ 231 246
spec 14188 14239 14190
spec 14238 13502 14240
= 14189 14239
= 14139 1
imp 14243 14172
spec 110 14189 1443
spec 14244 14239 14245
= 1 14217
addS 231 112
law 14248
refl 14239
law 14250
subst 14247 14239 14189 14249 14251
mp 14242 14246 14252
mp 14226 14241 14253
+ 2825 1
= 14255 2825
imp 14256 89
all 14257
imp 14258 89
+ 12591 1
= 14260 12591
imp 14261 89
all 14262
imp 14263 89
+ 12591 5
= 14232 14265
imp 14266 89
all 14267
imp 14268 89
imp 4112 14269
imp 14264 14270
+ 13044 1
= 14272 13044
imp 14273 89
all 14274
imp 14275 89
+ 13044 17
+ 14277 1
+ 13044 5
= 14278 14279
imp 14280 89
all 14281
imp 14282 89
imp 108 14283
imp 14276 14284
all 14285
+ 13094 1
= 14287 112
imp 14288 89
all 14289
imp 14290 89
+ 13094 17
+ 14292 1
= 14293 135
imp 14294 89
all 14295
imp 14296 89
imp 108 14297
imp 14291 14298
all 14299
all 14300
spec 144 231 1443
spec 14301 231 14302
spec 14286 246 14303
spec 14271 223 14304
spec 92 231 1443
mp 14259 14305 14306
mp 230 14307 1443
mp 14222 14254 14308
mp 14202 14216 14309
+ 664 1
= 14311 13967
imp 14312 89
all 14313
imp 14314 89
= 14194 664
imp 14316 89
all 14317
imp 14318 89
= 14208 14158
imp 14320 89
all 14321
imp 14322 89
+ 14158 1
= 14324 5
imp 14325 89
all 14326
imp 14327 89
imp 14328 14212
imp 14323 14329
+ 13044 516
+ 14331 1
= 14332 17
imp 14333 89
all 14334
imp 14335 89
= 14332 5
imp 14337 89
all 14338
imp 14339 89
imp 108 14340
imp 14336 14341
all 14342
spec 125 13502 1443
spec 14343 234 14344
spec 14330 235 14345
* 226 168
+ 14347 1
= 14348 664
imp 14349 89
all 14350
imp 14351 89
= 14194 14347
imp 14353 89
all 14354
imp 14355 89
* 568 246
= 14208 14357
imp 14358 89
all 14359
imp 14360 89
+ 14357 1
= 14362 5
imp 14363 89
all 14364
imp 14365 89
imp 14366 14212
imp 14361 14367
spec 14343 13498 14344
spec 14368 234 14369
= 13502 13498
= 14193 1
imp 14372 14212
spec 110 13502 1443
spec 14373 13498 14374
= 1 14347
mulS 223 5
law 14377
refl 13498
law 14379
subst 14376 13498 13502 14378 14380
mp 14371 14375 14381
mp 14356 14370 14382
= 1309 226
imp 14384 89
all 14385
imp 14386 89
= 2291 568
imp 14388 89
all 14389
imp 14390 89
= 14362 569
imp 14392 89
all 14393
imp 14394 89
imp 5519 14395
imp 14391 14396
= 4268 516
imp 14398 89
all 14399
imp 14400 89
* 516 17
+ 14402 1
= 14403 2292
imp 14404 89
all 14405
imp 14406 89
imp 108 14407
imp 14401 14408
all 14409
+ 725 1
= 14411 112
imp 14412 89
all 14413
imp 14414 89
* 725 17
+ 14416 1
= 14417 148
imp 14418 89
all 14419
imp 14420 89
imp 108 14421
imp 14415 14422
all 14423
all 14424
spec 157 223 1443
spec 14425 223 14426
spec 14410 6 14427
spec 14397 1 14428
spec 92 223 1443
mp 14387 14429 14430
mp 186 14431 1443
mp 14352 14383 14432
mp 14319 14346 14433
= 235 235
spec 14313 17 1443
mp 14435 14436 14081
intro 14437
mp 14315 14434 14438
mp 14198 14310 14439
mp 14154 14192 14440
= 235 232
= 13967 1
imp 14443 14168
spec 110 235 1443
spec 14444 232 14445
= 1 13950
refl 232
law 14448
subst 14447 232 225 1443 14449
subst 14443 225 232 14450 1443
mp 14442 14446 14451
mp 14150 14441 14452
mp 14144 14145 14453
intro 14454
imp 204 89
spec 221 1 1443
spec 220 5 14457
mp 14456 14458 1443
mp 186 14455 14459
intro 14460
dne 14461
intro 14462
intro 14463
intro 14464
gen 14465
gen 14466
gen 14467
gen 14468
gen 14469
gen 14470
mp 245 14138 14471
intro 14472
imp 8785 89
spec 209 5 8767
imp 851 843
spec 206 5 1443
spec 14476 1 14477
mp 200 14478 1443
mp 204 14475 14479
spec 11330 1 11331
subst 8785 1 5 1443 8787
mp 104 14481 14482
mp 108 1443 14483
intro 14484
mp 14474 14480 14485
intro 14486
gen 14487
gen 14488
mp 222 14473 14489
intro 14490
spec 5528 1 5529
spec 8530 5 14492
spec 5900 1 5901
mp 108 14494 1443
mp 187 14495 1443
mp 186 14493 14496
mp 204 14497 1443
mp 5510 5511 14498
intro 14499
dne 14500
intro 14501
intro 14502
gen 14503
gen 14504
mp 215 14491 14505
intro 14506
mp 192 11060 1443
= 224 112
imp 14509 89
all 14510
imp 14511 89
spec 14510 1 1443
+ 223 5
= 14514 1
= 1 133
refl 135
law 14517
subst 14516 135 17 1443 14518
subst 4218 17 135 14519 4220
= 14514 128
+ 51 3283
+ 112 193
+ 127 6
= 1 14524
= 14524 1
+ 112 341
+ 127 1762
= 14528 1
+ 51 113
+ 51 5056
= 14531 341
spec 7293 1 7294
refl 14530
law 14534
subst 14532 113 3283 14533 14535
+ 127 341
+ 51 128
= 14537 14538
spec 7305 51 7306
spec 14539 1 14540
subst 14529 14530 14522 14536 14541
= 14524 128
refl 14523
law 14544
subst 14543 193 341 9544 14545
subst 14526 14527 14522 14542 14546
subst 14525 14523 14522 14547 14545
+ 7698 1
+ 7041 5
= 14550 1
+ 7041 1
= 14552 14538
spec 1766 112 1767
spec 14553 1 14554
subst 14551 14530 14522 14536 14555
= 14514 13
refl 419
law 14558
subst 14557 246 7698 7924 14559
subst 14515 14549 14522 14556 14560
subst 14515 14522 14523 14548 14561
subst 14521 193 5 10300 14562
subst 14515 135 17 14520 14563
mp 8525 14513 14564
intro 14565
mp 14512 1443 14566
intro 14567
gen 14568
mp 196 14508 14569
intro 14570
dne 14571
mp 8528 1443 14572
intro 14573
= 112 113
= 1 7910
refl 9502
law 14577
subst 14576 9502 17 9917 14578
subst 14575 0 1 11067 14579
subst 4170 25 5 1443 14580
mp 37 1443 14581
intro 14582
dne 14583
mp 8528 1443 14584
intro 14585
mp 192 14574 14586
intro 14587
dne 14588
mp 8528 1443 14589
intro 14590
gen 14591
mp 107 1443 14592
intro 14593
dne 14594
intro 14595
intro 14596
gen 14597
gen 14598
mp 211 14507 14599
intro 14600
imp 186 89
= 8 168
imp 14603 89
all 14604
imp 14605 89
imp 14602 14606
all 14607
imp 206 14608
all 14609
imp 97 89
imp 14611 11095
all 14612
ind 206
mp 97 1443 8536
intro 14615
dne 14616
intro 14617
gen 14618
mp 14613 14614 14619
= 25 246
imp 14621 89
all 14622
imp 14623 89
spec 175 1 1443
spec 174 17 14625
imp 11157 888
spec 14627 1 1443
imp 1064 4183
spec 175 17 1443
spec 14629 1 14630
mp 121 14631 1443
subst 4102 193 5 10300 14632
mp 8528 1443 14633
intro 14634
mp 851 14628 14635
mp 843 14626 14636
subst 11153 193 5 10300 14637
mp 14624 1443 14638
intro 14639
gen 14640
mp 196 14508 14641
intro 14642
dne 14643
mp 14606 1443 14644
intro 14645
spec 97 6 1443
subst 11078 0 1 11067 14647
mp 14606 1443 14648
intro 14649
mp 192 14646 14650
intro 14651
dne 14652
intro 14653
gen 14654
intro 14655
gen 14656
mp 14610 14620 14657
mp 207 14601 14658
intro 14659
= 193 0
imp 14661 89
= 6 193
imp 14663 89
all 14664
imp 14665 89
imp 14662 14666
imp 198 14667
all 14668
= 0 0
imp 14670 89
= 0 193
imp 14672 89
all 14673
imp 14674 89
imp 14671 14675
ind 198
refl 0
law 14678
mp 14670 1443 14679
intro 14680
dne 14681
intro 14682
mp 14676 14677 14683
= 193 193
spec 14664 1 1443
refl 193
law 14687
mp 14685 14686 14688
intro 14689
intro 14690
intro 14691
gen 14692
mp 14669 14684 14693
mp 199 14660 14694
intro 14695
mp 186 14493 1443
spec 110 1 1443
spec 109 5 14698
subst 5931 5 1 1443 5933
mp 8785 14699 14700
mp 204 14697 14701
mp 5510 5511 14702
intro 14703
intro 14704
gen 14705
gen 14706
mp 190 14696 14707
intro 14708
nz 1
law 14710
+ 5 193
= 14712 9500
+ 1 6
= 14714 1753
= 6 0
imp 14715 14716
+ 1 168
= 14718 13
= 168 5
imp 14719 14720
all 14721
spec 46 193 1443
spec 14722 0 14723
spec 14717 5 14724
+ 17 6
= 14726 1
= 1 9502
refl 9500
law 14729
subst 14728 9500 5 9506 14730
subst 9478 5 9500 14731 1443
+ 17 1762
= 14733 1
+ 17 341
= 14735 9488
spec 7146 51 7147
spec 14736 1 14737
subst 14734 1764 9475 9486 14738
= 14726 25
refl 14712
law 14741
subst 14740 193 341 9544 14742
subst 14727 8384 9475 14739 14743
subst 14727 9475 7 9521 14744
subst 14727 7 9500 14732 14745
mp 14713 14725 14746
mp 14661 14711 14747
mp 89 1443 14748
intro 14749
gen 14750
mp 179 1443 14751
intro 14752
dne 14753
intro 14754
gen 14755
mp 182 14709 14756
intro 14757
spec 11441 1 1443
+ 246 5
= 14760 193
= 1 135
refl 25
law 14763
subst 14762 25 5 1443 14764
subst 5931 5 25 14765 5933
= 14760 1
+ 51 42
s 25
= 1 3083
= 3083 1
+ 42 51
+ 5 112
+ 14773 51
= 14774 1
+ 1 9479
spec 8385 17 8387
+ 1 9497
+ 5 7906
= 14779 8
refl 14778
law 14781
subst 14780 9497 9479 9912 14782
+ 14773 1
= 14784 7144
spec 22 17 6841
spec 14785 51 14786
subst 14775 14778 14776 14783 14787
subst 14775 14776 14768 14777 14788
s 42
= 1 14774
+ 42 0
s 14792
+ 14773 0
s 14794
= 14795 193
add0 42
law 14797
refl 14793
law 14799
subst 14796 14792 42 14798 14800
addS 42 0
law 14802
subst 14775 14793 14790 14801 14803
refl 14772
law 14805
subst 14791 14772 14790 14804 14806
= 3083 193
spec 5252 1 5253
refl 14769
law 14810
subst 14808 25 42 14809 14811
subst 14771 14790 14772 14807 14812
subst 14771 14772 14768 14789 14813
subst 14770 14769 14768 14814 14811
+ 7698 5
= 14816 1
+ 51 135
= 14818 341
refl 9488
law 14820
subst 14819 25 42 14809 14821
= 14549 14530
spec 1766 17 1767
spec 14823 1 14824
subst 14817 9488 14768 14822 14825
= 14760 13
refl 169
law 14828
subst 14827 168 9479 9927 14829
subst 14767 9487 14768 14826 14830
subst 14767 14768 14769 14815 14831
subst 14761 25 5 14766 14832
mp 170 14759 14833
intro 14834
mp 11443 1443 14835
intro 14836
gen 14837
mp 107 1443 14838
intro 14839
dne 14840
intro 14841
gen 14842
gen 14843
mp 176 14758 14844
intro 14845
spec 130 1 1443
+ 113 5
= 14848 18
= 7621 113
= 5056 112
imp 14850 14851
= 4923 8
= 4922 5
imp 14853 14854
all 14855
spec 40 113 1443
spec 14856 17 14857
spec 14852 5 14858
+ 5056 17
= 14860 1
+ 1 14773
+ 133 5
= 1 14863
= 14863 1
+ 17 127
+ 14866 5
= 14867 1
+ 5 3283
spec 32 112 7162
+ 17 5056
= 14871 25
refl 7144
law 14873
subst 14872 113 3283 14533 14874
+ 14866 1
+ 17 128
= 14876 14877
spec 6798 112 6799
spec 14878 1 14879
subst 14868 7144 14869 14875 14880
subst 14868 14869 14862 14870 14881
= 14863 13
spec 7293 5 7294
refl 159
law 14885
subst 14883 135 14773 14884 14886
subst 14865 14784 14862 14882 14887
subst 14864 159 14862 14888 14886
+ 3283 5
+ 5 127
+ 14891 17
= 14892 1
+ 1 135
+ 5 133
= 14895 8
refl 14894
law 14897
subst 14896 135 14773 14884 14898
+ 14891 1
= 14900 7314
spec 22 112 6841
spec 14901 5 14902
subst 14893 14894 14862 14899 14903
= 14860 42
refl 14848
law 14906
subst 14905 113 3283 14533 14907
subst 14861 14890 14862 14904 14908
subst 14861 14862 159 14889 14909
subst 14861 159 18 1443 14910
mp 14849 14859 14911
mp 114 14847 14912
intro 14913
mp 132 1443 14914
intro 14915
gen 14916
mp 162 1443 14917
intro 14918
dne 14919
intro 14920
gen 14921
gen 14922
gen 14923
mp 167 14846 14924
intro 14925
* 225 112
+ 14927 1
= 14928 146
imp 14929 89
all 14930
imp 14931 89
* 567 127
+ 14933 1
= 14934 14927
imp 14935 89
all 14936
imp 14937 89
+ 7529 7400
+ 14927 14939
= 14940 146
spec 14936 14939 1443
+ 7554 64
+ 14933 14943
= 14944 8047
= 1 6681
refl 980
law 14947
subst 14946 980 127 1443 14948
subst 6204 127 980 14949 6206
* 6681 5
+ 7554 14951
+ 14933 14952
* 6681 1
= 14953 14954
= 1 5056
refl 113
law 14957
subst 14956 113 17 1443 14958
subst 4218 17 113 14959 4220
= 14953 1
+ 7529 7669
+ 6722 14962
+ 64 14963
* 980 113
* 6681 5056
= 1 14966
= 14966 1
+ 5 225
* 14969 3283
+ 17 567
* 14971 14891
= 14972 1
+ 64 7529
+ 6722 7669
+ 14974 14975
+ 7553 7554
* 127 567
+ 6741 14978
+ 14977 14979
= 14980 1
+ 7529 14975
+ 64 14982
+ 7554 14979
+ 7553 14984
= 14985 7572
+ 7554 6768
+ 6741 8925
= 14987 14988
spec 9971 6722 9972
spec 14989 7669 14990
refl 14983
law 14992
subst 14986 14982 14963 14991 14993
+ 14977 1
+ 7553 8925
= 14995 14996
spec 7689 7529 7690
spec 14997 14975 14998
subst 14981 14983 14964 14994 14999
* 5 3283
* 225 3283
+ 15001 15002
* 17 14891
* 567 14891
+ 15004 15005
= 15006 1
+ 14974 15002
+ 14977 15005
= 15009 14995
= 15005 1
+ 7057 14927
+ 7373 14933
= 15013 1
+ 6722 14927
+ 6741 14933
= 15016 6768
spec 7380 112 7381
refl 15015
law 15019
subst 15017 14927 7669 15018 15020
+ 1 14933
= 15013 15022
refl 15012
law 15024
subst 15023 7057 6722 7382 15025
subst 15014 15015 14975 15021 15026
* 567 8
+ 7373 7379
= 15028 15029
* 515 8
* 515 5
+ 15032 10115
= 15031 15033
all 15034
spec 74 225 1443
spec 15035 1 15036
spec 15030 112 15037
subst 15011 15012 14975 15027 15038
refl 15008
law 15040
subst 15010 15002 14975 15039 15041
+ 1 15005
= 15006 15043
= 15004 1
+ 59 7529
+ 69 7554
= 15047 9791
refl 15046
law 15049
subst 15048 59 64 8981 15050
spec 6909 1 6910
spec 72 112 15052
subst 15045 15046 14974 15051 15053
refl 15003
law 15055
subst 15044 15001 14974 15054 15056
subst 15007 15008 14976 15042 15057
* 14971 1
+ 70 7379
= 15059 15060
* 135 1
+ 817 59
= 15062 15063
all 15064
spec 80 5 1443
spec 15065 225 15066
spec 15061 3283 15067
subst 14973 15003 14976 15058 15068
subst 14973 14976 14964 15000 15069
* 14969 113
* 14971 5056
= 15072 15059
refl 15071
law 15074
subst 15073 113 3283 14533 15075
* 1 5056
= 14966 15077
spec 7003 5 7004
refl 14965
law 15080
subst 15078 980 14969 15079 15081
subst 14968 15071 14970 15076 15082
subst 14968 14970 14964 15070 15083
subst 14967 14965 14964 15084 15081
+ 6722 7529
+ 64 15086
+ 7669 15087
+ 6741 7554
+ 7553 15089
+ 14978 15090
= 15091 1
+ 7669 15086
+ 64 15093
+ 14978 15089
+ 7553 15095
= 15096 7572
= 15095 1
+ 7669 7529
+ 6722 15099
+ 14978 7554
+ 6741 15101
= 15102 6768
+ 14978 1
+ 1 14978
= 15104 15105
spec 15 7669 1443
spec 15106 7529 15107
refl 15100
law 15109
subst 15103 15099 14962 15108 15110
+ 14978 6768
+ 6741 15104
= 15112 15113
* 225 515
+ 15115 8
+ 15115 1
+ 5 15117
= 15116 15118
all 15119
spec 34 7669 1443
spec 15120 6722 15121
spec 15114 7529 15122
subst 15098 15100 14963 15111 15123
refl 15094
law 15125
subst 15097 15093 14963 15124 15126
+ 14978 7572
+ 7553 15104
= 15128 15129
spec 15120 64 15121
spec 15130 15086 15131
subst 15092 15094 14964 15127 15132
* 980 1
+ 7529 15134
+ 7669 15135
+ 14978 14952
= 15137 15104
= 14952 1
+ 64 6722
+ 7529 15140
+ 7553 6741
+ 7554 15142
= 15143 1
+ 7529 6722
+ 64 15145
+ 7554 6741
+ 7553 15147
= 15148 7572
spec 9792 6722 9793
refl 15146
law 15151
subst 15149 15145 15086 15150 15152
+ 7554 7572
= 15154 14996
spec 9971 64 9972
spec 15155 6722 15156
subst 15144 15146 15087 15153 15157
= 14952 8925
= 14951 1
* 14969 1
* 14971 5
= 15162 1
+ 59 7057
+ 69 7373
= 15165 1
+ 64 7057
+ 7553 7373
= 15168 7572
refl 15167
law 15170
subst 15169 7057 6722 7382 15171
= 15165 7386
refl 15164
law 15174
subst 15173 59 64 8981 15175
subst 15166 15167 15140 15172 15176
spec 15061 1 15067
subst 15163 15164 15140 15177 15178
= 14951 64
refl 15134
law 15181
subst 15180 980 14969 15079 15182
subst 15160 15161 15140 15179 15183
refl 15135
law 15185
subst 15159 15134 15140 15184 15186
subst 15139 15141 15087 15158 15187
refl 15136
law 15189
subst 15138 15135 15087 15188 15190
+ 1 14952
= 14953 15192
+ 14927 15135
refl 15194
law 15195
subst 15193 14927 7669 15018 15196
subst 14961 15136 15088 15191 15197
subst 14961 15088 14964 15133 15198
subst 14961 14964 14965 15085 15199
subst 14955 113 17 14960 15200
subst 14945 980 127 14950 15201
mp 14941 14942 15202
intro 15203
mp 14938 1443 15204
intro 15205
gen 15206
mp 116 1443 15207
intro 15208
dne 15209
mp 14932 1443 15210
intro 15211
gen 15212
mp 131 1443 15213
intro 15214
dne 15215
intro 15216
intro 15217
gen 15218
gen 15219
gen 15220
gen 15221
mp 158 14926 15222
intro 15223
+ 225 112
+ 15225 1
= 15226 133
imp 15227 89
all 15228
imp 15229 89
+ 567 127
+ 15231 1
= 15232 15225
imp 15233 89
all 15234
imp 15235 89
+ 15225 8
= 15237 133
spec 15234 8 1443
+ 15231 18
= 15240 3283
+ 6681 1
= 15240 15242
= 15240 1
+ 5 2636
+ 1 15245
+ 980 113
+ 6681 5056
= 1 15248
= 15248 1
+ 14969 3283
+ 14971 14891
= 15252 1
+ 1 2636
+ 5 15254
spec 32 2636 7162
+ 225 3283
+ 5 15257
+ 567 14891
+ 17 15259
= 15260 25
= 15259 1
+ 1 15225
+ 5 15231
= 15264 8
spec 7003 112 7004
refl 15263
law 15267
subst 15265 15225 2636 15266 15268
+ 567 8
+ 5 4986
= 15270 15271
+ 515 8
+ 5 5001
= 15273 15274
all 15275
spec 34 225 1443
spec 15276 1 15277
spec 15272 112 15278
subst 15262 15263 15254 15269 15279
refl 15258
law 15281
subst 15261 15257 15254 15280 15282
+ 14971 1
+ 17 4986
= 15284 15285
spec 6798 225 6799
spec 15286 3283 15287
subst 15253 15258 15255 15283 15288
subst 15253 15255 15246 15256 15289
+ 14969 113
+ 14971 5056
= 15292 15284
refl 15291
law 15294
subst 15293 113 3283 14533 15295
+ 1 5056
= 15248 15297
refl 15247
law 15299
subst 15298 980 14969 15079 15300
subst 15250 15291 15251 15296 15301
subst 15250 15251 15246 15290 15302
subst 15249 15247 15246 15303 15300
+ 2636 13
+ 127 567
+ 15306 4222
= 15307 1
+ 1 14969
+ 112 15309
+ 5 14971
+ 127 15311
= 15312 1
+ 112 14969
+ 1 15314
+ 127 14971
+ 5 15316
= 15317 8
+ 127 25
= 15319 14877
spec 7305 5 7306
spec 15320 225 15321
refl 15315
law 15323
subst 15318 15314 15245 15322 15324
spec 7315 14969 7316
subst 15313 15315 15246 15325 15326
+ 225 13
+ 112 15328
+ 567 4222
+ 127 15330
= 15331 128
= 15330 1
+ 1 980
+ 5 6681
= 15335 8
refl 15334
law 15337
subst 15336 980 14969 15079 15338
spec 15272 5 15278
subst 15333 15334 15309 15339 15340
refl 15329
law 15342
subst 15332 15328 15309 15341 15343
+ 15306 1
+ 127 4986
= 15345 15346
+ 980 1
= 15348 7302
all 15349
spec 23 112 1443
spec 15350 225 15351
spec 15347 13 15352
subst 15308 15329 15310 15344 15353
subst 15308 15310 15246 15327 15354
+ 2636 8
+ 15306 18
= 15357 15345
refl 15356
law 15359
subst 15358 8 13 7104 15360
+ 1 18
= 15240 15362
refl 15237
law 15364
subst 15363 15225 2636 15266 15365
subst 15244 15356 15305 15361 15366
subst 15244 15305 15246 15355 15367
subst 15244 15246 15247 15304 15368
subst 15243 113 17 14960 15369
subst 15241 980 127 14950 15370
mp 15238 15239 15371
intro 15372
mp 15236 1443 15373
intro 15374
gen 15375
mp 116 1443 15376
intro 15377
dne 15378
mp 15230 1443 15379
intro 15380
gen 15381
mp 131 1443 15382
intro 15383
dne 15384
intro 15385
intro 15386
gen 15387
gen 15388
gen 15389
gen 15390
mp 145 15224 15391
intro 15392
= 7313 17
spec 11353 8 1443
+ 225 18
= 15396 1
= 15396 13
= 1 4922
subst 15399 5056 112 1443 5063
subst 8723 112 5056 15400 12163
+ 1 14891
+ 4922 5
= 1 15403
= 15403 1
+ 5249 5
= 15406 1
+ 5 6845
spec 32 127 7162
+ 17 980
= 15410 25
spec 7069 1 7070
refl 7314
law 15413
subst 15411 128 6845 15412 15414
+ 5249 1
+ 17 4974
= 15416 15417
spec 6798 127 6799
spec 15418 1 15419
subst 15407 7314 15408 15415 15420
subst 15407 15408 15402 15409 15421
= 15403 13
spec 7069 5 7070
refl 7621
law 15425
subst 15423 5056 14891 15424 15426
subst 15405 14900 15402 15422 15427
subst 15404 7621 15402 15428 15426
+ 127 13
+ 225 4222
= 15431 1
+ 5 4922
= 15433 8
refl 15297
law 15435
subst 15434 5056 14891 15424 15436
all 15272
spec 34 127 1443
spec 15438 1 15439
spec 7304 5 15440
subst 15432 15297 15402 15437 15441
= 15396 4974
refl 7313
law 15444
subst 15443 8 13 7104 15445
subst 15397 15430 15402 15442 15446
subst 15397 15402 7621 15429 15447
subst 15398 5056 112 15401 15448
subst 15397 113 17 14960 15449
mp 15394 15395 15450
intro 15451
mp 11355 1443 15452
intro 15453
gen 15454
mp 116 1443 15455
intro 15456
dne 15457
mp 6350 1443 15458
intro 15459
gen 15460
mp 116 1443 15461
intro 15462
dne 15463
intro 15464
intro 15465
gen 15466
gen 15467
gen 15468
mp 126 15393 15469
intro 15470
= 9500 1
spec 106 0 1443
= 9502 1
subst 15474 5 1 1443 9506
mp 15472 15473 15475
intro 15476
intro 15477
gen 15478
gen 15479
mp 111 15471 15480
intro 15481
= 1927 193
spec 100 51 1443
= 1 6
subst 15485 193 341 9544 14688
subst 9530 341 193 15486 9528
mp 15483 15484 15487
intro 15488
gen 15489
mp 103 15482 15490
intro 15491
spec 95 1 1443
spec 3 1 1443
mp 3 15493 15494
intro 15495
gen 15496
mp 98 15492 15497
intro 15498
= 1753 1
spec 90 0 1443
mp 15500 15501 9534
intro 15502
gen 15503
mp 93 15499 15504
intro 15505
* 69 193
* 5 193
* 17 15508
= 15507 15509
imp 84 15510
all 15511
* 59 0
* 1 0
* 5 15514
= 15513 15515
ind 84
* 69 0
= 15518 1
* 5 0
* 17 0
= 15521 70
= 1 15520
mul0 1
law 15524
refl 15514
law 15526
subst 15523 15514 0 15525 15527
refl 15520
law 15529
subst 15522 0 15514 15528 15530
= 1 15521
mul0 5
law 15533
subst 15532 15520 0 15534 15530
subst 11061 15520 15515 15531 15535
mul0 59
law 15537
subst 15519 0 15515 15536 15538
mp 15516 15517 15539
* 873 6
= 15541 1
+ 82 69
* 873 5
+ 15544 873
= 15545 1
+ 83 69
+ 10222 873
= 15548 1
+ 59 5
* 17 15550
+ 69 17
* 112 15552
= 15553 817
* 17 6
= 1 15555
mulS 5 1
law 15557
refl 15508
law 15559
subst 15556 15508 15550 15558 15560
refl 15551
law 15562
subst 15554 15550 15508 15561 15563
= 1 15553
+ 69 1
* 112 15566
+ 10222 817
= 15567 15568
spec 7757 59 7758
spec 15569 5 15570
subst 15565 15551 15547 15571 15563
subst 15549 15551 15509 15564 15572
= 15545 9280
refl 15543
law 15575
subst 15574 82 83 1443 15576
subst 15546 15547 15509 15573 15577
mulS 69 1
law 15579
subst 15542 15543 15509 15578 15580
intro 15581
gen 15582
mp 15512 15540 15583
gen 15584
gen 15585
mp 87 15506 15586
intro 15587
* 4198 5
= 15589 1
* 1 18
* 5 4198
= 15592 1
+ 8893 64
+ 7529 7553
= 15595 1
+ 70 64
+ 148 7553
+ 148 1
= 15598 15599
spec 66 1 1443
spec 65 5 15601
refl 15597
law 15603
subst 15600 64 59 15602 15604
+ 1 7553
= 15595 15606
spec 65 17 15601
refl 15594
law 15609
subst 15607 8893 70 15608 15610
subst 15596 15597 77 15605 15611
* 5 113
+ 7529 59
= 15613 15614
spec 73 17 6946
spec 15615 5 15616
subst 15593 15594 77 15612 15617
* 4198 1
* 1 4198
= 15619 15620
spec 66 18 1443
spec 15621 1 15622
subst 15590 15591 77 15618 15623
gen 15624
gen 15625
gen 15626
mp 81 15588 15627
intro 15628
* 17 14712
* 17 193
+ 69 15631
= 15630 15632
imp 72 15633
all 15634
* 5 1753
+ 59 15520
= 15636 15637
ind 72
* 17 9500
= 15640 1
= 69 1
+ 59 0
+ 69 0
= 15644 15566
refl 15643
law 15646
subst 15645 0 15520 15535 15647
= 1 15644
add0 59
law 15650
subst 15649 15643 59 15651 15647
subst 15642 15643 15637 15648 15652
= 15640 70
refl 15636
law 15655
subst 15654 1753 1 9534 15656
subst 15641 59 15637 15653 15657
mp 15638 15639 15658
* 112 14726
= 15660 1
* 17 9
* 112 395
= 15663 1
+ 68 17
* 112 18
+ 15666 112
= 15667 1
+ 71 17
+ 873 148
+ 15670 112
= 15671 1
+ 70 17
+ 69 15673
+ 148 112
+ 873 15675
+ 873 1
= 15676 15677
* 112 6
= 1 15679
mulS 17 1
law 15681
refl 15631
law 15683
subst 15680 15631 15673 15682 15684
refl 15674
law 15686
subst 15678 15673 15631 15685 15687
+ 15670 1
+ 873 15599
= 15689 15690
+ 7524 5
+ 15692 1
+ 7524 8
= 15693 15694
all 15695
spec 23 69 1443
spec 15696 70 15697
spec 15691 17 15698
subst 15672 15674 15632 15688 15699
= 15667 3283
refl 15665
law 15702
subst 15701 68 71 1443 15703
subst 15668 15669 15632 15700 15704
mulS 17 8
law 15706
subst 15664 15665 15632 15705 15707
= 15660 817
addS 5 1
law 15710
refl 15630
law 15712
subst 15709 14712 9 15711 15713
subst 15661 15662 15632 15708 15714
intro 15715
gen 15716
mp 15635 15659 15717
gen 15718
gen 15719
mp 75 15629 15720
intro 15721
= 15508 13245
imp 65 15723
all 15724
= 15514 48
ind 65
= 15520 1
* 0 5
= 1 15729
spec 49 1 1443
refl 48
law 15732
subst 15730 48 0 15731 15733
subst 15728 0 48 15734 15525
mp 15726 15727 15735
= 15555 1
= 15552 1
+ 64 5
* 6 17
= 1 15740
spec 62 1 1443
spec 61 5 15742
refl 13245
law 15744
subst 15741 13245 15739 15743 15745
= 15552 42
refl 15550
law 15748
subst 15747 59 64 1443 15749
subst 15738 15739 13245 15746 15750
subst 15737 15550 13245 15751 15558
intro 15752
gen 15753
mp 15725 15736 15754
gen 15755
mp 67 15722 15756
intro 15757
* 6 193
+ 15508 193
= 15759 15760
imp 61 15761
all 15762
+ 15514 0
= 13385 15764
ind 61
= 13389 1
+ 15520 0
= 1 15768
add0 15514
law 15770
refl 15764
law 15772
subst 15769 15764 15514 15771 15773
subst 11061 15514 15764 15774 15528
subst 15767 0 15764 15775 13393
mp 15765 15766 15776
* 168 6
= 15778 1
+ 9756 168
= 15780 1
+ 60 6
+ 69 5
+ 15783 168
= 15784 1
+ 60 5
s 15786
+ 15783 17
s 15788
= 15789 1
+ 15550 1
s 15791
+ 15552 5
s 15793
= 15794 1
+ 15550 193
+ 15552 6
= 15797 14714
refl 15796
law 15799
subst 15798 15550 15508 15561 15800
= 1 15797
addS 15550 1
law 15803
subst 15802 15796 15792 15804 15800
subst 15795 15796 15760 15801 15805
= 15789 193
+ 15783 1
+ 15566 5
= 15808 15809
+ 963 1
+ 15677 5
= 15811 15812
all 15813
spec 29 59 1443
spec 15814 1 15815
spec 15810 5 15816
refl 15787
law 15818
subst 15807 15786 15791 15817 15819
subst 15790 15792 15760 15806 15820
addS 60 5
law 15822
subst 15785 15787 15760 15821 15823
= 15780 14718
subst 15825 58 60 1443 13514
subst 15781 15782 15760 15824 15826
mulS 6 1
law 15828
subst 15779 13512 15760 15827 15829
intro 15830
gen 15831
mp 15763 15777 15832
gen 15833
mp 63 15758 15834
intro 15835
* 51 193
= 15837 193
imp 56 15838
all 15839
* 51 0
= 15841 0
ind 56
mul0 51
law 15844
mp 15842 15843 15845
* 51 6
= 15847 1
+ 55 51
+ 342 51
= 15850 1
+ 55 0
s 15852
+ 342 0
s 15854
= 15855 1
s 55
= 343 193
refl 15857
law 15859
subst 15858 55 1 1443 15860
= 15855 193
add0 55
law 15863
refl 15853
law 15865
subst 15862 15852 55 15864 15866
subst 15856 15857 193 15861 15867
addS 55 0
law 15869
subst 15851 15853 193 15868 15870
mulS 51 1
law 15872
subst 15848 15849 193 15871 15873
intro 15874
gen 15875
mp 15840 15846 15876
mp 57 15836 15877
intro 15878
= 6892 1
+ 15514 1
+ 15520 5
= 15882 1
= 15882 13
refl 15881
law 15885
subst 15884 15514 0 15525 15886
subst 15883 2 1 15494 15887
mulS 1 0
law 15889
subst 15880 15881 1 15888 15890
gen 15891
mp 54 15879 15892
intro 15893
* 0 193
= 15895 0
imp 49 15896
all 15897
* 0 0
= 15899 0
ind 49
mul0 0
law 15902
mp 15900 15901 15903
* 0 6
= 15905 1
+ 48 0
+ 15729 0
= 15908 1
add0 48
law 15910
subst 15909 48 0 1443 15911
mulS 0 1
law 15913
subst 15906 15907 0 15912 15914
intro 15915
gen 15916
mp 15898 15904 15917
mp 50 15894 15918
intro 15919
= 113 25
imp 15921 11721
= 128 8
= 127 5
imp 15923 15924
all 15925
spec 40 17 1443
spec 15926 5 15927
spec 15922 1 15928
= 135 1
= 14773 1
spec 14 5 9527
subst 15931 13 8 15932 1443
subst 15930 42 8 15933 14809
mp 36 15929 15934
intro 15935
gen 15936
gen 15937
gen 15938
mp 47 15920 15939
intro 15940
+ 17 193
= 15942 14712
imp 15943 37
imp 38 15944
all 15945
= 9500 1753
imp 15947 104
ind 38
subst 15474 1753 1 9534 1443
subst 5897 9500 1 15950 14731
intro 15951
mp 15948 15949 15952
= 14769 9
inj 25 8
law 15955
+ 112 6
= 15957 1
subst 15958 14712 9 15711 1443
= 1 15957
addS 17 1
law 15961
refl 15942
law 15963
subst 15960 15942 14769 15962 15964
subst 14771 15942 9 15959 15965
mp 15954 15956 15966
mp 36 1443 15967
intro 15968
intro 15969
gen 15970
mp 15946 15953 15971
gen 15972
gen 15973
mp 41 15941 15974
intro 15975
+ 112 18
= 15977 1
+ 4198 5
= 15979 1
+ 4222 1
+ 17 112
+ 15982 1
= 15983 7599
spec 6798 17 6799
spec 15984 1 15985
= 15979 13
spec 5252 5 5253
refl 19
law 15989
subst 15987 18 4222 15988 15990
subst 15980 15981 31 15986 15991
= 1 15979
+ 4198 1
= 15994 7598
spec 7623 5 7624
spec 15995 1 15996
subst 15993 19 20 15997 15990
subst 15978 19 31 15992 15998
gen 15999
gen 16000
gen 16001
mp 35 15976 16002
intro 16003
+ 17 13
+ 135 17
= 1 16006
spec 7623 1 7624
spec 6797 5 16008
refl 26
law 16010
subst 16007 26 16005 16009 16011
= 15977 113
refl 20
law 16014
subst 16013 8 13 7104 16015
subst 15978 16005 26 16012 16016
subst 15980 20 26 16017 15997
gen 16018
gen 16019
gen 16020
mp 30 16004 16021
intro 16022
+ 18 193
+ 17 14712
= 16024 16025
imp 21 16026
all 16027
+ 8 0
+ 5 1753
= 16029 16030
ind 21
+ 18 0
= 16033 1
= 18 25
= 1 9500
refl 1753
law 16037
subst 16036 1753 1 9534 16038
subst 16035 1 1753 16039 12234
add0 8
law 16041
subst 16034 8 16030 16040 16042
mp 16031 16032 16043
+ 4198 6
= 16045 1
s 19
s 15979
= 16048 1
s 20
s 15977
= 16051 1
+ 17 9
+ 112 395
= 16054 113
= 1 14726
subst 16056 14712 9 15711 14742
refl 16053
law 16058
subst 16055 9 14712 16057 16059
= 1 16054
addS 17 8
law 16062
subst 16061 16053 16050 16063 16059
subst 16052 16053 16025 16060 16064
= 16048 193
refl 16047
law 16067
subst 16066 19 20 1443 16068
subst 16049 16050 16025 16065 16069
addS 18 1
law 16071
subst 16046 16047 16025 16070 16072
intro 16073
gen 16074
mp 16028 16044 16075
gen 16076
gen 16077
mp 24 16023 16078
intro 16079
= 14712 9470
imp 14 16081
all 16082
= 1753 2
ind 14
refl 2
law 16086
subst 1516 2 1 15494 16087
subst 15472 1 2 16088 9534
mp 16084 16085 16089
= 395 1
s 13
= 1 9473
spec 11 1 1443
spec 10 5 16094
subst 16093 9470 16092 16095 9546
= 395 193
refl 9
law 16098
subst 16097 8 13 1443 16099
subst 16091 16092 9470 16096 16100
subst 14727 9 9470 16101 15711
intro 16102
gen 16103
mp 16083 16090 16104
gen 16105
mp 16 16080 16106
intro 16107
+ 6 193
s 14712
= 16109 16110
imp 10 16111
all 16112
+ 193 0
= 16114 9531
ind 10
+ 6 0
= 16117 1
subst 14663 1 1753 16039 14688
add0 193
law 16120
subst 16118 193 9531 16119 16121
mp 16115 16116 16122
+ 168 6
= 16124 1
s 7
s 9476
= 16127 1
s 9
s 395
= 16130 193
refl 16129
law 16132
subst 16131 9 14712 16057 16133
= 16127 193
refl 16126
law 16136
subst 16135 7 9 1443 16137
subst 16128 16129 16110 16134 16138
addS 6 1
law 16140
subst 16125 16126 16110 16139 16141
intro 16142
gen 16143
mp 16113 16123 16144
gen 16145
mp 12 16108 16146
intro 16147
+ 0 193
= 16149 193
imp 3 16150
all 16151
+ 0 0
= 16153 0
ind 3
add0 0
law 16156
mp 16154 16155 16157
+ 0 6
= 16159 1
s 2
s 1515
= 16162 193
refl 16161
law 16164
subst 16163 2 1 1443 16165
addS 0 1
law 16167
subst 16160 16161 193 16166 16168
intro 16169
gen 16170
mp 16152 16158 16171
mp 4 16148 16172"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n4 + n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + (n4 + n5))) → False)) → False) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ (Nat.succ 0)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n4 + n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + (n4 + n5))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0))))))))) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
