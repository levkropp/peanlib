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
v n10
* 22 43
+ 44 22
= 42 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n4
* 40 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n5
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
* 41 52
s 71
= 70 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 4
= 59 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
+ 12 4
s 86
+ 87 2
s 41
* 89 52
s 90
= 88 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 86
= 59 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
imp 85 104
imp 68 105
imp 49 106
all 107
all 108
all 109
v n6
s 111
+ 112 2
v n7
* 22 114
+ 115 22
s 116
* 117 4
s 118
= 113 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 111
= 12 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
imp 132 8
imp 110 133
imp 134 8
imp 135 8
imp 38 136
imp 137 8
imp 138 8
imp 21 139
imp 140 8
imp 141 8
all 142
imp 143 8
imp 144 8
all 145
imp 146 8
+ 43 1
= 42 148
imp 149 8
all 150
imp 151 8
imp 152 106
all 153
all 154
all 155
s 59
+ 157 2
+ 114 1
s 159
* 160 4
s 161
= 158 162
imp 163 8
all 164
imp 165 8
* 2 162
+ 167 59
= 12 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 166 173
imp 174 8
imp 175 8
imp 156 176
imp 177 8
imp 178 8
imp 38 179
imp 180 8
imp 181 8
imp 21 182
imp 183 8
imp 184 8
all 185
imp 186 8
imp 187 8
all 188
imp 189 8
= 42 43
imp 191 8
all 192
imp 193 8
imp 194 106
all 195
all 196
all 197
s 52
+ 199 2
s 114
* 201 4
s 202
= 200 203
imp 204 8
all 205
imp 206 8
* 2 203
+ 208 52
= 12 209
imp 210 8
all 211
imp 212 8
imp 213 8
imp 207 214
imp 215 8
imp 216 8
imp 198 217
imp 218 8
imp 219 8
imp 38 220
imp 221 8
imp 222 8
imp 21 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
+ 40 2
= 232 162
imp 233 8
all 234
imp 235 8
+ 167 39
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 236 242
imp 243 8
imp 244 8
imp 156 245
imp 246 8
imp 247 8
imp 38 248
imp 249 8
imp 250 8
imp 21 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
all 257
imp 258 8
+ 24 2
* 12 260
= 39 261
imp 259 262
imp 231 263
imp 190 264
imp 147 265
all 266
all 267
all 268
all 269
all 270"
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
imp 356 89
imp 418 1309
imp 1310 89
imp 1311 89
imp 373 1312
imp 1313 89
imp 1314 89
imp 356 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 373 89
imp 456 1324
imp 1325 89
imp 1326 89
imp 373 1327
imp 1328 89
imp 1329 89
imp 356 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1221 89
all 1339
imp 1340 89
all 1341
= 375 515
imp 1343 89
all 1344
imp 1345 89
imp 1346 414
all 1347
all 1348
all 1349
imp 1107 89
imp 1350 1351
imp 1352 89
imp 1353 89
imp 373 1354
imp 1355 89
imp 1356 89
imp 356 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
all 1368
+ 226 1
= 1370 570
imp 1371 89
all 1372
imp 1373 89
+ 575 225
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 566 1383
imp 1384 89
imp 1385 89
imp 373 1386
imp 1387 89
imp 1388 89
imp 356 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 224 610
imp 1398 89
all 1399
imp 1400 89
+ 615 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 607 1410
imp 1411 89
imp 1412 89
imp 373 1413
imp 1414 89
imp 1415 89
imp 356 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 599
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 608
* 1434 5
s 1435
= 419 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 373 1453
imp 1454 89
imp 1455 89
imp 356 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
v n11
+ 1473 655
s 1474
= 375 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 414
all 1480
all 1481
all 1482
* 515 127
* 567 112
+ 1484 1485
s 1486
+ 1487 1
+ 655 225
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 373 1510
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 375 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 414
all 1527
all 1528
all 1529
* 515 112
* 567 1274
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 373 1555
imp 1556 89
imp 1557 89
imp 356 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 791 1569
imp 693 1570
all 1571
all 1572
all 1573
imp 791 1574
imp 693 1575
all 1576
all 1577
all 1578
* 357 655
s 1580
= 375 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 414
all 1586
all 1587
all 1588
* 127 127
* 112 112
+ 1590 1591
s 1592
+ 1593 1
* 357 225
s 1595
s 1596
* 1597 5
s 1598
= 1594 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 1592
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1589 1613
imp 1614 89
imp 1615 89
imp 373 1616
imp 1617 89
imp 1618 89
imp 356 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
s 1581
= 375 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 414
all 1633
all 1634
all 1635
* 127 112
* 112 1274
+ 1637 1638
s 1639
+ 1640 1
s 1597
* 1642 5
s 1643
= 1641 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 1639
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1636 1658
imp 1659 89
imp 1660 89
imp 373 1661
imp 1662 89
imp 1663 89
imp 356 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1627 1673
imp 1674 89
imp 791 1675
imp 693 1676
all 1677
all 1678
all 1679
= 127 1
* 5 17
+ 5 17
* 17 1683
+ 1682 1684
+ 359 1
* 17 1686
* 17 112
+ 17 112
* 112 1689
+ 1688 1690
* 357 17
+ 1692 1
* 112 1693
= 1691 1694
= 1 5
v n10
+ 1697 51
= 375 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 414
all 1703
all 1704
all 1705
+ 515 51
s 1707
* 1708 5
s 1709
= 1370 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 225
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 89
imp 1706 1724
imp 1725 89
imp 1726 89
imp 373 1727
imp 1728 89
imp 1729 89
imp 356 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 419 1710
imp 1739 89
all 1740
imp 1741 89
+ 1715 112
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 1706 1751
imp 1752 89
imp 1753 89
imp 373 1754
imp 1755 89
imp 1756 89
imp 356 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
+ 1473 51
= 375 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 414
all 1771
all 1772
all 1773
+ 655 51
s 1775
* 1776 5
s 1777
= 224 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 127
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
imp 1774 1792
imp 1793 89
imp 1794 89
imp 373 1795
imp 1796 89
imp 1797 89
imp 356 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 419 1778
imp 1807 89
all 1808
imp 1809 89
+ 1783 112
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1774 1819
imp 1820 89
imp 1821 89
imp 373 1822
imp 1823 89
imp 1824 89
imp 356 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 104
imp 1806 1834
v n12
+ 1836 51
= 375 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 414
all 1842
all 1843
all 1844
+ 558 51
s 1846
* 1847 5
s 1848
= 224 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1845 1863
imp 1864 89
imp 1865 89
imp 373 1866
imp 1867 89
imp 1868 89
imp 356 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
= 419 1849
imp 1878 89
all 1879
imp 1880 89
+ 1854 112
= 17 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1881 1887
imp 1888 89
imp 1889 89
imp 1845 1890
imp 1891 89
imp 1892 89
imp 373 1893
imp 1894 89
imp 1895 89
imp 356 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 104
imp 1877 1905
all 1906
+ 127 51
hyp
spec 724 1908 1909
spec 1907 1 1910
spec 1835 17 1911
mp 1765 1912 1909
mp 1738 1913 1909
refl 1
law 1915
subst 1696 1 17 1914 1916
= 1691 1
* 17 17
+ 1682 1919
+ 1682 1920
+ 359 17
* 17 1922
+ 1692 112
* 112 1924
= 1 1925
= 1925 1
+ 5 1683
* 17 1928
+ 17 1689
* 112 1930
= 1931 1
+ 69 1684
+ 873 1690
= 1934 1
+ 1688 1
= 1691 1936
= 1690 1
+ 69 1919
+ 873 1591
+ 1 1591
= 1940 1941
* 1 112
= 817 1943
spec 66 17 1909
spec 1944 5 1945
refl 1939
law 1947
subst 1942 69 1682 1946 1948
* 112 25
+ 873 817
= 1950 1951
* 127 8
* 127 5
* 127 1
+ 1954 1955
= 1953 1956
all 1957
spec 74 17 1909
spec 1958 5 1959
spec 1952 17 1960
subst 1938 1939 1920 1949 1961
refl 1685
law 1963
subst 1937 1684 1920 1962 1964
+ 1 1690
= 1934 1966
refl 1933
law 1968
subst 1967 69 1682 1946 1969
subst 1935 1685 1921 1965 1970
spec 1952 1683 1960
subst 1932 1933 1921 1971 1972
= 1925 817
= 1924 1
+ 5 5
+ 1976 17
+ 17 17
+ 1978 1
+ 17 25
= 1979 1980
+ 112 8
= 159 1982
all 1983
spec 23 5 1909
spec 1984 5 1985
spec 1981 17 1986
+ 1 112
= 1924 1988
= 1692 1
+ 51 51
* 1991 5
* 1991 17
= 1993 1
+ 342 342
* 51 17
+ 1996 1996
= 1997 1
+ 5 342
+ 17 1996
= 2000 25
spec 56 5 1909
refl 1999
law 2003
subst 2001 342 5 2002 2004
+ 1 1996
= 1997 2006
refl 1995
law 2008
subst 2007 342 5 2002 2009
subst 1998 1999 1976 2005 2010
* 1991 1
+ 55 55
= 2012 2013
+ 51 5
* 2015 1
+ 55 59
= 2016 2017
all 2018
spec 80 51 1909
spec 2019 51 2020
spec 2014 5 2021
subst 1994 1995 1976 2011 2022
* 1 17
= 1692 2024
= 1 1991
= 1991 1
+ 51 0
s 2028
= 2029 193
add0 51
law 2031
refl 2029
law 2033
subst 2030 2028 51 2032 2034
addS 51 0
law 2036
subst 2027 2029 357 2035 2037
refl 1991
law 2039
subst 2026 1991 357 2038 2040
refl 359
law 2042
subst 2025 357 1991 2041 2043
subst 1990 1992 1976 2023 2044
refl 1922
law 2046
subst 1989 359 1976 2045 2047
subst 1975 1977 1928 1987 2048
refl 1923
law 2050
subst 1974 1922 1928 2049 2051
subst 1927 1929 1921 1973 2052
subst 1926 1923 1921 2053 2051
subst 1918 1921 1923 2054 1965
subst 1695 17 1 1917 2055
* 357 1697
s 2057
s 2058
= 375 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 414
all 2064
all 2065
all 2066
* 127 225
+ 127 225
* 225 2069
+ 2068 2070
s 2071
+ 2072 1
* 357 515
s 2074
s 2075
s 2076
* 2077 5
s 2078
= 2073 2079
imp 2080 89
all 2081
imp 2082 89
* 1 2079
+ 2084 2071
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2083 2090
imp 2091 89
imp 2092 89
imp 2067 2093
imp 2094 89
imp 2095 89
imp 373 2096
imp 2097 89
imp 2098 89
imp 356 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
+ 568 1
= 2108 2079
imp 2109 89
all 2110
imp 2111 89
+ 2084 567
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2120 89
imp 2067 2121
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
* 357 1473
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
+ 516 1
s 1628
* 2148 5
s 2149
= 2147 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 515
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2146 2164
imp 2165 89
imp 2166 89
imp 373 2167
imp 2168 89
imp 2169 89
imp 356 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
= 419 2150
imp 2179 89
all 2180
imp 2181 89
+ 2155 112
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 2146 2191
imp 2192 89
imp 2193 89
imp 373 2194
imp 2195 89
imp 2196 89
imp 356 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 1681
imp 2178 2206
* 357 1836
s 2208
s 2209
= 375 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 414
all 2215
all 2216
all 2217
* 357 558
s 2219
s 2220
s 2221
* 2222 5
s 2223
= 224 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 127
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 89
imp 2218 2238
imp 2239 89
imp 2240 89
imp 373 2241
imp 2242 89
imp 2243 89
imp 356 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
= 419 2224
imp 2253 89
all 2254
imp 2255 89
+ 2229 112
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 2218 2265
imp 2266 89
imp 2267 89
imp 373 2268
imp 2269 89
imp 2270 89
imp 356 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 104
imp 2252 2280
all 2281
* 357 127
s 2283
s 2284
spec 724 2285 1909
spec 2282 112 2286
spec 2207 1685 2287
= 375 567
imp 2289 89
all 2290
imp 2291 89
imp 2292 414
all 2293
all 2294
all 2295
* 246 5
s 2297
= 2147 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 515
= 17 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 2311 89
imp 2296 2312
imp 2313 89
imp 2314 89
imp 373 2315
imp 2316 89
imp 2317 89
imp 356 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
+ 2283 357
+ 1595 357
= 2328 1
+ 127 127
+ 51 2330
+ 51 2331
= 1 1597
= 1597 1
+ 2331 51
+ 225 225
+ 51 2336
+ 2337 51
= 2338 1
+ 2330 51
+ 51 2340
+ 2336 51
+ 51 2342
= 2343 341
= 2342 1
+ 51 127
+ 127 2346
+ 225 341
+ 225 1
+ 51 2349
= 2348 2350
+ 567 8
+ 567 1
+ 5 2353
= 2352 2354
all 2355
spec 34 127 1909
spec 2356 51 2357
spec 2351 127 2358
+ 127 1908
+ 225 51
+ 225 2361
= 2362 2349
+ 1 225
= 2349 2364
spec 15 127 1909
spec 2365 51 2366
refl 2360
law 2368
subst 2363 1908 2346 2367 2369
+ 2336 1
+ 225 2349
= 2371 2372
+ 567 5
+ 2374 1
= 2375 2352
all 2376
spec 23 127 1909
spec 2377 127 2378
spec 2373 51 2379
subst 2345 2360 2347 2370 2380
subst 2345 2347 2331 2359 2381
refl 2341
law 2383
subst 2344 2340 2331 2382 2384
+ 2337 1
+ 51 2371
= 2386 2387
+ 2015 1
+ 51 8
= 2389 2390
all 2391
spec 23 51 1909
spec 2392 2330 2393
spec 2388 51 2394
subst 2339 2341 2332 2385 2395
s 2331
= 1 2338
+ 2331 0
s 2399
+ 2337 0
s 2401
= 2402 193
add0 2331
law 2404
refl 2400
law 2406
subst 2403 2399 2331 2405 2407
addS 2331 0
law 2409
subst 2339 2400 2397 2408 2410
refl 2335
law 2412
subst 2398 2335 2397 2411 2413
= 1597 193
= 1596 1
s 2330
= 1 2342
+ 2330 0
s 2419
+ 2336 0
s 2421
= 2422 193
add0 2330
law 2424
refl 2420
law 2426
subst 2423 2419 2330 2425 2427
addS 2330 0
law 2429
subst 2345 2420 2417 2428 2430
refl 2340
law 2432
subst 2418 2340 2417 2431 2433
= 1596 193
= 1595 1
* 1991 127
* 1991 225
= 2438 1
* 51 127
+ 2440 2440
* 51 225
+ 2442 2442
= 2443 1
+ 127 2440
+ 225 2442
= 2446 2349
spec 56 127 1909
refl 2445
law 2449
subst 2447 2440 127 2448 2450
+ 1 2442
= 2443 2452
refl 2441
law 2454
subst 2453 2440 127 2448 2455
subst 2444 2445 2330 2451 2456
spec 2014 127 2021
subst 2439 2441 2330 2457 2458
* 1 225
= 1595 2460
refl 2283
law 2462
subst 2461 357 1991 2041 2463
subst 2436 2437 2330 2459 2464
refl 2284
law 2466
subst 2435 2283 2330 2465 2467
subst 2416 2417 2340 2434 2468
subst 2416 2340 2331 2382 2469
refl 2285
law 2471
subst 2415 2284 2331 2470 2472
subst 2334 2397 2335 2414 2473
subst 2334 2335 2332 2396 2474
subst 2333 2285 2332 2475 2472
+ 2330 1991
+ 2336 1991
= 2478 1
+ 51 2346
+ 127 2480
+ 51 225
+ 51 2482
+ 225 2483
= 2484 1
+ 51 2347
+ 225 2482
+ 51 2487
= 2488 341
refl 2486
law 2490
subst 2489 2347 2331 2359 2491
spec 2351 2346 2358
subst 2485 2486 2332 2492 2493
+ 127 1991
+ 127 2495
+ 225 1991
+ 225 2497
= 2498 2349
= 2497 1
+ 51 1908
+ 51 2361
= 2502 341
refl 2501
law 2504
subst 2503 1908 2346 2367 2505
spec 2351 51 2358
subst 2500 2501 2480 2506 2507
refl 2496
law 2509
subst 2499 2495 2480 2508 2510
spec 2373 1991 2379
subst 2479 2496 2481 2511 2512
subst 2479 2481 2332 2494 2513
+ 2330 357
+ 2336 357
= 2516 2371
refl 2515
law 2518
subst 2517 357 1991 2041 2519
+ 1 357
= 2328 2521
refl 2327
law 2523
subst 2522 2283 2330 2465 2524
subst 2329 2515 2477 2520 2525
subst 2329 2477 2332 2514 2526
subst 2329 2332 2285 2476 2527
subst 2326 2327 2285 2528 1909
mp 2135 2288 2529
= 375 2058
imp 2531 89
all 2532
imp 2533 89
imp 2534 414
all 2535
all 2536
all 2537
* 225 225
+ 1590 2539
s 2540
+ 2541 1
* 2076 5
s 2543
= 2542 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 2540
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2538 2558
imp 2559 89
imp 2560 89
imp 373 2561
imp 2562 89
imp 2563 89
imp 356 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2107 89
imp 2572 2573
s 1697
= 375 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 414
all 2580
all 2581
all 2582
* 517 5
s 2584
= 1370 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 225
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2598 89
imp 2583 2599
imp 2600 89
imp 2601 89
imp 373 2602
imp 2603 89
imp 2604 89
imp 356 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 375 1697
imp 2614 89
all 2615
imp 2616 89
imp 2617 414
all 2618
all 2619
all 2620
* 516 5
s 2622
= 224 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 127
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
imp 2636 89
imp 2621 2637
imp 2638 89
imp 2639 89
imp 373 2640
imp 2641 89
imp 2642 89
imp 356 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
= 375 1473
imp 2652 89
all 2653
imp 2654 89
imp 2655 414
all 2656
all 2657
all 2658
* 725 5
s 2660
= 1370 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 225
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 2659 2675
imp 2676 89
imp 2677 89
imp 373 2678
imp 2679 89
imp 2680 89
imp 356 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
s 1473
= 375 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 414
all 2695
all 2696
all 2697
* 1222 5
s 2699
= 419 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 112
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
imp 2713 89
imp 2698 2714
imp 2715 89
imp 2716 89
imp 373 2717
imp 2718 89
imp 2719 89
imp 356 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 375 2137
imp 2729 89
all 2730
imp 2731 89
imp 2732 414
all 2733
all 2734
all 2735
+ 2539 1591
s 2737
+ 2738 1
* 1628 5
s 2740
= 2739 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 2737
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
imp 2754 89
imp 2736 2755
imp 2756 89
imp 2757 89
imp 373 2758
imp 2759 89
imp 2760 89
imp 356 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
* 225 112
+ 225 112
* 112 2771
+ 2770 2772
s 2773
+ 2774 1
= 2775 2150
imp 2776 89
all 2777
imp 2778 89
+ 2155 2773
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 2146 2788
imp 2789 89
imp 2790 89
imp 373 2791
imp 2792 89
imp 2793 89
imp 356 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2769 2803
imp 2804 89
imp 2728 2805
imp 2689 2806
= 375 1836
imp 2808 89
all 2809
imp 2810 89
imp 2811 414
all 2812
all 2813
all 2814
* 599 5
s 2816
= 224 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 127
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2833 89
imp 373 2834
imp 2835 89
imp 2836 89
imp 356 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
s 1836
= 375 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 414
all 2851
all 2852
all 2853
* 1425 5
s 2855
= 419 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 112
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
imp 2869 89
imp 2854 2870
imp 2871 89
imp 2872 89
imp 373 2873
imp 2874 89
imp 2875 89
imp 356 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 375 2209
imp 2885 89
all 2886
imp 2887 89
imp 2888 414
all 2889
all 2890
all 2891
* 2221 5
s 2893
= 1594 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 1592
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2892 2908
imp 2909 89
imp 2910 89
imp 373 2911
imp 2912 89
imp 2913 89
imp 356 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
= 1641 2224
imp 2923 89
all 2924
imp 2925 89
+ 2229 1639
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2218 2935
imp 2936 89
imp 2937 89
imp 373 2938
imp 2939 89
imp 2940 89
imp 356 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2922 2950
imp 2951 89
imp 2884 2952
imp 2845 2953
all 2954
spec 1679 127 1909
spec 2955 5 2956
spec 2807 17 2957
mp 2651 2958 1909
= 2108 2298
imp 2960 89
all 2961
imp 2962 89
+ 2303 567
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2296 2972
imp 2973 89
imp 2974 89
imp 373 2975
imp 2976 89
imp 2977 89
imp 356 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
= 2361 1
= 1 226
= 226 1
= 1 2361
+ 127 0
s 2991
+ 225 0
s 2993
= 2994 193
add0 127
law 2996
refl 2992
law 2998
subst 2995 2991 127 2997 2999
addS 127 0
law 3001
subst 2987 2992 223 3000 3002
refl 1908
law 3004
subst 2990 1908 223 3003 3005
subst 2989 1908 2346 2367 3006
refl 223
law 3008
subst 2988 223 2346 3007 3009
subst 2987 2346 223 3010 2367
subst 2986 1908 223 3011 1909
mp 2613 2959 3012
mp 2107 1909 1909
intro 3014
intro 3015
mp 2574 3013 3016
intro 3017
dne 3018
mp 2107 2530 3019
subst 1681 1685 1687 2056 3020
intro 3021
intro 3022
intro 3023
intro 3024
gen 3025
gen 3026
gen 3027
gen 3028
gen 3029
intro 3030
+ 2539 1590
s 3032
+ 3033 1
= 3034 2298
imp 3035 89
all 3036
imp 3037 89
+ 2303 3032
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 3046 89
imp 2296 3047
imp 3048 89
imp 3049 89
imp 373 3050
imp 3051 89
imp 3052 89
imp 356 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
s 1978
s 1692
+ 112 112
s 3064
= 3065 1
+ 51 1978
* 357 112
s 3068
= 1 3069
= 3069 1
+ 1978 51
+ 3064 51
= 3073 1
+ 51 17
+ 17 3075
+ 112 341
+ 51 113
= 3077 3078
+ 127 8
+ 5 128
= 3080 3081
all 3082
spec 34 17 1909
spec 3083 51 3084
spec 3079 17 3085
+ 17 51
+ 17 3087
+ 112 51
+ 112 3089
= 3090 113
= 113 1988
spec 15 17 1909
spec 3092 51 3093
refl 3088
law 3095
subst 3091 3087 3075 3094 3096
+ 3064 1
+ 112 113
= 3098 3099
+ 127 5
+ 3101 1
= 3102 3080
all 3103
spec 23 17 1909
spec 3104 17 3105
spec 3100 51 3106
subst 3074 3088 3076 3097 3107
subst 3074 3076 3067 3086 3108
= 1 3073
+ 1978 0
s 3111
+ 3064 0
s 3113
= 3114 193
add0 1978
law 3116
refl 3112
law 3118
subst 3115 3111 1978 3117 3119
addS 1978 0
law 3121
subst 3074 3112 3062 3120 3122
refl 3072
law 3124
subst 3110 3072 3062 3123 3125
= 3069 193
= 3068 1
* 1991 112
= 3129 1
* 51 112
+ 3131 3131
= 3132 1
+ 112 3131
= 3134 113
spec 56 17 1909
refl 2000
law 3137
subst 3135 1996 17 3136 3138
+ 1 3131
= 3132 3140
refl 1997
law 3142
subst 3141 1996 17 3136 3143
subst 3133 2000 1978 3139 3144
spec 2014 17 2021
subst 3130 1997 1978 3145 3146
= 3068 1943
refl 1692
law 3149
subst 3148 357 1991 2041 3150
subst 3128 1993 1978 3147 3151
refl 3063
law 3153
subst 3127 1692 1978 3152 3154
subst 3071 3062 3072 3126 3155
subst 3071 3072 3067 3109 3156
subst 3070 3063 3067 3157 3154
subst 3066 3072 3067 3109 3126
subst 3066 3067 3063 3158 3159
+ 655 655
s 3161
= 375 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 414
all 3167
all 3168
all 3169
s 2336
s 3171
* 3172 5
s 3173
= 1594 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 1592
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
imp 3187 89
imp 3170 3188
imp 3189 89
imp 3190 89
imp 373 3191
imp 3192 89
imp 3193 89
imp 356 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
s 3162
= 375 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 414
all 3208
all 3209
all 3210
s 3172
* 3212 5
s 3213
= 1641 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 1639
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
imp 3227 89
imp 3211 3228
imp 3229 89
imp 3230 89
imp 373 3231
imp 3232 89
imp 3233 89
imp 356 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3202 3243
+ 558 558
s 3245
= 375 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 414
all 3251
all 3252
all 3253
+ 2539 1637
s 3255
+ 3256 1
+ 567 567
s 3258
s 3259
* 3260 5
s 3261
= 3257 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 3255
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3254 3276
imp 3277 89
imp 3278 89
imp 373 3279
imp 3280 89
imp 3281 89
imp 356 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
s 3246
= 375 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 414
all 3296
all 3297
all 3298
* 127 2771
+ 2770 3300
s 3301
+ 3302 1
s 3260
* 3304 5
s 3305
= 3303 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 3301
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 89
imp 3299 3320
imp 3321 89
imp 3322 89
imp 373 3323
imp 3324 89
imp 3325 89
imp 356 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3290 3335
imp 3336 89
imp 638 3337
imp 1397 3338
= 419 2585
imp 3340 89
all 3341
imp 3342 89
+ 2590 112
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 3351 89
imp 2583 3352
imp 3353 89
imp 3354 89
imp 373 3355
imp 3356 89
imp 3357 89
imp 356 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
+ 1697 1697
s 3367
= 375 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 414
all 3373
all 3374
all 3375
* 567 127
+ 3377 2770
s 3378
+ 3379 1
+ 515 515
s 3381
s 3382
* 3383 5
s 3384
= 3380 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 3378
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
imp 3376 3399
imp 3400 89
imp 3401 89
imp 373 3402
imp 3403 89
imp 3404 89
imp 356 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
s 3368
= 375 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 414
all 3419
all 3420
all 3421
* 225 1274
+ 1485 3423
s 3424
+ 3425 1
s 3383
* 3427 5
s 3428
= 3426 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 3424
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3422 3443
imp 3444 89
imp 3445 89
imp 373 3446
imp 3447 89
imp 3448 89
imp 356 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3413 3458
imp 3459 89
imp 3366 3460
imp 2651 3461
all 3462
+ 1836 655
s 3464
= 375 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 414
all 3470
all 3471
all 3472
* 655 127
+ 3474 1485
s 3475
+ 3476 1
+ 558 225
s 3478
s 3479
* 3480 5
s 3481
= 3477 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 3475
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 89
imp 3473 3496
imp 3497 89
imp 3498 89
imp 373 3499
imp 3500 89
imp 3501 89
imp 356 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
s 3465
= 375 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 414
all 3516
all 3517
all 3518
* 655 112
+ 3520 1532
s 3521
+ 3522 1
s 3480
* 3524 5
s 3525
= 3523 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 3521
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 89
imp 3519 3540
imp 3541 89
imp 3542 89
imp 373 3543
imp 3544 89
imp 3545 89
imp 356 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3510 3555
imp 3556 89
imp 791 3557
imp 693 3558
all 3559
all 3560
all 3561
imp 638 3562
imp 1397 3563
v n13
+ 3565 655
s 3566
= 375 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 414
all 3572
all 3573
all 3574
+ 1697 225
s 3576
s 3577
* 3578 5
s 3579
= 1488 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 1486
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 89
imp 3575 3594
imp 3595 89
imp 3596 89
imp 373 3597
imp 3598 89
imp 3599 89
imp 356 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
s 3567
= 375 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 414
all 3614
all 3615
all 3616
s 3578
* 3618 5
s 3619
= 1535 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 1533
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
imp 3617 3634
imp 3635 89
imp 3636 89
imp 373 3637
imp 3638 89
imp 3639 89
imp 356 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3608 3649
imp 3650 89
imp 791 3651
imp 693 3652
all 3653
all 3654
all 3655
imp 3366 3656
imp 2651 3657
all 3658
spec 1578 17 1909
spec 3659 5 3660
spec 3564 1 3661
mp 693 3662 1909
mp 791 3663 1909
spec 1573 17 3664
spec 3463 5 3665
spec 3339 1 3666
mp 693 3667 1909
mp 791 3668 1909
mp 3202 1909 1909
intro 3670
intro 3671
mp 3244 3669 3672
intro 3673
dne 3674
subst 3061 3062 3063 3160 3675
mp 1627 1909 3676
* 225 127
+ 225 127
* 127 3679
+ 3678 3680
s 3681
+ 3682 1
= 3683 2298
imp 3684 89
all 3685
imp 3686 89
+ 2303 3681
= 17 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 89
imp 2296 3696
imp 3697 89
imp 3698 89
imp 373 3699
imp 3700 89
imp 3701 89
imp 356 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
s 3062
s 3063
s 3065
= 3713 1
+ 51 3067
s 3069
= 1 3716
= 3716 1
+ 3067 51
+ 51 3064
+ 3720 51
= 3721 1
+ 51 3072
+ 51 3073
= 3724 341
refl 3723
law 3726
subst 3725 3072 3067 3109 3727
+ 3720 1
+ 51 3098
= 3729 3730
spec 2392 1978 2393
spec 3731 51 3732
subst 3722 3723 3715 3728 3733
s 3067
= 1 3721
+ 3067 0
s 3737
+ 3720 0
s 3739
= 3740 193
add0 3067
law 3742
refl 3738
law 3744
subst 3741 3737 3067 3743 3745
addS 3067 0
law 3747
subst 3722 3738 3735 3746 3748
refl 3719
law 3750
subst 3736 3719 3735 3749 3751
= 3716 193
refl 3712
law 3754
subst 3753 3063 3067 3157 3755
subst 3718 3735 3719 3752 3756
subst 3718 3719 3715 3734 3757
subst 3717 3712 3715 3758 3755
= 3713 193
refl 3711
law 3761
subst 3760 3062 3067 3159 3762
subst 3714 3735 3719 3752 3763
subst 3714 3719 3715 3734 3764
subst 3714 3715 3712 3759 3765
mp 3242 1909 1909
intro 3767
intro 3768
mp 3244 3669 3769
intro 3770
dne 3771
subst 3710 3711 3712 3766 3772
mp 1672 3677 3773
intro 3774
intro 3775
intro 3776
gen 3777
gen 3778
gen 3779
mp 1680 3031 3780
intro 3781
= 419 1236
imp 3783 89
all 3784
imp 3785 89
+ 1241 112
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 89
imp 1230 3795
imp 3796 89
imp 3797 89
imp 373 3798
imp 3799 89
imp 3800 89
imp 356 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
+ 1473 725
s 3810
= 375 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 414
all 3816
all 3817
all 3818
+ 655 226
s 3820
s 3821
* 3822 5
s 3823
= 1488 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 1486
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3819 3838
imp 3839 89
imp 3840 89
imp 373 3841
imp 3842 89
imp 3843 89
imp 356 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
s 3811
= 375 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 414
all 3858
all 3859
all 3860
s 3822
* 3862 5
s 3863
= 1535 3864
imp 3865 89
all 3866
imp 3867 89
* 1 3864
+ 3869 1533
= 17 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3877 89
imp 3861 3878
imp 3879 89
imp 3880 89
imp 373 3881
imp 3882 89
imp 3883 89
imp 356 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3852 3893
imp 3894 89
imp 3809 3895
imp 764 3896
all 3897
all 3898
imp 1573 3899
all 3900
= 224 343
imp 3902 89
all 3903
imp 3904 89
+ 348 127
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 418 3914
imp 3915 89
imp 3916 89
imp 373 3917
imp 3918 89
imp 3919 89
imp 356 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 1697 0
s 3929
= 375 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 414
all 3935
all 3936
all 3937
+ 515 0
s 3939
s 3940
* 3941 5
s 3942
= 3380 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 3378
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3956 89
imp 3938 3957
imp 3958 89
imp 3959 89
imp 373 3960
imp 3961 89
imp 3962 89
imp 356 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
s 3930
= 375 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 414
all 3977
all 3978
all 3979
s 3941
* 3981 5
s 3982
= 3426 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 3424
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 89
imp 3980 3997
imp 3998 89
imp 3999 89
imp 373 4000
imp 4001 89
imp 4002 89
imp 356 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 3971 4012
imp 4013 89
imp 483 4014
imp 3928 4015
all 4016
all 4017
ind 1573
+ 1473 0
s 4020
= 375 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 414
all 4026
all 4027
all 4028
+ 655 0
s 4030
s 4031
* 4032 5
s 4033
= 419 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 112
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 89
imp 4029 4048
imp 4049 89
imp 4050 89
imp 373 4051
imp 4052 89
imp 4053 89
imp 356 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
+ 148 70
+ 146 148
= 1 4064
+ 1955 148
= 4066 112
= 1 17
spec 447 5 1909
mp 3928 4069 1909
refl 5
law 4071
subst 4068 5 0 4070 4072
* 127 0
+ 4074 817
= 4075 112
spec 485 1 1909
mp 483 4077 1909
subst 1696 1 51 4078 1916
* 112 51
+ 4074 4080
= 4081 1
+ 0 17
spec 3 17 1909
* 17 51
+ 0 4085
+ 0 4080
= 4087 2
spec 53 17 1909
refl 4086
law 4090
subst 4088 4085 17 4089 4091
+ 1 4080
= 4081 4093
* 112 0
mul0 112
law 4096
+ 4095 4085
refl 4098
law 4099
subst 4094 4095 0 4097 4100
subst 4082 4086 4083 4092 4101
subst 4082 4083 17 4084 4102
subst 4076 51 1 4079 4103
subst 4067 0 5 4073 4104
refl 4063
law 4106
subst 4065 4063 17 4105 4107
= 1 2994
= 2994 1
subst 4110 223 1908 3006 3000
subst 4110 1908 2346 2367 4111
subst 4109 2992 2346 4112 2999
subst 2989 2346 2992 4113 3007
subst 2986 223 2992 4114 1909
subst 4062 17 4063 4108 4115
mp 3971 1909 4116
s 4021
= 375 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 414
all 4123
all 4124
all 4125
s 4032
* 4127 5
s 4128
= 419 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 112
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
imp 4142 89
imp 4126 4143
imp 4144 89
imp 4145 89
imp 373 4146
imp 4147 89
imp 4148 89
imp 356 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
+ 112 17
+ 817 68
* 112 18
+ 1954 4160
= 1 4161
* 112 13
+ 1954 4163
= 4164 1274
* 112 2
+ 1955 4166
= 4167 1274
* 127 51
+ 0 51
* 112 4170
+ 4169 4171
= 4172 1
= 1 1274
+ 1 127
= 128 4175
spec 15 112 1909
spec 4176 17 4177
refl 4158
law 4179
subst 4174 4158 1689 4178 4180
* 17 4170
+ 112 4182
+ 127 4171
= 4184 128
= 4171 1
= 4171 817
spec 3 51 1909
refl 4182
law 4189
subst 4187 4170 51 4188 4190
subst 4186 4085 17 4089 4191
refl 4183
law 4193
subst 4185 4182 17 4192 4194
+ 1 4171
= 4172 4196
spec 53 112 1909
+ 4080 4182
refl 4199
law 4200
subst 4197 4080 112 4198 4201
subst 4173 4183 4158 4195 4202
subst 4173 4158 1689 4178 4203
subst 4173 1689 4158 4181 4204
subst 4168 51 1 4079 4205
subst 4165 0 5 4073 4206
refl 4159
law 4208
subst 4162 4159 4158 4207 4209
+ 515 567
s 4211
+ 4212 1
= 4213 2298
imp 4214 89
all 4215
imp 4216 89
+ 2303 4211
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 89
imp 2296 4226
imp 4227 89
imp 4228 89
imp 373 4229
imp 4230 89
imp 4231 89
imp 356 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
s 2992
= 734 1
s 2994
= 1 4243
= 4243 1
+ 2346 51
+ 2482 51
= 4247 1
+ 2482 1
= 4249 2350
spec 2392 127 2393
spec 4250 51 4251
subst 4248 2501 2480 2506 4252
s 2346
= 1 4247
+ 2346 0
s 4256
+ 2482 0
s 4258
= 4259 193
add0 2346
law 4261
refl 4257
law 4263
subst 4260 4256 2346 4262 4264
addS 2346 0
law 4266
subst 4248 4257 4254 4265 4267
refl 4246
law 4269
subst 4255 4246 4254 4268 4270
= 4243 193
refl 4241
law 4273
subst 4272 2992 2346 4112 4274
subst 4245 4254 4246 4271 4275
subst 4245 4246 2480 4253 4276
subst 4244 4241 2480 4277 4274
= 734 193
refl 526
law 4280
subst 4279 223 2346 3007 4281
subst 4242 4254 4246 4271 4282
subst 4242 4246 2480 4253 4283
subst 4242 2480 4241 4278 4284
= 2108 2623
imp 4286 89
all 4287
imp 4288 89
+ 2628 567
= 17 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 4297 89
imp 2621 4298
imp 4299 89
imp 4300 89
imp 373 4301
imp 4302 89
imp 4303 89
imp 356 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
= 2147 2661
imp 4313 89
all 4314
imp 4315 89
+ 2666 515
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 2659 4325
imp 4326 89
imp 4327 89
imp 373 4328
imp 4329 89
imp 4330 89
imp 356 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
s 2690
= 375 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 414
all 4345
all 4346
all 4347
+ 515 112
s 4349
+ 4350 1
s 1222
* 4352 5
s 4353
= 4351 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 4349
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 89
imp 4348 4368
imp 4369 89
imp 4370 89
imp 373 4371
imp 4372 89
imp 4373 89
imp 356 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 2728 4382
imp 4339 4383
s 2846
= 375 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 414
all 4390
all 4391
all 4392
s 1425
* 4394 5
s 4395
= 1276 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 1274
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 89
imp 4393 4410
imp 4411 89
imp 4412 89
imp 373 4413
imp 4414 89
imp 4415 89
imp 356 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 2884 4424
imp 2845 4425
all 4426
spec 1307 127 1909
spec 4427 112 4428
spec 4384 17 4429
mp 4312 4430 1909
mp 2613 4431 1909
subst 4240 526 4241 4285 4432
subst 4157 4158 4159 4210 4433
mp 4011 4117 4434
intro 4435
intro 4436
intro 4437
gen 4438
gen 4439
mp 4018 4019 4440
= 419 570
imp 4442 89
all 4443
imp 4444 89
+ 575 112
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 566 4454
imp 4455 89
imp 4456 89
imp 373 4457
imp 4458 89
imp 4459 89
imp 356 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
spec 1368 17 1909
+ 1836 599
s 4472
= 375 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 414
all 4478
all 4479
all 4480
* 655 225
+ 4482 1484
s 4483
+ 4484 1
+ 558 568
s 4486
s 4487
* 4488 5
s 4489
= 4485 4490
imp 4491 89
all 4492
imp 4493 89
* 1 4490
+ 4495 4483
= 17 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4494 4501
imp 4502 89
imp 4503 89
imp 4481 4504
imp 4505 89
imp 4506 89
imp 373 4507
imp 4508 89
imp 4509 89
imp 356 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
s 4473
= 375 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 414
all 4524
all 4525
all 4526
* 515 3679
+ 3474 4528
s 4529
+ 4530 1
s 4488
* 4532 5
s 4533
= 4531 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 4529
= 17 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
imp 4547 89
imp 4527 4548
imp 4549 89
imp 4550 89
imp 373 4551
imp 4552 89
imp 4553 89
imp 356 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4518 4563
imp 4564 89
+ 1836 558
s 4566
= 375 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 414
all 4572
all 4573
all 4574
* 515 225
+ 3520 4576
s 4577
+ 4578 1
+ 558 567
s 4580
s 4581
* 4582 5
s 4583
= 4579 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 4577
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 89
imp 4575 4598
imp 4599 89
imp 4600 89
imp 373 4601
imp 4602 89
imp 4603 89
imp 356 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
s 4567
= 375 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 414
all 4618
all 4619
all 4620
+ 112 225
* 515 4622
+ 4482 4623
s 4624
+ 4625 1
s 4582
* 4627 5
s 4628
= 4626 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 4624
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
imp 4642 89
imp 4621 4643
imp 4644 89
imp 4645 89
imp 373 4646
imp 4647 89
imp 4648 89
imp 356 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4612 4658
imp 4659 89
+ 3565 2575
s 4661
= 375 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 414
all 4667
all 4668
all 4669
+ 1697 516
s 4671
s 4672
* 4673 5
s 4674
= 419 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 112
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 89
imp 4670 4689
imp 4690 89
imp 4691 89
imp 373 4692
imp 4693 89
imp 4694 89
imp 356 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
* 225 17
* 127 42
+ 4704 4705
+ 4704 1954
+ 1485 4704
= 1 4708
* 225 1
+ 1485 4710
+ 5 112
* 225 4712
+ 1485 4713
= 4711 4714
= 224 1436
imp 4716 89
all 4717
imp 4718 89
+ 1441 127
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 89
imp 1433 4728
imp 4729 89
imp 4730 89
imp 373 4731
imp 4732 89
imp 4733 89
imp 356 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 1370 610
imp 4743 89
all 4744
imp 4745 89
+ 615 225
= 17 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 89
imp 607 4755
imp 4756 89
imp 4757 89
imp 373 4758
imp 4759 89
imp 4760 89
imp 356 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
= 2108 2585
imp 4770 89
all 4771
imp 4772 89
+ 2590 567
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
imp 4781 89
imp 2583 4782
imp 4783 89
imp 4784 89
imp 373 4785
imp 4786 89
imp 4787 89
imp 356 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
s 2575
= 375 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 414
all 4802
all 4803
all 4804
s 517
* 4806 5
s 4807
= 419 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 112
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
imp 4821 89
imp 4805 4822
imp 4823 89
imp 4824 89
imp 373 4825
imp 4826 89
imp 4827 89
imp 356 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
= 1 4712
imp 4836 4837
imp 4796 4838
imp 2651 4839
= 224 2700
imp 4841 89
all 4842
imp 4843 89
+ 2705 127
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4844 4850
imp 4851 89
imp 4852 89
imp 2698 4853
imp 4854 89
imp 4855 89
imp 373 4856
imp 4857 89
imp 4858 89
imp 356 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
= 419 4354
imp 4868 89
all 4869
imp 4870 89
+ 4359 112
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 4348 4880
imp 4881 89
imp 4882 89
imp 373 4883
imp 4884 89
imp 4885 89
imp 356 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 1465
imp 4867 4895
imp 2689 4896
all 4897
= 1370 2817
imp 4899 89
all 4900
imp 4901 89
+ 2822 225
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4910 89
imp 2815 4911
imp 4912 89
imp 4913 89
imp 373 4914
imp 4915 89
imp 4916 89
imp 356 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
= 224 2856
imp 4926 89
all 4927
imp 4928 89
+ 2861 127
= 17 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4929 4935
imp 4936 89
imp 4937 89
imp 2854 4938
imp 4939 89
imp 4940 89
imp 373 4941
imp 4942 89
imp 4943 89
imp 356 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
= 419 4396
imp 4953 89
all 4954
imp 4955 89
+ 4401 112
= 17 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
imp 4964 89
imp 4393 4965
imp 4966 89
imp 4967 89
imp 373 4968
imp 4969 89
imp 4970 89
imp 356 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 1465
imp 4952 4980
imp 4925 4981
all 4982
all 4983
spec 1471 112 1909
spec 4984 1 4985
spec 4898 17 4986
spec 4840 5 4987
mp 4468 4988 1909
mp 4769 4989 1909
mp 4742 4990 1909
subst 4068 5 42 4991 4072
refl 4706
law 4993
subst 4715 42 5 4992 4994
refl 4707
law 4996
subst 4709 4707 4706 4995 4997
* 558 567
+ 127 567
* 655 5000
+ 4999 5001
s 5002
+ 5003 1
= 5004 2298
imp 5005 89
all 5006
imp 5007 89
+ 2303 5002
= 17 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 5015 89
imp 5016 89
imp 2296 5017
imp 5018 89
imp 5019 89
imp 373 5020
imp 5021 89
imp 5022 89
imp 356 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
+ 567 112
s 5032
s 5033
+ 567 246
s 5035
+ 515 127
s 5037
s 5038
= 5039 1
+ 112 567
+ 51 5041
+ 51 5042
+ 515 223
s 5044
= 1 5045
= 5045 1
+ 5042 51
+ 127 515
+ 51 5049
+ 5050 51
= 5051 1
+ 5041 51
+ 51 5053
+ 5049 51
+ 51 5055
= 5056 341
= 5055 1
+ 51 567
+ 112 5059
+ 127 341
+ 51 128
= 5061 5062
+ 225 8
+ 5 2349
= 5064 5065
all 5066
spec 34 112 1909
spec 5067 51 5068
spec 5063 567 5069
+ 567 51
+ 112 5071
+ 127 1707
= 5073 128
+ 515 1
+ 1 515
= 5075 5076
spec 15 567 1909
spec 5077 51 5078
refl 5072
law 5080
subst 5074 5071 5059 5079 5081
+ 5049 1
+ 127 5075
= 5083 5084
+ 980 1
= 5086 5064
all 5087
spec 23 112 1909
spec 5088 567 5089
spec 5085 51 5090
subst 5058 5072 5060 5082 5091
subst 5058 5060 5042 5070 5092
refl 5054
law 5094
subst 5057 5053 5042 5093 5095
+ 5050 1
+ 51 5083
= 5097 5098
spec 2392 5041 2393
spec 5099 51 5100
subst 5052 5054 5043 5096 5101
s 5042
= 1 5051
+ 5042 0
s 5105
+ 5050 0
s 5107
= 5108 193
add0 5042
law 5110
refl 5106
law 5112
subst 5109 5105 5042 5111 5113
addS 5042 0
law 5115
subst 5052 5106 5103 5114 5116
refl 5048
law 5118
subst 5104 5048 5103 5117 5119
= 5045 193
= 5044 1
+ 51 112
+ 567 5123
+ 515 2346
= 5125 1
+ 51 5032
+ 51 5037
= 5128 341
spec 5077 112 5078
refl 5127
law 5131
subst 5129 5032 5041 5130 5132
+ 515 341
+ 51 5075
= 5134 5135
+ 655 8
+ 655 1
+ 5 5138
= 5137 5139
all 5140
spec 34 567 1909
spec 5141 51 5142
spec 5136 112 5143
subst 5126 5127 5042 5133 5144
= 5044 5075
= 223 1
spec 4176 51 4177
= 1 1908
= 1908 1
+ 112 0
s 5151
= 2992 193
add0 112
law 5154
refl 5152
law 5156
subst 5153 5151 112 5155 5157
addS 112 0
law 5159
subst 5150 5152 246 5158 5160
refl 3089
law 5162
subst 5149 3089 246 5161 5163
subst 5147 3089 5123 5148 5164
refl 5035
law 5166
subst 5146 246 5123 5165 5167
subst 5122 5124 5042 5145 5168
refl 5036
law 5170
subst 5121 5035 5042 5169 5171
subst 5047 5103 5048 5120 5172
subst 5047 5048 5043 5102 5173
subst 5046 5036 5043 5174 5171
= 5039 193
= 5038 1
s 5041
= 1 5055
+ 5041 0
s 5180
+ 5049 0
s 5182
= 5183 193
add0 5041
law 5185
refl 5181
law 5187
subst 5184 5180 5041 5186 5188
addS 5041 0
law 5190
subst 5058 5181 5178 5189 5191
refl 5053
law 5193
subst 5179 5053 5178 5192 5194
= 5038 193
refl 5033
law 5197
subst 5196 5032 5041 5130 5198
subst 5177 5178 5053 5195 5199
subst 5177 5053 5042 5093 5200
refl 5034
law 5202
subst 5176 5033 5042 5201 5203
subst 5040 5103 5048 5120 5204
subst 5040 5048 5043 5102 5205
subst 5040 5043 5036 5175 5206
mp 4657 1909 1909
intro 5208
intro 5209
mp 4659 1909 5210
intro 5211
dne 5212
subst 5031 5034 5036 5207 5213
subst 4703 4706 4707 4998 5214
mp 4518 1909 5215
s 4662
= 375 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 414
all 5222
all 5223
all 5224
s 4673
* 5226 5
s 5227
= 419 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 112
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
imp 5225 5242
imp 5243 89
imp 5244 89
imp 373 5245
imp 5246 89
imp 5247 89
imp 356 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
+ 4710 146
+ 5257 4706
* 225 5
* 127 18
+ 5259 5260
* 567 17
* 225 4158
+ 5262 5263
= 1 5264
* 567 1
* 225 113
+ 5266 5267
* 567 5
+ 5269 2770
+ 5270 4714
= 5268 5271
* 567 4712
+ 112 4712
* 225 5274
+ 5273 5275
= 5276 1
* 1 127
* 17 127
* 17 225
+ 5279 5280
+ 5279 5281
+ 2460 5282
+ 5278 5283
= 1 5271
= 5271 1
+ 2460 5279
+ 5278 5281
+ 5287 5288
* 5 567
* 112 225
+ 5290 5291
* 5 225
* 112 567
+ 5291 5294
+ 5293 5295
+ 5292 5296
= 5297 1
+ 5278 5282
+ 2460 5299
+ 5293 1
+ 5290 5301
+ 5290 1
+ 5293 5303
= 5302 5304
* 17 515
+ 5306 8
+ 5306 1
+ 5 5308
= 5307 5309
all 5310
spec 34 2460 1909
spec 5311 5278 5312
spec 5305 5282 5313
+ 5279 5288
+ 2460 5315
+ 5291 5296
+ 5290 5317
= 5318 5303
+ 5291 5301
+ 5291 1
+ 5293 5321
= 5320 5322
* 127 567
+ 5324 8
+ 5324 1
+ 5 5326
= 5325 5327
all 5328
spec 34 5279 1909
spec 5329 5278 5330
spec 5323 5281 5331
refl 5316
law 5333
subst 5319 5315 5299 5332 5334
+ 5292 1
+ 5290 5321
= 5336 5337
+ 5306 5
+ 5339 1
= 5340 5307
all 5341
spec 23 2460 1909
spec 5342 5279 5343
spec 5338 5288 5344
subst 5298 5316 5300 5335 5345
subst 5298 5300 5284 5314 5346
+ 5287 4706
+ 5292 4714
= 5349 5336
= 4714 1
+ 5278 5279
+ 5280 5352
+ 5293 5291
+ 5294 5354
= 5355 1
+ 5280 5279
+ 5278 5357
+ 5294 5291
+ 5293 5359
= 5360 5301
+ 5294 1
+ 1 5294
= 5362 5363
spec 15 5280 1909
spec 5364 5279 5365
refl 5358
law 5367
subst 5361 5357 5281 5366 5368
+ 5294 5301
+ 5293 5362
= 5370 5371
* 127 515
+ 5373 8
+ 5373 1
+ 5 5375
= 5374 5376
all 5377
spec 34 5280 1909
spec 5378 5278 5379
spec 5372 5279 5380
subst 5356 5358 5288 5369 5381
+ 5280 4705
+ 5294 4713
= 5384 5362
= 4713 1
+ 1955 146
+ 5259 2770
= 5388 1
+ 5278 146
+ 5293 2770
= 5391 5301
= 4710 2460
spec 66 127 1909
spec 5393 17 5394
refl 5390
law 5396
subst 5392 146 5279 5395 5397
+ 1 2770
= 5388 5399
spec 5393 1 5394
refl 5387
law 5402
subst 5400 1955 5278 5401 5403
subst 5389 5390 5352 5398 5404
* 225 8
+ 5259 4710
= 5406 5407
* 567 8
+ 5269 5266
= 5409 5410
all 5411
spec 74 127 1909
spec 5412 1 5413
spec 5408 17 5414
subst 5386 5387 5352 5405 5415
refl 5383
law 5417
subst 5385 4705 5352 5416 5418
+ 1 4713
= 4714 5420
* 1 567
= 5266 5422
spec 66 225 1909
spec 5423 17 5424
subst 5421 4704 5280 5425 4994
subst 5351 5383 5353 5419 5426
subst 5351 5353 5288 5382 5427
refl 5348
law 5429
subst 5350 4706 5288 5428 5430
+ 1 4714
= 5271 5432
= 5270 1
+ 2460 146
+ 5290 2770
= 5436 5303
refl 5435
law 5438
subst 5437 146 5279 5395 5439
= 5270 5399
spec 5423 1 5424
refl 5257
law 5443
subst 5441 4710 2460 5442 5444
subst 5434 5435 5287 5440 5445
refl 5258
law 5447
subst 5433 5257 5287 5446 5448
subst 5286 5348 5289 5431 5449
subst 5286 5289 5284 5347 5450
subst 5285 5258 5284 5451 5448
+ 2460 5280
+ 5279 5279
+ 5278 5454
+ 5453 5455
+ 5290 5294
+ 5291 5291
+ 5293 5458
+ 5457 5459
= 5460 1
+ 5280 5455
+ 2460 5462
+ 5294 5459
+ 5290 5464
= 5465 5303
= 5464 1
+ 5280 5454
+ 5278 5468
+ 5294 5458
+ 5293 5470
= 5471 5301
= 5470 1
+ 5279 5357
+ 5291 5359
= 5475 5321
refl 5474
law 5477
subst 5476 5357 5281 5366 5478
+ 5294 5321
+ 5291 5362
= 5480 5481
spec 5378 5279 5379
spec 5482 5279 5483
subst 5473 5474 5282 5479 5484
refl 5469
law 5486
subst 5472 5468 5282 5485 5487
spec 5372 5454 5380
subst 5467 5469 5299 5488 5489
refl 5463
law 5491
subst 5466 5462 5299 5490 5492
+ 5457 1
+ 5290 5362
= 5494 5495
spec 5342 5280 5343
spec 5496 5455 5497
subst 5461 5463 5300 5493 5498
subst 5461 5300 5284 5314 5499
+ 17 42
* 127 5501
+ 5453 5502
+ 5457 5275
= 5504 5494
= 5275 1
+ 1 1978
* 127 5507
+ 5 3064
* 225 5509
= 5510 1
* 127 1978
+ 1955 5512
* 225 3064
+ 5259 5514
= 5515 1
+ 5278 5512
+ 5293 5514
= 5518 5301
= 5514 1
+ 146 146
+ 2770 2770
= 5522 1
+ 5279 146
+ 5291 2770
= 5525 5321
refl 5524
law 5527
subst 5526 146 5279 5395 5528
= 5522 5399
refl 5521
law 5531
subst 5530 146 5279 5395 5532
subst 5523 5524 5454 5529 5533
+ 2770 4710
= 5267 5535
spec 5412 17 5413
spec 5536 17 5537
subst 5520 5521 5454 5534 5538
refl 5517
law 5540
subst 5519 5512 5454 5539 5541
+ 1 5514
= 5515 5543
refl 5513
law 5545
subst 5544 1955 5278 5401 5546
subst 5516 5517 5455 5542 5547
spec 5408 1978 5414
subst 5511 5513 5455 5548 5549
= 5275 4710
+ 5 113
= 1982 5552
spec 3083 1 3084
spec 5553 17 5554
refl 5502
law 5556
subst 5551 5501 5507 5555 5557
subst 5506 5508 5455 5550 5558
refl 5503
law 5560
subst 5505 5502 5455 5559 5561
+ 1 5275
= 5276 5563
* 225 42
= 5273 1
+ 4710 4704
+ 5269 1485
= 5568 1
+ 2460 4704
+ 5290 1485
= 5571 5303
refl 5570
law 5573
subst 5572 4704 5280 5425 5574
+ 1 1485
= 5568 5576
refl 5567
law 5578
subst 5577 4710 2460 5442 5579
subst 5569 5570 5453 5575 5580
* 515 8
* 515 5
* 515 1
+ 5583 5584
= 5582 5585
all 5586
spec 74 225 1909
spec 5587 1 5588
spec 5411 17 5589
subst 5566 5567 5453 5581 5590
+ 5565 5502
refl 5592
law 5593
subst 5564 5565 5453 5591 5594
subst 5277 5503 5456 5562 5595
subst 5277 5456 5284 5500 5596
subst 5277 5284 5258 5452 5597
subst 5272 42 5 4992 5598
refl 5261
law 5600
subst 5265 5261 5258 5599 5601
* 558 127
* 655 567
+ 5603 5604
+ 5605 5002
s 5606
+ 5607 1
= 5608 2298
imp 5609 89
all 5610
imp 5611 89
+ 2303 5606
= 17 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5612 5618
imp 5619 89
imp 5620 89
imp 2296 5621
imp 5622 89
imp 5623 89
imp 373 5624
imp 5625 89
imp 5626 89
imp 356 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
s 5034
s 5036
s 5039
= 5638 1
+ 51 5043
s 5045
= 1 5641
= 5641 1
+ 5043 51
+ 51 5050
+ 5645 51
= 5646 1
+ 51 5048
+ 51 5051
= 5649 341
refl 5648
law 5651
subst 5650 5048 5043 5102 5652
+ 5645 1
+ 51 5097
= 5654 5655
spec 2392 5042 2393
spec 5656 51 5657
subst 5647 5648 5640 5653 5658
s 5043
= 1 5646
+ 5043 0
s 5662
+ 5645 0
s 5664
= 5665 193
add0 5043
law 5667
refl 5663
law 5669
subst 5666 5662 5043 5668 5670
addS 5043 0
law 5672
subst 5647 5663 5660 5671 5673
refl 5644
law 5675
subst 5661 5644 5660 5674 5676
= 5641 193
refl 5637
law 5679
subst 5678 5036 5043 5174 5680
subst 5643 5660 5644 5677 5681
subst 5643 5644 5640 5659 5682
subst 5642 5637 5640 5683 5680
= 5638 193
refl 5636
law 5686
subst 5685 5034 5043 5206 5687
subst 5639 5660 5644 5677 5688
subst 5639 5644 5640 5659 5689
subst 5639 5640 5637 5684 5690
+ 3565 1697
s 5692
= 375 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 414
all 5698
all 5699
all 5700
s 5605
+ 5702 1
+ 1697 515
s 5704
s 5705
* 5706 5
s 5707
= 5703 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 5605
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5701 5722
imp 5723 89
imp 5724 89
imp 373 5725
imp 5726 89
imp 5727 89
imp 356 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
s 5693
= 375 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 414
all 5742
all 5743
all 5744
s 5706
* 5746 5
s 5747
= 419 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 112
= 17 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 89
imp 5745 5762
imp 5763 89
imp 5764 89
imp 373 5765
imp 5766 89
imp 5767 89
imp 356 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
s 5737
= 375 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 414
all 5782
all 5783
all 5784
+ 5605 112
s 5786
+ 5787 1
s 5746
* 5789 5
s 5790
= 5788 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5786
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
imp 5804 89
imp 5785 5805
imp 5806 89
imp 5807 89
imp 373 5808
imp 5809 89
imp 5810 89
imp 356 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5776 5819
imp 5736 5820
v n14
+ 5822 1473
s 5823
= 375 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 414
all 5829
all 5830
all 5831
* 1522 5
s 5833
= 224 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 127
= 17 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
imp 5847 89
imp 5832 5848
imp 5849 89
imp 5850 89
imp 373 5851
imp 5852 89
imp 5853 89
imp 356 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
s 5824
= 375 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 414
all 5868
all 5869
all 5870
s 1522
* 5872 5
s 5873
= 419 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 112
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
imp 5887 89
imp 5871 5888
imp 5889 89
imp 5890 89
imp 373 5891
imp 5892 89
imp 5893 89
imp 356 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
s 5863
= 375 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 414
all 5908
all 5909
all 5910
s 5872
* 5912 5
s 5913
= 1276 5914
imp 5915 89
all 5916
imp 5917 89
* 1 5914
+ 5919 1274
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5918 5925
imp 5926 89
imp 5927 89
imp 5911 5928
imp 5929 89
imp 5930 89
imp 373 5931
imp 5932 89
imp 5933 89
imp 356 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5902 5942
imp 5862 5943
all 5944
spec 1307 5033 1909
spec 5945 5257 5946
spec 5821 4706 5947
mp 4612 1909 1909
intro 5949
intro 5950
mp 4659 1909 5951
intro 5952
dne 5953
mp 4612 5948 5954
mp 4657 5955 5213
subst 5635 5636 5637 5691 5956
subst 5256 5258 5261 5602 5957
mp 4562 5216 5958
intro 5959
intro 5960
+ 5603 3520
s 5962
+ 5963 1
= 5964 5708
imp 5965 89
all 5966
imp 5967 89
+ 5713 5962
= 17 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
imp 5976 89
imp 5701 5977
imp 5978 89
imp 5979 89
imp 373 5980
imp 5981 89
imp 5982 89
imp 356 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
* 558 112
* 655 1274
+ 5992 5993
s 5994
+ 5995 1
= 5996 5748
imp 5997 89
all 5998
imp 5999 89
+ 5753 5994
= 17 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
imp 6008 89
imp 5745 6009
imp 6010 89
imp 6011 89
imp 373 6012
imp 6013 89
imp 6014 89
imp 356 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 5991 6024
imp 6025 89
imp 3366 6026
imp 2651 6027
= 224 2661
imp 6029 89
all 6030
imp 6031 89
+ 2666 127
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 2659 6041
imp 6042 89
imp 6043 89
imp 373 6044
imp 6045 89
imp 6046 89
imp 356 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
* 1697 127
+ 6056 5992
s 6057
+ 6058 1
= 6059 5834
imp 6060 89
all 6061
imp 6062 89
+ 5839 6057
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 5832 6072
imp 6073 89
imp 6074 89
imp 373 6075
imp 6076 89
imp 6077 89
imp 356 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
* 1697 112
* 558 1274
+ 6087 6088
s 6089
+ 6090 1
= 6091 5874
imp 6092 89
all 6093
imp 6094 89
+ 5879 6089
= 17 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 89
imp 5871 6104
imp 6105 89
imp 6106 89
imp 373 6107
imp 6108 89
imp 6109 89
imp 356 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6086 6119
imp 6120 89
imp 2728 6121
imp 6055 6122
all 6123
spec 6124 1 1909
spec 6028 17 6125
mp 4468 6126 1909
mp 4769 6127 1909
mp 4660 5961 6128
mp 4565 1909 6129
intro 6130
gen 6131
mp 4470 4471 6132
intro 6133
dne 6134
intro 6135
intro 6136
gen 6137
gen 6138
intro 6139
gen 6140
mp 3901 4441 6141
intro 6142
intro 6143
gen 6144
gen 6145
gen 6146
mp 1579 3782 6147
intro 6148
s 3679
+ 6150 1
= 6151 1436
imp 6152 89
all 6153
imp 6154 89
+ 1441 3679
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
imp 6163 89
imp 1433 6164
imp 6165 89
imp 6166 89
imp 373 6167
imp 6168 89
imp 6169 89
imp 356 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 224 4808
imp 6179 89
all 6180
imp 6181 89
+ 4813 127
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 4805 6191
imp 6192 89
imp 6193 89
imp 373 6194
imp 6195 89
imp 6196 89
imp 356 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 4836 104
imp 6205 6206
= 224 4354
imp 6208 89
all 6209
imp 6210 89
+ 4359 127
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
imp 4348 6220
imp 6221 89
imp 6222 89
imp 373 6223
imp 6224 89
imp 6225 89
imp 356 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 4894 104
imp 6234 6235
all 6236
spec 724 374 1909
spec 6237 1 6238
spec 6207 18 6239
mp 1464 6240 1909
+ 5033 1
= 6242 4808
imp 6243 89
all 6244
imp 6245 89
+ 4813 5032
= 17 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6246 6252
imp 6253 89
imp 6254 89
imp 4805 6255
imp 6256 89
imp 6257 89
imp 373 6258
imp 6259 89
imp 6260 89
imp 356 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 3366 6269
imp 4312 6270
= 1276 4354
imp 6272 89
all 6273
imp 6274 89
+ 4359 1274
= 17 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6275 6281
imp 6282 89
imp 6283 89
imp 4348 6284
imp 6285 89
imp 6286 89
imp 373 6287
imp 6288 89
imp 6289 89
imp 356 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 2728 6298
imp 6055 6299
all 6300
spec 1307 112 1909
spec 6301 17 6302
spec 6271 5 6303
mp 1397 6304 1909
mp 1424 6305 1909
mp 6178 6241 6306
intro 6307
intro 6308
intro 6309
gen 6310
gen 6311
gen 6312
gen 6313
mp 1472 6149 6314
intro 6315
imp 1368 1341
all 6317
imp 446 89
all 6319
imp 6320 89
ind 1368
spec 6319 0 1909
mp 1323 6323 1909
intro 6324
mp 6321 6322 6325
spec 1341 1 1909
intro 6327
gen 6328
mp 6318 6326 6329
mp 1369 6316 6330
intro 6331
imp 557 89
all 6333
imp 6334 89
imp 1341 6335
all 6336
imp 483 89
all 6338
imp 6339 89
ind 1341
spec 6338 51 1909
mp 1338 6342 1909
intro 6343
mp 6340 6341 6344
imp 3809 89
all 6346
imp 6347 89
= 1233 1436
imp 6349 89
all 6350
imp 6351 89
+ 1441 1231
= 17 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6352 6358
imp 6359 89
imp 6360 89
imp 1433 6361
imp 6362 89
imp 6363 89
imp 373 6364
imp 6365 89
imp 6366 89
imp 356 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 4468 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 791 6381
spec 1272 5 1909
spec 6382 1 6383
mp 1221 6384 1909
imp 1464 89
all 6386
imp 6387 89
spec 6386 13 1909
mp 1264 1909 1909
intro 6390
intro 6391
mp 1266 1909 6392
intro 6393
dne 6394
mp 1264 6389 6395
intro 6396
mp 6388 1909 6397
intro 6398
gen 6399
mp 1269 6385 6400
intro 6401
dne 6402
mp 6348 1909 6403
intro 6404
gen 6405
mp 1340 1909 6406
intro 6407
dne 6408
intro 6409
gen 6410
mp 6337 6345 6411
mp 1342 6332 6412
intro 6413
s 357
s 6415
= 6416 349
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 347 6421
imp 6422 89
= 6416 366
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 364 6428
imp 6429 89
= 6416 314
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 312 6435
imp 6436 89
= 6416 387
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 385 6442
imp 6443 89
= 6416 405
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 403 6449
imp 6450 89
imp 6444 6451
imp 6437 6452
imp 452 6453
all 6454
all 6455
all 6456
imp 6430 89
imp 6457 6458
imp 6459 89
imp 6460 89
imp 6430 6461
imp 6462 89
imp 6463 89
imp 6423 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
spec 1336 6416 1909
* 51 51
s 6471
= 341 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 0
= 6416 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
* 357 51
s 6486
= 358 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 51
= 6416 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
* 246 51
s 6501
= 169 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 17
= 6416 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
* 374 51
s 6516
= 7 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 5
= 6416 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
* 397 51
s 6531
= 396 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 18
= 6416 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
imp 6530 6545
imp 6515 6546
imp 452 6547
all 6548
all 6549
all 6550
imp 6500 89
imp 6551 6552
imp 6553 89
imp 6554 89
imp 6500 6555
imp 6556 89
imp 6557 89
imp 6485 6558
imp 6559 89
spec 6467 51 1909
= 1991 6472
spec 6474 51 1909
= 1 6472
= 6472 1
= 6472 193
spec 56 51 1909
refl 6472
law 6568
subst 6566 6471 51 6567 6569
subst 6565 357 1991 2041 6570
subst 6564 6472 1991 6571 6569
mp 6562 6563 6572
intro 6573
mp 6476 1909 6574
* 357 6472
+ 6576 0
= 6416 6577
spec 6480 357 1909
= 6416 1
+ 51 1991
+ 51 6581
= 1 6577
= 6577 1
+ 6582 0
add0 6582
law 6586
+ 1 0
= 6577 6588
= 6576 1
* 1991 1991
= 6591 1
+ 1991 1991
+ 1991 1
+ 51 341
= 6594 6595
spec 2392 51 2393
spec 6596 1991 6597
* 51 1991
+ 6599 6599
= 6600 1
+ 1991 6599
= 6602 6594
= 6599 1
+ 6471 6471
= 6605 1
+ 51 6471
= 6607 341
refl 6607
law 6609
subst 6608 6471 51 6567 6610
+ 1 6471
= 6605 6612
refl 6605
law 6614
subst 6613 6471 51 6567 6615
subst 6606 6607 1991 6611 6616
* 51 341
+ 6471 55
= 6618 6619
* 51 8
+ 342 55
= 6621 6622
all 6623
spec 74 51 1909
spec 6624 51 6625
spec 6620 51 6626
subst 6604 6605 1991 6617 6627
refl 6602
law 6629
subst 6603 6599 1991 6628 6630
+ 1 6599
= 6600 6632
refl 6600
law 6634
subst 6633 6599 1991 6628 6635
subst 6601 6602 6593 6631 6636
spec 2014 1991 2021
subst 6592 6600 6593 6637 6638
subst 6592 6593 6582 6598 6639
* 1991 6472
= 6641 2012
refl 6641
law 6643
subst 6642 6472 1991 6571 6644
= 6576 6477
refl 6576
law 6647
subst 6646 357 1991 2041 6648
subst 6590 6641 6591 6645 6649
subst 6590 6591 6582 6640 6650
refl 6577
law 6652
subst 6589 6576 6582 6651 6653
subst 6584 6585 6582 6587 6654
subst 6583 6577 6582 6655 6653
+ 6581 51
= 6657 1
+ 1991 51
+ 51 6659
= 6660 341
spec 6596 51 6597
refl 6660
law 6663
subst 6661 6659 6581 6662 6664
+ 6581 1
+ 51 6594
= 6666 6667
spec 2392 1991 2393
spec 6668 51 6669
subst 6658 6660 6582 6665 6670
s 6581
= 1 6657
+ 6581 0
s 6674
= 6675 193
add0 6581
law 6677
refl 6675
law 6679
subst 6676 6674 6581 6678 6680
addS 6581 0
law 6682
subst 6658 6675 6672 6681 6683
refl 6657
law 6685
subst 6673 6657 6672 6684 6686
= 6416 193
= 6415 1
s 1991
= 1 6659
= 6659 1
+ 1991 0
s 6693
= 6694 193
add0 1991
law 6696
refl 6694
law 6698
subst 6695 6693 1991 6697 6699
addS 1991 0
law 6701
subst 6692 6694 6690 6700 6702
refl 6659
law 6704
subst 6691 6659 6690 6703 6705
= 6415 193
refl 6415
law 6708
subst 6707 357 1991 2041 6709
subst 6689 6690 6659 6706 6710
subst 6689 6659 6581 6662 6711
refl 6416
law 6713
subst 6688 6415 6581 6712 6714
subst 6580 6672 6657 6687 6715
subst 6580 6657 6582 6671 6716
subst 6580 6582 6577 6656 6717
mp 6578 6579 6718
intro 6719
mp 6482 6575 6720
intro 6721
mp 6485 1909 6722
+ 357 51
= 6724 6487
spec 6489 51 1909
= 6724 1
= 1 6487
= 6487 1
= 6487 193
= 6486 1
* 1991 51
= 6732 1
spec 2014 51 2021
subst 6733 6605 1991 6617 6734
= 6486 52
refl 6486
law 6737
subst 6736 357 1991 2041 6738
subst 6731 6732 1991 6735 6739
refl 6487
law 6741
subst 6730 6486 1991 6740 6742
subst 6729 6690 6659 6706 6743
subst 6729 6659 6581 6662 6744
subst 6728 6487 6581 6745 6742
+ 1 51
= 6724 6747
refl 6724
law 6749
subst 6748 357 1991 2041 6750
subst 6727 6659 6581 6662 6751
subst 6727 6581 6487 6746 6752
mp 6725 6726 6753
intro 6754
mp 6491 1909 6755
* 51 6487
+ 6757 51
= 6416 6758
spec 6495 51 1909
= 1 6758
= 6758 1
= 6758 6747
= 6757 1
* 51 6581
= 6765 1
+ 6471 6599
= 6767 1
+ 51 6599
= 6769 341
refl 6769
law 6771
subst 6770 6599 1991 6628 6772
= 6767 6632
refl 6767
law 6775
subst 6774 6471 51 6567 6776
subst 6768 6769 6581 6773 6777
spec 6620 1991 6626
subst 6766 6767 6581 6778 6779
= 6757 55
refl 6757
law 6782
subst 6781 6487 6581 6745 6783
subst 6764 6765 6581 6780 6784
refl 6758
law 6786
subst 6763 6757 6581 6785 6787
subst 6762 6657 6582 6671 6788
subst 6761 6758 6582 6789 6787
subst 6580 6582 6758 6790 6717
mp 6759 6760 6791
intro 6792
mp 6497 6756 6793
intro 6794
mp 6500 1909 6795
= 375 246
imp 6797 89
all 6798
imp 6799 89
spec 181 168 1909
= 341 246
imp 6802 89
all 6803
imp 6804 89
+ 526 1
= 6806 51
imp 6807 89
all 6808
imp 6809 89
= 6806 5
imp 6811 89
all 6812
imp 6813 89
imp 808 6814
imp 6810 6815
+ 734 1
= 6817 17
imp 6818 89
all 6819
imp 6820 89
= 6817 5
imp 6822 89
all 6823
imp 6824 89
imp 108 6825
imp 6821 6826
all 6827
s 168
spec 125 6829 1909
spec 6828 51 6830
spec 6816 168 6831
mp 452 6832 1909
spec 490 17 1909
mp 6805 6833 6834
mp 6800 6801 6835
intro 6836
dne 6837
intro 6838
intro 6839
intro 6840
gen 6841
gen 6842
gen 6843
mp 6551 1909 6844
mp 6500 6845 6795
intro 6846
mp 6554 6796 6847
intro 6848
mp 6557 6723 6849
intro 6850
mp 6560 6561 6851
intro 6852
mp 6469 6470 6853
intro 6854
mp 1338 6414 6855
intro 6856
imp 379 6453
all 6858
all 6859
all 6860
imp 6423 89
imp 6861 6862
imp 6863 89
imp 6864 89
imp 6430 6865
imp 6866 89
imp 6867 89
imp 6423 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
spec 1321 6416 1909
imp 379 6547
all 6875
all 6876
all 6877
imp 6485 89
imp 6878 6879
imp 6880 89
imp 6881 89
imp 6500 6882
imp 6883 89
imp 6884 89
imp 6485 6885
imp 6886 89
spec 6871 51 1909
= 2 246
imp 6889 89
all 6890
imp 6891 89
= 6806 0
imp 6893 89
all 6894
imp 6895 89
imp 97 6814
imp 6896 6897
spec 6828 0 6830
spec 6898 168 6899
mp 379 6900 1909
spec 97 168 1909
mp 6892 6901 6902
mp 6800 6801 6903
intro 6904
dne 6905
intro 6906
intro 6907
intro 6908
gen 6909
gen 6910
gen 6911
mp 6878 1909 6912
mp 6485 6913 6722
intro 6914
mp 6881 6796 6915
intro 6916
mp 6884 6723 6917
intro 6918
mp 6887 6888 6919
intro 6920
mp 6873 6874 6921
intro 6922
mp 1323 6857 6923
intro 6924
= 419 2623
imp 6926 89
all 6927
imp 6928 89
+ 2628 112
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
imp 6937 89
imp 2621 6938
imp 6939 89
imp 6940 89
imp 373 6941
imp 6942 89
imp 6943 89
imp 356 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
= 1233 4808
imp 6953 89
all 6954
imp 6955 89
+ 4813 1231
= 17 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 89
imp 4805 6965
imp 6966 89
imp 6967 89
imp 373 6968
imp 6969 89
imp 6970 89
imp 356 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6952 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 638 6985
spec 1272 17 1909
spec 6986 1 6987
mp 791 6988 1909
s 4622
+ 6990 1
= 6991 4808
imp 6992 89
all 6993
imp 6994 89
+ 4813 4622
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
imp 4805 7004
imp 7005 89
imp 7006 89
imp 373 7007
imp 7008 89
imp 7009 89
imp 356 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 6952 104
imp 2651 7019
= 419 2661
imp 7021 89
all 7022
imp 7023 89
+ 2666 112
= 17 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 7032 89
imp 2659 7033
imp 7034 89
imp 7035 89
imp 373 7036
imp 7037 89
imp 7038 89
imp 356 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 104
imp 6055 7048
all 7049
spec 724 112 1909
spec 7050 1 7051
spec 7020 17 7052
mp 4468 1909 1909
intro 7054
intro 7055
mp 6377 1909 7056
intro 7057
dne 7058
mp 4468 7053 7059
mp 1397 7060 1909
mp 6375 1909 1909
intro 7062
intro 7063
mp 6377 1909 7064
intro 7065
dne 7066
subst 7018 1 17 7061 7067
mp 6178 1909 7068
intro 7069
gen 7070
mp 6380 6989 7071
intro 7072
dne 7073
intro 7074
intro 7075
gen 7076
gen 7077
gen 7078
mp 1308 6925 7079
intro 7080
= 6991 1436
imp 7082 89
all 7083
imp 7084 89
+ 1441 4622
= 17 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 89
imp 1433 7094
imp 7095 89
imp 7096 89
imp 373 7097
imp 7098 89
imp 7099 89
imp 356 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 4468 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
+ 5178 1
= 7115 4808
imp 7116 89
all 7117
imp 7118 89
+ 4813 5041
= 17 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 7127 89
imp 4805 7128
imp 7129 89
imp 7130 89
imp 373 7131
imp 7132 89
imp 7133 89
imp 356 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 6952 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
* 226 17
s 7149
= 7 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 5
= 112 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
all 7164
= 225 285
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 283 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
all 7175
spec 513 5 1909
spec 7176 1 7177
spec 511 112 7178
+ 112 515
s 7180
+ 7181 1
= 7182 4354
imp 7183 89
all 7184
imp 7185 89
+ 4359 7180
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 4348 7195
imp 7196 89
imp 7197 89
imp 373 7198
imp 7199 89
imp 7200 89
imp 356 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7047 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
spec 7213 1 1909
= 127 349
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 347 7221
imp 7222 89
= 127 366
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 364 7228
imp 7229 89
= 515 314
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 312 7235
imp 7236 89
= 515 387
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 385 7242
imp 7243 89
= 515 405
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 403 7249
imp 7250 89
imp 7244 7251
imp 7237 7252
imp 562 7253
all 7254
all 7255
all 7256
= 169 570
imp 7258 89
all 7259
imp 7260 89
+ 575 17
= 127 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 89
imp 7257 7270
imp 7271 89
imp 7272 89
imp 7230 7273
imp 7274 89
imp 7275 89
imp 7223 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
spec 6950 17 1909
s 1996
= 341 7283
imp 7284 89
all 7285
imp 7286 89
* 1 7283
+ 7288 0
= 112 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7287 7294
imp 7295 89
= 358 3063
imp 7297 89
all 7298
imp 7299 89
* 1 3063
+ 7301 51
= 112 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
= 169 904
imp 7310 89
all 7311
imp 7312 89
* 1 904
+ 7314 17
= 567 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
* 374 225
s 7323
= 7 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 5
= 567 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
* 397 225
s 7338
= 396 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 18
= 567 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7337 7352
imp 7322 7353
imp 659 7354
all 7355
all 7356
all 7357
imp 7358 7164
imp 7359 89
imp 7360 89
imp 7309 7361
imp 7362 89
imp 7363 89
imp 7296 7364
imp 7365 89
spec 7279 5 1909
mp 7296 1909 1909
mp 7309 1909 1909
= 6806 599
imp 7370 89
all 7371
imp 7372 89
* 223 567
s 7374
= 419 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 112
= 515 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
* 526 567
s 7389
= 7 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 5
= 515 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
s 135
+ 7404 1
* 527 567
s 7406
= 7405 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 135
= 515 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7403 7420
imp 7388 7421
imp 7373 7422
= 6817 2575
imp 7424 89
all 7425
imp 7426 89
* 226 515
s 7428
= 169 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 17
= 655 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
* 734 515
s 7443
= 7 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 5
= 655 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
* 1234 515
s 7458
= 396 7459
imp 7460 89
all 7461
imp 7462 89
* 1 7459
+ 7464 18
= 655 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7463 7470
imp 7471 89
imp 7457 7472
imp 7442 7473
imp 7427 7474
all 7475
* 246 655
s 7477
= 169 7478
imp 7479 89
all 7480
imp 7481 89
* 1 7478
+ 7483 17
= 558 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7482 7489
imp 7490 89
* 374 655
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 558 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
* 397 655
s 7507
= 396 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 18
= 558 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
imp 7506 7521
imp 7491 7522
imp 2694 7523
all 7524
all 7525
spec 7526 17 1909
spec 7476 5 7527
spec 7423 1 7528
= 5138 725
imp 7530 89
all 7531
imp 7532 89
= 6806 558
imp 7534 89
all 7535
imp 7536 89
+ 558 1
= 7538 5
imp 7539 89
all 7540
imp 7541 89
imp 7542 6814
imp 7537 7543
spec 6828 515 6830
spec 7544 516 7545
mp 659 7546 1909
spec 102 515 1909
mp 7533 7547 7548
mp 729 7529 7549
mp 7322 7550 1909
mp 7337 7551 1909
intro 7552
intro 7553
intro 7554
gen 7555
gen 7556
gen 7557
mp 7358 1909 7558
mp 7163 7559 1909
intro 7560
mp 7360 7369 7561
intro 7562
mp 7363 7368 7563
intro 7564
mp 7366 7367 7565
intro 7566
mp 7281 7282 7567
intro 7568
mp 6952 1909 7569
= 169 1425
imp 7571 89
all 7572
imp 7573 89
imp 1031 292
imp 7574 7575
all 7576
all 7577
imp 7578 89
imp 7127 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
= 169 4797
imp 7587 89
all 7588
imp 7589 89
imp 7590 1127
all 7591
all 7592
imp 7593 89
imp 4879 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 1158 292
imp 1111 7603
all 7604
all 7605
imp 7606 89
imp 1107 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
all 7615
= 1697 1119
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 1117 7621
imp 7622 89
imp 7623 292
imp 1111 7624
all 7625
all 7626
imp 7627 89
imp 1107 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
all 7636
all 7637
spec 1142 17 1909
spec 7638 5 7639
spec 7616 526 7640
spec 7602 1988 7641
s 5049
+ 7643 1
= 7644 4354
imp 7645 89
all 7646
imp 7647 89
+ 4359 5049
= 17 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7648 7654
imp 7655 89
imp 7656 89
imp 4348 7657
imp 7658 89
imp 7659 89
imp 373 7660
imp 7661 89
imp 7662 89
imp 356 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
+ 225 655
s 7672
+ 7673 1
= 7674 4396
imp 7675 89
all 7676
imp 7677 89
+ 4401 7672
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 89
imp 4393 7687
imp 7688 89
imp 7689 89
imp 373 7690
imp 7691 89
imp 7692 89
imp 356 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
= 112 349
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 347 7706
imp 7707 89
= 112 366
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 364 7713
imp 7714 89
= 567 314
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 312 7720
imp 7721 89
= 567 387
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 385 7727
imp 7728 89
= 567 405
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 403 7734
imp 7735 89
imp 7729 7736
imp 7722 7737
imp 4344 7738
all 7739
all 7740
all 7741
= 112 7649
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7648 7747
imp 7748 89
imp 7749 89
imp 7742 7750
imp 7751 89
imp 7752 89
imp 7715 7753
imp 7754 89
imp 7755 89
imp 7708 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
spec 7699 5 1909
spec 7759 1 1909
s 2440
= 341 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 0
= 225 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
= 341 517
imp 7778 89
all 7779
imp 7780 89
= 341 1222
imp 7782 89
all 7783
imp 7784 89
s 2442
= 7 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 5
= 567 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 7 7283
imp 7800 89
all 7801
imp 7802 89
+ 7288 5
= 112 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7799 7811
imp 7785 7812
spec 7577 0 1909
spec 7813 0 7814
spec 490 568 1909
mp 7781 7815 7816
mp 7777 7817 1909
mp 356 1909 7818
= 358 2284
imp 7820 89
all 7821
imp 7822 89
* 1 2284
+ 7824 51
= 225 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
= 358 517
imp 7833 89
all 7834
imp 7835 89
= 358 1222
imp 7837 89
all 7838
imp 7839 89
= 7 1596
imp 7841 89
all 7842
imp 7843 89
* 1 1596
+ 7845 5
= 567 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 7 3063
imp 7854 89
all 7855
imp 7856 89
+ 7301 5
= 112 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7853 7865
imp 7840 7866
spec 7577 51 1909
spec 7867 51 7868
= 341 516
imp 7870 89
all 7871
imp 7872 89
= 358 6
imp 7874 89
all 7875
imp 7876 89
imp 808 7877
spec 175 51 1909
spec 7878 568 7879
spec 490 567 1909
mp 7873 7880 7881
mp 7836 7869 7882
mp 7832 7883 1909
mp 373 1909 7884
= 17 558
imp 7886 89
* 397 515
s 7888
= 396 7889
imp 7890 89
all 7891
imp 7892 89
* 1 7889
+ 7894 18
= 655 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7893 7900
imp 7901 89
+ 397 1
= 7903 4797
imp 7904 89
all 7905
imp 7906 89
+ 527 1
= 7908 4340
imp 7909 89
all 7910
imp 7911 89
* 527 655
s 7913
= 7 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 5
= 558 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
* 527 225
s 7928
= 7 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 5
= 567 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
imp 7927 7942
imp 7912 7943
= 169 4385
imp 7945 89
all 7946
imp 7947 89
* 168 558
s 7949
= 7 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 5
= 1697 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
imp 7963 1031
imp 7948 7964
all 7965
spec 7966 6829 1909
spec 7944 8 7967
= 7908 6
imp 7969 89
all 7970
imp 7971 89
imp 6814 7972
spec 175 6829 1909
spec 7973 599 7974
mp 2579 7975 1909
mp 7907 7968 7976
* 374 515
s 7978
= 7 7979
imp 7980 89
all 7981
imp 7982 89
* 1 7979
+ 7984 5
= 655 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
* 246 515
s 7993
= 169 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 17
= 655 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
= 6806 2690
imp 8008 89
all 8009
imp 8010 89
* 223 655
s 8012
= 419 8013
imp 8014 89
all 8015
imp 8016 89
* 1 8013
+ 8018 112
= 558 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
* 526 655
s 8027
= 7 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 5
= 558 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
= 7405 7914
imp 8042 89
all 8043
imp 8044 89
+ 7919 135
= 558 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 8041 8053
imp 8026 8054
imp 8011 8055
= 6817 2846
imp 8057 89
all 8058
imp 8059 89
* 226 558
s 8061
= 169 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 17
= 1697 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
* 734 558
s 8076
= 7 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 5
= 1697 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
* 1234 558
s 8091
= 396 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 18
= 1697 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
imp 8090 8105
imp 8075 8106
imp 8060 8107
all 8108
s 3565
= 375 8110
imp 8111 89
all 8112
imp 8113 89
* 246 1697
s 8115
= 169 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 17
= 1473 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
* 374 1697
s 8130
= 7 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 5
= 1473 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
* 397 1697
s 8145
= 396 8146
imp 8147 89
all 8148
imp 8149 89
* 1 8146
+ 8151 18
= 1473 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8150 8157
imp 8158 89
imp 8144 8159
imp 8129 8160
imp 8114 8161
all 8162
all 8163
spec 8164 17 1909
spec 8109 5 8165
spec 8056 1 8166
mp 2579 8167 1909
= 419 4797
imp 8169 89
all 8170
imp 8171 89
all 7966
s 8110
= 169 8174
imp 8175 89
all 8176
imp 8177 89
* 168 1697
s 8179
= 7 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 5
= 1473 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
imp 8193 1126
imp 8178 8194
all 8195
all 8196
= 224 4340
imp 8198 89
all 8199
imp 8200 89
* 223 225
s 8202
= 7 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 5
= 567 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 7 8013
imp 8217 89
all 8218
imp 8219 89
+ 8018 5
= 558 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8216 8228
imp 8201 8229
imp 8197 8230
s 5822
s 8232
= 169 8233
imp 8234 89
all 8235
imp 8236 89
* 168 1473
s 8238
= 7 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 5
= 1836 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
imp 8252 1158
imp 8237 8253
all 8254
all 8255
imp 1031 7963
imp 7948 8257
imp 8256 8258
all 8259
* 168 1836
s 8261
= 7 8262
imp 8263 89
all 8264
imp 8265 89
* 1 8262
+ 8267 5
= 3565 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
imp 8275 7963
imp 1016 8276
all 8277
all 8278
imp 1126 8193
imp 1166 8280
imp 8279 8281
all 8282
all 8283
* 168 3565
s 8285
= 7 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 5
= 5822 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
= 1473 1024
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 1022 8304
imp 8305 89
imp 8299 8306
imp 1016 8307
all 8308
all 8309
= 558 1072
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 1070 8315
imp 8316 89
imp 8317 8252
imp 1166 8318
imp 8310 8319
all 8320
all 8321
all 8322
* 168 5822
s 8324
= 7 8325
imp 8326 89
all 8327
imp 8328 89
v n15
* 1 8325
+ 8331 5
= 8330 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8329 8337
imp 8338 89
imp 8339 1031
imp 1016 8340
all 8341
all 8342
imp 1173 8275
imp 1166 8344
imp 8343 8345
all 8346
all 8347
all 8348
all 8349
v n16
= 8351 1151
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 1149 8356
imp 8357 89
imp 8358 1031
imp 1016 8359
all 8360
all 8361
= 5822 1024
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 1022 8367
imp 8368 89
imp 1173 8369
imp 1166 8370
imp 8362 8371
all 8372
all 8373
all 8374
all 8375
all 8376
spec 1182 515 1909
spec 8377 567 8378
spec 8350 127 8379
spec 8323 112 8380
spec 8284 1425 8381
spec 8260 17 8382
spec 8231 5 8383
mp 8173 8384 1909
= 419 374
imp 8386 89
all 8387
imp 8388 89
= 224 526
imp 8390 89
all 8391
imp 8392 89
= 224 5
imp 8394 89
all 8395
imp 8396 89
imp 6814 8397
imp 8393 8398
= 1370 17
imp 8400 89
all 8401
imp 8402 89
= 1370 5
imp 8404 89
all 8405
imp 8406 89
imp 108 8407
imp 8403 8408
all 8409
spec 125 168 1909
spec 8410 6829 8411
spec 8399 1425 8412
spec 102 168 1909
mp 8389 8413 8414
mp 4801 8415 1909
mp 8172 8385 8416
mp 321 8417 1909
mp 8007 8168 8418
= 6806 4340
imp 8420 89
all 8421
imp 8422 89
* 526 225
s 8424
= 7 8425
imp 8426 89
all 8427
imp 8428 89
* 1 8425
+ 8430 5
= 567 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
imp 8438 8041
imp 8423 8439
imp 8197 8440
spec 8260 168 8382
spec 8441 1 8442
mp 8173 8443 1909
mp 4801 8444 1909
mp 394 8445 1909
mp 7992 8419 8446
mp 7902 7977 8447
intro 8448
= 419 1697
imp 8450 89
all 8451
imp 8452 89
= 6806 6
imp 8454 89
all 8455
imp 8456 89
imp 8397 8457
spec 175 168 1909
spec 8458 558 8459
= 113 1697
imp 8461 89
all 8462
imp 8463 89
= 112 1
imp 8465 89
imp 8466 8397
imp 1064 8467
spec 210 17 1909
spec 8468 558 8469
= 419 2575
imp 8471 89
all 8472
imp 8473 89
= 224 6
imp 8475 89
all 8476
imp 8477 89
imp 8478 1064
spec 831 17 1909
spec 8479 558 8480
imp 8457 8397
spec 831 168 1909
spec 8482 599 8483
mp 4801 8484 1909
mp 8474 8481 8485
mp 8464 8470 8486
mp 7887 8487 1909
mp 8453 8460 8488
mp 2579 8449 8489
mp 412 1909 8490
intro 8491
s 4158
+ 8493 1
s 6
s 8495
* 8496 225
s 8497
= 8494 8498
imp 8499 89
all 8500
imp 8501 89
* 1 8498
+ 8503 4158
= 567 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8502 8509
imp 8510 89
= 1 112
refl 17
law 8513
subst 8512 17 558 1909 8514
s 1683
+ 8516 1
s 4340
* 8518 225
s 8519
= 8517 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 1683
= 567 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
* 2575 127
s 8534
= 169 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 17
= 225 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
= 2108 8535
imp 8549 89
all 8550
imp 8551 89
+ 8540 567
= 225 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
* 2690 225
s 8561
= 2147 8562
imp 8563 89
all 8564
imp 8565 89
* 1 8562
+ 8567 515
= 567 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8566 8573
imp 8574 89
= 7 8562
imp 8576 89
all 8577
imp 8578 89
+ 8567 5
= 567 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
= 567 1
imp 8587 8588
imp 8575 8589
* 2846 567
s 8591
= 169 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 17
= 515 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
= 7 8592
imp 8606 89
all 8607
imp 8608 89
+ 8597 5
= 515 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 104
imp 8605 8618
all 8619
= 7 7994
imp 8621 89
all 8622
imp 8623 89
+ 7999 5
= 655 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 104
imp 8007 8633
all 8634
all 8635
= 558 314
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 312 8641
imp 8642 89
= 558 326
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 325 8648
imp 8649 89
imp 8650 104
imp 8643 8651
all 8652
all 8653
all 8654
spec 339 127 1909
spec 8655 112 8656
spec 8636 558 8657
spec 8620 225 8658
spec 8590 5 8659
* 2575 515
s 8661
= 2108 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 567
= 655 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
+ 2575 1
= 8676 4797
imp 8677 89
all 8678
imp 8679 89
+ 2690 1
= 8681 4340
imp 8682 89
all 8683
imp 8684 89
* 2690 655
s 8686
= 7 8687
imp 8688 89
all 8689
imp 8690 89
* 1 8687
+ 8692 5
= 558 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8691 8698
imp 8699 89
imp 8700 8587
imp 8685 8701
spec 7966 558 1909
spec 8702 225 8703
= 8676 2575
imp 8705 89
all 8706
imp 8707 89
= 8681 2690
imp 8709 89
all 8710
imp 8711 89
= 8681 5
imp 8713 89
all 8714
imp 8715 89
imp 8716 8716
imp 8712 8717
+ 2846 1
= 8719 17
imp 8720 89
all 8721
imp 8722 89
= 8719 5
imp 8724 89
all 8725
imp 8726 89
imp 108 8727
imp 8723 8728
all 8729
spec 125 599 1909
spec 8730 599 8731
spec 8718 1425 8732
spec 92 599 1909
mp 8708 8733 8734
spec 102 599 1909
mp 8680 8735 8736
mp 8680 8704 8737
mp 8675 8738 1909
mp 8560 8660 8739
* 6 225
s 8741
= 419 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 112
= 567 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
subst 8755 17 558 1909 1909
mp 8548 8740 8756
+ 515 5
s 8758
+ 8759 1
= 8760 8520
imp 8761 89
all 8762
imp 8763 89
+ 8525 8758
= 567 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8764 8770
imp 8771 89
* 4797 127
s 8773
= 7 8774
imp 8775 89
all 8776
imp 8777 89
* 1 8774
+ 8779 5
= 225 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8778 8785
imp 8786 89
+ 599 1
= 8788 8774
imp 8789 89
all 8790
imp 8791 89
+ 8779 558
= 225 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
* 4340 225
s 8801
= 8676 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 1697
= 567 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
= 7 8802
imp 8816 89
all 8817
imp 8818 89
+ 8807 5
= 567 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
= 558 1
imp 8827 8828
imp 8815 8829
* 4385 567
s 8831
= 169 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 17
= 515 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
= 7 8832
imp 8846 89
all 8847
imp 8848 89
+ 8837 5
= 515 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8849 8855
imp 8856 89
imp 8857 104
imp 8845 8858
all 8859
spec 8636 599 8657
spec 8860 655 8861
spec 8830 1 8862
* 4797 515
s 8864
= 8788 8865
imp 8866 89
all 8867
imp 8868 89
* 1 8865
+ 8870 558
= 655 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8869 8876
imp 8877 89
+ 4797 1
= 8879 4797
imp 8880 89
all 8881
imp 8882 89
+ 4340 1
= 8884 4340
imp 8885 89
all 8886
imp 8887 89
* 4340 655
s 8889
= 7 8890
imp 8891 89
all 8892
imp 8893 89
* 1 8890
+ 8895 5
= 558 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
imp 8903 8827
imp 8888 8904
spec 7966 599 1909
spec 8905 655 8906
spec 92 1425 1909
mp 8883 8907 8908
mp 8878 8909 1909
mp 8800 8863 8910
* 8495 225
s 8912
= 169 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 17
= 567 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
subst 8926 17 558 1909 1909
mp 8787 8911 8927
subst 8772 655 1 8928 1909
subst 8533 225 5 8757 8929
subst 8511 558 17 8515 8930
mp 412 1909 8931
intro 8932
mp 7887 8492 8933
intro 8934
dne 8935
intro 8936
intro 8937
intro 8938
gen 8939
gen 8940
gen 8941
mp 4805 1909 8942
mp 7127 8943 1909
intro 8944
mp 7130 7885 8945
intro 8946
mp 7133 7819 8947
intro 8948
mp 7136 7763 8949
intro 8950
mp 7761 7762 8951
intro 8952
intro 8953
mp 7578 1909 1909
intro 8955
intro 8956
mp 7580 1909 8957
intro 8958
dne 8959
mp 7578 8954 8960
intro 8961
mp 7127 1909 1909
intro 8963
intro 8964
mp 7580 1909 8965
intro 8966
dne 8967
mp 7127 8962 8968
intro 8969
mp 7581 8970 1909
mp 7701 1909 8971
intro 8972
gen 8973
mp 7583 1909 8974
intro 8975
dne 8976
mp 7671 1909 8977
intro 8978
gen 8979
mp 7586 7642 8980
intro 8981
dne 8982
mp 7142 7570 8983
intro 8984
mp 7145 7216 8985
intro 8986
mp 7215 1909 8987
intro 8988
gen 8989
mp 7165 7179 8990
intro 8991
dne 8992
intro 8993
mp 1206 1909 1909
intro 8995
intro 8996
mp 1208 1909 8997
intro 8998
dne 8999
mp 1206 8994 9000
intro 9001
mp 1191 1909 1909
intro 9003
intro 9004
mp 1208 1909 9005
intro 9006
dne 9007
mp 1191 9002 9008
intro 9009
mp 1209 1909 1909
intro 9011
intro 9012
mp 1211 1909 9013
intro 9014
dne 9015
mp 1209 9010 9016
intro 9017
mp 373 1909 1909
intro 9019
intro 9020
mp 1211 1909 9021
intro 9022
dne 9023
mp 373 9018 9024
intro 9025
mp 1212 1909 1909
intro 9027
intro 9028
mp 1214 1909 9029
intro 9030
dne 9031
mp 1212 9026 9032
intro 9033
mp 356 1909 1909
intro 9035
intro 9036
mp 1214 1909 9037
intro 9038
dne 9039
mp 356 9034 9040
intro 9041
mp 1215 9042 1909
mp 7148 1909 9043
intro 9044
gen 9045
mp 1217 1909 9046
intro 9047
dne 9048
mp 7114 1909 9049
intro 9050
gen 9051
mp 1220 1909 9052
intro 9053
dne 9054
intro 9055
gen 9056
gen 9057
mp 1273 7081 9058
intro 9059
imp 8632 89
all 9061
imp 1158 89
all 9063
imp 9064 89
= 1697 285
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 283 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
all 9075
spec 513 567 1909
spec 9076 225 9077
spec 9065 5 9078
= 7 904
imp 9080 89
all 9081
imp 9082 89
+ 7314 5
= 567 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
= 169 7375
imp 9092 89
all 9093
imp 9094 89
+ 7380 17
= 515 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9095 9101
imp 9102 89
= 7 7375
imp 9104 89
all 9105
imp 9106 89
+ 7380 5
= 515 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9107 9113
imp 9114 89
imp 9115 104
imp 9103 9116
= 7 7429
imp 9118 89
all 9119
imp 9120 89
+ 7434 5
= 655 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
imp 9129 104
imp 7442 9130
all 9131
= 7 7478
imp 9133 89
all 9134
imp 9135 89
+ 7483 5
= 558 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9136 9142
imp 9143 89
imp 9144 104
imp 7491 9145
all 9146
all 9147
= 1697 314
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 312 9153
imp 9154 89
= 1697 326
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 325 9160
imp 9161 89
imp 9162 104
imp 9155 9163
all 9164
all 9165
all 9166
spec 339 225 1909
spec 9167 127 9168
spec 9148 17 9169
spec 9132 1 9170
spec 9117 5 9171
= 419 127
imp 9173 89
all 9174
imp 9175 89
= 224 225
imp 9177 89
all 9178
imp 9179 89
imp 8228 9115
imp 9180 9181
imp 7963 1126
imp 1111 9183
all 9184
spec 9185 17 1909
spec 9182 1 9186
mp 9176 9187 1909
mp 8632 9188 1909
mp 9091 9172 9189
mp 7322 9190 1909
subst 8228 1 5 9191 1909
mp 8007 1909 9192
intro 9193
gen 9194
mp 9062 9079 9195
intro 9196
dne 9197
intro 9198
intro 9199
intro 9200
gen 9201
gen 9202
gen 9203
gen 9204
gen 9205
gen 9206
gen 9207
mp 1183 9060 9208
intro 9209
imp 888 847
imp 808 9211
all 9212
+ 225 17
+ 9214 1
= 9215 5
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
imp 9222 89
imp 808 9223
imp 9224 89
imp 9225 89
all 9226
+ 5032 1
= 9228 5
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 850 9233
imp 9234 89
imp 9235 89
imp 808 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
spec 860 113 1909
spec 9241 5 9242
= 169 515
imp 9244 89
all 9245
imp 9246 89
imp 9247 7603
all 9248
all 9249
imp 9250 89
imp 678 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 1126 1079
imp 1111 9260
all 9261
all 9262
imp 9263 89
all 9264
= 2349 5
imp 9266 89
all 9267
imp 9268 89
= 8 225
imp 9270 89
all 9271
imp 9272 89
imp 9273 847
imp 808 9274
all 9275
= 2353 5
imp 9277 89
all 9278
imp 9279 89
imp 1158 1079
imp 9247 9281
all 9282
all 9283
imp 9284 89
all 9285
imp 9286 89
imp 9280 9287
imp 9276 9288
imp 808 9289
= 5075 5
imp 9291 89
all 9292
imp 9293 89
imp 7963 1079
imp 1016 9295
all 9296
all 9297
imp 9298 89
all 9299
imp 9300 89
imp 9294 9301
imp 850 9302
imp 808 9303
all 9304
= 5138 5
imp 9306 89
all 9307
imp 9308 89
imp 8306 1079
imp 1016 9310
all 9311
all 9312
imp 9313 89
all 9314
imp 9315 89
imp 9309 9316
imp 850 9317
imp 808 9318
all 9319
all 9320
spec 1092 127 1909
spec 9321 112 9322
spec 9305 17 9323
spec 9290 1 9324
mp 808 9325 1909
mp 9213 9326 1909
= 2349 9214
imp 9328 89
all 9329
imp 9330 89
= 2353 5032
imp 9332 89
all 9333
imp 9334 89
imp 9232 9280
imp 9335 9336
= 5075 17
imp 9338 89
all 9339
imp 9340 89
imp 108 9294
imp 9341 9342
all 9343
spec 125 127 1909
spec 9344 3101 9345
spec 9337 1 9346
= 3101 3101
spec 9329 5 1909
refl 3101
law 9350
mp 9348 9349 9351
intro 9352
mp 9331 9347 9353
mp 9219 9354 1909
mp 9269 9327 9355
= 169 655
imp 9357 89
all 9358
imp 9359 89
imp 7963 292
imp 9360 9361
all 9362
all 9363
imp 9364 89
imp 1382 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
* 226 112
s 9374
= 224 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 127
= 5 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
= 7 901
imp 9389 89
all 9390
imp 9391 89
* 1 901
+ 9393 5
= 127 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9392 9399
imp 9400 89
= 112 9394
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9392 9406
imp 9407 89
imp 9401 9408
imp 9247 9409
all 9410
all 9411
imp 9412 89
imp 9388 9413
imp 9414 89
imp 9415 89
all 9416
imp 9273 936
imp 808 9418
all 9419
= 8 567
imp 9421 89
all 9422
imp 9423 89
imp 9424 1002
imp 808 9425
all 9426
* 568 127
s 9428
= 169 9429
imp 9430 89
all 9431
imp 9432 89
* 1 9429
+ 9434 17
= 5 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9433 9440
imp 9441 89
= 225 1024
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 1022 9447
imp 9448 89
imp 9449 1038
imp 9360 9450
all 9451
all 9452
imp 9453 89
imp 9442 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 843 9459
imp 9427 9460
imp 998 9461
imp 843 892
imp 808 9463
all 9464
= 5 7315
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 7313 9470
imp 9471 89
= 567 1119
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 1117 9477
imp 9478 89
= 112 1119
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 1117 9484
imp 9485 89
imp 9479 9486
imp 1016 9487
all 9488
all 9489
imp 9490 89
imp 9472 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 888 9496
imp 9465 9497
imp 884 9498
all 9499
spec 1054 1 1909
spec 1053 5 9501
spec 9500 112 9502
spec 9462 17 9503
mp 804 9504 1909
mp 9420 9505 1909
= 9228 17
imp 9507 89
all 9508
imp 9509 89
= 113 5032
imp 9511 89
all 9512
imp 9513 89
= 128 5037
imp 9515 89
all 9516
imp 9517 89
+ 5037 1
= 9519 5
imp 9520 89
all 9521
imp 9522 89
imp 9523 1064
imp 9518 9524
= 2349 17
imp 9526 89
all 9527
imp 9528 89
imp 108 9269
imp 9529 9530
all 9531
spec 125 17 1909
spec 9532 9214 9533
spec 9525 5 9534
+ 17 225
= 9536 9214
spec 9512 225 1909
spec 3092 225 3093
mp 9537 9538 9539
intro 9540
mp 9514 9535 9541
mp 9510 9542 1909
mp 117 9506 9543
= 169 558
imp 9545 89
all 9546
imp 9547 89
imp 8193 292
imp 9548 9549
all 9550
all 9551
imp 9552 89
imp 4297 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
spec 9559 1 1909
imp 1158 9408
imp 9247 9563
all 9564
all 9565
imp 9566 89
imp 9388 9567
imp 9568 89
spec 9368 17 1909
mp 9388 1909 1909
= 419 655
imp 9572 89
all 9573
imp 9574 89
* 246 567
s 9576
= 7 9577
imp 9578 89
all 9579
imp 9580 89
* 1 9577
+ 9582 5
= 225 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9581 9588
imp 9589 89
= 127 9583
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9581 9595
imp 9596 89
imp 9590 9597
imp 9575 9598
= 225 1119
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 1117 9604
imp 9605 89
imp 9479 9606
imp 9548 9607
all 9608
spec 9609 5 1909
spec 9599 1 9610
mp 9247 9611 1909
* 246 558
s 9613
= 7 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 5
= 1697 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
imp 9627 9590
imp 9575 9628
imp 8193 9479
imp 9548 9630
all 9631
spec 9632 5 1909
spec 9629 1 9633
mp 9247 9634 1909
mp 1158 9635 1909
mp 9401 9612 9636
intro 9637
intro 9638
gen 9639
gen 9640
mp 9566 9571 9641
intro 9642
mp 9569 9570 9643
intro 9644
mp 9370 9562 9645
intro 9646
intro 9647
mp 9412 1909 1909
intro 9649
intro 9650
mp 9414 1909 9651
intro 9652
dne 9653
mp 9412 9648 9654
intro 9655
intro 9571
intro 9657
mp 9414 1909 9658
intro 9659
dne 9660
mp 9388 9656 9661
intro 9662
mp 9415 9663 1909
mp 9561 1909 9664
intro 9665
gen 9666
mp 9417 9544 9667
intro 9668
dne 9669
mp 9373 1909 9670
intro 9671
gen 9672
mp 9265 9356 9673
intro 9674
dne 9675
intro 9676
mp 9219 1909 1909
intro 9678
intro 9679
mp 9221 1909 9680
intro 9681
dne 9682
mp 9219 9677 9683
intro 9684
mp 9213 1909 1909
intro 9686
intro 9687
mp 9221 1909 9688
intro 9689
dne 9690
mp 9213 9685 9691
intro 9692
mp 9222 1909 1909
intro 9694
intro 9695
mp 9224 1909 9696
intro 9697
dne 9698
mp 9222 9693 9699
intro 9700
mp 808 1909 1909
intro 9702
intro 9703
mp 9224 1909 9704
intro 9705
dne 9706
mp 808 9701 9707
intro 9708
mp 9225 9709 1909
mp 9259 1909 9710
intro 9711
gen 9712
mp 9227 9243 9713
intro 9714
dne 9715
gen 9716
gen 9717
gen 9718
gen 9719
mp 1143 9210 9720
intro 9721
= 169 127
imp 9723 89
all 9724
imp 9725 89
imp 1126 9408
imp 9726 9727
all 9728
all 9729
imp 9730 89
all 9731
imp 9732 89
imp 843 9733
all 9734
= 25 17
imp 9736 89
all 9737
imp 9738 89
spec 9734 5 1909
spec 92 5 1909
mp 9739 9740 9741
intro 9742
= 169 223
imp 9744 89
all 9745
imp 9746 89
imp 9747 9727
all 9748
all 9749
imp 9750 89
all 9751
imp 9752 89
imp 943 9753
imp 9734 9754
all 9755
= 2 17
imp 9757 89
all 9758
imp 9759 89
= 169 0
imp 9761 89
all 9762
imp 9763 89
imp 9764 1080
all 9765
all 9766
imp 9767 89
all 9768
imp 9769 89
imp 9760 9770
ind 9734
= 567 9394
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9392 9777
imp 9778 89
= 0 285
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 283 9784
imp 9785 89
imp 9779 9786
imp 9764 9787
all 9788
all 9789
spec 9768 0 1909
= 169 17
imp 9792 89
all 9793
imp 9794 89
spec 181 5 1909
= 419 0
imp 9797 89
all 9798
imp 9799 89
= 419 5
imp 9801 89
all 9802
imp 9803 89
imp 97 9804
imp 9800 9805
= 224 17
imp 9807 89
all 9808
imp 9809 89
imp 108 8397
imp 9810 9811
all 9812
spec 125 6 1909
spec 9813 0 9814
spec 9806 5 9815
mp 9764 9816 1909
spec 97 5 1909
mp 9760 9817 9818
mp 9795 9796 9819
intro 9820
dne 9821
intro 9822
intro 9823
gen 9824
gen 9825
mp 9790 9791 9826
intro 9827
intro 9828
mp 9771 9772 9829
mp 843 1909 1909
= 169 226
imp 9832 89
all 9833
imp 9834 89
imp 1158 1038
imp 9835 9836
all 9837
all 9838
imp 9839 89
all 9840
imp 9841 89
= 515 9583
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9581 9847
imp 9848 89
imp 9849 89
all 9850
imp 1126 89
all 9852
imp 9853 89
= 558 285
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 283 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
all 9864
spec 513 225 1909
spec 9865 127 9866
spec 9854 5 9867
= 169 568
imp 9869 89
all 9870
imp 9871 89
imp 7963 9486
imp 9872 9873
all 9874
all 9875
imp 9876 89
all 9877
imp 9878 89
= 169 8203
imp 9880 89
all 9881
imp 9882 89
+ 8208 17
= 5 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9890 89
imp 9606 9486
imp 1111 9892
all 9893
all 9894
imp 9895 89
imp 9891 9896
imp 9897 89
imp 9898 89
all 9899
= 341 225
imp 9901 89
all 9902
imp 9903 89
= 59 567
imp 9905 89
all 9906
imp 9907 89
imp 9273 9908
imp 808 9909
all 9910
* 226 567
s 9912
= 169 9913
imp 9914 89
all 9915
imp 9916 89
* 1 9913
+ 9918 17
= 5 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9917 9924
imp 9925 89
= 567 1151
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 1149 9931
imp 9932 89
= 112 1151
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 1149 9938
imp 9939 89
imp 9933 9940
imp 9247 9941
all 9942
all 9943
imp 9944 89
imp 9926 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9273 9950
imp 9911 9951
imp 9904 9952
= 341 567
imp 9954 89
all 9955
imp 9956 89
= 59 515
imp 9958 89
all 9959
imp 9960 89
imp 843 9961
imp 808 9962
all 9963
= 5 8000
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 7998 9969
imp 9970 89
= 515 7956
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 7954 9976
imp 9977 89
= 112 7956
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 7954 9983
imp 9984 89
imp 9978 9985
imp 1016 9986
all 9987
all 9988
imp 9989 89
imp 9971 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9424 9995
imp 9964 9996
imp 9957 9997
all 9998
= 655 1024
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 1022 10004
imp 10005 89
imp 10006 1038
imp 1016 10007
all 10008
all 10009
imp 10010 89
imp 1012 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 843 10016
imp 1005 10017
imp 998 10018
all 10019
all 10020
spec 1054 5 1909
spec 10021 112 10022
spec 9999 17 10023
spec 9953 1 10024
mp 884 10025 1909
= 8 515
imp 10027 89
all 10028
imp 10029 89
imp 10030 9908
imp 808 10031
spec 10032 1 1909
mp 808 10033 1909
= 128 567
imp 10035 89
all 10036
imp 10037 89
= 25 225
imp 10039 89
all 10040
imp 10041 89
imp 9269 108
imp 10042 10043
spec 125 1 1909
spec 124 112 10045
spec 10044 225 10046
mp 888 10047 1909
mp 10038 10048 1909
mp 9424 10034 10049
intro 10050
intro 10051
gen 10052
mp 895 10026 10053
= 5075 127
imp 10055 89
all 10056
imp 10057 89
= 25 655
imp 10059 89
all 10060
imp 10061 89
imp 9309 108
imp 10062 10063
spec 124 567 10045
spec 10064 112 10065
* 223 515
s 10067
= 7 10068
imp 10069 89
all 10070
imp 10071 89
* 1 10068
+ 10073 5
= 655 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10072 10079
imp 10080 89
= 8 655
imp 10082 89
all 10083
imp 10084 89
imp 10081 10085
= 8 558
imp 10087 89
all 10088
imp 10089 89
imp 1158 10090
all 10091
= 8 1697
imp 10093 89
all 10094
imp 10095 89
imp 9072 10096
all 10097
all 10098
spec 1059 567 1909
spec 10099 225 10100
spec 10092 17 10101
spec 10086 1 10102
mp 9849 10103 1909
mp 10030 10066 10104
mp 10058 10105 1909
mp 888 10054 10106
= 169 516
imp 10108 89
all 10109
imp 10110 89
imp 8193 9940
imp 10111 10112
all 10113
all 10114
imp 10115 89
all 10116
imp 10117 89
spec 10116 1 1909
= 5 225
imp 10120 89
= 419 515
imp 10122 89
all 10123
imp 10124 89
= 567 9137
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 9136 10130
imp 10131 89
= 127 9137
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 9136 10137
imp 10138 89
imp 10132 10139
imp 10125 10140
= 225 7956
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 7954 10146
imp 10147 89
imp 9978 10148
imp 9360 10149
all 10150
spec 10151 5 1909
spec 10141 1 10152
mp 1111 10153 1909
= 7 8116
imp 10155 89
all 10156
imp 10157 89
+ 8121 5
= 1473 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10166 10132
imp 10125 10167
imp 8252 9978
imp 9360 10169
all 10170
spec 10171 5 1909
spec 10168 1 10172
mp 1111 10173 1909
mp 7963 10174 1909
mp 9606 10154 10175
intro 10176
= 25 567
imp 10178 89
all 10179
imp 10180 89
= 17 1
imp 10182 89
imp 10183 9804
imp 121 10184
spec 210 5 1909
spec 10185 225 10186
= 419 6
imp 10188 89
all 10189
imp 10190 89
imp 10191 121
spec 831 5 1909
spec 10192 225 10193
mp 9872 10194 1909
mp 10181 10187 10195
mp 10121 10196 1909
mp 1111 10177 10197
mp 9486 1909 10198
intro 10199
* 6 655
s 10201
= 169 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 17
= 127 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
subst 4068 5 225 1909 4072
* 568 558
s 10217
= 7 10218
imp 10219 89
all 10220
imp 10221 89
* 1 10218
+ 10223 5
= 1697 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10222 10229
imp 10230 89
* 516 655
s 10232
= 7 10233
imp 10234 89
all 10235
imp 10236 89
* 1 10233
+ 10238 5
= 127 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10237 10244
imp 10245 89
= 224 10218
imp 10247 89
all 10248
imp 10249 89
+ 10223 127
= 1697 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
* 516 1697
s 10259
= 1370 10260
imp 10261 89
all 10262
imp 10263 89
* 1 10260
+ 10265 225
= 1473 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10264 10271
imp 10272 89
= 7 10260
imp 10274 89
all 10275
imp 10276 89
+ 10265 5
= 1473 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
imp 10285 1681
imp 10273 10286
* 725 1473
s 10288
= 169 10289
imp 10290 89
all 10291
imp 10292 89
* 1 10289
+ 10294 17
= 1836 10295
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 10293 10300
imp 10301 89
= 7 10289
imp 10303 89
all 10304
imp 10305 89
+ 10294 5
= 1836 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10306 10312
imp 10313 89
imp 10314 104
imp 10302 10315
all 10316
* 246 1836
s 10318
= 169 10319
imp 10320 89
all 10321
imp 10322 89
* 1 10319
+ 10324 17
= 3565 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10323 10330
imp 10331 89
= 7 10319
imp 10333 89
all 10334
imp 10335 89
+ 10324 5
= 3565 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10336 10342
imp 10343 89
imp 10344 104
imp 10332 10345
all 10346
all 10347
= 5822 314
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 312 10353
imp 10354 89
= 5822 326
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 325 10360
imp 10361 89
imp 10362 104
imp 10355 10363
all 10364
all 10365
all 10366
spec 339 558 1909
spec 10367 655 10368
spec 10348 225 10369
spec 10317 112 10370
spec 10287 1 10371
mp 10258 10372 1909
mp 10231 10373 1909
subst 10246 112 1 10374 1909
intro 10375
* 6 1697
s 10377
= 169 10378
imp 10379 89
all 10380
imp 10381 89
* 1 10378
+ 10383 17
= 1473 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10382 10389
imp 10390 89
= 1 567
refl 225
law 10393
subst 10392 225 5 10216 10394
subst 10391 5 225 10395 1909
mp 10231 10376 10396
subst 10215 225 5 10216 10397
mp 9486 1909 10398
intro 10399
mp 10121 10200 10400
intro 10401
dne 10402
intro 10403
intro 10404
gen 10405
gen 10406
mp 9876 10119 10407
intro 10408
intro 10409
mp 9895 1909 1909
intro 10411
intro 10412
mp 9897 1909 10413
intro 10414
dne 10415
mp 9895 10410 10416
intro 10417
mp 9891 1909 1909
intro 10419
intro 10420
mp 9897 1909 10421
intro 10422
dne 10423
mp 9891 10418 10424
intro 10425
mp 9898 10426 1909
mp 10118 1909 10427
intro 10428
gen 10429
mp 9900 10107 10430
intro 10431
dne 10432
mp 9879 1909 10433
intro 10434
gen 10435
mp 9851 9868 10436
intro 10437
dne 10438
mp 9842 1909 10439
intro 10440
gen 10441
mp 9732 9831 10442
intro 10443
dne 10444
intro 10445
= 25 168
imp 10447 89
all 10448
imp 10449 89
imp 186 108
imp 10450 10451
spec 124 193 10045
spec 10452 17 10453
spec 102 1 1909
mp 102 10454 10455
mp 943 10456 1909
mp 843 10446 10457
intro 10458
intro 10459
gen 10460
mp 9756 9830 10461
mp 9735 9743 10462
intro 10463
intro 10464
intro 10465
gen 10466
gen 10467
gen 10468
gen 10469
mp 1093 9722 10470
intro 10471
mp 289 1909 1909
intro 10473
intro 10474
mp 291 1909 10475
intro 10476
dne 10477
+ 5 284
= 10479 127
spec 10040 284 1909
* 5 308
+ 17 10482
= 10483 1
= 1 225
refl 127
law 10486
subst 10485 127 285 1909 10487
= 25 42
spec 15 5 1909
spec 10489 284 10490
subst 10484 285 127 10488 10491
mp 10480 10481 10492
intro 10493
mp 10042 1909 10494
intro 10495
gen 10496
mp 288 10478 10497
intro 10498
dne 10499
intro 10500
gen 10501
gen 10502
gen 10503
gen 10504
mp 1060 10472 10505
intro 10506
= 7 127
imp 10508 89
all 10509
imp 10510 89
* 8742 1
* 8203 17
s 10513
= 10512 10514
imp 10515 89
all 10516
imp 10517 89
imp 10511 10518
all 10519
imp 10520 89
all 10521
imp 204 892
imp 808 10523
all 10524
* 6 567
s 10526
* 10527 1
* 9577 17
s 10529
= 10528 10530
imp 10531 89
all 10532
imp 10533 89
imp 943 10534
all 10535
imp 10536 89
all 10537
imp 10538 89
imp 10525 10539
imp 884 10540
spec 960 17 1909
spec 10541 5 10542
mp 998 10543 1909
mp 1005 10544 1909
= 419 8203
imp 10546 89
all 10547
imp 10548 89
+ 8208 112
= 5 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
imp 1126 9486
imp 1111 10558
all 10559
all 10560
imp 10561 89
imp 10557 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
* 308 5
s 10568
* 307 225
+ 10570 17
* 10569 10571
+ 225 10572
= 10573 314
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 312 10578
imp 10579 89
* 9913 112
s 10581
* 9912 515
+ 10583 127
* 10582 10584
+ 515 10585
= 10586 1024
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 1022 10591
imp 10592 89
imp 1031 10593
imp 1016 10594
all 10595
all 10596
imp 10597 89
imp 10580 10598
imp 10599 89
s 293
* 278 127
+ 10602 5
* 10601 10603
+ 127 10604
spec 10565 10605 1909
= 25 307
imp 10607 89
all 10608
imp 10609 89
imp 121 10191
spec 175 5 1909
spec 10611 278 10612
= 128 307
imp 10614 89
all 10615
imp 10616 89
= 25 127
imp 10618 89
all 10619
imp 10620 89
= 113 225
imp 10622 89
all 10623
imp 10624 89
imp 9269 121
imp 10625 10626
= 128 17
imp 10628 89
all 10629
imp 10630 89
imp 108 1064
imp 10631 10632
all 10633
spec 125 5 1909
spec 10634 112 10635
spec 10627 278 10636
mp 10621 10637 1909
+ 2440 1
= 10639 307
imp 10640 89
all 10641
imp 10642 89
= 128 2440
imp 10644 89
all 10645
imp 10646 89
= 2349 2442
imp 10648 89
all 10649
imp 10650 89
+ 2442 1
= 10652 5
imp 10653 89
all 10654
imp 10655 89
imp 10656 9269
imp 10651 10657
= 2353 17
imp 10659 89
all 10660
imp 10661 89
imp 108 9280
imp 10662 10663
all 10664
spec 125 112 1909
spec 10665 3131 10666
spec 10658 278 10667
= 112 3131
imp 1681 9269
spec 110 112 1909
spec 10670 3131 10671
= 1 2440
spec 56 112 1909
refl 3131
law 10675
subst 10673 3131 112 10674 10676
mp 10669 10672 10677
mp 10647 10668 10678
= 128 127
imp 10680 89
all 10681
imp 10682 89
= 341 223
imp 10684 89
all 10685
imp 10686 89
= 10652 231
imp 10688 89
all 10689
imp 10690 89
imp 9269 10691
imp 10687 10692
= 341 226
imp 10694 89
all 10695
imp 10696 89
+ 1996 1
= 10698 664
imp 10699 89
all 10700
imp 10701 89
imp 108 10702
imp 10697 10703
all 10704
= 10698 148
imp 10706 89
all 10707
imp 10708 89
imp 108 10709
imp 998 10710
all 10711
all 10712
spec 157 51 1909
spec 10713 168 10714
spec 10705 112 10715
spec 10693 112 10716
mp 6805 10717 6834
spec 92 112 1909
mp 10683 10718 10719
mp 10643 10679 10720
mp 10617 10638 10721
mp 10610 10613 10722
mp 312 1909 10723
* 1 10603
+ 10725 127
* 10726 279
+ 10727 5
= 10605 10728
spec 10575 10726 1909
s 975
* 10731 10571
+ 225 10732
* 1 10571
+ 10734 225
* 10735 308
+ 10736 17
= 10733 10737
* 8203 1
s 10739
* 8202 567
+ 10741 5
* 10740 10742
+ 567 10743
* 1 10742
+ 10745 567
* 10746 8203
+ 10747 5
= 10744 10748
all 10749
* 9913 1
s 10751
* 9912 17
+ 10753 5
* 10752 10754
+ 17 10755
* 1 10754
+ 10757 17
* 10758 9913
+ 10759 5
= 10756 10760
all 10761
all 10762
spec 973 278 1909
spec 10763 127 10764
spec 10750 5 10765
spec 10738 1 10766
mp 10729 10730 10767
intro 10768
mp 10577 10724 10769
intro 10770
mp 10580 1909 10771
* 1018 1
= 10773 10585
imp 10774 89
all 10775
imp 10776 89
* 7994 1
= 10778 5
imp 10779 89
all 10780
imp 10781 89
+ 655 5
= 10783 8000
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 7998 10788
imp 10789 89
imp 10782 10790
imp 8007 10791
+ 10741 112
* 10514 10793
= 169 8013
imp 10795 89
all 10796
imp 10797 89
+ 8018 17
= 558 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
* 8013 1
= 10807 5
imp 10808 89
all 10809
imp 10810 89
+ 558 5
= 10812 10799
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 10798 10817
imp 10818 89
imp 10811 10819
imp 10806 10820
all 10821
= 169 9614
imp 10823 89
all 10824
imp 10825 89
+ 9619 17
= 1697 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
* 9614 1
= 10835 5
imp 10836 89
all 10837
imp 10838 89
+ 1697 5
= 10840 10827
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10826 10845
imp 10846 89
imp 10839 10847
imp 10834 10848
all 10849
all 10850
= 1473 314
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 312 10856
imp 10857 89
+ 1473 5
= 10859 314
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 312 10864
imp 10865 89
imp 979 10866
imp 10858 10867
all 10868
all 10869
all 10870
spec 993 567 1909
spec 10871 225 10872
spec 10851 5 10873
spec 10822 1 10874
spec 10792 10794 10875
mp 1031 10876 1909
= 10773 10582
imp 10878 89
all 10879
imp 10880 89
* 568 515
s 10882
* 10883 127
s 10884
= 10778 10885
imp 10886 89
all 10887
imp 10888 89
* 10885 5
= 10778 10890
imp 10891 89
all 10892
imp 10893 89
imp 10889 10894
= 10807 17
imp 10896 89
all 10897
imp 10898 89
= 10807 69
imp 10900 89
all 10901
imp 10902 89
imp 10899 10903
all 10904
spec 828 8742 1909
spec 10905 10514 10906
spec 10895 10793 10907
= 7 567
imp 10909 89
all 10910
imp 10911 89
* 6 515
s 10913
* 10914 1
= 10915 10885
imp 10916 89
all 10917
imp 10918 89
imp 10912 10919
spec 10920 5 1909
mp 1016 10921 1909
mp 10881 10908 10922
mp 10777 10877 10923
intro 10924
intro 10925
gen 10926
gen 10927
mp 10597 10772 10928
intro 10929
mp 10600 10606 10930
intro 10931
mp 10567 1909 10932
intro 10933
gen 10934
mp 10522 10545 10935
intro 10936
dne 10937
intro 10938
intro 10939
intro 10940
gen 10941
gen 10942
gen 10943
gen 10944
mp 1055 10507 10945
intro 10946
mp 312 1909 1909
intro 10948
intro 10949
mp 320 1909 10950
intro 10951
dne 10952
mp 312 1909 10953
mp 318 1909 1909
intro 10955
intro 10956
mp 320 1909 10957
intro 10958
dne 10959
+ 567 17
= 10961 10550
imp 10962 89
all 10963
imp 10964 89
= 10739 17
imp 10966 89
all 10967
+ 9918 127
= 4349 10969
imp 10970 89
all 10971
imp 10972 89
* 8 8203
+ 10974 112
= 10961 10975
spec 10971 8 1909
* 18 9913
+ 10978 127
= 1988 10979
* 5 8203
+ 10981 112
= 1 515
refl 567
law 10984
subst 10983 567 10982 1909 10985
* 17 9913
+ 10987 127
+ 10988 1
= 10989 10979
* 9913 5
= 1 10991
refl 10739
law 10993
subst 10992 10739 17 1909 10994
subst 8512 17 10739 10995 8514
+ 10988 10991
= 10997 1
* 1 2068
* 5 2068
+ 5293 112
+ 11000 11001
+ 5 11002
+ 2460 11003
+ 10999 11004
+ 1 11005
= 1 10979
= 10979 1
+ 11000 5293
+ 5 11009
+ 2460 11010
+ 10999 11011
+ 1 11012
+ 11013 112
* 225 567
* 5 11015
* 17 11015
* 17 567
+ 11017 11018
+ 17 11019
+ 5290 11020
+ 11016 11021
+ 5 11022
+ 11023 127
= 11024 1
+ 11012 112
+ 1 11026
+ 11022 127
+ 5 11028
= 11029 8
= 11028 1
+ 11011 112
+ 10999 11032
+ 11021 127
+ 11016 11034
+ 11016 1
= 11035 11036
= 11034 1
+ 11010 112
+ 2460 11039
+ 11020 127
+ 5290 11041
= 11042 5303
= 11041 1
+ 11009 112
+ 5 11045
+ 11019 127
+ 17 11047
= 11048 25
+ 11019 1
+ 11018 1
+ 11017 11051
= 11050 11052
* 567 515
* 112 11054
+ 11055 5
+ 11056 1
+ 11055 8
= 11057 11058
all 11059
spec 23 11000 1909
spec 11060 5293 11061
spec 11053 112 11062
refl 11046
law 11064
subst 11049 11045 11002 11063 11065
+ 11020 1
+ 17 11050
= 11067 11068
spec 1984 11009 1985
spec 11069 112 11070
subst 11044 11046 11003 11066 11071
refl 11040
law 11073
subst 11043 11039 11003 11072 11074
+ 11021 1
+ 5290 11067
= 11076 11077
spec 5342 11010 5343
spec 11078 112 11079
subst 11038 11040 11004 11075 11080
refl 11033
law 11082
subst 11037 11032 11004 11081 11083
+ 11022 1
+ 11016 11076
= 11085 11086
* 17 11054
+ 11088 5
+ 11089 1
+ 11088 8
= 11090 11091
all 11092
spec 23 10999 1909
spec 11093 11011 11094
spec 11087 112 11095
subst 11031 11033 11005 11084 11096
refl 11027
law 11098
subst 11030 11026 11005 11097 11099
+ 11023 1
+ 5 11085
= 11101 11102
spec 23 1 1909
spec 22 11012 11104
spec 11103 112 11105
subst 11025 11027 11006 11100 11106
= 10979 4175
= 10978 1
+ 2068 225
+ 51 11110
* 13 11111
+ 11015 567
+ 51 11113
* 1683 11114
= 11115 1
+ 10999 2460
+ 1 11117
+ 11118 11010
+ 11016 5290
+ 5 11120
+ 11121 11020
= 11122 1
+ 11117 11010
+ 1 11124
+ 11120 11020
+ 5 11126
= 11127 8
+ 11120 1
+ 11016 5303
= 11129 11130
spec 11093 2460 11094
spec 11131 11010 11132
refl 11125
law 11134
subst 11128 11124 11012 11133 11135
+ 11121 1
+ 5 11129
= 11137 11138
spec 22 11117 11104
spec 11139 11010 11140
subst 11123 11125 11013 11136 11141
* 1 11111
* 5 11111
+ 11143 11144
* 5 11114
* 17 11114
+ 11146 11147
= 11148 1
+ 11118 11144
+ 11121 11147
= 11151 11137
= 11147 1
* 5 51
* 5 11110
+ 11154 11155
* 17 11113
+ 4085 11157
= 11158 1
+ 5 11155
+ 17 11157
= 11161 25
+ 11015 1
* 17 11163
+ 11017 70
= 11164 11165
* 112 8
+ 148 817
= 11167 11168
all 11169
spec 74 5 1909
spec 11170 2068 11171
spec 11166 225 11172
refl 11160
law 11174
subst 11162 11155 11009 11173 11175
+ 1 11157
= 11158 11177
spec 53 5 1909
refl 11156
law 11180
subst 11178 11154 5 11179 11181
subst 11159 11160 11010 11176 11182
* 17 341
+ 4085 70
= 11184 11185
spec 11170 51 11171
spec 11186 11110 11187
subst 11153 11156 11010 11183 11188
refl 11150
law 11190
subst 11152 11144 11010 11189 11191
+ 1 11147
= 11148 11193
= 11146 1
* 1 11110
+ 52 11196
* 5 11113
+ 11154 11198
= 11199 1
+ 1 11196
+ 5 11198
= 11202 8
* 5 11163
+ 11016 59
= 11204 11205
spec 74 1 1909
spec 73 2068 11207
spec 11206 225 11208
refl 11201
law 11210
subst 11203 11196 11117 11209 11211
+ 1 11198
= 11199 11213
spec 53 1 1909
refl 11197
law 11216
subst 11214 52 1 11215 11217
subst 11200 11201 11118 11212 11218
* 5 341
+ 11154 59
= 11220 11221
spec 73 51 11207
spec 11222 11110 11223
subst 11195 11197 11118 11219 11224
refl 11145
law 11226
subst 11194 11143 11118 11225 11227
subst 11149 11150 11119 11192 11228
* 1683 1
+ 59 70
= 11230 11231
spec 80 1 1909
spec 79 5 11233
spec 11232 11111 11234
subst 11116 11145 11119 11229 11235
subst 11116 11119 11013 11142 11236
* 13 8203
* 1683 9913
= 11239 11230
= 9913 1
+ 11110 51
+ 11113 51
= 11243 1
+ 2068 2482
+ 11015 341
+ 51 11163
= 11246 11247
+ 11054 8
+ 11054 1
+ 5 11250
= 11249 11251
all 11252
spec 34 2068 1909
spec 11253 51 11254
spec 11248 225 11255
+ 2068 2361
+ 11015 5071
= 11258 11163
+ 1 567
= 2353 11260
spec 15 225 1909
spec 11261 51 11262
refl 11257
law 11264
subst 11259 2361 2482 11263 11265
+ 11113 1
+ 11015 2353
= 11267 11268
+ 11054 5
+ 11270 1
= 11271 11249
all 11272
spec 23 2068 1909
spec 11273 225 11274
spec 11269 51 11275
subst 11244 11257 11245 11266 11276
subst 11244 11245 11111 11256 11277
s 11110
= 1 11243
+ 11110 0
s 11281
+ 11113 0
s 11283
= 11284 193
add0 11110
law 11286
refl 11282
law 11288
subst 11285 11281 11110 11287 11289
addS 11110 0
law 11291
subst 11244 11282 11279 11290 11292
refl 11242
law 11294
subst 11280 11242 11279 11293 11295
= 9913 193
= 9912 1
* 2346 225
* 2482 567
= 11300 1
+ 225 2068
spec 11261 2068 11262
+ 2442 2068
* 51 567
+ 11305 11015
+ 1 11015
= 11306 11307
spec 56 225 1909
refl 11304
law 11310
subst 11308 2442 225 11309 11311
* 2482 1
+ 55 4710
= 11313 11314
spec 2019 127 2020
spec 11315 225 11316
subst 11301 11304 11302 11312 11317
subst 11301 11302 11110 11303 11318
= 9912 5422
refl 8202
law 11321
subst 11320 223 2346 3007 11322
subst 11298 11299 11110 11319 11323
refl 8203
law 11325
subst 11297 8202 11110 11324 11326
subst 11241 11279 11242 11296 11327
subst 11241 11242 11111 11278 11328
refl 11238
law 11330
subst 11240 8203 11111 11329 11331
= 10978 9918
spec 10489 1 10490
refl 10974
law 11335
subst 11333 8 13 11334 11336
subst 11109 11238 11112 11332 11337
subst 11109 11112 11013 11237 11338
refl 10975
law 11340
subst 11108 10974 11013 11339 11341
subst 11008 11014 11006 11107 11342
subst 11007 10975 11006 11343 11341
+ 11003 11118
+ 11018 127
+ 11017 11346
+ 17 11347
+ 11348 11121
= 11349 1
+ 2460 11002
+ 10999 11351
+ 1 11352
+ 5 11353
+ 5290 11347
+ 11016 11355
+ 5 11356
+ 17 11357
= 11358 1
+ 5 11352
+ 1 11360
+ 17 11356
+ 5 11362
= 11363 8
= 11362 1
+ 5 11351
+ 10999 11366
+ 17 11355
+ 11016 11368
= 11369 11036
+ 17 5303
+ 5290 25
= 11371 11372
all 5553
spec 34 5 1909
spec 11374 2460 11375
spec 11373 11002 11376
refl 11367
law 11378
subst 11370 11366 11004 11377 11379
+ 17 11036
+ 11016 25
= 11381 11382
spec 11374 10999 11375
spec 11383 11351 11384
subst 11365 11367 11005 11380 11385
refl 11361
law 11387
subst 11364 11360 11005 11386 11388
spec 11374 1 11375
spec 32 11352 11390
subst 11359 11361 11006 11389 11391
+ 11002 11118
+ 5 11393
+ 11347 11121
+ 17 11395
= 11396 25
= 11395 1
+ 2460 11001
+ 10999 11399
+ 1 11400
+ 11000 11401
+ 5290 11346
+ 11016 11403
+ 5 11404
+ 11017 11405
= 11406 1
+ 11000 11400
+ 1 11408
+ 11017 11404
+ 5 11410
= 11411 8
= 11410 1
+ 11000 11399
+ 10999 11414
+ 11017 11403
+ 11016 11416
= 11417 11036
+ 11017 5303
+ 11017 1
+ 5290 11420
= 11419 11421
+ 11055 1
+ 5 11423
= 11058 11424
all 11425
spec 34 11000 1909
spec 11426 2460 11427
spec 11422 11001 11428
refl 11415
law 11430
subst 11418 11414 11351 11429 11431
+ 11017 11036
+ 11016 11420
= 11433 11434
spec 11426 10999 11427
spec 11435 11399 11436
subst 11413 11415 11352 11432 11437
refl 11409
law 11439
subst 11412 11408 11352 11438 11440
+ 11017 8
+ 5 11420
= 11442 11443
spec 11426 1 11427
spec 11444 11400 11445
subst 11407 11409 11353 11441 11446
+ 11001 11118
+ 11000 11448
+ 11346 11121
+ 11017 11450
= 11451 11420
= 11450 1
+ 2460 112
+ 10999 11454
+ 1 11455
+ 5293 11456
+ 5290 127
+ 11016 11458
+ 5 11459
+ 11018 11460
= 11461 1
+ 5293 11455
+ 1 11463
+ 11018 11459
+ 5 11465
= 11466 8
= 11465 1
+ 5293 11454
+ 10999 11469
+ 11018 11458
+ 11016 11471
= 11472 11036
+ 11018 5303
+ 5290 11051
= 11474 11475
* 112 515
+ 11477 8
+ 11477 1
+ 5 11479
= 11478 11480
all 11481
spec 34 5293 1909
spec 11482 2460 11483
spec 11476 112 11484
refl 11470
law 11486
subst 11473 11469 11399 11485 11487
+ 11018 11036
+ 11016 11051
= 11489 11490
spec 11482 10999 11483
spec 11491 11454 11492
subst 11468 11470 11400 11488 11493
refl 11464
law 11495
subst 11467 11463 11400 11494 11496
+ 11018 8
+ 5 11051
= 11498 11499
spec 11482 1 11483
spec 11500 11455 11501
subst 11462 11464 11401 11497 11502
+ 112 11118
+ 5293 11504
+ 127 11121
+ 11018 11506
= 11507 11051
= 11506 1
+ 112 11117
+ 1 11510
+ 127 11120
+ 5 11512
= 11513 8
= 11512 1
+ 112 2460
+ 10999 11516
+ 127 5290
+ 11016 11518
= 11519 11036
spec 4176 2460 4177
refl 11517
law 11522
subst 11520 11516 11454 11521 11523
+ 127 11036
+ 11016 128
= 11525 11526
spec 5067 10999 5068
spec 11527 2460 11528
subst 11515 11517 11455 11524 11529
refl 11511
law 11531
subst 11514 11510 11455 11530 11532
spec 5067 1 5068
spec 3082 11117 11534
subst 11509 11511 11456 11533 11535
refl 11505
law 11537
subst 11508 11504 11456 11536 11538
+ 11346 1
+ 11018 128
= 11540 11541
+ 11477 5
+ 11543 1
= 11544 11478
all 11545
spec 23 5293 1909
spec 11546 112 11547
spec 11542 11118 11548
subst 11453 11505 11457 11539 11549
subst 11453 11457 11401 11503 11550
refl 11449
law 11552
subst 11452 11448 11401 11551 11553
+ 11347 1
+ 11017 11540
= 11555 11556
spec 11060 11001 11061
spec 11557 11118 11558
subst 11398 11449 11402 11554 11559
subst 11398 11402 11353 11447 11560
refl 11394
law 11562
subst 11397 11393 11353 11561 11563
+ 11348 1
+ 17 11555
= 11565 11566
spec 1984 11002 1985
spec 11567 11118 11568
subst 11350 11394 11354 11564 11569
subst 11350 11354 11006 11392 11570
+ 11003 10739
+ 11348 10991
= 11573 11565
= 10991 1
* 11111 1
* 11114 5
= 11577 1
* 11110 1
+ 55 11579
* 11113 5
+ 342 11581
= 11582 1
+ 1 11579
+ 5 11581
= 11585 8
= 11581 1
* 2068 1
+ 11588 4710
* 11015 5
+ 11590 5269
= 11591 1
+ 10999 4710
+ 11016 5269
= 11594 11036
refl 11593
law 11596
subst 11595 4710 2460 5442 11597
+ 1 5269
= 11591 11599
= 11590 1
* 127 2460
* 225 5290
= 11603 1
* 5278 225
* 5293 1
* 5 4710
= 11606 11607
spec 86 1 1909
spec 85 127 11609
spec 11608 225 11610
* 1955 225
* 5259 567
= 11613 5422
refl 11612
law 11615
subst 11614 1955 5278 5401 11616
= 1 11613
* 5259 1
* 225 59
= 11619 11620
* 5269 1
* 567 59
= 11622 11623
all 11624
spec 86 127 1909
spec 11625 1 11626
spec 11621 225 11627
subst 11618 11612 11602 11628 11616
subst 11604 11612 11605 11617 11629
subst 11604 11605 10999 11611 11630
* 127 4710
* 225 5269
= 11633 4710
refl 11632
law 11635
subst 11634 4710 2460 5442 11636
* 11015 1
* 225 5266
= 11638 11639
spec 11625 225 11626
spec 11640 1 11641
subst 11601 11632 11602 11637 11642
subst 11601 11602 10999 11631 11643
refl 11589
law 11645
subst 11600 11588 10999 11644 11646
subst 11592 11593 11117 11598 11647
* 11113 1
+ 11638 5266
= 11649 11650
* 11270 1
* 11054 1
+ 11653 59
= 11652 11654
all 11655
spec 80 2068 1909
spec 11656 225 11657
spec 11651 1 11658
subst 11587 11589 11117 11648 11659
refl 11584
law 11661
subst 11586 11579 11117 11660 11662
+ 1 11581
= 11582 11664
spec 56 1 1909
refl 11580
law 11667
subst 11665 55 1 11666 11668
subst 11583 11584 11118 11663 11669
* 11114 1
+ 55 11649
= 11671 11672
spec 2019 11110 2020
spec 11673 1 11674
subst 11578 11580 11118 11670 11675
= 10991 64
subst 11677 8203 11111 11329 10994
subst 11575 11576 11118 11676 11678
refl 11572
law 11680
subst 11574 10739 11118 11679 11681
+ 1 10991
= 10997 11683
= 10988 1
= 10988 4175
= 10987 1
= 10987 70
refl 10981
law 11689
subst 11688 8203 11111 11329 11690
subst 11687 11144 11010 11189 11691
refl 10982
law 11693
subst 11686 10981 11010 11692 11694
subst 11685 11039 11003 11072 11695
+ 10982 10739
refl 11697
law 11698
subst 11684 10982 11003 11696 11699
subst 10998 11572 11345 11682 11700
subst 10998 11345 11006 11571 11701
subst 10998 11006 10975 11344 11702
subst 10990 10739 17 10996 11703
subst 10980 10982 567 10986 11704
mp 10976 10977 11705
intro 11706
mp 10973 1909 11707
intro 11708
gen 11709
mp 10968 1909 11710
intro 11711
dne 11712
mp 10965 1909 11713
intro 11714
gen 11715
mp 317 10960 11716
intro 11717
dne 11718
mp 984 10954 11719
intro 11720
intro 11721
intro 11722
gen 11723
gen 11724
gen 11725
gen 11726
gen 11727
mp 994 10947 11728
intro 11729
+ 1637 17
* 1094 11731
+ 112 11732
= 11733 1
* 5 112
* 1 11735
* 1 1688
* 17 1591
* 1 11738
+ 17 1688
+ 5 11740
+ 11739 11741
+ 11737 11742
+ 11736 11743
+ 64 11744
* 5 11731
+ 11746 112
* 11747 223
+ 11748 17
= 1 11749
= 11749 1
+ 11739 11740
+ 11737 11752
+ 11736 11753
+ 64 11754
+ 11755 5
* 5 5279
* 112 127
* 5 11758
* 112 1590
* 5 11760
+ 112 11758
+ 11761 11762
+ 11759 11763
+ 11757 11764
+ 1682 11765
+ 11766 17
= 11767 1
+ 11754 5
+ 64 11769
+ 11765 17
+ 1682 11771
+ 1682 1
= 11772 11773
= 11771 1
+ 11753 5
+ 11736 11776
+ 11764 17
+ 11757 11778
+ 11757 1
= 11779 11780
= 11778 1
+ 11752 5
+ 11737 11783
+ 11763 17
+ 11759 11785
+ 11759 1
= 11786 11787
= 11785 1
+ 11740 5
+ 11739 11790
+ 11762 17
+ 11761 11792
+ 11761 1
= 11793 11794
= 11792 1
+ 5 1688
+ 17 11797
+ 112 25
+ 17 113
= 11799 11800
spec 3083 5 3084
spec 11801 1688 11802
+ 1688 5
+ 17 11804
+ 11758 17
+ 112 11806
= 11807 113
+ 11758 1
+ 1 11758
= 11809 11810
spec 15 1688 1909
spec 11811 5 11812
refl 11805
law 11814
subst 11808 11804 11797 11813 11815
+ 11762 1
+ 112 11809
= 11817 11818
spec 3104 1688 3105
spec 11819 5 11820
subst 11796 11805 11798 11816 11821
subst 11796 11798 11741 11803 11822
refl 11791
law 11824
subst 11795 11790 11741 11823 11825
+ 11763 1
+ 11761 11817
= 11827 11828
* 127 2539
* 17 11830
+ 11831 5
+ 11832 1
+ 11831 8
= 11833 11834
all 11835
spec 23 11739 1909
spec 11836 11740 11837
spec 11829 5 11838
subst 11789 11791 11742 11826 11839
refl 11784
law 11841
subst 11788 11783 11742 11840 11842
+ 11764 1
+ 11759 11827
= 11844 11845
* 17 2068
+ 11847 5
+ 11848 1
+ 11847 8
= 11849 11850
all 11851
spec 23 11737 1909
spec 11852 11752 11853
spec 11846 5 11854
subst 11782 11784 11743 11843 11855
refl 11777
law 11857
subst 11781 11776 11743 11856 11858
+ 11765 1
+ 11757 11844
= 11860 11861
* 17 5291
+ 11863 5
+ 11864 1
+ 11863 8
= 11865 11866
all 11867
spec 23 11736 1909
spec 11868 11753 11869
spec 11862 5 11870
subst 11775 11777 11744 11859 11871
refl 11770
law 11873
subst 11774 11769 11744 11872 11874
+ 11766 1
+ 1682 11860
= 11876 11877
+ 11804 1
+ 1688 8
= 11879 11880
all 11881
spec 23 64 1909
spec 11882 11754 11883
spec 11878 5 11884
subst 11768 11770 11745 11875 11885
= 11749 42
= 11748 1
+ 11737 17
+ 64 11889
* 11890 5123
+ 11759 112
+ 1682 11892
* 11893 2346
= 11894 1
+ 64 11736
+ 11896 11753
+ 1682 11757
+ 11898 1
+ 1682 11780
= 11899 11900
spec 11882 11736 11883
spec 11901 11753 11902
* 64 5123
* 11889 5123
+ 11904 11905
* 1682 2346
* 11892 2346
+ 11907 11908
= 11909 1
+ 11896 11905
+ 11898 11908
= 11912 11899
= 11908 1
+ 11737 11739
+ 11915 11740
+ 11759 11761
+ 11917 1
+ 11759 11794
= 11918 11919
spec 11852 11739 11853
spec 11920 11740 11921
* 11737 5123
* 17 5123
+ 11923 11924
* 11759 2346
* 112 2346
+ 11926 11927
= 11928 1
+ 11915 11924
+ 11917 11927
= 11931 11918
= 11927 1
+ 4085 1688
+ 4080 11758
= 11935 11810
refl 11934
law 11937
subst 11936 4085 17 4089 11938
* 112 341
+ 4080 817
= 11940 11941
spec 1958 51 1959
spec 11942 112 11943
subst 11933 11934 11740 11939 11944
refl 11930
law 11946
subst 11932 11924 11740 11945 11947
+ 1 11927
= 11928 11949
= 11926 1
* 11737 51
* 11737 112
+ 11952 11953
* 11759 51
* 11759 127
+ 11955 11956
= 11957 1
+ 11737 11953
+ 11759 11956
= 11960 11787
= 11956 1
* 1688 112
* 1 11963
* 11758 127
* 5 11965
= 11966 59
* 11758 1
* 112 1955
= 11968 11969
* 1954 1
* 127 59
= 11971 11972
all 11973
spec 86 17 1909
spec 11974 112 11975
spec 11970 112 11976
refl 11964
law 11978
subst 11967 11963 11738 11977 11979
* 11759 1
* 5 11968
= 11981 11982
spec 85 1688 11609
spec 11983 112 11984
subst 11962 11964 11739 11980 11985
refl 11959
law 11987
subst 11961 11953 11739 11986 11988
+ 1 11956
= 11957 11990
spec 53 11737 1909
refl 11954
law 11993
subst 11991 11952 11737 11992 11994
subst 11958 11959 11915 11989 11995
* 11759 341
+ 11955 11981
= 11997 11998
* 11847 8
* 11847 5
* 11847 1
+ 12001 12002
= 12000 12003
all 12004
spec 74 11737 1909
spec 12005 51 12006
spec 11999 112 12007
subst 11951 11954 11915 11996 12008
refl 11925
law 12010
subst 11950 11923 11915 12009 12011
subst 11929 11930 11916 11948 12012
* 11892 1
+ 11981 817
= 12014 12015
* 11848 1
+ 12002 59
= 12017 12018
all 12019
spec 80 11737 1909
spec 12020 17 12021
spec 12016 5123 12022
subst 11914 11925 11916 12013 12023
subst 11914 11916 11753 11922 12024
refl 11911
law 12026
subst 11913 11905 11753 12025 12027
+ 1 11908
= 11909 12029
= 11907 1
* 64 51
* 64 112
+ 12032 12033
* 1682 51
* 1682 127
+ 12035 12036
= 12037 1
+ 64 12033
+ 1682 12036
= 12040 11773
* 1682 1
* 5 70
= 12042 12043
spec 85 5 11609
spec 12044 112 12045
refl 12039
law 12047
subst 12041 12033 11736 12046 12048
+ 1 12036
= 12037 12050
spec 53 64 1909
refl 12034
law 12053
subst 12051 12032 64 12052 12054
subst 12038 12039 11896 12049 12055
* 1682 341
+ 12035 12042
= 12057 12058
* 1688 8
* 1688 5
* 1688 1
+ 12061 12062
= 12060 12063
all 12064
spec 74 64 1909
spec 12065 51 12066
spec 12059 112 12067
subst 12031 12034 11896 12056 12068
refl 11906
law 12070
subst 12030 11904 11896 12069 12071
subst 11910 11911 11897 12028 12072
* 11893 1
+ 12042 12014
= 12074 12075
* 11804 1
+ 12062 59
= 12077 12078
all 12079
spec 80 64 1909
spec 12080 11889 12081
spec 12076 5123 12082
subst 11895 11906 11897 12073 12083
subst 11895 11897 11755 11903 12084
* 11890 246
* 11893 223
= 12087 12074
refl 12086
law 12089
subst 12088 246 5123 5165 12090
* 1 223
= 11748 12092
= 11747 1
+ 64 11737
+ 12095 17
+ 1682 11759
+ 12097 1
+ 1682 11787
= 12098 12099
spec 11882 11737 11883
spec 12100 17 12101
= 11747 1988
= 11746 1
* 1 11797
* 5 25
+ 1682 59
= 12106 12107
spec 73 5 11207
spec 12108 1688 12109
= 11746 59
= 11731 1
= 11731 42
= 1955 5278
spec 66 112 1909
spec 12114 17 12115
refl 963
law 12117
subst 12113 873 1688 12116 12118
subst 12112 11804 11797 11813 12119
refl 966
law 12121
subst 12111 963 11797 12120 12122
subst 12104 12105 12095 12110 12123
refl 967
law 12125
subst 12103 966 12095 12124 12126
subst 12094 12096 11890 12102 12127
refl 968
law 12129
subst 12093 967 11890 12128 12130
subst 11888 12086 11891 12091 12131
subst 11888 11891 11755 12085 12132
refl 969
law 12134
subst 11887 968 11755 12133 12135
subst 11751 11756 11745 11886 12136
subst 11750 969 11745 12137 12135
+ 11739 11797
+ 11737 12139
+ 11736 12140
+ 64 12141
+ 17 12142
+ 17 11758
+ 11761 12144
+ 11759 12145
+ 11757 12146
+ 1682 12147
+ 112 12148
= 12149 1
+ 17 12141
+ 64 12151
+ 112 12147
+ 1682 12153
= 12154 11773
= 12153 1
+ 17 12140
+ 11736 12157
+ 112 12146
+ 11757 12159
= 12160 11780
= 12159 1
+ 17 12139
+ 11737 12163
+ 112 12145
+ 11759 12165
= 12166 11787
= 12165 1
+ 11739 11798
+ 112 12144
+ 11761 12170
= 12171 11794
refl 12169
law 12173
subst 12172 11798 11741 11803 12174
+ 112 11794
+ 11761 113
= 12176 12177
spec 3083 11739 3084
spec 12178 11797 12179
subst 12168 12169 11742 12175 12180
refl 12164
law 12182
subst 12167 12163 11742 12181 12183
+ 112 11787
+ 11759 113
= 12185 12186
spec 3083 11737 3084
spec 12187 12139 12188
subst 12162 12164 11743 12184 12189
refl 12158
law 12191
subst 12161 12157 11743 12190 12192
+ 112 11780
+ 11757 113
= 12194 12195
spec 3083 11736 3084
spec 12196 12140 12197
subst 12156 12158 11744 12193 12198
refl 12152
law 12200
subst 12155 12151 11744 12199 12201
+ 112 11773
+ 1682 113
= 12203 12204
spec 3083 64 3084
spec 12205 12141 12206
subst 12150 12152 11745 12202 12207
= 11733 113
= 11732 1
+ 1 1943
+ 51 12211
* 12212 11797
* 5 127
+ 5 12214
+ 51 12215
* 12216 12144
= 12217 1
+ 11736 11915
+ 64 12219
+ 11797 12220
+ 11757 11917
+ 1682 12222
+ 12144 12223
= 12224 1
+ 11739 1688
+ 11737 12226
+ 11736 12227
+ 64 12228
+ 5 12229
+ 11761 11758
+ 11759 12231
+ 11757 12232
+ 1682 12233
+ 17 12234
= 12235 1
+ 5 12228
+ 64 12237
+ 17 12233
+ 1682 12239
= 12240 11773
= 12239 1
+ 5 12227
+ 11736 12243
+ 17 12232
+ 11757 12245
= 12246 11780
= 12245 1
+ 5 12226
+ 11737 12249
+ 17 12231
+ 11759 12251
= 12252 11787
+ 17 11794
+ 11761 25
= 12254 12255
spec 11374 11739 11375
spec 12256 1688 12257
refl 12250
law 12259
subst 12253 12249 12139 12258 12260
+ 17 11787
+ 11759 25
= 12262 12263
spec 11374 11737 11375
spec 12264 12226 12265
subst 12248 12250 12140 12261 12266
refl 12244
law 12268
subst 12247 12243 12140 12267 12269
+ 17 11780
+ 11757 25
= 12271 12272
spec 11374 11736 11375
spec 12273 12227 12274
subst 12242 12244 12141 12270 12275
refl 12238
law 12277
subst 12241 12237 12141 12276 12278
+ 17 11773
+ 1682 25
= 12280 12281
spec 11374 64 11375
spec 12282 12228 12283
subst 12236 12238 12142 12279 12284
+ 1688 12220
+ 5 12286
+ 11758 12223
+ 17 12288
= 12289 25
= 12288 1
+ 1688 12219
+ 64 12292
+ 11758 12222
+ 1682 12294
= 12295 11773
= 12294 1
+ 1688 11915
+ 11736 12298
+ 11758 11917
+ 11757 12300
= 12301 11780
= 12300 1
+ 1688 11739
+ 11737 12304
+ 11758 11761
+ 11759 12306
= 12307 11787
spec 11811 11739 11812
refl 12305
law 12310
subst 12308 12304 12226 12309 12311
+ 11758 11787
+ 11759 11809
= 12313 12314
+ 2068 8
+ 2068 1
+ 5 12317
= 12316 12318
all 12319
spec 34 1688 1909
spec 12320 11737 12321
spec 12315 11739 12322
subst 12303 12305 12227 12312 12323
refl 12299
law 12325
subst 12302 12298 12227 12324 12326
+ 11758 11780
+ 11757 11809
= 12328 12329
spec 12320 11736 12321
spec 12330 11915 12331
subst 12297 12299 12228 12327 12332
refl 12293
law 12334
subst 12296 12292 12228 12333 12335
+ 11758 11773
+ 1682 11809
= 12337 12338
spec 12320 64 12321
spec 12339 12219 12340
subst 12291 12293 12229 12336 12341
refl 12287
law 12343
subst 12290 12286 12229 12342 12344
+ 12144 1
+ 17 11809
= 12346 12347
spec 1984 1688 1985
spec 12348 12220 12349
subst 12225 12287 12230 12345 12350
subst 12225 12230 12142 12285 12351
* 51 11797
* 12211 11797
+ 12353 12354
* 51 12144
* 12215 12144
+ 12356 12357
= 12358 1
+ 11797 12354
+ 12144 12357
= 12361 12346
= 12357 1
+ 11736 11739
+ 12095 12364
+ 11757 11761
+ 12097 12366
= 12367 1
+ 11737 12364
+ 64 12369
+ 11759 12366
+ 1682 12371
= 12372 11773
+ 11759 11780
+ 11757 11787
= 12374 12375
+ 11847 1
+ 5 12377
= 11850 12378
all 12379
spec 34 11737 1909
spec 12380 11736 12381
spec 12376 11739 12382
refl 12370
law 12384
subst 12373 12369 12219 12383 12385
spec 12100 12364 12101
subst 12368 12370 12220 12386 12387
* 1943 11797
+ 12105 12389
* 5 12144
* 12214 12144
+ 12391 12392
= 12393 1
+ 12095 12389
+ 12097 12392
= 12396 12098
= 12392 1
* 1943 5
* 1943 1688
+ 12399 12400
* 12214 17
* 12214 11758
+ 12402 12403
= 12404 1
+ 11736 12400
+ 11757 12403
= 12407 11780
= 12403 1
* 112 1688
* 1 12410
* 127 11758
* 5 12412
= 12413 59
= 12412 1
* 873 112
* 1637 127
= 12417 5278
refl 12416
law 12419
subst 12418 873 1688 12116 12420
= 1 12417
* 1637 1
* 127 817
= 12423 12424
all 11621
spec 86 112 1909
spec 12426 17 12427
spec 12425 112 12428
subst 12422 12416 12410 12429 12420
subst 12415 12416 11963 12421 12430
subst 12415 11963 11738 11977 12431
refl 12411
law 12433
subst 12414 12410 11738 12432 12434
* 12214 1
* 5 1955
= 12436 12437
spec 85 112 11609
spec 12438 1688 12439
subst 12409 12411 11739 12435 12440
refl 12406
law 12442
subst 12408 12400 11739 12441 12443
+ 1 12403
= 12404 12445
= 12402 1
* 1 148
* 5 146
= 12449 59
spec 12114 5 12115
refl 12448
law 12452
subst 12450 148 11735 12451 12453
spec 12438 5 12439
subst 12447 12448 11736 12454 12455
refl 12401
law 12457
subst 12446 12399 11736 12456 12458
subst 12405 12406 12364 12444 12459
* 12214 25
+ 12402 12436
= 12461 12462
* 5280 8
* 5280 5
* 5280 1
+ 12465 12466
= 12464 12467
all 12468
spec 74 1943 1909
spec 12469 5 12470
spec 12463 1688 12471
subst 12398 12401 12364 12460 12472
refl 12395
law 12474
subst 12397 12389 12364 12473 12475
+ 1 12392
= 12393 12477
refl 12390
law 12479
subst 12478 12105 12095 12110 12480
subst 12394 12395 12365 12476 12481
* 12215 1
+ 59 12436
= 12483 12484
spec 79 1943 11233
spec 12485 11797 12486
subst 12363 12390 12365 12482 12487
subst 12363 12365 12220 12388 12488
refl 12360
law 12490
subst 12362 12354 12220 12489 12491
+ 1 12357
= 12358 12493
= 12356 1
* 51 1688
+ 342 12496
* 51 11758
+ 1996 12498
= 12499 1
+ 5 12496
+ 17 12498
= 12502 25
spec 56 1688 1909
refl 12501
law 12505
subst 12503 12496 1688 12504 12506
+ 1 12498
= 12499 12508
refl 12497
law 12510
subst 12509 342 5 2002 12511
subst 12500 12501 11797 12507 12512
* 51 25
+ 1996 55
= 12514 12515
spec 6624 5 6625
spec 12516 1688 12517
subst 12495 12497 11797 12513 12518
refl 12355
law 12520
subst 12494 12353 11797 12519 12521
subst 12359 12360 12221 12492 12522
* 12216 1
+ 55 12483
= 12524 12525
spec 2019 12211 2020
spec 12526 11797 12527
subst 12218 12355 12221 12523 12528
subst 12218 12221 12142 12352 12529
* 12212 963
* 12216 11731
= 12532 12524
refl 12531
law 12534
subst 12533 963 11797 12120 12535
* 1 11731
= 11732 12537
= 1094 1
+ 12211 51
+ 12215 51
= 12541 1
+ 51 1943
+ 1 12543
+ 5 341
= 12545 2390
spec 34 1 1909
spec 33 51 12547
spec 12546 1943 12548
+ 1943 51
+ 1 12550
+ 12214 51
+ 5 12552
= 12553 8
+ 12214 1
+ 1 12214
= 12555 12556
spec 15 1943 1909
spec 12557 51 12558
refl 12551
law 12560
subst 12554 12550 12543 12559 12561
+ 12215 1
+ 5 12555
= 12563 12564
spec 22 1943 11104
spec 12565 51 12566
subst 12542 12551 12544 12562 12567
subst 12542 12544 12212 12549 12568
s 12211
= 1 12541
+ 12211 0
s 12572
+ 12215 0
s 12574
= 12575 193
add0 12211
law 12577
refl 12573
law 12579
subst 12576 12572 12211 12578 12580
addS 12211 0
law 12582
subst 12542 12573 12570 12581 12583
refl 12540
law 12585
subst 12571 12540 12570 12584 12586
= 1094 193
= 231 1
* 5123 1
* 2346 5
= 12591 1
+ 55 817
+ 342 1954
= 12594 1
+ 1 817
+ 5 1954
= 12597 8
spec 12114 1 12115
refl 12596
law 12600
subst 12598 817 1943 12599 12601
+ 1 1954
= 12594 12603
refl 12593
law 12605
subst 12604 55 1 11666 12606
subst 12595 12596 12211 12602 12607
* 2346 1
+ 55 1955
= 12609 12610
spec 2019 112 2020
spec 12611 1 12612
subst 12592 12593 12211 12608 12613
= 231 64
refl 251
law 12616
subst 12615 246 5123 5165 12617
subst 12589 12590 12211 12614 12618
refl 962
law 12620
subst 12588 251 12211 12619 12621
subst 12539 12570 12540 12587 12622
subst 12539 12540 12212 12569 12623
refl 964
law 12625
subst 12538 962 12212 12624 12626
subst 12210 12531 12213 12536 12627
subst 12210 12213 12142 12530 12628
refl 965
law 12630
subst 12209 964 12142 12629 12631
subst 11734 12143 11745 12208 12632
subst 11734 11745 969 12138 12633
gen 12634
gen 12635
gen 12636
gen 12637
mp 974 11730 12638
intro 12639
imp 943 10518
all 12641
imp 12642 89
all 12643
imp 12644 89
imp 204 12645
all 12646
spec 12646 1 1909
spec 92 1 1909
mp 92 12648 12649
intro 12650
imp 263 10518
all 12652
imp 12653 89
all 12654
imp 12655 89
imp 219 12656
imp 12646 12657
all 12658
= 7 0
imp 12660 89
all 12661
imp 12662 89
imp 12663 952
all 12664
imp 12665 89
all 12666
imp 12667 89
imp 97 12668
ind 12646
* 6 112
s 12671
* 12672 1
* 279 0
s 12674
= 12673 12675
imp 12676 89
all 12677
imp 12678 89
imp 12663 12679
all 12680
spec 12666 0 1909
spec 181 1 1909
imp 97 186
imp 9764 12684
= 419 17
imp 12686 89
all 12687
imp 12688 89
imp 108 9804
imp 12689 12690
all 12691
spec 125 193 1909
spec 12692 0 12693
spec 12685 1 12694
mp 12663 12695 1909
spec 97 1 1909
mp 97 12696 12697
mp 180 12683 12698
intro 12699
dne 12700
intro 12701
gen 12702
mp 12681 12682 12703
intro 12704
intro 12705
mp 12669 12670 12706
spec 10452 5 10453
mp 102 12708 10455
mp 219 12709 1909
mp 204 1909 12710
= 7 223
imp 12712 89
all 12713
imp 12714 89
* 9913 17
s 12716
= 10528 12717
imp 12718 89
all 12719
imp 12720 89
imp 12715 12721
all 12722
imp 12723 89
all 12724
imp 12725 89
* 904 5
= 12727 10740
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
= 113 112
imp 12734 89
all 12735
imp 12736 89
* 1018 5
= 12738 10752
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 10511 12745
imp 10683 12746
imp 9911 12747
imp 9904 12748
imp 9424 9961
imp 808 12750
all 12751
* 1113 5
s 10778
= 12753 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 219 12761
imp 10042 12762
imp 12752 12763
imp 9957 12764
all 12765
= 341 515
imp 12767 89
all 12768
imp 12769 89
= 59 655
imp 12771 89
all 12772
imp 12773 89
imp 888 12774
imp 808 12775
all 12776
* 1145 5
* 7478 1
s 12779
= 12778 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 219 12787
imp 899 12788
imp 12777 12789
imp 12770 12790
all 12791
all 12792
spec 920 112 1909
spec 12793 17 12794
spec 12766 17 12795
spec 12749 5 12796
mp 884 12797 1909
mp 895 12798 1909
spec 92 17 1909
mp 12737 12799 12800
mp 1166 12801 1909
= 7 226
imp 12803 89
all 12804
imp 12805 89
* 10883 17
s 12807
= 10915 12808
imp 12809 89
all 12810
imp 12811 89
imp 12806 12812
all 12813
imp 12814 89
all 12815
imp 12816 89
= 7 568
imp 12818 89
all 12819
imp 12820 89
* 10202 1
* 10233 17
s 12823
= 12822 12824
imp 12825 89
all 12826
imp 12827 89
imp 12821 12828
all 12829
imp 12830 89
all 12831
imp 12832 89
* 127 12808
+ 12834 17
* 10883 12835
s 12836
= 10915 12837
imp 12838 89
all 12839
imp 12840 89
imp 12806 12841
all 12842
* 17 10740
+ 12844 1
spec 12831 12845 1909
* 1145 1
= 12847 5
imp 12848 89
all 12849
imp 12850 89
s 10991
* 10582 12852
* 112 12852
+ 12854 5
* 9913 12855
s 12856
= 1 12837
* 10883 1
s 12859
* 127 12860
+ 12861 1
* 10883 12862
s 12863
* 10885 12860
= 12864 12865
* 10233 1
s 12867
* 5 12868
+ 12869 1
* 10233 12870
s 12871
* 10233 5
s 12873
* 12874 12868
= 12872 12875
all 12876
spec 931 9913 1909
spec 12877 112 12878
spec 12866 5 12879
refl 12857
law 12881
subst 12858 12857 12853 12880 12882
= 1 127
imp 12884 89
* 10885 12808
= 10915 12886
imp 12887 89
all 12888
imp 12889 89
* 10233 225
s 12891
= 12847 12892
imp 12893 89
all 12894
imp 12895 89
* 12892 5
= 12847 12897
imp 12898 89
all 12899
imp 12900 89
imp 12896 12901
= 10835 17
imp 12903 89
all 12904
imp 12905 89
= 10835 69
imp 12907 89
all 12908
imp 12909 89
imp 12906 12910
all 12911
* 193 567
s 12913
spec 828 12914 1909
spec 12912 10582 12915
spec 12902 12852 12916
= 7 225
imp 12918 89
all 12919
imp 12920 89
= 12822 12892
imp 12922 89
all 12923
imp 12924 89
imp 10912 12925
spec 12926 1 1909
spec 210 1 1909
spec 209 127 12928
spec 831 1 1909
spec 830 127 12930
mp 12806 12931 1909
mp 9273 12929 12932
mp 12885 12933 1909
mp 12921 12927 12934
mp 10919 12917 12935
mp 12890 1909 12936
intro 12937
* 10233 112
s 12939
* 12892 12940
= 12822 12941
imp 12942 89
all 12943
imp 12944 89
subst 1696 1 127 1909 1916
* 568 655
s 12947
* 12948 1
= 12949 5
imp 12950 89
all 12951
imp 12952 89
* 12852 10582
= 1 12886
* 10885 1
* 1 10885
= 12956 12957
spec 66 10582 1909
spec 12958 12852 12959
refl 12853
law 12961
subst 12955 12853 12954 12960 12962
* 7429 1
= 12964 12808
imp 12965 89
all 12966
imp 12967 89
= 12949 12940
imp 12969 89
all 12970
imp 12971 89
* 12940 5
= 12949 12973
imp 12974 89
all 12975
imp 12976 89
imp 12972 12977
* 516 558
s 12979
* 12980 1
= 12981 17
imp 12982 89
all 12983
imp 12984 89
= 12981 69
imp 12986 89
all 12987
imp 12988 89
imp 12985 12989
all 12990
spec 828 7375 1909
spec 12991 12852 12992
spec 12978 10582 12993
* 7375 17
= 12995 12852
spec 12966 17 1909
mp 12996 12997 1909
intro 12998
mp 12968 12994 12999
subst 12953 12954 12853 12963 13000
subst 12945 127 1 12946 13001
mp 12890 1909 13002
intro 13003
mp 12885 12938 13004
intro 13005
dne 13006
subst 12851 12853 12857 12883 13007
intro 13008
gen 13009
mp 12843 12846 13010
intro 13011
mp 12833 1909 13012
intro 13013
gen 13014
mp 12730 1909 13015
intro 13016
dne 13017
mp 12817 1909 13018
intro 13019
gen 13020
mp 12733 12802 13021
intro 13022
dne 13023
mp 12726 1909 13024
intro 13025
gen 13026
mp 12644 12711 13027
intro 13028
dne 13029
intro 13030
intro 13031
gen 13032
mp 12659 12707 13033
mp 12647 12651 13034
intro 13035
intro 13036
gen 13037
gen 13038
mp 961 12640 13039
intro 13040
s 148
* 17 13042
+ 13043 5
* 112 13044
s 13045
= 13046 1
* 5 1919
* 1 13048
+ 2024 1682
+ 13049 13050
+ 51 13051
s 873
* 13053 13042
= 1 13054
= 13054 1
+ 51 1682
+ 51 2024
* 13057 13058
+ 51 1688
+ 51 11735
* 13060 13061
= 13062 1
+ 13049 1682
+ 13058 13064
* 5 11738
+ 13066 1688
+ 13061 13067
= 13068 1
+ 2024 13064
+ 51 13070
+ 11735 13067
+ 51 13072
= 13073 341
+ 13066 1
+ 11735 13075
+ 11735 1
+ 13066 13077
= 13076 13078
+ 5279 8
+ 5279 1
+ 5 13081
= 13080 13082
all 13083
spec 34 2024 1909
spec 13084 13049 13085
spec 13079 1682 13086
refl 13071
law 13088
subst 13074 13070 13051 13087 13089
+ 13061 1
+ 51 13077
= 13091 13092
spec 2392 2024 2393
spec 13093 13064 13094
subst 13069 13071 13052 13090 13095
* 51 13058
* 1682 13058
+ 13097 13098
* 51 13061
* 1688 13061
+ 13100 13101
= 13102 1
+ 13058 13098
+ 13061 13101
= 13105 13091
= 13101 1
+ 1682 13049
+ 1 1688
= 1936 13109
spec 15 1682 1909
spec 13110 13049 13111
* 1682 2024
+ 12035 13113
* 1688 51
* 1688 11735
+ 13115 13116
= 13117 1
+ 1682 13113
+ 1688 13116
= 13120 1936
= 13116 1
* 1 1919
* 5 13123
* 5 1591
* 17 13125
= 13126 1
* 64 1919
spec 12044 1919 12045
* 59 1919
* 69 1591
* 1 1591
= 13131 13132
= 70 2024
spec 66 5 1909
spec 13134 1 13135
refl 13130
law 13137
subst 13133 59 64 13136 13138
= 1 13131
* 148 1
* 112 59
= 13141 13142
all 13143
spec 86 5 1909
spec 13144 1 13145
spec 84 1919 13146
subst 13140 13130 13124 13147 13138
subst 13127 13130 13128 13139 13148
subst 13127 13128 13049 13129 13149
* 17 2024
* 5 13151
* 112 11735
* 17 13153
= 13154 70
= 13153 1
* 2024 17
* 11735 1
* 5 817
= 13158 13159
spec 85 17 11609
spec 13160 17 13161
* 70 17
* 148 112
= 13164 1943
spec 1944 1 1945
refl 13163
law 13167
subst 13165 70 2024 13166 13168
= 1 13164
spec 11974 1 11975
spec 13143 17 13171
subst 13170 13163 13151 13172 13168
subst 13156 13163 13157 13169 13173
subst 13156 13157 13123 13162 13174
refl 13152
law 13176
subst 13155 13151 13123 13175 13177
* 17 817
= 12062 13179
spec 13144 17 13145
spec 13180 2024 13181
subst 13122 13152 13124 13178 13182
subst 13122 13124 13049 13150 13183
refl 13119
law 13185
subst 13121 13113 13049 13184 13186
+ 1 13116
= 13117 13188
spec 53 1682 1909
refl 13114
law 13191
subst 13189 12035 1682 13190 13192
subst 13118 13119 13108 13187 13193
* 1688 341
+ 13115 12062
= 13195 13196
* 11758 8
* 11758 5
+ 13199 11968
= 13198 13200
all 13201
spec 74 1682 1909
spec 13202 51 13203
spec 13197 2024 13204
subst 13107 13114 13108 13194 13205
subst 13107 13108 13064 13112 13206
refl 13104
law 13208
subst 13106 13098 13064 13207 13209
+ 1 13101
= 13102 13211
= 13100 1
* 51 2024
+ 6471 13214
* 51 11735
+ 6471 13216
= 13217 1
+ 51 13214
+ 51 13216
= 13220 341
spec 56 2024 1909
refl 13219
law 13223
subst 13221 13214 2024 13222 13224
+ 1 13216
= 13217 13226
refl 13215
law 13228
subst 13227 6471 51 6567 13229
subst 13218 13219 13058 13225 13230
spec 6620 2024 6626
subst 13213 13215 13058 13231 13232
refl 13099
law 13234
subst 13212 13097 13058 13233 13235
subst 13103 13104 13065 13210 13236
* 13060 1
+ 55 12062
= 13238 13239
spec 2019 1682 2020
spec 13240 13058 13241
subst 13063 13099 13065 13237 13242
subst 13063 13065 13052 13096 13243
* 13057 922
* 13060 13042
= 13246 13238
= 13042 1
+ 2024 51
+ 1 11735
= 13077 13250
spec 15 2024 1909
spec 13251 51 13252
s 2024
+ 11735 51
= 1 13255
= 13255 1
+ 2024 0
s 13258
+ 11735 0
s 13260
= 13261 193
add0 2024
law 13263
refl 13259
law 13265
subst 13262 13258 2024 13264 13266
addS 2024 0
law 13268
subst 13257 13259 13254 13267 13269
refl 13249
law 13271
subst 13256 13249 13254 13270 13272
= 13042 193
refl 922
law 13275
subst 13274 70 2024 13166 13276
subst 13248 13254 13249 13273 13277
subst 13248 13249 13058 13253 13278
refl 13245
law 13280
subst 13247 922 13058 13279 13281
* 1 13042
= 13054 13283
= 13053 1
+ 1682 51
spec 13110 51 13111
s 1682
+ 1688 51
= 1 13289
= 13289 1
+ 1682 0
s 13292
+ 1688 0
s 13294
= 13295 193
add0 1682
law 13297
refl 13293
law 13299
subst 13296 13292 1682 13298 13300
addS 1682 0
law 13302
subst 13291 13293 13288 13301 13303
refl 13286
law 13305
subst 13290 13286 13288 13304 13306
= 13053 193
refl 927
law 13309
subst 13308 69 1682 1946 13310
subst 13285 13288 13286 13307 13311
subst 13285 13286 13057 13287 13312
refl 928
law 13314
subst 13284 927 13057 13313 13315
subst 13056 13245 13059 13282 13316
subst 13056 13059 13052 13244 13317
subst 13055 928 13052 13318 13315
+ 13051 51
+ 11735 1688
+ 13066 13321
+ 13322 51
= 13323 1
+ 51 13050
+ 13049 13325
+ 13066 341
+ 51 13075
= 13327 13328
* 17 11760
+ 13330 8
+ 13330 1
+ 5 13332
= 13331 13333
all 13334
spec 34 13049 1909
spec 13335 51 13336
spec 13329 13050 13337
+ 13050 51
+ 13049 13339
+ 13321 51
+ 13066 13341
= 13342 13075
= 13341 1
+ 2024 13057
+ 11735 341
= 13346 13092
spec 13084 51 13085
spec 13347 1682 13348
+ 2024 13286
+ 11735 13289
= 13351 13077
refl 13350
law 13353
subst 13352 13286 13057 13287 13354
+ 13321 1
+ 11735 1936
= 13356 13357
+ 5279 5
+ 13359 1
= 13360 13080
all 13361
spec 23 2024 1909
spec 13362 1682 13363
spec 13358 51 13364
subst 13344 13350 13345 13355 13365
subst 13344 13345 13325 13349 13366
refl 13340
law 13368
subst 13343 13339 13325 13367 13369
+ 13322 1
+ 13066 13356
= 13371 13372
+ 13330 5
+ 13374 1
= 13375 13331
all 13376
spec 23 13049 1909
spec 13377 13050 13378
spec 13373 51 13379
subst 13324 13340 13326 13370 13380
subst 13324 13326 13052 13338 13381
s 13051
= 1 13323
+ 13051 0
s 13385
+ 13322 0
s 13387
= 13388 193
add0 13051
law 13390
refl 13386
law 13392
subst 13389 13385 13051 13391 13393
addS 13051 0
law 13395
subst 13324 13386 13383 13394 13396
refl 13320
law 13398
subst 13384 13320 13383 13397 13399
= 13046 193
= 13045 1
* 1 1682
+ 13403 5
+ 1 13404
* 17 13405
* 5 1688
+ 13407 17
+ 5 13408
* 112 13409
= 13410 1
* 17 13404
+ 70 13412
* 112 13408
+ 148 13414
= 13415 1
+ 2024 13412
+ 11735 13414
= 13418 13077
= 13414 1
* 17 13403
+ 13421 69
* 112 13407
+ 13423 873
= 13424 1
+ 13049 69
+ 13066 873
= 13427 13075
refl 13426
law 13429
subst 13428 69 1682 1946 13430
+ 1 873
= 13424 13432
= 13423 1
* 17 1682
* 1 13435
* 5 12410
= 13437 59
= 12410 1
* 1682 17
spec 13180 17 13181
* 69 17
= 12416 1943
refl 13442
law 13444
subst 13443 69 1682 1946 13445
= 1 12416
* 873 1
* 112 70
= 13448 13449
spec 11974 5 11975
spec 13450 17 13451
subst 13447 13442 13435 13452 13445
subst 13439 13442 13440 13446 13453
subst 13439 13440 13048 13441 13454
refl 13436
law 13456
subst 13438 13435 13048 13455 13457
* 2024 1682
spec 13160 1682 13161
* 70 1682
* 148 1688
= 13462 11737
refl 13461
law 13464
subst 13463 70 2024 13166 13465
= 1 13462
spec 13143 1682 13171
subst 13467 13461 13421 13468 13465
subst 13434 13461 13459 13466 13469
subst 13434 13459 13436 13460 13470
subst 13434 13436 13049 13458 13471
refl 13422
law 13473
subst 13433 13421 13049 13472 13474
subst 13425 13426 13064 13431 13475
+ 13407 1
* 112 13477
+ 13423 817
= 13478 13479
spec 1958 13403 1959
spec 13480 5 13481
subst 13420 13422 13064 13476 13482
refl 13417
law 13484
subst 13419 13412 13064 13483 13485
+ 1 13414
= 13415 13487
refl 13413
law 13489
subst 13488 70 2024 13166 13490
subst 13416 13417 13070 13486 13491
spec 1958 1 1959
spec 11169 13404 13493
subst 13411 13413 13070 13492 13494
subst 13411 13070 13051 13087 13495
= 13045 817
= 13044 1
+ 13404 1
+ 13408 5
= 13500 1
+ 13403 13
+ 13407 8
+ 5 13477
= 13503 13504
* 17 11758
+ 13506 8
+ 13506 1
+ 5 13508
= 13507 13509
all 13510
spec 34 13403 1909
spec 13511 1 13512
spec 13505 5 13513
+ 13403 8
+ 13407 18
= 13516 13477
refl 13515
law 13518
subst 13517 8 13 11334 13519
+ 13408 1
+ 13407 25
= 13521 13522
+ 13506 5
+ 13524 1
= 13525 13507
all 13526
spec 23 13403 1909
spec 13527 5 13528
spec 13523 1 13529
subst 13501 13515 13502 13520 13530
subst 13501 13502 13405 13514 13531
= 13044 13
= 13043 1
* 5 13058
* 17 13061
= 13536 1
+ 5 13403
spec 10489 13403 10490
* 5 2024
+ 11154 13540
* 17 11735
+ 4085 13542
= 13543 1
+ 5 13540
+ 17 13542
= 13546 25
= 13542 1
* 64 17
spec 12044 17 12045
* 59 17
* 69 112
= 13552 1943
refl 13551
law 13554
subst 13553 59 64 13136 13555
= 1 13552
spec 84 17 13146
subst 13557 13551 13540 13558 13555
subst 13548 13551 13549 13556 13559
subst 13548 13549 13403 13550 13560
refl 13545
law 13562
subst 13547 13540 13403 13561 13563
+ 1 13542
= 13543 13565
refl 13541
law 13567
subst 13566 11154 5 11179 13568
subst 13544 13545 13538 13564 13569
spec 11186 2024 11187
subst 13537 13541 13538 13570 13571
subst 13537 13538 13404 13539 13572
= 13043 70
refl 923
law 13575
subst 13574 922 13058 13279 13576
subst 13534 13535 13404 13573 13577
refl 924
law 13579
subst 13533 923 13404 13578 13580
subst 13498 13499 13405 13532 13581
refl 925
law 13583
subst 13497 924 13405 13582 13584
subst 13402 13406 13051 13496 13585
refl 926
law 13587
subst 13401 925 13051 13586 13588
subst 13047 13383 13320 13400 13589
subst 13047 13320 13052 13382 13590
subst 13047 13052 928 13319 13591
gen 13592
gen 13593
gen 13594
mp 932 13041 13595
intro 13596
* 9577 5
* 7375 1
s 13599
= 13598 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
= 58 225
imp 13608 89
all 13609
spec 9910 193 1909
spec 490 1 1909
mp 490 13611 13612
= 113 127
imp 13614 89
all 13615
imp 13616 89
imp 1064 186
imp 9726 13618
spec 12692 17 12693
spec 13619 112 13620
+ 193 5
= 13622 17
spec 941 5 1909
+ 6 17
= 13625 1
+ 51 13
+ 168 5
= 1 13628
= 13628 1
+ 3075 5
= 13631 1
+ 51 18
= 13633 341
refl 2390
law 13635
subst 13634 8 13 11334 13636
+ 3075 1
+ 51 25
= 13638 13639
spec 2392 5 2393
spec 13640 1 13641
subst 13632 2390 13627 13637 13642
= 13628 13
= 168 1
+ 5 51
spec 10489 51 10490
= 1 3087
= 3087 1
+ 5 0
s 13650
+ 17 0
s 13652
= 13653 193
add0 5
law 13655
refl 13651
law 13657
subst 13654 13650 5 13656 13658
addS 5 0
law 13660
subst 13649 13651 6 13659 13661
refl 13646
law 13663
subst 13648 13646 6 13662 13664
subst 13645 13646 2015 13647 13665
refl 7
law 13667
subst 13644 6 2015 13666 13668
subst 13630 2389 13627 13643 13669
subst 13629 7 13627 13670 13668
+ 341 5
spec 2392 1 2393
spec 2391 5 13673
= 13625 42
= 6 1
spec 15 1 1909
spec 14 51 13677
= 1 13646
= 13646 1
s 6588
= 13651 193
add0 1
law 13683
refl 13681
law 13685
subst 13682 6588 1 13684 13686
addS 1 0
law 13688
subst 13680 13681 193 13687 13689
refl 6747
law 13691
subst 13679 6747 193 13690 13692
subst 13676 6747 341 13678 13693
refl 13622
law 13695
subst 13675 193 341 13694 13696
subst 13626 13672 13627 13674 13697
subst 13626 13627 7 13671 13698
subst 13626 7 17 1909 13699
mp 13623 13624 13700
intro 13701
mp 943 13621 13702
mp 13617 13703 1909
mp 10511 13613 13704
* 10068 5
s 12964
= 13706 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
* 9577 1
* 9576 9576
* 9576 13716
s 13717
= 13715 13718
imp 13719 89
all 13720
= 341 9576
imp 13722 89
all 13723
imp 13724 89
spec 871 900 1909
= 341 231
imp 13727 89
all 13728
imp 13729 89
imp 808 13730
imp 10687 13731
spec 815 168 1909
spec 13732 225 13733
mp 6805 13734 6834
mp 9957 13735 1909
mp 13725 13726 13736
* 226 655
s 13738
* 13739 5
s 12949
= 13740 13741
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
* 223 17
* 223 10067
* 13749 13750
+ 13751 5
* 10068 13752
= 13753 13707
imp 13754 89
all 13755
imp 13756 89
* 246 9576
* 2297 13758
+ 13759 1
spec 13746 13760 1909
* 9577 13760
* 7375 13759
s 13763
= 13762 13764
spec 13755 13759 1909
= 13753 1
* 9577 13759
+ 13768 13715
* 10068 13751
+ 13770 13706
= 13771 1
+ 13768 13718
* 10067 10067
* 10067 13774
s 13775
+ 13770 13776
= 13777 1
* 1017 13759
s 13779
+ 13768 13780
* 7993 13751
s 13782
+ 13770 13783
= 13784 1
+ 9577 1017
* 13786 13759
s 13787
+ 10068 7993
* 13789 13751
s 13790
* 1 13751
s 13792
= 13791 13793
= 1 7429
= 7429 1
+ 246 168
* 13797 567
s 13798
+ 223 246
* 13800 515
s 13801
= 13802 1
+ 9576 1017
s 13804
= 1 13789
+ 10068 1
+ 10067 1
s 13808
= 13807 13809
spec 11 9576 1909
spec 13810 1017 13811
refl 13786
law 13813
subst 13806 13786 13805 13812 13814
= 13802 193
* 13800 1
+ 234 251
= 13817 13818
+ 226 5
* 13820 1
* 226 1
+ 13822 59
= 13821 13823
all 13824
spec 80 246 1909
spec 13825 168 13826
spec 13819 567 13827
refl 13799
law 13829
subst 13816 13798 13804 13828 13830
subst 13803 13805 13786 13815 13831
* 1 515
s 13833
= 7429 13834
+ 246 17
s 13836
= 1 13800
addS 246 17
law 13839
refl 13797
law 13841
subst 13838 13797 13837 13840 13842
= 226 193
+ 223 112
= 1 13845
refl 13836
law 13847
subst 13846 13836 127 1909 13848
subst 13844 127 13836 13849 3009
subst 2989 13837 13797 13843 13850
refl 7375
law 13852
subst 13835 223 13797 13851 13853
subst 13796 13799 13786 13832 13854
subst 13795 7375 13786 13855 13853
refl 13788
law 13857
subst 13794 13786 7375 13856 13858
+ 13768 13779
s 13860
+ 13770 13782
s 13862
= 13863 193
= 1 13790
* 13789 1
* 10068 1
* 7993 1
+ 13867 13868
= 13866 13869
+ 13739 5
* 13871 1
* 13739 1
+ 13873 59
= 13872 13874
all 13875
spec 80 9577 1909
spec 13876 1017 13877
spec 13870 13759 13878
refl 13787
law 13880
subst 13865 13787 13860 13879 13881
refl 13861
law 13883
subst 13864 13860 13787 13882 13884
addS 13768 13779
law 13886
subst 13785 13861 13788 13885 13887
subst 13785 13788 13764 13859 13888
+ 13770 193
= 13777 13890
= 1 13782
= 13782 1
* 168 2297
* 567 13758
* 13894 13895
* 515 13750
* 1 13897
= 13898 13775
* 246 13749
= 1 13900
= 13900 1
* 168 5
* 246 13903
* 246 17
* 223 13905
= 13906 234
refl 13904
law 13908
subst 13907 13903 567 1909 13909
+ 13407 11735
+ 1682 13911
+ 5 13912
= 1 13906
= 13906 1
+ 5 1682
* 5123 13916
* 2346 11740
= 13918 1
+ 13916 13911
+ 11740 1
+ 17 1936
= 13921 13922
spec 1984 1682 1985
spec 13923 13911 13924
* 51 13916
* 112 13916
+ 13926 13927
* 51 11740
* 127 11740
+ 13929 13930
= 13931 1
+ 13916 13927
+ 11740 13930
= 13934 13921
= 13930 1
+ 11735 13407
+ 1 5279
= 13081 13938
spec 15 11735 1909
spec 13939 13407 13940
* 112 1682
+ 148 13942
* 127 1688
+ 146 13944
= 13945 1
+ 11735 13942
+ 5279 13944
= 13948 13081
= 13944 1
* 5 873
* 17 1637
= 13952 70
refl 13951
law 13954
subst 13953 873 1688 12116 13955
* 11735 17
* 5279 1
* 17 1955
= 13958 13959
spec 13144 112 13145
spec 13960 17 13961
* 148 17
* 146 112
= 13964 1943
refl 13963
law 13966
subst 13965 148 11735 12451 13967
= 1 13964
* 146 1
* 127 70
= 13970 13971
spec 12426 5 12427
spec 13972 17 13973
subst 13969 13963 13942 13974 13967
subst 13950 13963 13957 13968 13975
subst 13950 13957 13951 13962 13976
subst 13950 13951 13407 13956 13977
refl 13947
law 13979
subst 13949 13942 13407 13978 13980
+ 1 13944
= 13945 13982
refl 13943
law 13984
subst 13983 148 11735 12451 13985
subst 13946 13947 13937 13981 13986
* 127 25
+ 146 1955
= 13988 13989
all 5408
spec 74 112 1909
spec 13991 5 13992
spec 13990 1682 13993
subst 13936 13943 13937 13987 13994
subst 13936 13937 13911 13941 13995
refl 13933
law 13997
subst 13935 13927 13911 13996 13998
+ 1 13930
= 13931 14000
= 13929 1
* 51 1682
+ 342 14003
+ 1996 12496
= 14005 1
+ 5 14003
+ 17 12496
= 14008 25
spec 56 1682 1909
refl 14007
law 14011
subst 14009 14003 1682 14010 14012
+ 1 12496
= 14005 14014
refl 14004
law 14016
subst 14015 342 5 2002 14017
subst 14006 14007 13916 14013 14018
spec 12516 1682 12517
subst 14002 14004 13916 14019 14020
refl 13928
law 14022
subst 14001 13926 13916 14021 14023
subst 13932 13933 13920 13999 14024
spec 12611 13916 12612
subst 13919 13928 13920 14025 14026
subst 13919 13920 13913 13925 14027
* 5123 13903
* 2346 13905
= 14030 12609
= 13905 1
* 3075 5
* 5123 17
= 14034 1
+ 342 69
+ 1996 873
= 14037 1
+ 5 69
+ 17 873
= 14040 25
refl 14039
law 14042
subst 14041 69 1682 1946 14043
= 14037 13432
refl 14036
law 14046
subst 14045 342 5 2002 14047
subst 14038 14039 13916 14044 14048
= 12590 12593
spec 2019 17 2020
spec 14050 5 14051
subst 14035 14036 13916 14049 14052
= 13905 2024
= 246 1
= 1 3089
= 3089 1
= 5152 193
add0 17
law 14059
refl 13653
law 14061
subst 14058 13652 17 14060 14062
addS 17 0
law 14064
subst 14057 13653 168 14063 14065
refl 3087
law 14067
subst 14056 3087 168 14066 14068
subst 14055 3087 3075 3094 14069
refl 13903
law 14071
subst 14054 168 3075 14070 14072
subst 14032 14033 13916 14053 14073
refl 14029
law 14075
subst 14031 13903 13916 14074 14076
* 1 13905
= 13906 14078
subst 14079 246 5123 5165 13909
subst 13915 14029 13917 14077 14080
subst 13915 13917 13913 14028 14081
subst 13914 13904 13913 14082 13909
+ 5 11735
* 3075 14084
+ 17 5279
* 5123 14086
= 14087 1
+ 1682 13407
+ 14084 14089
+ 1688 13506
+ 14086 14091
= 14092 1
+ 11735 14089
+ 5 14094
+ 5279 14091
+ 17 14096
= 14097 25
= 14096 1
+ 1682 13937
+ 5279 13506
+ 1688 14101
= 14102 1936
refl 14100
law 14104
subst 14103 13937 13911 13941 14105
+ 5279 1936
+ 1688 13081
= 14107 14108
+ 5291 8
+ 5 5321
= 14110 14111
all 14112
spec 34 11735 1909
spec 14113 1682 14114
spec 14109 13407 14115
subst 14099 14100 13912 14106 14116
refl 14095
law 14118
subst 14098 14094 13912 14117 14119
+ 14086 1
+ 17 13081
= 14121 14122
spec 1984 11735 1985
spec 14123 14089 14124
subst 14093 14095 13913 14120 14125
* 51 14084
* 17 14084
+ 14127 14128
* 51 14086
* 112 14086
+ 14130 14131
= 14132 1
+ 14084 14128
+ 14086 14131
= 14135 14121
= 14131 1
+ 69 13542
* 112 5279
+ 873 14139
= 14140 1
+ 1682 13542
+ 1688 14139
= 14143 1936
= 14139 1
* 1682 112
spec 13180 112 13181
* 873 127
= 14148 5278
refl 13552
law 14150
subst 14149 69 1682 1946 14151
= 1 14148
spec 13450 112 13451
subst 14153 13552 13542 14154 14151
subst 14145 13552 14146 14152 14155
subst 14145 14146 13407 14147 14156
refl 14142
law 14158
subst 14144 13542 13407 14157 14159
+ 1 14139
= 14140 14161
refl 14138
law 14163
subst 14162 69 1682 1946 14164
subst 14141 14142 14089 14160 14165
spec 1952 11735 1960
subst 14137 14138 14089 14166 14167
refl 14134
law 14169
subst 14136 14128 14089 14168 14170
+ 1 14131
= 14132 14172
= 14130 1
+ 342 13216
* 51 5279
+ 1996 14176
= 14177 1
+ 5 13216
+ 17 14176
= 14180 25
spec 56 11735 1909
refl 14179
law 14183
subst 14181 13216 11735 14182 14184
+ 1 14176
= 14177 14186
refl 14175
law 14188
subst 14187 342 5 2002 14189
subst 14178 14179 14084 14185 14190
spec 12516 11735 12517
subst 14174 14175 14084 14191 14192
refl 14129
law 14194
subst 14173 14127 14084 14193 14195
subst 14133 14134 14090 14171 14196
spec 14050 14084 14051
subst 14088 14129 14090 14197 14198
subst 14088 14090 13913 14126 14199
* 3075 2297
* 5123 13749
= 14202 12590
= 13749 1
* 5123 5
* 2346 17
= 14206 1
+ 342 148
+ 1996 146
= 14209 1
+ 5 148
+ 17 146
= 14212 25
refl 14211
law 14214
subst 14213 148 11735 12451 14215
+ 1 146
= 14209 14217
refl 14208
law 14219
subst 14218 342 5 2002 14220
subst 14210 14211 14084 14216 14221
spec 12611 5 12612
subst 14207 14208 14084 14222 14223
= 13749 2024
refl 2297
law 14226
subst 14225 246 5123 5165 14227
subst 14204 14205 14084 14224 14228
refl 14201
law 14230
subst 14203 2297 14084 14229 14231
* 1 13749
= 13900 14233
refl 13894
law 14235
subst 14234 168 3075 14070 14236
subst 13902 14201 14085 14232 14237
subst 13902 14085 13913 14200 14238
subst 13902 13913 13904 14083 14239
subst 13902 13904 9576 13910 14240
subst 13901 13894 9576 14241 14236
* 10067 1
= 14243 13775
= 1 13897
= 13897 1
* 567 246
* 14247 9576
* 515 223
* 14249 10067
* 1 10067
= 14250 14251
= 5584 13833
spec 66 567 1909
spec 14253 246 14254
refl 14248
law 14256
subst 14252 14247 9576 14255 14257
= 1 14250
* 14249 1
* 515 234
= 14260 14261
* 655 5
* 14263 1
* 655 59
= 14264 14265
all 14266
spec 86 567 1909
spec 14267 246 14268
spec 14262 9576 14269
subst 14259 14248 13895 14270 14257
subst 14246 14248 13716 14258 14271
refl 13895
law 14273
subst 14245 13895 13716 14272 14274
refl 13717
law 14276
subst 14244 13716 13895 14275 14277
subst 13899 9576 13894 14242 14278
* 13749 1
* 7993 14280
* 13900 5584
= 14281 14282
* 8012 59
* 655 1
* 231 14285
= 14284 14286
all 14287
* 7149 59
* 664 70
= 14289 14290
all 14291
all 14292
spec 879 168 1909
spec 14293 567 14294
spec 14288 2297 14295
spec 14283 13758 14296
subst 13893 13896 13717 14279 14297
refl 13779
law 14299
subst 13892 13779 13717 14298 14300
refl 13773
law 14302
subst 13891 13717 13779 14301 14303
subst 13778 13781 13764 13889 14304
+ 13770 1
= 13771 14306
refl 13769
law 14308
subst 14307 13715 13718 1909 14309
subst 13772 13773 13764 14305 14310
+ 13751 1
* 10068 14312
+ 13770 13867
= 14313 14314
* 13739 8
+ 13740 13873
= 14316 14317
all 14318
spec 74 9577 1909
spec 14319 13759 14320
spec 14315 1 14321
subst 13767 13769 13764 14311 14322
mp 13765 13766 14323
intro 14324
mp 13757 13761 14325
intro 14326
mp 13748 1909 14327
intro 14328
gen 14329
mp 13721 13737 14330
intro 14331
dne 14332
mp 13714 1909 14333
intro 14334
gen 14335
mp 13610 13705 14336
intro 14337
dne 14338
mp 13607 1909 14339
intro 14340
gen 14341
mp 218 1909 14342
intro 14343
dne 14344
intro 14345
intro 14346
intro 14347
intro 14348
gen 14349
gen 14350
gen 14351
gen 14352
mp 921 13597 14353
intro 14354
* 1637 69
= 14356 1
* 112 83
* 112 69
* 127 14359
= 14360 1
* 112 12043
* 146 148
= 1 14363
spec 13972 70 13973
refl 875
law 14366
subst 14364 875 14362 14365 14367
= 14360 1955
= 14359 1
* 17 148
= 1 14371
= 14371 1
= 14371 70
refl 12043
law 14375
subst 14374 70 2024 13166 14376
subst 14373 13540 13403 13561 14377
subst 14372 12043 13403 14378 14376
* 17 64
= 13942 1
* 1 69
= 13951 59
refl 14382
law 14384
subst 14383 69 1682 1946 14385
* 2024 5
spec 13160 5 13161
* 70 5
= 13963 2024
refl 14389
law 14391
subst 14390 70 2024 13166 14392
= 1 13963
spec 13143 5 13171
subst 14394 14389 14380 14395 14392
subst 14381 14389 14387 14393 14396
subst 14381 14387 14382 14388 14397
subst 14381 14382 13403 14386 14398
= 14359 817
refl 83
law 14401
subst 14400 59 64 13136 14402
subst 14370 14380 13403 14399 14403
subst 14370 13403 12043 14379 14404
refl 14358
law 14406
subst 14369 83 12043 14405 14407
subst 14361 14362 875 14368 14408
spec 12425 59 12428
subst 14357 14358 875 14409 14410
gen 14411
gen 14412
gen 14413
gen 14414
mp 880 14355 14415
intro 14416
spec 862 1 1909
mp 808 14418 1909
* 168 1
* 17 1919
s 14421
= 14420 14422
imp 14423 89
all 14424
imp 14425 89
s 59
* 6 14427
= 14428 866
spec 14424 14427 1909
s 64
* 193 14431
* 1 1
* 1 14433
s 14434
= 14432 14435
subst 4068 5 193 1909 4072
* 6 5
s 14438
* 8495 14439
= 14440 1
+ 14433 14434
+ 14433 14442
+ 14433 14443
+ 1 14444
+ 1 14445
+ 1 14446
+ 51 14447
+ 51 14448
* 193 193
* 193 14450
s 14451
* 6 6
* 6 14453
s 14454
= 1 14455
= 14455 1
+ 14448 51
+ 864 865
+ 864 14459
+ 864 14460
+ 5 14461
+ 5 14462
+ 5 14463
+ 51 14464
+ 14465 51
= 14466 1
+ 14447 51
+ 51 14468
+ 14464 51
+ 51 14470
= 14471 341
= 14470 1
+ 51 14446
+ 1 14474
spec 12546 14446 12548
+ 14446 51
+ 1 14477
+ 14463 51
+ 5 14479
= 14480 8
= 14479 1
+ 51 14445
+ 1 14483
spec 12546 14445 12548
+ 14445 51
+ 1 14486
+ 14462 51
+ 5 14488
= 14489 8
= 14488 1
+ 51 14444
+ 1 14492
spec 12546 14444 12548
+ 14444 51
+ 1 14495
+ 14461 51
+ 5 14497
= 14498 8
= 14497 1
+ 51 14443
+ 14433 14501
+ 864 341
+ 864 1
+ 51 14504
= 14503 14505
+ 1919 8
+ 1919 1
+ 5 14508
= 14507 14509
all 14510
spec 34 14433 1909
spec 14511 51 14512
spec 14506 14443 14513
+ 14443 51
+ 14433 14515
+ 14460 51
+ 864 14517
= 14518 14504
= 14517 1
+ 51 14442
+ 14433 14521
spec 14506 14442 14513
+ 14442 51
+ 14433 14524
+ 14459 51
+ 864 14526
= 14527 14504
= 14526 1
+ 51 14434
+ 14433 14530
spec 14506 14434 14513
+ 14434 51
+ 14433 14533
+ 865 51
+ 864 14535
= 14536 14504
+ 865 1
+ 1 865
= 14538 14539
spec 15 14434 1909
spec 14540 51 14541
refl 14534
law 14543
subst 14537 14533 14530 14542 14544
+ 14459 1
+ 864 14538
= 14546 14547
+ 1919 5
+ 14549 1
= 14550 14507
all 14551
spec 23 14433 1909
spec 14552 14434 14553
spec 14548 51 14554
subst 14529 14534 14531 14545 14555
subst 14529 14531 14521 14532 14556
refl 14525
law 14558
subst 14528 14524 14521 14557 14559
+ 14460 1
+ 864 14546
= 14561 14562
spec 14552 14442 14553
spec 14563 51 14564
subst 14520 14525 14522 14560 14565
subst 14520 14522 14501 14523 14566
refl 14516
law 14568
subst 14519 14515 14501 14567 14569
+ 14461 1
+ 864 14561
= 14571 14572
spec 14552 14443 14553
spec 14573 51 14574
subst 14500 14516 14502 14570 14575
subst 14500 14502 14492 14514 14576
refl 14496
law 14578
subst 14499 14495 14492 14577 14579
+ 14462 1
+ 5 14571
= 14581 14582
spec 22 14444 11104
spec 14583 51 14584
subst 14491 14496 14493 14580 14585
subst 14491 14493 14483 14494 14586
refl 14487
law 14588
subst 14490 14486 14483 14587 14589
+ 14463 1
+ 5 14581
= 14591 14592
spec 22 14445 11104
spec 14593 51 14594
subst 14482 14487 14484 14590 14595
subst 14482 14484 14474 14485 14596
refl 14478
law 14598
subst 14481 14477 14474 14597 14599
+ 14464 1
+ 5 14591
= 14601 14602
spec 22 14446 11104
spec 14603 51 14604
subst 14473 14478 14475 14600 14605
subst 14473 14475 14448 14476 14606
refl 14469
law 14608
subst 14472 14468 14448 14607 14609
+ 14465 1
+ 51 14601
= 14611 14612
spec 2392 14447 2393
spec 14613 51 14614
subst 14467 14469 14449 14610 14615
s 14448
= 1 14466
+ 14448 0
s 14619
+ 14465 0
s 14621
= 14622 193
add0 14448
law 14624
refl 14620
law 14626
subst 14623 14619 14448 14625 14627
addS 14448 0
law 14629
subst 14467 14620 14617 14628 14630
refl 14458
law 14632
subst 14618 14458 14617 14631 14633
= 14455 193
= 14454 1
+ 1 14433
+ 1 14637
+ 51 14638
* 341 14639
+ 5 864
+ 5 14641
+ 51 14642
* 2015 14643
= 14644 1
+ 1 14443
+ 14639 14646
+ 5 14460
+ 14643 14648
= 14649 1
+ 14638 14646
+ 51 14651
+ 14642 14648
+ 51 14653
= 14654 341
= 14653 1
+ 14637 14646
+ 1 14657
+ 14641 14648
+ 5 14659
= 14660 8
= 14659 1
+ 14433 14646
+ 1 14663
+ 864 14648
+ 5 14665
= 14666 8
+ 864 8
+ 5 14504
= 14668 14669
spec 14511 1 14512
spec 14670 14443 14671
refl 14664
law 14673
subst 14667 14663 14445 14672 14674
+ 14641 1
= 14676 14669
spec 22 14433 11104
spec 14677 14646 14678
subst 14662 14664 14446 14675 14679
refl 14658
law 14681
subst 14661 14657 14446 14680 14682
+ 14642 1
+ 5 14676
= 14684 14685
spec 22 14637 11104
spec 14686 14646 14687
subst 14656 14658 14447 14683 14688
refl 14652
law 14690
subst 14655 14651 14447 14689 14691
+ 14643 1
+ 51 14684
= 14693 14694
spec 2392 14638 2393
spec 14695 14646 14696
subst 14650 14652 14448 14692 14697
* 51 14639
* 1 14639
+ 14699 14700
* 51 14643
* 5 14643
+ 14702 14703
= 14704 1
+ 14639 14700
+ 14643 14703
= 14707 14693
= 14703 1
* 1 14638
+ 52 14710
* 5 14642
+ 11154 14712
= 14713 1
+ 1 14710
+ 5 14712
= 14716 8
= 14712 1
* 1 14637
+ 14433 14719
* 5 14641
+ 864 14721
= 14722 14504
* 5 8
+ 864 59
= 14724 14725
spec 73 1 11207
spec 14726 14433 14727
refl 14720
law 14729
subst 14723 14719 14442 14728 14730
spec 14726 14637 14727
subst 14718 14720 14443 14731 14732
refl 14715
law 14734
subst 14717 14710 14443 14733 14735
+ 1 14712
= 14713 14737
refl 14711
law 14739
subst 14738 52 1 11215 14740
subst 14714 14715 14646 14736 14741
spec 11222 14638 11223
subst 14709 14711 14646 14742 14743
refl 14706
law 14745
subst 14708 14700 14646 14744 14746
+ 1 14703
= 14704 14748
= 14702 1
* 51 14638
+ 6471 14751
* 51 14642
+ 6471 14753
= 14754 1
+ 51 14751
+ 51 14753
= 14757 341
= 14753 1
* 51 14637
+ 55 14760
* 51 14641
+ 342 14762
= 14763 1
+ 1 14760
+ 5 14762
= 14766 8
= 14762 1
* 51 14433
+ 55 14769
* 51 864
+ 342 14771
= 14772 1
+ 1 14769
+ 5 14771
= 14775 8
spec 56 14433 1909
refl 14774
law 14778
subst 14776 14769 14433 14777 14779
+ 1 14771
= 14772 14781
refl 14770
law 14783
subst 14782 55 1 11666 14784
subst 14773 14774 14637 14780 14785
spec 6624 1 6625
spec 6623 14433 14787
subst 14768 14770 14637 14786 14788
refl 14765
law 14790
subst 14767 14760 14637 14789 14791
+ 1 14762
= 14763 14793
refl 14761
law 14795
subst 14794 55 1 11666 14796
subst 14764 14765 14638 14792 14797
spec 6623 14637 14787
subst 14759 14761 14638 14798 14799
refl 14756
law 14801
subst 14758 14751 14638 14800 14802
+ 1 14753
= 14754 14804
refl 14752
law 14806
subst 14805 6471 51 6567 14807
subst 14755 14756 14639 14803 14808
spec 6620 14638 6626
subst 14750 14752 14639 14809 14810
refl 14701
law 14812
subst 14749 14699 14639 14811 14813
subst 14705 14706 14647 14747 14814
spec 2019 1 2020
spec 2018 14639 14816
subst 14645 14701 14647 14815 14817
subst 14645 14647 14448 14698 14818
* 341 14450
* 2015 14453
= 14821 2016
= 14453 1
* 341 341
* 2015 2015
= 14825 1
+ 341 14637
spec 2391 14637 13673
* 1 341
+ 6618 14829
* 51 2015
* 5 2015
+ 14831 14832
= 14833 1
+ 341 14829
+ 2015 14832
= 14836 2389
= 14832 1
+ 52 14433
+ 11154 864
+ 1 864
= 14840 14841
refl 14839
law 14843
subst 14842 52 1 11215 14844
spec 11222 1 11223
subst 14838 14839 14637 14845 14846
refl 14835
law 14848
subst 14837 14829 14637 14847 14849
+ 1 14832
= 14833 14851
= 14831 1
+ 6471 342
= 14854 1
+ 51 55
+ 51 342
= 14857 341
refl 14856
law 14859
subst 14858 55 1 11666 14860
+ 1 342
= 14854 14862
refl 6619
law 14864
subst 14863 6471 51 6567 14865
subst 14855 14856 341 14861 14866
spec 6620 1 6626
subst 14853 6619 341 14867 14868
refl 14830
law 14870
subst 14852 6618 341 14869 14871
subst 14834 14835 14827 14850 14872
spec 2018 341 14816
subst 14826 14830 14827 14873 14874
subst 14826 14827 14639 14828 14875
* 341 193
* 2015 6
= 14878 2016
refl 14877
law 14880
subst 14879 193 341 13694 14881
* 1 6
= 14453 14883
refl 14450
law 14885
subst 14884 193 341 13694 14886
subst 14823 14877 14824 14882 14887
subst 14823 14824 14639 14876 14888
refl 14820
law 14890
subst 14822 14450 14639 14889 14891
* 1 14453
= 14454 14893
refl 14451
law 14895
subst 14894 193 341 13694 14896
subst 14636 14820 14640 14892 14897
subst 14636 14640 14448 14819 14898
refl 14452
law 14900
subst 14635 14451 14448 14899 14901
subst 14457 14617 14458 14634 14902
subst 14457 14458 14449 14616 14903
subst 14456 14452 14449 14904 14901
+ 51 14637
* 6595 14906
+ 51 2015
+ 51 14641
* 14908 14909
= 14910 1
+ 1 14646
+ 51 14912
+ 14906 14913
+ 5 14648
+ 51 14915
+ 14909 14916
= 14917 1
+ 14637 14913
+ 51 14919
+ 14641 14916
+ 51 14921
= 14922 341
= 14921 1
+ 14433 14913
+ 1 14925
+ 864 14916
+ 5 14927
= 14928 8
= 14927 1
+ 14433 14912
+ 51 14931
+ 864 14915
+ 51 14933
= 14934 341
= 14933 1
spec 14670 14646 14671
subst 14936 14664 14446 14675 14937
refl 14932
law 14939
subst 14935 14931 14446 14938 14940
spec 14506 14912 14513
subst 14930 14932 14474 14941 14942
refl 14926
law 14944
subst 14929 14925 14474 14943 14945
spec 14677 14913 14678
subst 14924 14926 14475 14946 14947
subst 14924 14475 14448 14476 14948
refl 14920
law 14950
subst 14923 14919 14448 14949 14951
+ 14909 1
+ 51 14676
= 14953 14954
spec 2392 14637 2393
spec 14955 14913 14956
subst 14918 14920 14449 14952 14957
* 51 14906
* 341 14906
+ 14959 14960
* 51 14909
* 2015 14909
+ 14962 14963
= 14964 1
+ 14906 14960
+ 14909 14963
= 14967 14953
= 14963 1
+ 1 14442
+ 14906 14970
+ 5 14459
+ 14909 14972
= 14973 1
+ 14637 14970
+ 51 14975
+ 14641 14972
+ 51 14977
= 14978 341
= 14977 1
+ 14433 14970
+ 1 14981
+ 864 14972
+ 5 14983
= 14984 8
spec 14670 14442 14671
refl 14982
law 14987
subst 14985 14981 14646 14986 14988
spec 14677 14970 14678
subst 14980 14982 14912 14989 14990
refl 14976
law 14992
subst 14979 14975 14912 14991 14993
spec 14955 14970 14956
subst 14974 14976 14913 14994 14995
* 1 14906
+ 14959 14997
* 5 14909
+ 14962 14999
= 15000 1
+ 14906 14997
+ 14909 14999
= 15003 14953
= 14999 1
+ 52 14719
+ 11154 14721
= 15007 1
+ 1 14719
+ 5 14721
= 15010 8
refl 15009
law 15012
subst 15011 14719 14442 14728 15013
+ 1 14721
= 15007 15015
refl 15006
law 15017
subst 15016 52 1 11215 15018
subst 15008 15009 14970 15014 15019
spec 11222 14637 11223
subst 15005 15006 14970 15020 15021
refl 15002
law 15023
subst 15004 14997 14970 15022 15024
+ 1 14999
= 15000 15026
= 14962 1
+ 6471 14760
+ 6471 14762
= 15030 1
+ 51 14760
+ 51 14762
= 15033 341
refl 15032
law 15035
subst 15034 14760 14637 14789 15036
= 15030 14793
refl 15029
law 15039
subst 15038 6471 51 6567 15040
subst 15031 15032 14906 15037 15041
spec 6620 14637 6626
subst 15028 15029 14906 15042 15043
refl 14998
law 15045
subst 15027 14959 14906 15044 15046
subst 15001 15002 14971 15025 15047
spec 2018 14906 14816
subst 14969 14998 14971 15048 15049
subst 14969 14971 14913 14996 15050
refl 14966
law 15052
subst 14968 14960 14913 15051 15053
+ 1 14963
= 14964 15055
refl 14961
law 15057
subst 15056 14959 14906 15044 15058
subst 14965 14966 14914 15054 15059
* 14908 1
+ 55 2016
= 15061 15062
spec 2019 341 2020
spec 15063 14906 15064
subst 14911 14961 14914 15060 15065
subst 14911 14914 14449 14958 15066
* 193 1
s 15068
* 6595 15069
* 14908 14439
= 15071 15061
= 14439 1
+ 14637 51
+ 14641 51
= 15075 1
+ 51 14433
+ 1 15077
spec 12546 14433 12548
+ 14433 51
+ 1 15080
+ 864 51
+ 5 15082
= 15083 8
= 14504 14841
spec 15 14433 1909
spec 15085 51 15086
refl 15081
law 15088
subst 15084 15080 15077 15087 15089
spec 14677 51 14678
subst 15076 15081 15078 15090 15091
subst 15076 15078 14906 15079 15092
s 14637
= 1 15075
+ 14637 0
s 15096
+ 14641 0
s 15098
= 15099 193
add0 14637
law 15101
refl 15097
law 15103
subst 15100 15096 14637 15102 15104
addS 14637 0
law 15106
subst 15076 15097 15094 15105 15107
refl 15074
law 15109
subst 15095 15074 15094 15108 15110
= 14439 193
= 14438 1
* 341 1
* 2015 5
= 15115 1
+ 55 14433
+ 342 864
= 15118 14841
refl 15117
law 15120
subst 15119 55 1 11666 15121
spec 2018 1 14816
subst 15116 15117 14637 15122 15123
= 14438 64
refl 15068
law 15126
subst 15125 193 341 13694 15127
subst 15113 15114 14637 15124 15128
refl 15069
law 15130
subst 15112 15068 14637 15129 15131
subst 15073 15094 15074 15111 15132
subst 15073 15074 14906 15093 15133
refl 15070
law 15135
subst 15072 15069 14906 15134 15136
* 1 14439
= 14440 15138
s 193
= 8495 1
+ 341 51
+ 2015 51
= 15143 1
+ 51 6747
+ 51 13646
= 15146 341
refl 15145
law 15148
subst 15147 6747 341 13678 15149
spec 2391 51 13673
subst 15144 15145 6595 15150 15151
s 341
= 1 15143
+ 341 0
s 15155
+ 2015 0
s 15157
= 15158 193
add0 341
law 15160
refl 15156
law 15162
subst 15159 15155 341 15161 15163
addS 341 0
law 15165
subst 15144 15156 15153 15164 15166
refl 15142
law 15168
subst 15154 15142 15153 15167 15169
= 8495 193
refl 15140
law 15172
subst 15171 193 341 13694 15173
subst 15141 15153 15142 15170 15174
subst 15141 15142 6595 15152 15175
* 15140 15069
refl 15177
law 15178
subst 15139 15140 6595 15176 15179
subst 14441 15070 14907 15137 15180
subst 14441 14907 14449 15067 15181
subst 14441 14449 14452 14905 15182
subst 14436 193 5 14437 15183
mp 14429 14430 15184
intro 15185
mp 14426 1909 15186
intro 15187
gen 15188
mp 196 14419 15189
intro 15190
dne 15191
intro 15192
gen 15193
mp 872 14417 15194
intro 15195
spec 198 1 1909
= 0 1
imp 15198 89
imp 808 15199
spec 189 0 1909
spec 15200 1 15201
mp 808 15202 1909
subst 1696 1 0 1909 1916
mp 15198 15203 15204
intro 15205
mp 192 15197 15206
intro 15207
gen 15208
mp 863 15196 15209
intro 15210
= 8 246
imp 15212 89
all 15213
imp 15214 89
imp 15215 847
imp 808 15216
all 15217
imp 15218 851
imp 15219 89
imp 15220 89
imp 808 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 859 15226
all 15227
= 8 0
imp 15229 89
all 15230
imp 15231 89
imp 15232 847
imp 808 15233
all 15234
imp 15235 200
imp 15236 89
imp 15237 89
imp 808 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
ind 859
= 59 168
imp 15245 89
all 15246
imp 15247 89
imp 15232 15248
imp 808 15249
all 15250
imp 102 89
imp 15251 15252
imp 15253 89
imp 15254 89
imp 490 15255
imp 15256 89
spec 15241 193 1909
mp 490 1909 13612
= 341 0
imp 15260 89
all 15261
imp 15262 89
spec 181 0 1909
imp 108 808
imp 804 15265
all 15266
spec 125 51 1909
spec 15267 1 15268
spec 15266 0 15269
mp 808 15270 1909
mp 15232 15271 1909
mp 15263 15264 15272
intro 15273
dne 15274
intro 15275
intro 15276
gen 15277
mp 15251 1909 15278
mp 102 15279 10455
intro 15280
mp 15254 15259 15281
intro 15282
mp 15257 15258 15283
intro 15284
mp 15243 15244 15285
= 8 223
imp 15287 89
all 15288
imp 15289 89
imp 15290 847
imp 808 15291
all 15292
imp 1064 89
imp 15293 15294
imp 15295 89
imp 15296 89
imp 808 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
* 5 168
= 341 15303
imp 15304 89
all 15305
imp 15306 89
* 17 246
= 59 15308
imp 15309 89
all 15310
imp 15311 89
imp 15215 15312
imp 808 15313
all 15314
= 113 15303
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15315 15320
imp 15321 89
imp 15322 89
imp 15307 15323
imp 15324 89
spec 15300 14883 1909
= 341 168
imp 15327 89
all 15328
imp 15329 89
spec 815 1 1909
spec 814 6 15331
mp 808 15332 1909
spec 490 5 1909
mp 15330 15333 15334
mp 15307 1909 15335
= 1 168
imp 15337 89
= 70 112
imp 15339 89
all 15340
imp 15341 89
= 70 148
imp 15343 89
all 15344
imp 15345 89
imp 15342 15346
spec 828 1 1909
spec 827 5 15348
spec 15347 168 15349
imp 888 936
imp 808 15351
spec 15352 1 1909
mp 808 15353 1909
spec 830 17 12930
spec 209 168 12928
mp 15215 15356 1909
mp 15338 15357 1909
mp 263 15355 15358
mp 843 15354 15359
mp 847 15350 15360
mp 15312 1909 15361
intro 15362
= 64 15303
spec 15310 5 1909
= 2024 15308
subst 1696 1 168 1909 1916
* 1 246
= 251 15368
spec 66 168 1909
spec 15369 5 15370
subst 15366 168 1 15367 15371
mp 15364 15365 15372
intro 15373
mp 15312 1909 15374
intro 15375
mp 15338 15363 15376
intro 15377
dne 15378
intro 15379
intro 15380
gen 15381
mp 15315 1909 15382
= 8 15303
imp 15384 89
all 15385
imp 15386 89
spec 9532 1 9533
spec 10633 14883 15388
mp 121 15389 1909
spec 838 1 1909
spec 837 6 15391
mp 15330 15392 15334
mp 15387 15390 15393
mp 15319 15383 15394
intro 15395
mp 15322 15336 15396
intro 15397
mp 15325 15326 15398
intro 15399
intro 15400
mp 121 1909 1909
intro 15402
intro 15403
mp 852 1909 15404
intro 15405
dne 15406
mp 121 15401 15407
intro 15408
mp 850 1909 1909
intro 15410
intro 15411
mp 852 1909 15412
intro 15413
dne 15414
mp 850 15409 15415
intro 15416
mp 853 1909 1909
intro 15418
intro 15419
mp 855 1909 15420
intro 15421
dne 15422
mp 853 15417 15423
intro 15424
mp 855 1909 9704
intro 15426
dne 15427
mp 808 15425 15428
intro 15429
mp 856 15430 1909
mp 15302 1909 15431
intro 15432
gen 15433
mp 858 1909 15434
intro 15435
dne 15436
intro 15437
gen 15438
mp 15228 15286 15439
gen 15440
mp 861 15211 15441
intro 15442
+ 4085 1
= 15444 69
imp 15445 89
all 15446
imp 15447 89
= 25 4085
imp 15449 89
all 15450
imp 15451 89
= 113 4080
imp 15453 89
all 15454
imp 15455 89
+ 4080 1
= 15457 5
imp 15458 89
all 15459
imp 15460 89
imp 15461 121
imp 15456 15462
spec 10634 11154 10635
spec 15463 59 15464
= 5 11154
imp 10182 121
spec 110 5 1909
spec 15467 11154 15468
= 1 4085
refl 11154
law 15471
subst 15470 11154 5 11179 15472
mp 15466 15469 15473
mp 15452 15465 15474
= 15457 148
imp 15476 89
all 15477
imp 15478 89
imp 808 15479
imp 12737 15480
= 147 1954
imp 15482 89
all 15483
imp 15484 89
imp 108 15485
imp 10683 15486
all 15487
= 2349 112
imp 15489 89
all 15490
imp 15491 89
+ 4704 1
= 15493 148
imp 15494 89
all 15495
imp 15496 89
imp 108 15497
imp 15492 15498
all 15499
all 15500
spec 157 5 1909
spec 15501 5 15502
spec 15488 51 15503
spec 15481 1 15504
mp 9739 15505 9741
mp 808 15506 1909
mp 15448 15475 15507
intro 15508
gen 15509
gen 15510
mp 839 15443 15511
intro 15512
+ 3087 1
= 15514 13646
imp 15515 89
all 15516
imp 15517 89
= 3102 18
imp 15519 89
all 15520
imp 15521 89
imp 15522 10631
all 15523
spec 166 5 1909
spec 15524 1 15525
spec 164 51 15526
= 169 13646
imp 15528 89
all 15529
imp 15530 89
= 15514 168
imp 15532 89
all 15533
imp 15534 89
+ 3089 1
= 15536 246
imp 15537 89
all 15538
imp 15539 89
= 15536 5
imp 15541 89
all 15542
imp 15543 89
imp 9804 15544
imp 15540 15545
+ 1908 1
= 15547 17
imp 15548 89
all 15549
imp 15550 89
= 15547 5
imp 15552 89
all 15553
imp 15554 89
imp 108 15555
imp 15551 15556
all 15557
spec 125 13646 1909
spec 15558 6 15559
spec 15546 6747 15560
= 13646 6
imp 13649 15544
spec 110 13646 1909
spec 15563 6 15564
refl 6
law 15566
subst 15337 6 2015 13666 15567
subst 13649 2015 6 15568 13647
mp 15562 15565 15569
mp 15535 15561 15570
= 7 13646
imp 15572 89
all 15573
imp 15574 89
= 419 168
imp 15576 89
all 15577
imp 15578 89
imp 186 9804
imp 15579 15580
spec 9813 193 9814
spec 15581 6747 15582
mp 173 15583 1909
= 193 6747
imp 13676 186
spec 110 193 1909
spec 15586 6747 15587
subst 13679 6747 341 13678 13692
subst 13676 341 6747 15589 13694
mp 15585 15588 15590
mp 15575 15584 15591
mp 15531 15571 15592
mp 15518 15527 15593
intro 15594
gen 15595
gen 15596
mp 832 15513 15597
intro 15598
= 1955 873
imp 15600 89
all 15601
imp 15602 89
* 112 64
= 15604 69
spec 15601 64 1909
* 127 1682
= 15607 1
* 817 5
* 1954 17
= 15610 2024
refl 15609
law 15612
subst 15611 817 17 1909 15613
= 1 15610
spec 12426 1 12427
spec 11973 5 15616
subst 15615 15609 15604 15617 15613
subst 15608 15609 69 15614 15618
mp 15605 15606 15619
intro 15620
mp 15603 1909 15621
intro 15622
gen 15623
mp 820 1909 15624
intro 15625
dne 15626
intro 15627
gen 15628
gen 15629
gen 15630
mp 829 15599 15631
intro 15632
+ 6471 1
= 15634 69
imp 15635 89
all 15636
imp 15637 89
= 341 6471
imp 15639 89
all 15640
imp 15641 89
= 15634 5
imp 15643 89
all 15644
imp 15645 89
imp 15646 808
imp 15642 15647
spec 15267 6471 15268
spec 15648 59 15649
= 51 6471
= 51 1
imp 15652 808
spec 110 51 1909
spec 15653 6471 15654
= 1 6471
refl 6471
law 15657
subst 15656 6471 51 6567 15658
mp 15651 15655 15659
mp 15642 15650 15660
= 15634 148
imp 15662 89
all 15663
imp 15664 89
imp 808 15665
imp 998 15666
= 10698 1954
imp 15668 89
all 15669
imp 15670 89
imp 108 15671
imp 884 15672
all 15673
spec 10713 5 10714
spec 15674 51 15675
spec 15667 1 15676
mp 804 15677 1909
mp 808 15678 1909
mp 15638 15661 15679
intro 15680
intro 15681
gen 15682
gen 15683
mp 816 15633 15684
intro 15685
spec 798 1 1909
mp 724 1909 1909
intro 15688
intro 15689
mp 797 15687 15690
intro 15691
dne 15692
gen 15693
mp 800 15686 15694
intro 15695
= 224 1236
imp 15697 89
all 15698
imp 15699 89
+ 1241 127
= 17 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15700 15706
imp 15707 89
imp 15708 89
imp 1230 15709
imp 15710 89
imp 15711 89
imp 373 15712
imp 15713 89
imp 15714 89
imp 356 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 3809 104
imp 15723 15724
all 15725
all 15726
imp 15727 89
imp 795 15728
imp 15729 89
imp 798 15730
all 15731
imp 446 104
imp 3928 15733
all 15734
all 15735
= 224 360
imp 15737 89
all 15738
imp 15739 89
+ 365 127
= 17 15741
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 15740 15746
imp 15747 89
imp 15748 89
imp 456 15749
imp 15750 89
imp 15751 89
imp 373 15752
imp 15753 89
imp 15754 89
imp 356 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 483 104
imp 15763 15764
all 15765
all 15766
imp 15767 89
imp 15736 15768
imp 15769 89
ind 798
spec 447 1 1909
mp 446 15772 1909
subst 1696 1 0 15773 1916
subst 10182 0 1 15774 4070
intro 15775
intro 15776
gen 15777
gen 15778
mp 15736 1909 15779
spec 485 5 1909
mp 15763 15781 1909
subst 10182 51 1 4079 15782
intro 15783
intro 15784
gen 15785
gen 15786
mp 15767 15780 15787
intro 15788
mp 15770 15771 15789
mp 795 1909 1909
intro 15791
intro 15792
mp 797 1909 15793
intro 15794
dne 15795
mp 795 1909 15796
= 112 8
imp 15798 89
imp 3366 15799
imp 15800 89
imp 15801 89
imp 2651 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 2728 640
imp 15810 89
imp 15811 89
imp 6055 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 1464 15820
spec 653 17 1909
spec 15821 5 15822
mp 15723 15823 1909
= 112 17
= 127 8
imp 15826 89
imp 2884 15827
imp 15828 89
imp 15829 89
imp 2845 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
= 1370 4808
imp 15838 89
all 15839
imp 15840 89
+ 4813 225
= 17 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15841 15847
imp 15848 89
imp 15849 89
imp 4805 15850
imp 15851 89
imp 15852 89
imp 373 15853
imp 15854 89
imp 15855 89
imp 356 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
= 375 3565
imp 15865 89
all 15866
imp 15867 89
imp 15868 414
all 15869
all 15870
all 15871
* 2575 5
s 15873
= 224 15874
imp 15875 89
all 15876
imp 15877 89
* 1 15874
+ 15879 127
= 17 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15878 15885
imp 15886 89
imp 15887 89
imp 15872 15888
imp 15889 89
imp 15890 89
imp 373 15891
imp 15892 89
imp 15893 89
imp 356 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 8114 414
all 15903
all 15904
all 15905
* 4797 5
s 15907
= 419 15908
imp 15909 89
all 15910
imp 15911 89
* 1 15908
+ 15913 112
= 17 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15912 15919
imp 15920 89
imp 15921 89
imp 15906 15922
imp 15923 89
imp 15924 89
imp 373 15925
imp 15926 89
imp 15927 89
imp 356 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 640
imp 15937 89
imp 15938 89
imp 15902 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 4894 15947
spec 653 127 1909
spec 15948 17 15949
mp 15864 15950 1909
= 127 112
= 225 127
= 1274 1
subst 10485 127 8 1909 10487
= 1988 18
= 2108 2817
imp 15957 89
all 15958
imp 15959 89
+ 2822 567
= 17 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15960 15966
imp 15967 89
imp 15968 89
imp 2815 15969
imp 15970 89
imp 15971 89
imp 373 15972
imp 15973 89
imp 15974 89
imp 356 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
= 2147 15874
imp 15984 89
all 15985
imp 15986 89
+ 15879 515
= 17 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15987 15993
imp 15994 89
imp 15995 89
imp 15872 15996
imp 15997 89
imp 15998 89
imp 373 15999
imp 16000 89
imp 16001 89
imp 356 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
= 419 15874
imp 16011 89
all 16012
imp 16013 89
+ 15879 112
= 17 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 16014 16020
imp 16021 89
imp 16022 89
imp 15872 16023
imp 16024 89
imp 16025 89
imp 373 16026
imp 16027 89
imp 16028 89
imp 356 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 1681
imp 16010 16038
= 375 5822
imp 16040 89
all 16041
imp 16042 89
imp 16043 414
all 16044
all 16045
all 16046
* 2690 5
s 16048
= 224 16049
imp 16050 89
all 16051
imp 16052 89
* 1 16049
+ 16054 127
= 17 16055
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
imp 16053 16060
imp 16061 89
imp 16062 89
imp 16047 16063
imp 16064 89
imp 16065 89
imp 373 16066
imp 16067 89
imp 16068 89
imp 356 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
= 419 16049
imp 16078 89
all 16079
imp 16080 89
+ 16054 112
= 17 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16081 16087
imp 16088 89
imp 16089 89
imp 16047 16090
imp 16091 89
imp 16092 89
imp 373 16093
imp 16094 89
imp 16095 89
imp 356 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 104
imp 16077 16105
all 16106
all 16107
= 375 8232
imp 16109 89
all 16110
imp 16111 89
imp 16112 414
all 16113
all 16114
all 16115
* 4340 5
s 16117
= 224 16118
imp 16119 89
all 16120
imp 16121 89
* 1 16118
+ 16123 127
= 17 16124
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 16122 16129
imp 16130 89
imp 16131 89
imp 16116 16132
imp 16133 89
imp 16134 89
imp 373 16135
imp 16136 89
imp 16137 89
imp 356 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
= 419 16118
imp 16147 89
all 16148
imp 16149 89
+ 16123 112
= 17 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16150 16156
imp 16157 89
imp 16158 89
imp 16116 16159
imp 16160 89
imp 16161 89
imp 373 16162
imp 16163 89
imp 16164 89
imp 356 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 104
imp 16146 16174
all 16175
all 16176
imp 16177 89
imp 16108 16178
mp 16108 1909 1909
intro 16180
intro 16181
mp 16179 1909 16182
intro 16183
dne 16184
spec 16107 112 16185
spec 16039 5 16186
mp 15983 16187 1909
mp 2845 16188 1909
refl 112
law 16190
subst 12884 112 5 16189 16191
= 25 18
= 1370 2856
imp 16194 89
all 16195
imp 16196 89
+ 2861 225
= 17 16198
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
imp 16197 16203
imp 16204 89
imp 16205 89
imp 2854 16206
imp 16207 89
imp 16208 89
imp 373 16209
imp 16210 89
imp 16211 89
imp 356 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
= 2108 15908
imp 16221 89
all 16222
imp 16223 89
+ 15913 567
= 17 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 16232 89
imp 15906 16233
imp 16234 89
imp 16235 89
imp 373 16236
imp 16237 89
imp 16238 89
imp 356 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 15936 8465
imp 16247 16248
mp 16177 1909 1909
intro 16250
intro 16251
mp 16179 1909 16252
intro 16253
dne 16254
spec 16176 17 16255
spec 16249 1 16256
mp 16220 16257 1909
mp 2884 16258 1909
subst 8512 17 1 16259 8514
refl 8
law 16261
subst 16193 1 17 16260 16262
subst 15956 5 112 16192 16263
subst 15954 8 127 15955 16264
subst 8588 4158 127 16265 1909
intro 16266
mp 15826 1909 1909
intro 16268
intro 16269
mp 15828 1909 16270
intro 16271
dne 16272
mp 15826 16267 16273
intro 16274
mp 2884 1909 1909
intro 16276
intro 16277
mp 15828 1909 16278
intro 16279
dne 16280
mp 2884 16275 16281
intro 16282
mp 15829 1909 1909
intro 16284
intro 16285
mp 15831 1909 16286
intro 16287
dne 16288
mp 15829 16283 16289
intro 16290
mp 2845 1909 1909
intro 16292
intro 16293
mp 15831 1909 16294
intro 16295
dne 16296
mp 2845 16291 16297
intro 16298
mp 15832 16299 1909
mp 15953 1909 16300
intro 16301
gen 16302
mp 15834 1909 16303
intro 16304
dne 16305
mp 15952 1909 16306
intro 16307
gen 16308
mp 15837 15951 16309
intro 16310
dne 16311
intro 16312
mp 15798 1909 1909
intro 16314
intro 16315
mp 15800 1909 16316
intro 16317
dne 16318
mp 15798 16313 16319
intro 16320
mp 3366 1909 1909
intro 16322
intro 16323
mp 15800 1909 16324
intro 16325
dne 16326
mp 3366 16321 16327
intro 16328
mp 15801 1909 1909
intro 16330
intro 16331
mp 15803 1909 16332
intro 16333
dne 16334
mp 15801 16329 16335
intro 16336
mp 2651 1909 1909
intro 16338
intro 16339
mp 15803 1909 16340
intro 16341
dne 16342
mp 2651 16337 16343
intro 16344
mp 15804 16345 1909
mp 15825 1909 16346
intro 16347
gen 16348
mp 15806 1909 16349
intro 16350
dne 16351
mp 37 1909 16352
intro 16353
gen 16354
mp 15809 15824 16355
intro 16356
dne 16357
intro 16358
intro 16359
gen 16360
gen 16361
mp 15727 15797 16362
intro 16363
intro 16364
gen 16365
mp 15732 15790 16366
mp 799 15696 16367
intro 16368
imp 15809 89
imp 2728 15827
imp 16371 89
imp 16372 89
imp 6055 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
= 225 8
imp 16382 89
imp 2884 16383
imp 16384 89
imp 16385 89
imp 2845 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
* 608 112
s 16395
= 7 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 5
= 127 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
imp 16409 89
all 16410
imp 1173 89
all 16412
imp 16413 89
= 567 285
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 283 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
all 16424
spec 513 17 1909
spec 16425 5 16426
spec 16414 223 16427
= 567 8
imp 16429 89
imp 15936 16430
imp 16431 89
imp 16432 89
imp 15902 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
= 225 25
imp 16442 89
imp 2884 16443
imp 16444 89
imp 16445 89
imp 4925 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
spec 16439 5 1909
spec 16449 1 1909
= 225 349
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 347 16458
imp 16459 89
= 225 366
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 364 16465
imp 16466 89
= 655 314
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 312 16472
imp 16473 89
= 655 387
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 385 16479
imp 16480 89
= 655 405
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 403 16486
imp 16487 89
imp 16481 16488
imp 16474 16489
imp 2617 16490
all 16491
all 16492
all 16493
= 225 6930
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 6929 16499
imp 16500 89
imp 16501 89
imp 16494 16502
imp 16503 89
imp 16504 89
imp 16467 16505
imp 16506 89
imp 16507 89
imp 16460 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
spec 6053 112 1909
s 3131
= 341 16515
imp 16516 89
all 16517
imp 16518 89
* 1 16515
+ 16520 0
= 127 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 16519 16526
imp 16527 89
= 358 3069
imp 16529 89
all 16530
imp 16531 89
* 1 3069
+ 16533 51
= 127 16534
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
imp 16532 16539
imp 16540 89
= 169 9577
imp 16542 89
all 16543
imp 16544 89
+ 9582 17
= 515 16546
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16545 16551
imp 16552 89
* 374 567
s 16554
= 7 16555
imp 16556 89
all 16557
imp 16558 89
* 1 16555
+ 16560 5
= 515 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16559 16566
imp 16567 89
* 397 567
s 16569
= 396 16570
imp 16571 89
all 16572
imp 16573 89
* 1 16570
+ 16575 18
= 515 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16574 16581
imp 16582 89
imp 16568 16583
imp 16553 16584
imp 562 16585
all 16586
all 16587
all 16588
* 568 112
s 16590
= 169 16591
imp 16592 89
all 16593
imp 16594 89
* 1 16591
+ 16596 17
= 127 16597
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 16595 16602
imp 16603 89
imp 16604 89
imp 16589 16605
imp 16606 89
imp 16607 89
imp 16541 16608
imp 16609 89
imp 16610 89
imp 16528 16611
imp 16612 89
spec 16511 17 1909
mp 16528 1909 1909
mp 16541 1909 1909
= 6806 4797
imp 16617 89
all 16618
imp 16619 89
= 419 10068
imp 16621 89
all 16622
imp 16623 89
+ 10073 112
= 655 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16624 16630
imp 16631 89
* 526 515
s 16633
= 7 16634
imp 16635 89
all 16636
imp 16637 89
* 1 16634
+ 16639 5
= 655 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16638 16645
imp 16646 89
* 527 515
s 16648
= 7405 16649
imp 16650 89
all 16651
imp 16652 89
* 1 16649
+ 16654 135
= 655 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16653 16660
imp 16661 89
imp 16647 16662
imp 16632 16663
imp 16620 16664
= 6817 4340
imp 16666 89
all 16667
imp 16668 89
= 169 13739
imp 16670 89
all 16671
imp 16672 89
* 1 13739
+ 16674 17
= 558 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
* 734 655
s 16683
= 7 16684
imp 16685 89
all 16686
imp 16687 89
* 1 16684
+ 16689 5
= 558 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 16688 16695
imp 16696 89
* 1234 655
s 16698
= 396 16699
imp 16700 89
all 16701
imp 16702 89
* 1 16699
+ 16704 18
= 558 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
imp 16697 16712
imp 16682 16713
imp 16669 16714
all 16715
* 374 558
s 16717
= 7 16718
imp 16719 89
all 16720
imp 16721 89
* 1 16718
+ 16723 5
= 1697 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16722 16729
imp 16730 89
* 397 558
s 16732
= 396 16733
imp 16734 89
all 16735
imp 16736 89
* 1 16733
+ 16738 18
= 1697 16739
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 16737 16744
imp 16745 89
imp 16731 16746
imp 10834 16747
imp 4389 16748
all 16749
all 16750
spec 16751 17 1909
spec 16716 5 16752
spec 16665 1 16753
= 7538 1425
imp 16755 89
all 16756
imp 16757 89
= 6806 1697
imp 16759 89
all 16760
imp 16761 89
+ 1697 1
= 16763 5
imp 16764 89
all 16765
imp 16766 89
imp 16767 6814
imp 16762 16768
spec 6828 655 6830
spec 16769 1222 16770
mp 562 16771 1909
= 8788 1425
imp 16773 89
all 16774
imp 16775 89
= 7538 599
imp 16777 89
all 16778
imp 16779 89
= 16763 2575
imp 16781 89
all 16782
imp 16783 89
= 8676 5
imp 16785 89
all 16786
imp 16787 89
imp 16788 16767
imp 16784 16789
+ 1473 1
= 16791 17
imp 16792 89
all 16793
imp 16794 89
= 16791 5
imp 16796 89
all 16797
imp 16798 89
imp 108 16799
imp 16795 16800
all 16801
spec 125 655 1909
spec 16802 725 16803
spec 16790 1222 16804
spec 102 655 1909
mp 16780 16805 16806
= 8788 599
imp 16808 89
all 16809
imp 16810 89
imp 16788 16788
imp 8708 16812
= 8681 17
imp 16814 89
all 16815
imp 16816 89
imp 108 8716
imp 16817 16818
all 16819
spec 125 725 1909
spec 16820 725 16821
spec 16813 1222 16822
spec 92 725 1909
mp 16811 16823 16824
spec 102 725 1909
mp 16776 16825 16826
mp 16776 16807 16827
mp 16758 16772 16828
mp 1429 16754 16829
mp 16553 16830 1909
mp 16568 16831 1909
intro 16832
intro 16833
intro 16834
gen 16835
gen 16836
gen 16837
mp 16589 1909 16838
mp 16604 16839 1909
intro 16840
mp 16607 16616 16841
intro 16842
mp 16610 16615 16843
intro 16844
mp 16613 16614 16845
intro 16846
mp 16513 16514 16847
intro 16848
mp 6055 1909 16849
imp 2579 16490
all 16851
all 16852
all 16853
= 169 2585
imp 16855 89
all 16856
imp 16857 89
+ 2590 17
= 225 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16858 16864
imp 16865 89
imp 16866 89
imp 16854 16867
imp 16868 89
imp 16869 89
imp 16467 16870
imp 16871 89
imp 16872 89
imp 16460 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
spec 2726 112 1909
imp 603 16585
all 16880
all 16881
all 16882
imp 16883 16410
imp 16884 89
imp 16885 89
imp 16541 16886
imp 16887 89
imp 16888 89
imp 16528 16889
imp 16890 89
spec 16876 17 1909
= 6806 2575
imp 16893 89
all 16894
imp 16895 89
imp 16788 6814
imp 16896 16897
spec 6828 725 6830
spec 16898 1222 16899
mp 603 16900 1909
mp 16776 16901 16826
mp 1429 16754 16902
mp 16553 16903 1909
mp 16568 16904 1909
intro 16905
intro 16906
intro 16907
gen 16908
gen 16909
gen 16910
mp 16883 1909 16911
mp 16409 16912 1909
intro 16913
mp 16885 16616 16914
intro 16915
mp 16888 16615 16916
intro 16917
mp 16891 16892 16918
intro 16919
mp 16878 16879 16920
intro 16921
mp 2728 1909 16922
* 1434 112
s 16924
= 396 16925
imp 16926 89
all 16927
imp 16928 89
* 1 16925
+ 16930 18
= 127 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16929 16936
imp 16937 89
= 1370 16925
imp 16939 89
all 16940
imp 16941 89
+ 16930 225
= 127 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16942 16948
imp 16949 89
* 4806 127
s 16951
= 2108 16952
imp 16953 89
all 16954
imp 16955 89
* 1 16952
+ 16957 567
= 225 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
= 7 16952
imp 16966 89
all 16967
imp 16968 89
+ 16957 5
= 225 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16969 16975
imp 16976 89
= 225 1
imp 16977 16978
imp 16965 16979
* 4352 225
s 16981
= 169 16982
imp 16983 89
all 16984
imp 16985 89
* 1 16982
+ 16987 17
= 567 16988
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 16986 16993
imp 16994 89
= 7 16982
imp 16996 89
all 16997
imp 16998 89
+ 16987 5
= 567 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16999 17005
imp 17006 89
imp 17007 104
imp 16995 17008
all 17009
imp 9849 104
imp 16553 17011
all 17012
all 17013
= 655 326
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 325 17019
imp 17020 89
imp 17021 104
imp 16474 17022
all 17023
all 17024
all 17025
spec 339 112 1909
spec 17026 17 17027
spec 17014 734 17028
spec 17010 127 17029
spec 16980 8 17030
mp 16950 17031 1909
+ 608 1
= 17033 608
imp 17034 89
all 17035
imp 17036 89
+ 517 1
= 17038 517
imp 17039 89
all 17040
imp 17041 89
* 516 127
s 17043
= 419 17044
imp 17045 89
all 17046
imp 17047 89
* 1 17044
+ 17049 112
= 225 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17048 17055
imp 17056 89
* 517 127
s 17058
= 7 17059
imp 17060 89
all 17061
imp 17062 89
* 1 17059
+ 17064 5
= 225 17065
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
imp 17063 17070
imp 17071 89
= 7405 16952
imp 17073 89
all 17074
imp 17075 89
+ 16957 135
= 225 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17076 17082
imp 17083 89
imp 17072 17084
imp 17057 17085
imp 17042 17086
+ 1222 1
= 17088 1222
imp 17089 89
all 17090
imp 17091 89
* 725 225
s 17093
= 169 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 17
= 567 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
* 1222 225
s 17108
= 7 17109
imp 17110 89
all 17111
imp 17112 89
* 1 17109
+ 17114 5
= 567 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17113 17120
imp 17121 89
= 396 16982
imp 17123 89
all 17124
imp 17125 89
+ 16987 18
= 567 17127
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
imp 17126 17132
imp 17133 89
imp 17122 17134
imp 17107 17135
imp 17092 17136
all 17137
imp 1429 16585
all 17139
all 17140
spec 17141 225 1909
spec 17138 5 17142
spec 17087 1 17143
spec 92 734 1909
mp 17037 17144 17145
mp 16604 17146 1909
mp 16409 17147 1909
mp 16938 17032 17148
mp 15826 16923 17149
intro 17150
mp 16372 16850 17151
intro 17152
mp 16375 16453 17153
intro 17154
mp 16451 16452 17155
intro 17156
mp 16441 1909 17157
intro 17158
gen 17159
mp 16411 16428 17160
intro 17161
dne 17162
mp 16394 1909 17163
intro 17164
gen 17165
mp 7165 7179 17166
intro 17167
dne 17168
intro 17169
mp 542 1909 1909
intro 17171
intro 17172
mp 544 1909 17173
intro 17174
dne 17175
mp 542 17170 17176
intro 17177
mp 525 1909 1909
intro 17179
intro 17180
mp 544 1909 17181
intro 17182
dne 17183
mp 525 17178 17184
intro 17185
mp 545 1909 1909
intro 17187
intro 17188
mp 547 1909 17189
intro 17190
dne 17191
mp 545 17186 17192
intro 17193
mp 547 1909 9021
intro 17195
dne 17196
mp 373 17194 17197
intro 17198
mp 548 1909 1909
intro 17200
intro 17201
mp 550 1909 17202
intro 17203
dne 17204
mp 548 17199 17205
intro 17206
mp 550 1909 9037
intro 17208
dne 17209
mp 356 17207 17210
intro 17211
mp 551 17212 1909
mp 16381 1909 17213
intro 17214
gen 17215
mp 553 1909 17216
intro 17217
dne 17218
mp 16370 1909 17219
intro 17220
gen 17221
mp 556 1909 17222
intro 17223
dne 17224
intro 17225
gen 17226
gen 17227
mp 654 16369 17228
intro 17229
imp 301 89
all 17231
+ 975 5
= 17233 17
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 325 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
* 193 5
spec 502 17244 1909
spec 17243 17 17245
imp 333 89
all 17247
imp 17248 89
spec 17247 1 1909
= 17233 225
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 325 17255
imp 17256 89
imp 17257 333
* 901 1
+ 17259 5
= 17260 567
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 9392 17265
imp 17266 89
imp 17267 9779
all 17268
= 294 515
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 283 17274
imp 17275 89
= 515 285
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 283 17281
imp 17282 89
imp 17276 17283
all 17284
all 17285
spec 507 112 1909
spec 17286 17 17287
spec 17269 5 17288
spec 17258 1 17289
mp 301 17290 1909
mp 292 17250 17291
intro 17292
mp 17249 1909 17293
intro 17294
gen 17295
mp 17232 17246 17296
intro 17297
dne 17298
gen 17299
gen 17300
gen 17301
mp 514 17230 17302
intro 17303
mp 283 1909 1909
intro 17305
intro 17306
mp 300 1909 17307
intro 17308
dne 17309
mp 283 1909 17310
mp 298 1909 1909
intro 17312
intro 17313
mp 300 1909 17314
intro 17315
dne 17316
spec 316 1 1909
+ 10568 17
= 17319 42
= 975 313
spec 66 279 1909
spec 17321 1 17322
refl 294
law 17324
subst 17320 293 284 17323 17325
= 1 17319
subst 17327 294 127 1909 17325
subst 16978 294 285 17326 17328
mp 286 17318 17329
intro 17330
mp 318 1909 17331
intro 17332
gen 17333
mp 297 17317 17334
intro 17335
dne 17336
mp 289 17311 17337
intro 17338
intro 17339
gen 17340
gen 17341
gen 17342
gen 17343
mp 508 17304 17344
intro 17345
= 264 168
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 263 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 501 17356
all 17357
= 7 168
imp 17359 89
all 17360
imp 17361 89
+ 14420 5
= 17363 0
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 17362 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
ind 501
+ 58 0
= 17375 0
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 490 17380
imp 17381 89
spec 17371 0 1909
* 193 0
+ 17384 0
= 17385 0
spec 17377 0 1909
* 6 0
+ 17388 0
= 17389 1
mul0 193
law 17391
add0 17384
law 17393
subst 17390 17384 0 17392 17394
mp 17386 17387 17395
intro 17396
mp 17379 15259 17397
intro 17398
mp 17382 17383 17399
intro 17400
mp 17373 17374 17401
+ 234 5
= 17403 246
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 12715 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
mp 495 1909 1909
intro 17414
intro 17415
mp 497 1909 17416
intro 17417
dne 17418
+ 13822 5
= 17420 223
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 12806 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
= 6 246
imp 17431 89
+ 6829 1
= 17433 223
imp 17434 89
all 17435
imp 17436 89
+ 234 168
= 17438 246
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
imp 17437 17443
imp 17444 89
spec 17428 6 1909
imp 13645 89
= 375 5
imp 17448 89
all 17449
imp 17450 89
imp 17447 17451
imp 9804 17452
spec 210 6 1909
spec 17453 246 17454
mp 9747 17455 1909
mp 17432 17456 1909
mp 17437 1909 17457
+ 251 6
= 17459 168
spec 17440 1 1909
+ 231 168
= 17462 1
s 264
+ 231 17
s 17465
= 17466 193
refl 17464
law 17468
subst 17467 264 17 1909 17469
addS 251 5
law 17471
subst 17463 17464 168 17470 17472
mp 17460 17461 17473
intro 17474
mp 17442 17458 17475
intro 17476
mp 17445 17446 17477
intro 17478
mp 17430 1909 17479
intro 17480
+ 234 0
= 17482 246
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 10687 17487
imp 17488 89
spec 17428 0 1909
spec 490 112 1909
mp 10687 1909 17491
* 246 193
+ 17493 0
= 17494 168
spec 17484 193 1909
* 223 6
+ 17497 0
= 17498 1
+ 251 246
+ 231 223
= 17501 1
+ 64 1
+ 64 168
= 17503 17504
= 1 223
subst 15337 6 246 1909 15567
refl 246
law 17508
subst 17506 246 6 17507 17509
+ 58 6
refl 17511
law 17512
subst 17505 6 246 17510 17513
subst 17502 17459 168 17473 17514
mulS 246 1
law 17516
add0 17493
law 17518
subst 17499 17493 17500 17517 17519
subst 17499 17500 168 17515 17520
mp 17495 17496 17521
intro 17522
mp 17486 17492 17523
intro 17524
mp 17489 17490 17525
intro 17526
mp 17430 1909 17527
intro 17528
mp 17432 17481 17529
intro 17530
dne 17531
mp 17430 1909 17532
intro 17533
gen 17534
mp 494 17419 17535
intro 17536
dne 17537
intro 17538
mp 263 1909 1909
intro 17540
intro 17541
mp 497 1909 17542
intro 17543
dne 17544
mp 263 17539 17545
mp 17413 1909 17546
intro 17547
gen 17548
mp 500 1909 17549
intro 17550
dne 17551
intro 17552
gen 17553
mp 17358 17402 17554
gen 17555
mp 503 17346 17556
intro 17557
imp 97 490
spec 175 0 1909
spec 17559 1 17560
mp 97 17561 12697
gen 17562
mp 491 17558 17563
intro 17564
= 5 51
= 17 51
= 224 3063
imp 17568 89
all 17569
imp 17570 89
+ 7301 127
= 112 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 17571 17577
imp 17578 89
imp 7865 8465
imp 17579 17580
= 169 3069
imp 17582 89
all 17583
imp 17584 89
+ 16533 17
= 127 17586
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 17585 17591
imp 17592 89
= 7 3069
imp 17594 89
all 17595
imp 17596 89
+ 16533 5
= 127 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17597 17603
imp 17604 89
imp 17605 104
imp 17593 17606
all 17607
= 567 326
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 325 17613
imp 17614 89
imp 17615 104
imp 7722 17616
all 17617
all 17618
all 17619
spec 339 5 1909
spec 17620 1 17621
spec 337 51 17622
spec 17608 17 17623
spec 17581 51 17624
mp 468 17625 1909
mp 373 17626 1909
intro 17627
mp 468 1909 1909
intro 17629
intro 17630
mp 470 1909 17631
intro 17632
dne 17633
mp 468 17628 17634
intro 17635
mp 456 1909 1909
intro 17637
intro 17638
mp 470 1909 17639
intro 17640
dne 17641
mp 456 17636 17642
intro 17643
mp 471 1909 1909
intro 17645
intro 17646
mp 473 1909 17647
intro 17648
dne 17649
mp 471 17644 17650
intro 17651
mp 473 1909 9021
intro 17653
dne 17654
mp 373 17652 17655
intro 17656
mp 474 1909 1909
intro 17658
intro 17659
mp 476 1909 17660
intro 17661
dne 17662
mp 474 17657 17663
intro 17664
mp 476 1909 9037
intro 17666
dne 17667
mp 356 17665 17668
intro 17669
mp 477 17670 1909
mp 17567 1909 17671
intro 17672
gen 17673
mp 479 1909 17674
intro 17675
dne 17676
mp 17566 1909 17677
intro 17678
gen 17679
mp 482 1909 17680
intro 17681
dne 17682
intro 17683
gen 17684
mp 486 17565 17685
intro 17686
= 5 0
= 17 0
= 224 7283
imp 17690 89
all 17691
imp 17692 89
+ 7288 127
= 112 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17693 17699
imp 17700 89
imp 7811 8465
imp 17701 17702
= 169 16515
imp 17704 89
all 17705
imp 17706 89
+ 16520 17
= 127 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17707 17713
imp 17714 89
= 7 16515
imp 17716 89
all 17717
imp 17718 89
+ 16520 5
= 127 17720
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 17719 17725
imp 17726 89
imp 17727 104
imp 17715 17728
all 17729
spec 337 0 17622
spec 17730 17 17731
spec 17703 0 17732
mp 431 17733 1909
mp 356 17734 1909
intro 17735
mp 431 1909 1909
intro 17737
intro 17738
mp 433 1909 17739
intro 17740
dne 17741
mp 431 17736 17742
intro 17743
mp 418 1909 1909
intro 17745
intro 17746
mp 433 1909 17747
intro 17748
dne 17749
mp 418 17744 17750
intro 17751
mp 434 1909 1909
intro 17753
intro 17754
mp 436 1909 17755
intro 17756
dne 17757
mp 434 17752 17758
intro 17759
mp 436 1909 9021
intro 17761
dne 17762
mp 373 17760 17763
intro 17764
mp 437 1909 1909
intro 17766
intro 17767
mp 439 1909 17768
intro 17769
dne 17770
mp 437 17765 17771
intro 17772
mp 439 1909 9037
intro 17774
dne 17775
mp 356 17773 17776
intro 17777
mp 440 17778 1909
mp 17689 1909 17779
intro 17780
gen 17781
mp 442 1909 17782
intro 17783
dne 17784
mp 17688 1909 17785
intro 17786
gen 17787
mp 445 1909 17788
intro 17789
dne 17790
intro 17791
gen 17792
mp 448 17687 17793
intro 17794
+ 975 17
= 17796 225
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
imp 312 17801
imp 17802 89
+ 10739 112
= 17804 567
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 10549 17809
imp 17810 89
+ 10739 5
= 17812 567
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 8207 17817
imp 17818 89
imp 17819 10182
imp 17811 17820
+ 10751 17
= 17822 515
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 9917 17827
imp 17828 89
= 7 9913
imp 17830 89
all 17831
imp 17832 89
+ 10751 5
= 17834 515
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 17833 17839
imp 17840 89
imp 17841 104
imp 17829 17842
all 17843
= 252 655
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
imp 250 17849
imp 17850 89
= 264 655
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 263 17856
imp 17857 89
imp 17858 104
imp 17851 17859
all 17860
all 17861
spec 276 127 1909
spec 17862 278 17863
spec 17844 5 17864
spec 17821 1 17865
imp 8216 17819
+ 10773 5
= 17868 515
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 1022 17873
imp 17874 89
imp 1031 17875
all 17876
= 655 285
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 283 17882
imp 17883 89
= 294 655
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 283 17889
imp 17890 89
imp 17884 17891
all 17892
all 17893
spec 305 127 1909
spec 17894 112 17895
spec 17877 17 17896
spec 17867 5 17897
mp 321 17898 1909
mp 17803 17866 17899
spec 17867 1 17897
mp 333 17901 1909
mp 17257 17900 17902
intro 17903
intro 17904
gen 17905
gen 17906
gen 17907
gen 17908
gen 17909
mp 340 17795 17910
intro 17911
mp 291 1909 17307
intro 17913
dne 17914
mp 283 1909 17915
spec 17798 1 1909
= 17319 1
subst 17918 285 127 10488 17326
mp 295 17917 17919
intro 17920
mp 17800 1909 17921
intro 17922
gen 17923
mp 288 10478 17924
intro 17925
dne 17926
mp 298 17916 17927
intro 17928
intro 17929
gen 17930
gen 17931
gen 17932
gen 17933
mp 306 17912 17934
intro 17935
imp 236 89
all 17937
= 232 17465
= 4175 1988
imp 17940 15952
= 2364 13
= 225 5
imp 17942 17943
all 17944
spec 46 112 1909
spec 17945 17 17946
spec 17941 231 17947
+ 7149 127
= 17949 1
+ 13822 112
+ 7149 112
= 17951 17952
imp 843 10182
imp 121 17954
spec 214 5 1909
spec 17955 1 17956
= 419 226
imp 17958 89
all 17959
imp 17960 89
= 224 568
imp 17962 89
all 17963
imp 17964 89
+ 664 112
= 17966 567
+ 13822 127
= 17968 567
imp 17969 204
imp 17967 17970
imp 17965 17971
= 1370 516
imp 17973 89
all 17974
imp 17975 89
+ 569 127
= 17977 515
* 568 1
+ 17979 225
= 17980 515
imp 17981 204
imp 17978 17982
imp 17976 17983
all 17984
= 2108 725
imp 17986 89
all 17987
imp 17988 89
+ 2622 225
= 17990 655
* 516 1
+ 17992 17
= 17993 655
imp 17994 204
imp 17991 17995
imp 17989 17996
all 17997
all 17998
= 224 599
imp 18000 89
all 18001
imp 18002 89
+ 2660 112
= 18004 558
* 725 1
+ 18006 17
= 18007 558
imp 18008 204
imp 18005 18009
imp 18003 18010
all 18011
all 18012
all 18013
= 232 1697
= 235 1697
imp 18016 204
imp 18015 18017
imp 230 18018
all 18019
all 18020
all 18021
all 18022
spec 244 225 1909
spec 18023 127 18024
spec 18014 17 18025
spec 17999 112 18026
spec 17985 1 18027
spec 17972 5 18028
mp 17961 18029 1909
mp 236 18030 1909
mp 233 18031 1909
mp 108 17957 18032
= 1370 568
imp 18034 89
all 18035
imp 18036 89
= 17949 567
= 17951 567
imp 18039 843
imp 18038 18040
imp 18037 18041
= 2108 516
imp 18043 89
all 18044
imp 18045 89
+ 569 225
= 18047 515
+ 17979 127
= 18049 515
imp 18050 204
imp 18048 18051
imp 18046 18052
all 18053
= 2147 725
imp 18055 89
all 18056
imp 18057 89
+ 2622 567
= 18059 655
imp 18060 17995
imp 18058 18061
all 18062
all 18063
spec 18014 112 18025
spec 18064 17 18065
spec 18054 5 18066
spec 18042 1 18067
mp 230 18068 1909
mp 233 18069 1909
mp 236 18070 1909
mp 204 18033 18071
subst 4068 5 1 18072 4072
subst 1696 1 5 18073 1916
refl 17465
law 18075
subst 17953 5 1 18074 18076
= 1 17966
refl 235
law 18079
subst 18078 235 225 1909 18080
subst 8588 235 17465 18077 18081
subst 17950 225 17465 18082 1909
mp 17939 17948 18083
mp 15825 1909 18084
intro 18085
gen 18086
mp 17938 1909 18087
intro 18088
dne 18089
mp 37 1909 18090
intro 18091
gen 18092
mp 255 1909 18093
intro 18094
dne 18095
intro 18096
mp 268 1909 1909
intro 18098
intro 18099
mp 270 1909 18100
intro 18101
dne 18102
mp 268 18097 18103
intro 18104
mp 270 1909 17542
intro 18106
dne 18107
mp 263 18105 18108
intro 18109
mp 271 18110 1909
intro 18111
mp 256 1909 1909
intro 18113
intro 18114
mp 258 1909 18115
intro 18116
dne 18117
mp 256 18112 18118
intro 18119
mp 250 1909 1909
intro 18121
intro 18122
mp 258 1909 18123
intro 18124
dne 18125
mp 250 18120 18126
intro 18127
mp 259 18128 1909
intro 18129
intro 18130
gen 18131
gen 18132
gen 18133
gen 18134
mp 277 17936 18135
intro 18136
s 17949
+ 18138 1
= 18139 17949
imp 18140 89
all 18141
imp 18142 89
spec 181 232 1909
+ 17966 1
= 18145 17949
imp 18146 89
all 18147
imp 18148 89
= 18139 17966
imp 18150 89
all 18151
imp 18152 89
+ 16590 225
s 18154
+ 18155 1
* 568 17
+ 18157 127
= 18156 18158
imp 18159 89
all 18160
imp 18161 89
+ 18158 1
= 18163 5
imp 18164 89
all 18165
imp 18166 89
= 18156 5
imp 18168 89
all 18169
imp 18170 89
imp 18167 18171
imp 18162 18172
+ 17043 567
s 18174
+ 18175 1
= 18176 17
imp 18177 89
all 18178
imp 18179 89
= 18176 5
imp 18181 89
all 18182
imp 18183 89
imp 108 18184
imp 18180 18185
all 18186
s 232
spec 125 18188 1909
spec 18187 235 18189
spec 18173 232 18190
+ 7149 226
+ 18192 1
= 18193 17966
imp 18194 89
all 18195
imp 18196 89
= 18139 18192
imp 18198 89
all 18199
imp 18200 89
+ 16590 568
= 18156 18202
imp 18203 89
all 18204
imp 18205 89
+ 18202 1
= 18207 5
imp 18208 89
all 18209
imp 18210 89
imp 18211 18171
imp 18206 18212
spec 18187 17501 18189
spec 18213 235 18214
+ 7149 223
+ 18216 1
= 18217 18192
imp 18218 89
all 18219
imp 18220 89
= 18139 18216
imp 18222 89
all 18223
imp 18224 89
+ 16590 226
= 18156 18226
imp 18227 89
all 18228
imp 18229 89
+ 18226 1
= 18231 5
imp 18232 89
all 18233
imp 18234 89
imp 18235 18171
imp 18230 18236
+ 231 246
spec 18187 18238 18189
spec 18237 17501 18239
= 18188 18238
= 18138 1
imp 18242 18171
spec 110 18188 1909
spec 18243 18238 18244
= 1 18216
addS 231 112
law 18247
refl 18238
law 18249
subst 18246 18238 18188 18248 18250
mp 18241 18245 18251
mp 18225 18240 18252
+ 7149 1
= 18254 7149
imp 18255 89
all 18256
imp 18257 89
+ 16590 1
= 18259 16590
imp 18260 89
all 18261
imp 18262 89
+ 16590 5
= 18231 18264
imp 18265 89
all 18266
imp 18267 89
imp 8407 18268
imp 18263 18269
+ 17043 1
= 18271 17043
imp 18272 89
all 18273
imp 18274 89
+ 17043 17
+ 18276 1
+ 17043 5
= 18277 18278
imp 18279 89
all 18280
imp 18281 89
imp 108 18282
imp 18275 18283
all 18284
+ 17093 1
= 18286 112
imp 18287 89
all 18288
imp 18289 89
+ 17093 17
+ 18291 1
= 18292 135
imp 18293 89
all 18294
imp 18295 89
imp 108 18296
imp 18290 18297
all 18298
all 18299
spec 144 231 1909
spec 18300 231 18301
spec 18285 246 18302
spec 18270 223 18303
spec 92 231 1909
mp 18258 18304 18305
mp 230 18306 1909
mp 18221 18253 18307
mp 18201 18215 18308
+ 664 1
= 18310 17966
imp 18311 89
all 18312
imp 18313 89
= 18193 664
imp 18315 89
all 18316
imp 18317 89
= 18207 18157
imp 18319 89
all 18320
imp 18321 89
+ 18157 1
= 18323 5
imp 18324 89
all 18325
imp 18326 89
imp 18327 18211
imp 18322 18328
+ 17043 516
+ 18330 1
= 18331 17
imp 18332 89
all 18333
imp 18334 89
= 18331 5
imp 18336 89
all 18337
imp 18338 89
imp 108 18339
imp 18335 18340
all 18341
spec 125 17501 1909
spec 18342 234 18343
spec 18329 235 18344
* 226 168
+ 18346 1
= 18347 664
imp 18348 89
all 18349
imp 18350 89
= 18193 18346
imp 18352 89
all 18353
imp 18354 89
* 568 246
= 18207 18356
imp 18357 89
all 18358
imp 18359 89
+ 18356 1
= 18361 5
imp 18362 89
all 18363
imp 18364 89
imp 18365 18211
imp 18360 18366
spec 18342 17497 18343
spec 18367 234 18368
= 17501 17497
= 18192 1
imp 18371 18211
spec 110 17501 1909
spec 18372 17497 18373
= 1 18346
mulS 223 5
law 18376
refl 17497
law 18378
subst 18375 17497 17501 18377 18379
mp 18370 18374 18380
mp 18355 18369 18381
= 1370 226
imp 18383 89
all 18384
imp 18385 89
= 2108 568
imp 18387 89
all 18388
imp 18389 89
= 18361 569
imp 18391 89
all 18392
imp 18393 89
imp 9804 18394
imp 18390 18395
= 2147 516
imp 18397 89
all 18398
imp 18399 89
* 516 17
+ 18401 1
= 18402 2622
imp 18403 89
all 18404
imp 18405 89
imp 108 18406
imp 18400 18407
all 18408
+ 725 1
= 18410 112
imp 18411 89
all 18412
imp 18413 89
* 725 17
+ 18415 1
= 18416 148
imp 18417 89
all 18418
imp 18419 89
imp 108 18420
imp 18414 18421
all 18422
all 18423
spec 157 223 1909
spec 18424 223 18425
spec 18409 6 18426
spec 18396 1 18427
spec 92 223 1909
mp 18386 18428 18429
mp 186 18430 1909
mp 18351 18382 18431
mp 18318 18345 18432
= 235 235
spec 18312 17 1909
mp 18434 18435 18080
intro 18436
mp 18314 18433 18437
mp 18197 18309 18438
mp 18153 18191 18439
= 235 232
= 17966 1
imp 18442 18167
spec 110 235 1909
spec 18443 232 18444
= 1 17949
refl 232
law 18447
subst 18446 232 225 1909 18448
subst 18442 225 232 18449 1909
mp 18441 18445 18450
mp 18149 18440 18451
mp 18143 18144 18452
intro 18453
imp 204 89
spec 221 1 1909
spec 220 5 18456
mp 18455 18457 1909
mp 186 18454 18458
intro 18459
dne 18460
intro 18461
intro 18462
intro 18463
gen 18464
gen 18465
gen 18466
gen 18467
gen 18468
gen 18469
mp 245 18137 18470
intro 18471
imp 1696 89
spec 209 5 12928
imp 851 843
spec 206 5 1909
spec 18475 1 18476
mp 200 18477 1909
mp 204 18474 18478
spec 15467 1 15468
subst 1696 1 5 1909 1916
mp 104 18480 18481
mp 108 1909 18482
intro 18483
mp 18473 18479 18484
intro 18485
gen 18486
gen 18487
mp 222 18472 18488
intro 18489
spec 9813 1 9814
spec 12691 5 18491
spec 10185 1 10186
mp 108 18493 1909
mp 187 18494 1909
mp 186 18492 18495
mp 204 18496 1909
mp 9795 9796 18497
intro 18498
dne 18499
intro 18500
intro 18501
gen 18502
gen 18503
mp 215 18490 18504
intro 18505
mp 192 15197 1909
= 224 112
imp 18508 89
all 18509
imp 18510 89
spec 18509 1 1909
+ 223 5
= 18513 1
= 1 133
refl 135
law 18516
subst 18515 135 17 1909 18517
subst 8512 17 135 18518 8514
= 18513 128
+ 51 1988
+ 112 193
+ 127 6
= 1 18523
= 18523 1
+ 127 2015
= 18526 1
+ 51 3101
= 18528 341
spec 4176 1 4177
refl 3078
law 18531
subst 18529 113 1988 18530 18532
spec 5063 1 5069
subst 18527 3078 18521 18533 18534
= 18523 128
refl 18522
law 18537
subst 18536 193 341 13694 18538
subst 18525 3077 18521 18535 18539
subst 18524 18522 18521 18540 18538
+ 5123 1
+ 2346 5
= 18543 1
+ 2346 1
= 18545 5062
spec 2392 112 2393
spec 18546 1 18547
subst 18544 3078 18521 18533 18548
= 18513 13
refl 419
law 18551
subst 18550 246 5123 5165 18552
subst 18514 18542 18521 18549 18553
subst 18514 18521 18522 18541 18554
subst 18520 193 5 14437 18555
subst 18514 135 17 18519 18556
mp 12686 18512 18557
intro 18558
mp 18511 1909 18559
intro 18560
gen 18561
mp 196 18507 18562
intro 18563
dne 18564
mp 12689 1909 18565
intro 18566
= 112 113
= 1 5151
refl 13652
law 18570
subst 18569 13652 17 14060 18571
subst 18568 0 1 15204 18572
subst 8465 25 5 1909 18573
mp 37 1909 18574
intro 18575
dne 18576
mp 12689 1909 18577
intro 18578
mp 192 18567 18579
intro 18580
dne 18581
mp 12689 1909 18582
intro 18583
gen 18584
mp 107 1909 18585
intro 18586
dne 18587
intro 18588
intro 18589
gen 18590
gen 18591
mp 211 18506 18592
intro 18593
imp 186 89
= 8 168
imp 18596 89
all 18597
imp 18598 89
imp 18595 18599
all 18600
imp 206 18601
all 18602
imp 97 89
imp 18604 15232
all 18605
ind 206
mp 97 1909 12697
intro 18608
dne 18609
intro 18610
gen 18611
mp 18606 18607 18612
= 25 246
imp 18614 89
all 18615
imp 18616 89
spec 175 1 1909
spec 174 17 18618
imp 15294 888
spec 18620 1 1909
imp 1064 8478
spec 175 17 1909
spec 18622 1 18623
mp 121 18624 1909
subst 8397 193 5 14437 18625
mp 12689 1909 18626
intro 18627
mp 851 18621 18628
mp 843 18619 18629
subst 15290 193 5 14437 18630
mp 18617 1909 18631
intro 18632
gen 18633
mp 196 18507 18634
intro 18635
dne 18636
mp 18599 1909 18637
intro 18638
spec 97 6 1909
subst 15215 0 1 15204 18640
mp 18599 1909 18641
intro 18642
mp 192 18639 18643
intro 18644
dne 18645
intro 18646
gen 18647
intro 18648
gen 18649
mp 18603 18613 18650
mp 207 18594 18651
intro 18652
= 193 0
imp 18654 89
= 6 193
imp 18656 89
all 18657
imp 18658 89
imp 18655 18659
imp 198 18660
all 18661
= 0 0
imp 18663 89
= 0 193
imp 18665 89
all 18666
imp 18667 89
imp 18664 18668
ind 198
refl 0
law 18671
mp 18663 1909 18672
intro 18673
dne 18674
intro 18675
mp 18669 18670 18676
= 193 193
spec 18657 1 1909
refl 193
law 18680
mp 18678 18679 18681
intro 18682
intro 18683
intro 18684
gen 18685
mp 18662 18677 18686
mp 199 18653 18687
intro 18688
mp 186 18492 1909
spec 110 1 1909
spec 109 5 18691
subst 4068 5 1 1909 4072
mp 1696 18692 18693
mp 204 18690 18694
mp 9795 9796 18695
intro 18696
intro 18697
gen 18698
gen 18699
mp 190 18689 18700
intro 18701
nz 1
law 18703
+ 5 193
= 18705 13650
+ 1 6
= 18707 6588
= 6 0
imp 18708 18709
+ 1 168
= 18711 13
= 168 5
imp 18712 18713
all 18714
spec 46 193 1909
spec 18715 0 18716
spec 18710 5 18717
+ 17 6
= 18719 1
= 1 13652
refl 13650
law 18722
subst 18721 13650 5 13656 18723
subst 13630 5 13650 18724 1909
+ 17 2015
= 18726 1
+ 17 341
= 18728 13639
spec 11374 51 11375
spec 18729 1 18730
subst 18727 2390 13627 13637 18731
= 18719 25
refl 18705
law 18734
subst 18733 193 341 13694 18735
subst 18720 12545 13627 18732 18736
subst 18720 13627 7 13671 18737
subst 18720 7 13650 18725 18738
mp 18706 18718 18739
mp 18654 18704 18740
mp 89 1909 18741
intro 18742
gen 18743
mp 179 1909 18744
intro 18745
dne 18746
intro 18747
gen 18748
mp 182 18702 18749
intro 18750
spec 15577 1 1909
+ 246 5
= 18753 193
= 1 135
refl 25
law 18756
subst 18755 25 5 1909 18757
subst 4068 5 25 18758 4072
= 18753 1
+ 51 42
s 25
= 1 7404
= 7404 1
+ 42 51
+ 4712 51
= 18766 1
+ 1 3075
spec 12546 17 12548
+ 1 3087
+ 5 3089
= 18771 8
refl 18770
law 18773
subst 18772 3087 3075 3094 18774
+ 4712 1
= 18776 5552
spec 22 17 11104
spec 18777 51 18778
subst 18767 18770 18768 18775 18779
subst 18767 18768 18761 18769 18780
s 42
= 1 18766
+ 42 0
s 18784
+ 4712 0
s 18786
= 18787 193
add0 42
law 18789
refl 18785
law 18791
subst 18788 18784 42 18790 18792
addS 42 0
law 18794
subst 18767 18785 18782 18793 18795
refl 18765
law 18797
subst 18783 18765 18782 18796 18798
= 7404 193
spec 3092 1 3093
refl 18762
law 18802
subst 18800 25 42 18801 18803
subst 18764 18782 18765 18799 18804
subst 18764 18765 18761 18781 18805
subst 18763 18762 18761 18806 18803
+ 5123 5
= 18808 1
+ 51 135
= 18810 341
refl 13639
law 18812
subst 18811 25 42 18801 18813
= 18542 3078
spec 2392 17 2393
spec 18815 1 18816
subst 18809 13639 18761 18814 18817
= 18753 13
refl 169
law 18820
subst 18819 168 3075 14070 18821
subst 18760 13638 18761 18818 18822
subst 18760 18761 18762 18807 18823
subst 18754 25 5 18759 18824
mp 170 18752 18825
intro 18826
mp 15579 1909 18827
intro 18828
gen 18829
mp 107 1909 18830
intro 18831
dne 18832
intro 18833
gen 18834
gen 18835
mp 176 18751 18836
intro 18837
spec 130 1 1909
+ 113 5
= 18840 18
= 3102 113
= 3101 112
imp 18842 18843
= 9215 8
= 9214 5
imp 18845 18846
all 18847
spec 40 113 1909
spec 18848 17 18849
spec 18844 5 18850
+ 3101 17
= 18852 1
+ 1 4712
+ 133 5
= 1 18855
= 18855 1
+ 17 127
+ 18858 5
= 18859 1
+ 5 1988
spec 32 112 11390
+ 17 3101
= 18863 25
refl 5552
law 18865
subst 18864 113 1988 18530 18866
+ 18858 1
+ 17 128
= 18868 18869
spec 1984 112 1985
spec 18870 1 18871
subst 18860 5552 18861 18867 18872
subst 18860 18861 18854 18862 18873
= 18855 13
spec 4176 5 4177
refl 159
law 18877
subst 18875 135 4712 18876 18878
subst 18857 18776 18854 18874 18879
subst 18856 159 18854 18880 18878
+ 1988 5
+ 5 127
+ 18883 17
= 18884 1
+ 1 135
+ 5 133
= 18887 8
refl 18886
law 18889
subst 18888 135 4712 18876 18890
+ 18883 1
= 18892 3081
spec 22 112 11104
spec 18893 5 18894
subst 18885 18886 18854 18891 18895
= 18852 42
refl 18840
law 18898
subst 18897 113 1988 18530 18899
subst 18853 18882 18854 18896 18900
subst 18853 18854 159 18881 18901
subst 18853 159 18 1909 18902
mp 18841 18851 18903
mp 114 18839 18904
intro 18905
mp 132 1909 18906
intro 18907
gen 18908
mp 162 1909 18909
intro 18910
dne 18911
intro 18912
gen 18913
gen 18914
gen 18915
mp 167 18838 18916
intro 18917
+ 2770 1
= 18919 146
imp 18920 89
all 18921
imp 18922 89
+ 3377 1
= 18924 2770
imp 18925 89
all 18926
imp 18927 89
+ 11735 1955
+ 2770 18929
= 18930 146
spec 18926 18929 1909
+ 5279 64
+ 3377 18933
= 18934 1943
= 1 10961
refl 980
law 18937
subst 18936 980 127 1909 18938
subst 10485 127 980 18939 10487
* 10961 5
+ 5279 18941
+ 3377 18942
* 10961 1
= 18943 18944
= 1 3101
refl 113
law 18947
subst 18946 113 17 1909 18948
subst 8512 17 113 18949 8514
= 18943 1
+ 11735 5291
+ 2460 18952
+ 64 18953
* 980 113
* 10961 3101
= 1 18956
= 18956 1
+ 5 225
* 18959 1988
+ 17 567
* 18961 18883
= 18962 1
+ 64 11735
+ 2460 5291
+ 18964 18965
+ 1682 5279
+ 5290 5324
+ 18967 18968
= 18969 1
+ 11735 18965
+ 64 18971
+ 5279 18968
+ 1682 18973
= 18974 11773
+ 5279 5303
+ 5290 13081
= 18976 18977
spec 14113 2460 14114
spec 18978 5291 18979
refl 18972
law 18981
subst 18975 18971 18953 18980 18982
+ 18967 1
+ 1682 13081
= 18984 18985
spec 11882 11735 11883
spec 18986 18965 18987
subst 18970 18972 18954 18983 18988
* 5 1988
* 225 1988
+ 18990 18991
* 17 18883
* 567 18883
+ 18993 18994
= 18995 1
+ 18964 18991
+ 18967 18994
= 18998 18984
= 18994 1
+ 4710 2770
+ 5269 3377
= 19002 1
+ 2460 2770
+ 5290 3377
= 19005 5303
spec 5423 112 5424
refl 19004
law 19008
subst 19006 2770 5291 19007 19009
+ 1 3377
= 19002 19011
refl 19001
law 19013
subst 19012 4710 2460 5442 19014
subst 19003 19004 18965 19010 19015
spec 5411 112 5589
subst 19000 19001 18965 19016 19017
refl 18997
law 19019
subst 18999 18991 18965 19018 19020
+ 1 18994
= 18995 19022
= 18993 1
+ 59 11735
+ 69 5279
= 19026 13938
refl 19025
law 19028
subst 19027 59 64 13136 19029
spec 11170 1 11171
spec 72 112 19031
subst 19024 19025 18964 19030 19032
refl 18992
law 19034
subst 19023 18990 18964 19033 19035
subst 18996 18997 18966 19021 19036
* 18961 1
+ 70 5266
= 19038 19039
* 135 1
+ 817 59
= 19041 19042
all 19043
spec 80 5 1909
spec 19044 225 19045
spec 19040 1988 19046
subst 18963 18992 18966 19037 19047
subst 18963 18966 18954 18989 19048
* 18959 113
* 18961 3101
= 19051 19038
refl 19050
law 19053
subst 19052 113 1988 18530 19054
* 1 3101
= 18956 19056
spec 11261 5 11262
refl 18955
law 19059
subst 19057 980 18959 19058 19060
subst 18958 19050 18960 19055 19061
subst 18958 18960 18954 19049 19062
subst 18957 18955 18954 19063 19060
+ 2460 11735
+ 64 19065
+ 5291 19066
+ 5290 5279
+ 1682 19068
+ 5324 19069
= 19070 1
+ 5291 19065
+ 64 19072
+ 5324 19068
+ 1682 19074
= 19075 11773
= 19074 1
+ 5291 11735
+ 2460 19078
+ 5324 5279
+ 5290 19080
= 19081 5303
+ 1 5324
= 5326 19083
spec 15 5291 1909
spec 19084 11735 19085
refl 19079
law 19087
subst 19082 19078 18952 19086 19088
+ 5324 5303
+ 5290 5326
= 19090 19091
* 225 515
+ 19093 8
+ 19093 1
+ 5 19095
= 19094 19096
all 19097
spec 34 5291 1909
spec 19098 2460 19099
spec 19092 11735 19100
subst 19077 19079 18953 19089 19101
refl 19073
law 19103
subst 19076 19072 18953 19102 19104
+ 5324 11773
+ 1682 5326
= 19106 19107
spec 19098 64 19099
spec 19108 19065 19109
subst 19071 19073 18954 19105 19110
* 980 1
+ 11735 19112
+ 5291 19113
+ 5324 18942
= 19115 5326
= 18942 1
+ 64 2460
+ 11735 19118
+ 1682 5290
+ 5279 19120
= 19121 1
+ 11735 2460
+ 64 19123
+ 5279 5290
+ 1682 19125
= 19126 11773
spec 13939 2460 13940
refl 19124
law 19129
subst 19127 19123 19065 19128 19130
+ 5279 11773
= 19132 18985
spec 14113 64 14114
spec 19133 2460 19134
subst 19122 19124 19066 19131 19135
= 18942 13081
= 18941 1
* 18959 1
* 18961 5
= 19140 1
+ 59 4710
+ 69 5269
= 19143 1
+ 64 4710
+ 1682 5269
= 19146 11773
refl 19145
law 19148
subst 19147 4710 2460 5442 19149
= 19143 11599
refl 19142
law 19152
subst 19151 59 64 13136 19153
subst 19144 19145 19118 19150 19154
spec 19040 1 19046
subst 19141 19142 19118 19155 19156
= 18941 64
refl 19112
law 19159
subst 19158 980 18959 19058 19160
subst 19138 19139 19118 19157 19161
refl 19113
law 19163
subst 19137 19112 19118 19162 19164
subst 19117 19119 19066 19136 19165
refl 19114
law 19167
subst 19116 19113 19066 19166 19168
+ 1 18942
= 18943 19170
+ 2770 19113
refl 19172
law 19173
subst 19171 2770 5291 19007 19174
subst 18951 19114 19067 19169 19175
subst 18951 19067 18954 19111 19176
subst 18951 18954 18955 19064 19177
subst 18945 113 17 18950 19178
subst 18935 980 127 18940 19179
mp 18931 18932 19180
intro 19181
mp 18928 1909 19182
intro 19183
gen 19184
mp 116 1909 19185
intro 19186
dne 19187
mp 18923 1909 19188
intro 19189
gen 19190
mp 131 1909 19191
intro 19192
dne 19193
intro 19194
intro 19195
gen 19196
gen 19197
gen 19198
gen 19199
mp 158 18918 19200
intro 19201
+ 2771 1
= 19203 133
imp 19204 89
all 19205
imp 19206 89
+ 567 127
+ 19208 1
= 19209 2771
imp 19210 89
all 19211
imp 19212 89
+ 2771 8
= 19214 133
spec 19211 8 1909
+ 19208 18
= 19217 1988
+ 10961 1
= 19217 19219
= 19217 1
+ 5 4622
+ 1 19222
+ 980 113
+ 10961 3101
= 1 19225
= 19225 1
+ 18959 1988
+ 18961 18883
= 19229 1
+ 1 4622
+ 5 19231
spec 32 4622 11390
+ 225 1988
+ 5 19234
+ 567 18883
+ 17 19236
= 19237 25
= 19236 1
+ 1 2771
+ 5 19208
= 19241 8
spec 11261 112 11262
refl 19240
law 19244
subst 19242 2771 4622 19243 19245
+ 515 8
+ 5 5075
= 19247 19248
all 19249
spec 34 225 1909
spec 19250 1 19251
spec 2355 112 19252
subst 19239 19240 19231 19246 19253
refl 19235
law 19255
subst 19238 19234 19231 19254 19256
+ 18961 1
+ 17 2353
= 19258 19259
spec 1984 225 1985
spec 19260 1988 19261
subst 19230 19235 19232 19257 19262
subst 19230 19232 19223 19233 19263
+ 18959 113
+ 18961 3101
= 19266 19258
refl 19265
law 19268
subst 19267 113 1988 18530 19269
+ 1 3101
= 19225 19271
refl 19224
law 19273
subst 19272 980 18959 19058 19274
subst 19227 19265 19228 19270 19275
subst 19227 19228 19223 19264 19276
subst 19226 19224 19223 19277 19274
+ 4622 13
+ 5000 1683
= 19280 1
+ 1 18959
+ 112 19282
+ 5 18961
+ 127 19284
= 19285 1
+ 112 18959
+ 1 19287
+ 127 18961
+ 5 19289
= 19290 8
+ 127 25
= 19292 18869
spec 5067 5 5068
spec 19293 225 19294
refl 19288
law 19296
subst 19291 19287 19222 19295 19297
spec 3082 18959 11534
subst 19286 19288 19223 19298 19299
+ 225 13
+ 112 19301
+ 567 1683
+ 127 19303
= 19304 128
= 19303 1
+ 1 980
+ 5 10961
= 19308 8
refl 19307
law 19310
subst 19309 980 18959 19058 19311
spec 2355 5 19252
subst 19306 19307 19282 19312 19313
refl 19302
law 19315
subst 19305 19301 19282 19314 19316
+ 5000 1
+ 127 2353
= 19318 19319
spec 5088 225 5089
spec 19320 13 19321
subst 19281 19302 19283 19317 19322
subst 19281 19283 19223 19300 19323
+ 4622 8
+ 5000 18
= 19326 19318
refl 19325
law 19328
subst 19327 8 13 11334 19329
+ 1 18
= 19217 19331
refl 19214
law 19333
subst 19332 2771 4622 19243 19334
subst 19221 19325 19279 19330 19335
subst 19221 19279 19223 19324 19336
subst 19221 19223 19224 19278 19337
subst 19220 113 17 18950 19338
subst 19218 980 127 18940 19339
mp 19215 19216 19340
intro 19341
mp 19213 1909 19342
intro 19343
gen 19344
mp 116 1909 19345
intro 19346
dne 19347
mp 19207 1909 19348
intro 19349
gen 19350
mp 131 1909 19351
intro 19352
dne 19353
intro 19354
intro 19355
gen 19356
gen 19357
gen 19358
gen 19359
mp 145 19202 19360
intro 19361
= 3080 17
spec 15490 8 1909
+ 225 18
= 19365 1
= 19365 13
= 1 9214
subst 19368 3101 112 1909 9351
subst 12884 112 3101 19369 16191
+ 1 18883
+ 9214 5
= 1 19372
= 19372 1
+ 9536 5
= 19375 1
+ 5 4175
spec 32 127 11390
+ 17 980
= 19379 25
spec 2365 1 2366
refl 3081
law 19382
subst 19380 128 4175 19381 19383
+ 9536 1
+ 17 2349
= 19385 19386
spec 1984 127 1985
spec 19387 1 19388
subst 19376 3081 19377 19384 19389
subst 19376 19377 19371 19378 19390
= 19372 13
spec 2365 5 2366
refl 3102
law 19394
subst 19392 3101 18883 19393 19395
subst 19374 18892 19371 19391 19396
subst 19373 3102 19371 19397 19395
+ 127 13
+ 225 1683
= 19400 1
+ 5 9214
= 19402 8
refl 19271
law 19404
subst 19403 3101 18883 19393 19405
spec 2356 1 2357
spec 5066 5 19407
subst 19401 19271 19371 19406 19408
= 19365 2349
refl 3080
law 19411
subst 19410 8 13 11334 19412
subst 19366 19399 19371 19409 19413
subst 19366 19371 3102 19398 19414
subst 19367 3101 112 19370 19415
subst 19366 113 17 18950 19416
mp 19363 19364 19417
intro 19418
mp 15492 1909 19419
intro 19420
gen 19421
mp 116 1909 19422
intro 19423
dne 19424
mp 10631 1909 19425
intro 19426
gen 19427
mp 116 1909 19428
intro 19429
dne 19430
intro 19431
intro 19432
gen 19433
gen 19434
gen 19435
mp 126 19362 19436
intro 19437
= 13650 1
spec 106 0 1909
= 13652 1
subst 19441 5 1 1909 13656
mp 19439 19440 19442
intro 19443
intro 19444
gen 19445
gen 19446
mp 111 19438 19447
intro 19448
= 6747 193
spec 100 51 1909
= 1 6
subst 19452 193 341 13694 18681
subst 13680 341 193 19453 13678
mp 19450 19451 19454
intro 19455
gen 19456
mp 103 19449 19457
intro 19458
spec 95 1 1909
spec 3 1 1909
mp 3 19460 19461
intro 19462
gen 19463
mp 98 19459 19464
intro 19465
= 6588 1
spec 90 0 1909
mp 19467 19468 13684
intro 19469
gen 19470
mp 93 19466 19471
intro 19472
* 69 193
* 5 193
* 17 19475
= 19474 19476
imp 84 19477
all 19478
* 59 0
* 1 0
* 5 19481
= 19480 19482
ind 84
* 69 0
= 19485 1
* 5 0
* 17 0
= 19488 70
= 1 19487
mul0 1
law 19491
refl 19481
law 19493
subst 19490 19481 0 19492 19494
refl 19487
law 19496
subst 19489 0 19481 19495 19497
= 1 19488
mul0 5
law 19500
subst 19499 19487 0 19501 19497
subst 15198 19487 19482 19498 19502
mul0 59
law 19504
subst 19486 0 19482 19503 19505
mp 19483 19484 19506
* 873 6
= 19508 1
+ 82 69
* 873 5
+ 19511 873
= 19512 1
+ 83 69
+ 14359 873
= 19515 1
+ 59 5
* 17 19517
+ 69 17
* 112 19519
= 19520 817
* 17 6
= 1 19522
mulS 5 1
law 19524
refl 19475
law 19526
subst 19523 19475 19517 19525 19527
refl 19518
law 19529
subst 19521 19517 19475 19528 19530
= 1 19520
+ 69 1
* 112 19533
+ 14359 817
= 19534 19535
spec 1958 59 1959
spec 19536 5 19537
subst 19532 19518 19514 19538 19530
subst 19516 19518 19476 19531 19539
= 19512 13432
refl 19510
law 19542
subst 19541 82 83 1909 19543
subst 19513 19514 19476 19540 19544
mulS 69 1
law 19546
subst 19509 19510 19476 19545 19547
intro 19548
gen 19549
mp 19479 19507 19550
gen 19551
gen 19552
mp 87 19473 19553
intro 19554
* 4158 5
= 19556 1
* 1 18
* 5 4158
= 19559 1
+ 2024 64
+ 11735 1682
= 19562 1
+ 70 64
+ 148 1682
+ 148 1
= 19565 19566
spec 66 1 1909
spec 65 5 19568
refl 19564
law 19570
subst 19567 64 59 19569 19571
+ 1 1682
= 19562 19573
spec 65 17 19568
refl 19561
law 19576
subst 19574 2024 70 19575 19577
subst 19563 19564 77 19572 19578
* 5 113
+ 11735 59
= 19580 19581
spec 73 17 11207
spec 19582 5 19583
subst 19560 19561 77 19579 19584
* 4158 1
* 1 4158
= 19586 19587
spec 66 18 1909
spec 19588 1 19589
subst 19557 19558 77 19585 19590
gen 19591
gen 19592
gen 19593
mp 81 19555 19594
intro 19595
* 17 18705
* 17 193
+ 69 19598
= 19597 19599
imp 72 19600
all 19601
* 5 6588
+ 59 19487
= 19603 19604
ind 72
* 17 13650
= 19607 1
= 69 1
+ 59 0
+ 69 0
= 19611 19533
refl 19610
law 19613
subst 19612 0 19487 19502 19614
= 1 19611
add0 59
law 19617
subst 19616 19610 59 19618 19614
subst 19609 19610 19604 19615 19619
= 19607 70
refl 19603
law 19622
subst 19621 6588 1 13684 19623
subst 19608 59 19604 19620 19624
mp 19605 19606 19625
* 112 18719
= 19627 1
* 17 9
* 112 395
= 19630 1
+ 68 17
+ 4160 112
= 19633 1
+ 71 17
+ 873 148
+ 19636 112
= 19637 1
+ 70 17
+ 69 19639
+ 148 112
+ 873 19641
+ 873 1
= 19642 19643
* 112 6
= 1 19645
mulS 17 1
law 19647
refl 19598
law 19649
subst 19646 19598 19639 19648 19650
refl 19640
law 19652
subst 19644 19639 19598 19651 19653
+ 19636 1
+ 873 19566
= 19655 19656
+ 1637 5
+ 19658 1
+ 1637 8
= 19659 19660
all 19661
spec 23 69 1909
spec 19662 70 19663
spec 19657 17 19664
subst 19638 19640 19599 19654 19665
= 19633 1988
refl 19632
law 19668
subst 19667 68 71 1909 19669
subst 19634 19635 19599 19666 19670
mulS 17 8
law 19672
subst 19631 19632 19599 19671 19673
= 19627 817
addS 5 1
law 19676
refl 19597
law 19678
subst 19675 18705 9 19677 19679
subst 19628 19629 19599 19674 19680
intro 19681
gen 19682
mp 19602 19626 19683
gen 19684
gen 19685
mp 75 19596 19686
intro 19687
= 19475 17244
imp 65 19689
all 19690
= 19481 48
ind 65
= 19487 1
* 0 5
= 1 19695
spec 49 1 1909
refl 48
law 19698
subst 19696 48 0 19697 19699
subst 19694 0 48 19700 19492
mp 19692 19693 19701
= 19522 1
= 19519 1
+ 64 5
* 6 17
= 1 19706
spec 62 1 1909
spec 61 5 19708
refl 17244
law 19710
subst 19707 17244 19705 19709 19711
= 19519 42
refl 19517
law 19714
subst 19713 59 64 1909 19715
subst 19704 19705 17244 19712 19716
subst 19703 19517 17244 19717 19525
intro 19718
gen 19719
mp 19691 19702 19720
gen 19721
mp 67 19688 19722
intro 19723
* 6 193
+ 19475 193
= 19725 19726
imp 61 19727
all 19728
+ 19481 0
= 17384 19730
ind 61
= 17388 1
+ 19487 0
= 1 19734
add0 19481
law 19736
refl 19730
law 19738
subst 19735 19730 19481 19737 19739
subst 15198 19481 19730 19740 19495
subst 19733 0 19730 19741 17392
mp 19731 19732 19742
* 168 6
= 19744 1
+ 13903 168
= 19746 1
+ 60 6
+ 69 5
+ 19749 168
= 19750 1
+ 60 5
s 19752
+ 19749 17
s 19754
= 19755 1
+ 19517 1
s 19757
+ 19519 5
s 19759
= 19760 1
+ 19517 193
+ 19519 6
= 19763 18707
refl 19762
law 19765
subst 19764 19517 19475 19528 19766
= 1 19763
addS 19517 1
law 19769
subst 19768 19762 19758 19770 19766
subst 19761 19762 19726 19767 19771
= 19755 193
+ 19749 1
+ 19533 5
= 19774 19775
+ 963 1
+ 19643 5
= 19777 19778
all 19779
spec 29 59 1909
spec 19780 1 19781
spec 19776 5 19782
refl 19753
law 19784
subst 19773 19752 19757 19783 19785
subst 19756 19758 19726 19772 19786
addS 60 5
law 19788
subst 19751 19753 19726 19787 19789
= 19746 18711
subst 19791 58 60 1909 17513
subst 19747 19748 19726 19790 19792
mulS 6 1
law 19794
subst 19745 17511 19726 19793 19795
intro 19796
gen 19797
mp 19729 19743 19798
gen 19799
mp 63 19724 19800
intro 19801
* 51 193
= 19803 193
imp 56 19804
all 19805
* 51 0
= 19807 0
ind 56
mul0 51
law 19810
mp 19808 19809 19811
* 51 6
= 19813 1
+ 55 51
+ 342 51
= 19816 1
+ 55 0
s 19818
+ 342 0
s 19820
= 19821 1
s 55
= 343 193
refl 19823
law 19825
subst 19824 55 1 1909 19826
= 19821 193
add0 55
law 19829
refl 19819
law 19831
subst 19828 19818 55 19830 19832
subst 19822 19823 193 19827 19833
addS 55 0
law 19835
subst 19817 19819 193 19834 19836
mulS 51 1
law 19838
subst 19814 19815 193 19837 19839
intro 19840
gen 19841
mp 19806 19812 19842
mp 57 19802 19843
intro 19844
= 11154 1
+ 19481 1
+ 19487 5
= 19848 1
= 19848 13
refl 19847
law 19851
subst 19850 19481 0 19492 19852
subst 19849 2 1 19461 19853
mulS 1 0
law 19855
subst 19846 19847 1 19854 19856
gen 19857
mp 54 19845 19858
intro 19859
* 0 193
= 19861 0
imp 49 19862
all 19863
* 0 0
= 19865 0
ind 49
mul0 0
law 19868
mp 19866 19867 19869
* 0 6
= 19871 1
+ 48 0
+ 19695 0
= 19874 1
add0 48
law 19876
subst 19875 48 0 1909 19877
mulS 0 1
law 19879
subst 19872 19873 0 19878 19880
intro 19881
gen 19882
mp 19864 19870 19883
mp 50 19860 19884
intro 19885
= 113 25
imp 19887 15825
= 128 8
= 127 5
imp 19889 19890
all 19891
spec 40 17 1909
spec 19892 5 19893
spec 19888 1 19894
= 135 1
= 4712 1
spec 14 5 13677
subst 19897 13 8 19898 1909
subst 19896 42 8 19899 18801
mp 36 19895 19900
intro 19901
gen 19902
gen 19903
gen 19904
mp 47 19886 19905
intro 19906
+ 17 193
= 19908 18705
imp 19909 37
imp 38 19910
all 19911
= 13650 6588
imp 19913 104
ind 38
subst 19441 6588 1 13684 1909
subst 10182 13650 1 19916 18724
intro 19917
mp 19914 19915 19918
= 18762 9
inj 25 8
law 19921
+ 112 6
= 19923 1
subst 19924 18705 9 19677 1909
= 1 19923
addS 17 1
law 19927
refl 19908
law 19929
subst 19926 19908 18762 19928 19930
subst 18764 19908 9 19925 19931
mp 19920 19922 19932
mp 36 1909 19933
intro 19934
intro 19935
gen 19936
mp 19912 19919 19937
gen 19938
gen 19939
mp 41 19907 19940
intro 19941
+ 112 18
= 19943 1
+ 4158 5
= 19945 1
+ 1683 1
+ 1689 1
= 19948 11800
spec 1984 17 1985
spec 19949 1 19950
= 19945 13
spec 3092 5 3093
refl 19
law 19954
subst 19952 18 1683 19953 19955
subst 19946 19947 31 19951 19956
= 1 19945
+ 4158 1
= 19959 11799
spec 3104 5 3105
spec 19960 1 19961
subst 19958 19 20 19962 19955
subst 19944 19 31 19957 19963
gen 19964
gen 19965
gen 19966
mp 35 19942 19967
intro 19968
+ 17 13
+ 135 17
= 1 19971
spec 3104 1 3105
spec 1983 5 19973
refl 26
law 19975
subst 19972 26 19970 19974 19976
= 19943 113
refl 20
law 19979
subst 19978 8 13 11334 19980
subst 19944 19970 26 19977 19981
subst 19946 20 26 19982 19962
gen 19983
gen 19984
gen 19985
mp 30 19969 19986
intro 19987
+ 18 193
+ 17 18705
= 19989 19990
imp 21 19991
all 19992
+ 8 0
+ 5 6588
= 19994 19995
ind 21
+ 18 0
= 19998 1
= 18 25
= 1 13650
refl 6588
law 20002
subst 20001 6588 1 13684 20003
subst 20000 1 6588 20004 16262
add0 8
law 20006
subst 19999 8 19995 20005 20007
mp 19996 19997 20008
+ 4158 6
= 20010 1
s 19
s 19945
= 20013 1
s 20
s 19943
= 20016 1
+ 17 9
+ 112 395
= 20019 113
= 1 18719
subst 20021 18705 9 19677 18735
refl 20018
law 20023
subst 20020 9 18705 20022 20024
= 1 20019
addS 17 8
law 20027
subst 20026 20018 20015 20028 20024
subst 20017 20018 19990 20025 20029
= 20013 193
refl 20012
law 20032
subst 20031 19 20 1909 20033
subst 20014 20015 19990 20030 20034
addS 18 1
law 20036
subst 20011 20012 19990 20035 20037
intro 20038
gen 20039
mp 19993 20009 20040
gen 20041
gen 20042
mp 24 19988 20043
intro 20044
= 18705 13622
imp 14 20046
all 20047
= 6588 2
ind 14
+ 0 5
= 1 20051
refl 2
law 20053
subst 20052 2 1 19461 20054
subst 19439 1 2 20055 13684
mp 20049 20050 20056
= 395 1
s 13
= 1 13625
spec 11 1 1909
spec 10 5 20061
subst 20060 13622 20059 20062 13696
= 395 193
refl 9
law 20065
subst 20064 8 13 1909 20066
subst 20058 20059 13622 20063 20067
subst 18720 9 13622 20068 19677
intro 20069
gen 20070
mp 20048 20057 20071
gen 20072
mp 16 20045 20073
intro 20074
+ 6 193
s 18705
= 20076 20077
imp 10 20078
all 20079
+ 193 0
= 20081 13681
ind 10
+ 6 0
= 20084 1
subst 18656 1 6588 20004 18681
add0 193
law 20087
subst 20085 193 13681 20086 20088
mp 20082 20083 20089
+ 168 6
= 20091 1
s 7
s 13628
= 20094 1
s 9
s 395
= 20097 193
refl 20096
law 20099
subst 20098 9 18705 20022 20100
= 20094 193
refl 20093
law 20103
subst 20102 7 9 1909 20104
subst 20095 20096 20077 20101 20105
addS 6 1
law 20107
subst 20092 20093 20077 20106 20108
intro 20109
gen 20110
mp 20080 20090 20111
gen 20112
mp 12 20075 20113
intro 20114
+ 0 193
= 20116 193
imp 3 20117
all 20118
+ 0 0
= 20120 0
ind 3
add0 0
law 20123
mp 20121 20122 20124
+ 0 6
= 20126 1
s 2
s 20051
= 20129 193
refl 20128
law 20131
subst 20130 2 1 1909 20132
addS 0 1
law 20134
subst 20127 20128 193 20133 20135
intro 20136
gen 20137
mp 20119 20125 20138
mp 4 20115 20139"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n2 * (((Nat.succ (Nat.succ 0)) * n3) + n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) * n6))) + n1))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n2))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n4))))))))) → (n1 = (n2 * (((Nat.succ (Nat.succ 0)) * n3) + n4)))))))))))) :=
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
