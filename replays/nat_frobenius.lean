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
  peanis_table% "v n1
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n5
= 2 14
imp 15 5
all 16
imp 17 5
v n2
= 2 19
imp 20 5
all 21
imp 22 5
imp 8 23
imp 18 24
all 25
imp 26 5
imp 13 27
imp 28 5
imp 29 5
imp 8 30
imp 31 5
imp 32 23
all 33
z
s 35
+ 36 1
= 37 14
imp 38 5
all 39
imp 40 5
+ 36 0
= 42 3
imp 41 43
+ 14 1
= 45 36
imp 46 5
all 47
imp 48 5
= 0 35
imp 49 50
imp 51 5
imp 44 52
imp 53 5
= 37 3
imp 55 5
all 56
imp 57 5
= 37 9
imp 58 59
+ 3 1
= 61 36
imp 62 5
all 63
imp 64 5
= 1 35
imp 65 66
imp 67 5
imp 60 68
imp 69 5
* 19 0
+ 71 1
= 72 9
imp 73 5
all 74
imp 75 5
imp 70 76
imp 54 77
all 78
all 79
* 0 3
* 1 9
+ 81 82
= 83 19
imp 84 5
all 85
imp 86 5
imp 87 5
all 88
imp 89 5
imp 80 90
imp 34 91
all 92
all 93
all 94"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 89
all 227
imp 228 89
imp 229 201
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 235
imp 97 236
all 237
imp 238 89
imp 92 239
imp 240 89
imp 241 89
imp 97 242
imp 243 89
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 207
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 122
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 122
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 122
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 1 122
imp 295 296
= 246 122
imp 298 89
all 299
imp 300 89
* 122 1
+ 302 5
= 303 137
imp 304 89
all 305
imp 306 89
imp 307 89
imp 280 308
imp 309 89
imp 301 310
imp 311 89
imp 297 312
imp 313 89
imp 285 314
all 315
all 316
all 317
all 318
= 5 0
= 1 17
imp 320 321
= 246 17
imp 323 89
all 324
imp 325 89
= 7 17
imp 327 89
all 328
imp 329 89
+ 70 5
= 331 122
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 326 338
imp 339 89
imp 322 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
imp 183 118
all 348
all 349
= 59 122
imp 351 89
all 352
imp 353 89
= 59 137
imp 355 89
all 356
imp 357 89
imp 354 235
imp 358 359
all 360
imp 361 89
imp 235 362
imp 363 89
imp 364 89
imp 354 365
imp 366 89
imp 358 235
imp 354 368
all 369
imp 370 89
imp 354 371
imp 372 89
imp 373 89
imp 235 374
imp 375 89
imp 367 376
all 377
all 378
all 379
= 302 17
imp 381 89
all 382
imp 383 89
= 302 18
imp 385 89
all 386
imp 387 89
= 302 5
imp 389 89
all 390
imp 391 89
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
+ 17 158
+ 0 302
= 403 404
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
= 70 5
imp 412 89
all 413
imp 414 89
imp 411 415
all 416
all 417
v n5
* 419 5
+ 137 420
* 419 1
+ 122 422
= 421 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
+ 122 420
+ 17 422
= 431 432
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
= 421 432
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 439 446
imp 430 447
all 448
all 449
all 450
all 451
* 137 5
+ 122 453
* 137 1
+ 17 455
= 454 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
+ 17 453
+ 122 455
= 464 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 463 472
all 473
all 474
all 475
= 455 122
imp 477 89
all 478
imp 479 89
imp 463 439
imp 480 481
all 482
all 483
all 484
all 485
imp 415 411
all 487
all 488
= 59 419
imp 490 89
all 491
imp 492 89
imp 493 235
imp 358 494
all 495
imp 496 89
imp 358 497
imp 498 89
imp 499 89
imp 354 500
imp 501 89
imp 354 494
all 503
imp 504 89
imp 358 505
imp 506 89
imp 507 89
imp 235 508
imp 509 89
imp 502 510
imp 430 511
all 512
all 513
all 514
all 515
imp 295 320
= 7 137
imp 518 89
all 519
imp 520 89
* 122 17
+ 522 1
= 523 137
imp 524 89
imp 521 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 301 530
imp 531 89
imp 517 532
imp 533 89
imp 285 534
all 535
all 536
all 537
all 538
imp 320 201
imp 326 288
imp 541 89
imp 540 542
imp 543 89
imp 544 89
all 545
imp 546 89
all 547
all 548
imp 210 330
all 550
all 551
s 137
+ 553 1
s 419
= 554 555
imp 556 89
all 557
imp 558 89
* 553 5
+ 560 122
= 561 419
* 553 1
+ 563 17
= 564 419
imp 565 214
imp 562 566
imp 559 567
all 568
all 569
all 570
all 571
all 572
all 573
+ 258 1
= 575 419
imp 576 89
all 577
imp 578 89
* 137 122
+ 580 17
= 581 419
imp 582 89
imp 579 583
imp 584 89
= 7 419
imp 586 89
all 587
imp 588 89
+ 453 1
= 590 419
imp 591 89
imp 589 592
imp 593 89
= 122 5
= 17 1
imp 596 89
imp 595 597
imp 598 89
imp 594 599
imp 585 600
all 601
all 602
all 603
all 604
all 605
all 606
imp 314 285
imp 534 608
imp 301 609
all 610
all 611
all 612
all 613
imp 314 282
imp 534 615
all 616
all 617
all 618
all 619
+ 137 302
= 403 621
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 342 628
all 629
all 630
all 631
= 122 0
= 5 17
imp 633 634
= 246 137
imp 636 89
all 637
imp 638 89
= 179 137
imp 640 89
all 641
imp 642 89
+ 455 17
= 644 122
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
imp 639 651
imp 652 89
imp 635 653
imp 654 89
imp 493 368
all 656
imp 657 89
imp 354 658
imp 659 89
imp 660 89
imp 358 661
imp 662 89
imp 510 663
imp 655 664
all 665
all 666
all 667
all 668
= 25 122
imp 670 89
all 671
imp 672 89
imp 367 89
all 674
imp 675 89
imp 673 676
all 677
all 678
all 679
all 676
all 681
= 25 69
imp 683 89
all 684
imp 685 89
imp 250 686
all 687
all 688
imp 202 118
imp 415 690
all 691
all 692
= 48 5
imp 694 89
all 695
imp 696 89
imp 697 201
all 698
imp 235 114
imp 415 700
all 701
all 702
= 70 137
imp 704 89
all 705
imp 706 89
= 70 122
imp 708 89
all 709
imp 710 89
imp 358 354
imp 493 712
all 713
imp 714 89
imp 711 715
imp 716 89
imp 717 89
imp 707 718
imp 719 89
imp 663 114
imp 720 721
all 722
all 723
all 724
all 725
v n8
* 727 419
+ 728 137
v n7
= 729 730
* 727 17
+ 580 732
* 727 1
+ 453 734
v n6
+ 735 736
= 733 737
+ 17 420
* 727 739
* 730 122
+ 740 741
* 419 122
+ 1 743
* 727 744
* 730 5
+ 745 746
+ 747 736
= 742 748
imp 738 749
imp 731 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
all 758
all 759
= 123 137
imp 761 89
all 762
imp 763 89
* 736 122
* 419 17
+ 765 766
* 736 5
+ 768 422
+ 769 137
= 767 770
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 367 783
imp 764 784
all 785
all 786
all 787
all 788
all 784
all 790
all 791
+ 766 453
= 793 465
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 326 803
imp 367 804
all 805
all 806
all 807
* 17 137
+ 809 420
* 17 122
+ 811 422
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 430 819
all 820
all 821
all 822
all 823
+ 156 420
+ 522 422
= 825 826
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 430 833
all 834
all 835
all 836
all 837
* 736 17
+ 839 420
= 840 423
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
imp 521 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 301 853
imp 415 854
imp 720 855
all 856
all 857
all 858
all 859
+ 17 137
+ 861 420
+ 17 122
+ 863 422
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 430
all 872
all 873
all 874
all 875
imp 430 871
all 877
all 878
all 879
all 880
+ 122 17
+ 882 455
= 454 883
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 392
imp 392 890
imp 892 89
imp 891 893
imp 894 89
all 895
all 896
all 897
+ 17 302
= 5 899
imp 900 89
all 901
imp 902 89
imp 463 903
imp 903 463
imp 905 89
imp 904 906
imp 907 89
imp 118 908
all 909
all 910
all 911
+ 863 1
= 913 5
imp 914 89
all 915
imp 916 89
imp 196 917
imp 463 918
all 919
all 920
all 921
+ 5 122
= 179 923
imp 924 89
all 925
imp 926 89
imp 927 118
imp 463 928
all 929
all 930
all 931
imp 673 211
imp 127 201
imp 934 89
imp 933 935
imp 936 89
imp 937 89
all 938
imp 939 89
all 940
all 941
= 419 0
imp 943 89
= 137 0
imp 945 89
= 246 736
imp 947 89
all 948
imp 949 89
+ 51 5
= 951 419
imp 950 952
+ 736 1
= 954 51
imp 955 89
all 956
imp 957 89
imp 958 320
imp 959 89
imp 953 960
imp 961 89
= 246 419
imp 963 89
all 964
imp 965 89
imp 966 636
+ 419 1
= 968 51
imp 969 89
all 970
imp 971 89
imp 972 201
imp 973 89
imp 967 974
imp 975 89
= 281 137
imp 977 89
all 978
imp 979 89
s 765
+ 981 1
+ 137 419
= 982 983
imp 984 89
all 985
imp 986 89
imp 579 987
imp 980 988
imp 976 989
imp 962 990
imp 946 991
imp 944 992
all 993
all 994
all 995
all 996
all 997
all 998
imp 97 235
imp 235 1000
all 1001
imp 1002 89
imp 97 1003
imp 1004 89
imp 1005 89
imp 92 1006
imp 1007 89
all 1008
imp 295 89
* 5 137
* 1 122
+ 1011 1012
= 1013 17
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
hyp
imp 320 89
imp 663 89
all 1023
= 59 736
imp 1025 89
all 1026
imp 1027 89
imp 1028 359
all 1029
imp 1030 89
imp 235 1031
imp 1032 89
imp 1033 89
imp 493 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
spec 681 17 1021
spec 1039 5 1040
* 5 419
* 1 137
+ 1042 1043
= 1044 122
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
+ 137 422
= 840 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 521 1060
imp 1061 89
imp 1062 89
all 1063
= 70 419
imp 1065 89
all 1066
imp 1067 89
imp 493 354
imp 1028 1069
all 1070
imp 1071 89
imp 707 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
* 730 17
+ 1078 768
* 736 1
+ 122 1080
= 1079 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 589 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 639 1094
imp 415 1095
imp 1077 1096
= 70 736
imp 1098 89
all 1099
imp 1100 89
= 59 730
imp 1102 89
all 1103
imp 1104 89
imp 1028 354
imp 1105 1106
all 1107
imp 1108 89
imp 1068 1109
imp 1110 89
imp 1111 89
imp 1101 1112
imp 1113 89
= 7 736
imp 1115 89
all 1116
imp 1117 89
+ 732 746
* 730 1
+ 122 1120
= 1119 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1118 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 966 1134
imp 415 1135
imp 1114 1136
all 1137
= 70 730
imp 1139 89
all 1140
imp 1141 89
= 59 727
imp 1143 89
all 1144
imp 1145 89
imp 1146 712
all 1147
imp 1148 89
imp 711 1149
imp 1150 89
imp 1151 89
imp 1142 1152
imp 1153 89
v n9
* 1155 17
+ 1156 420
= 1157 423
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 521 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 301 1170
imp 415 1171
imp 1154 1172
all 1173
all 1174
spec 859 122 1021
spec 1175 17 1176
spec 1138 1 1177
spec 1097 5 1178
mp 663 1179 1021
imp 1028 494
all 1181
imp 1182 89
imp 358 1183
imp 1184 89
imp 1185 89
imp 493 1186
imp 1187 89
imp 1188 354
spec 1189 1 1021
mp 663 1190 1021
mp 235 1180 1191
= 0 17
imp 1193 89
= 2 122
imp 1195 89
all 1196
imp 1197 89
= 0 1
imp 1199 89
imp 1200 250
imp 107 1201
spec 220 0 1021
spec 1202 17 1203
spec 107 17 1021
mp 1198 1204 1205
refl 0
law 1207
subst 201 0 17 1021 1208
mp 295 1021 1209
intro 1210
mp 1194 1206 1211
mp 301 1192 1212
* 5 736
* 1 419
+ 1214 1215
= 1216 137
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
+ 420 455
= 122 1224
imp 1225 89
all 1226
imp 1227 89
imp 1059 1228
imp 1228 1059
imp 1230 89
imp 1229 1231
+ 420 1
= 1233 122
imp 1234 89
all 1235
imp 1236 89
+ 839 1
= 1238 5
imp 1239 89
all 1240
imp 1241 89
+ 741 768
+ 17 1080
= 1243 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
+ 839 422
= 5 1252
imp 1253 89
all 1254
imp 1255 89
imp 1251 1256
imp 1256 1251
imp 1258 89
imp 1257 1259
imp 1260 89
imp 1242 1261
+ 122 746
+ 17 1120
= 1263 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
= 5 1244
imp 1272 89
all 1273
imp 1274 89
imp 1271 1275
imp 1275 1271
imp 1277 89
imp 1276 1278
imp 1279 89
imp 118 1280
all 1281
spec 911 122 1021
spec 1282 455 1283
spec 1262 17 1284
s 420
+ 1286 1
+ 122 137
= 1287 1288
imp 1289 89
all 1290
imp 1291 89
s 839
+ 1293 1
+ 5 419
= 1294 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 1242
imp 1251 1300
+ 5 736
= 179 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 118
imp 1271 1307
all 1308
spec 931 122 1021
spec 1309 455 1310
spec 1301 17 1311
mp 1059 1312 1021
imp 950 963
imp 958 201
imp 1315 89
imp 1314 1316
imp 1317 89
imp 1318 89
all 1319
= 25 730
imp 1321 89
all 1322
imp 1323 89
= 8 736
imp 1324 1325
+ 730 1
= 1327 17
imp 1328 89
all 1329
imp 1330 89
imp 1331 201
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
spec 941 137 1021
spec 1338 51 1339
= 1294 983
imp 1341 89
all 1342
imp 1343 89
s 741
+ 1345 1
+ 419 736
= 1346 1347
imp 1348 89
all 1349
imp 1350 89
= 575 736
imp 1352 89
all 1353
imp 1354 89
= 281 419
imp 1356 89
all 1357
imp 1358 89
= 246 730
imp 1360 89
all 1361
imp 1362 89
= 951 736
imp 1363 1364
= 1327 51
imp 1366 89
all 1367
imp 1368 89
imp 1369 320
imp 1370 89
imp 1365 1371
imp 1372 89
= 736 0
imp 1374 89
= 730 0
imp 1376 89
= 246 727
imp 1378 89
all 1379
imp 1380 89
+ 51 17
= 1382 730
imp 1381 1383
+ 727 1
= 1385 51
imp 1386 89
all 1387
imp 1388 89
imp 1389 295
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1363 947
imp 1369 201
imp 1395 89
imp 1394 1396
imp 1397 89
+ 158 1
= 1399 736
imp 1400 89
all 1401
imp 1402 89
= 554 730
imp 1404 89
all 1405
imp 1406 89
* 727 137
s 1408
+ 1409 1
+ 736 730
= 1410 1411
imp 1412 89
all 1413
imp 1414 89
imp 1407 1415
imp 1403 1416
imp 1398 1417
imp 1393 1418
imp 1375 1419
imp 1377 1420
= 727 0
imp 1422 89
= 246 1155
imp 1424 89
all 1425
imp 1426 89
= 951 727
imp 1427 1428
+ 1155 1
= 1430 51
imp 1431 89
all 1432
imp 1433 89
imp 1434 320
imp 1435 89
imp 1429 1436
imp 1437 89
imp 1381 1360
imp 1389 201
imp 1440 89
imp 1439 1441
imp 1442 89
= 281 730
imp 1444 89
all 1445
imp 1446 89
+ 555 1
= 1448 727
imp 1449 89
all 1450
imp 1451 89
* 1155 419
s 1453
+ 1454 1
+ 730 727
= 1455 1456
imp 1457 89
all 1458
imp 1459 89
imp 1452 1460
imp 1447 1461
imp 1443 1462
imp 1438 1463
imp 1377 1464
imp 1423 1465
all 1466
= 1155 0
imp 1468 89
v n10
= 246 1470
imp 1471 89
all 1472
imp 1473 89
= 951 1155
imp 1474 1475
+ 1470 1
= 1477 51
imp 1478 89
all 1479
imp 1480 89
imp 1481 320
imp 1482 89
imp 1476 1483
imp 1484 89
imp 1427 1378
imp 1434 201
imp 1487 89
imp 1486 1488
imp 1489 89
= 281 727
imp 1491 89
all 1492
imp 1493 89
= 575 1155
imp 1495 89
all 1496
imp 1497 89
* 1470 122
s 1499
+ 1500 1
+ 727 1155
= 1501 1502
imp 1503 89
all 1504
imp 1505 89
imp 1498 1506
imp 1494 1507
imp 1490 1508
imp 1485 1509
imp 1423 1510
imp 1469 1511
all 1512
all 1513
= 1470 0
imp 1515 89
v n11
= 246 1517
imp 1518 89
all 1519
imp 1520 89
= 951 1470
imp 1521 1522
+ 1517 1
= 1524 51
imp 1525 89
all 1526
imp 1527 89
imp 1528 320
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1474 1424
imp 1481 201
imp 1534 89
imp 1533 1535
imp 1536 89
= 575 1470
imp 1538 89
all 1539
imp 1540 89
* 1517 122
s 1542
+ 1543 1
+ 137 1470
= 1544 1545
imp 1546 89
all 1547
imp 1548 89
imp 1541 1549
imp 980 1550
imp 1537 1551
imp 1532 1552
imp 1469 1553
imp 1516 1554
all 1555
all 1556
all 1557
= 1517 0
imp 1559 89
v n12
= 246 1561
imp 1562 89
all 1563
imp 1564 89
= 951 1517
imp 1565 1566
+ 1561 1
= 1568 51
imp 1569 89
all 1570
imp 1571 89
imp 1572 320
imp 1573 89
imp 1567 1574
imp 1575 89
* 1561 122
s 1577
+ 1578 1
= 1579 983
imp 1580 89
all 1581
imp 1582 89
imp 579 1583
imp 980 1584
imp 976 1585
imp 1576 1586
imp 946 1587
imp 1560 1588
all 1589
all 1590
all 1591
all 1592
spec 998 736 1021
spec 1593 419 1594
spec 1558 137 1595
spec 1514 17 1596
spec 1467 5 1597
spec 1421 1 1598
mp 1375 1599 1021
mp 944 1600 1021
mp 1373 1601 1021
mp 1318 1602 1021
imp 1398 1403
imp 1393 1604
imp 1443 1447
imp 1438 1606
all 1607
spec 1608 5 1021
spec 1605 1 1609
mp 1373 1610 1021
mp 1318 1611 1021
mp 1359 1603 1612
mp 1355 1613 1021
mp 1351 1021 1614
intro 1615
gen 1616
mp 1320 1340 1617
intro 1618
dne 1619
mp 1344 1021 1620
intro 1621
gen 1622
mp 1320 1340 1623
intro 1624
dne 1625
mp 1292 1313 1626
mp 1237 1285 1627
mp 1229 1021 1021
intro 1629
intro 1630
mp 1232 1628 1631
intro 1632
dne 1633
mp 1059 1634 1021
* 5 730
* 1 736
+ 1636 1637
= 1638 419
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
* 17 736
+ 1646 1215
= 1647 137
imp 1648 89
all 1649
imp 1650 89
spec 1643 5 1021
spec 1649 1 1021
+ 1646 1042
= 1654 1
= 1 137
refl 122
law 1657
subst 1656 122 1224 1021 1658
+ 1043 1042
= 1 840
= 840 1
+ 1646 1
+ 1 1646
= 1663 1664
spec 15 1042 1021
spec 1665 1043 1666
+ 1042 455
+ 1646 420
= 1669 1663
= 422 1215
spec 66 137 1021
spec 1671 1 1672
refl 1668
law 1674
subst 1670 455 1043 1673 1675
+ 1 420
= 840 1677
= 1080 1637
spec 66 419 1021
spec 1679 5 1680
refl 1224
law 1682
subst 1678 420 1042 1681 1683
subst 1662 1668 1044 1676 1684
subst 1662 1044 1660 1667 1685
subst 1661 1224 1660 1686 1683
subst 1655 1660 1224 1687 1667
subst 1655 1224 122 1659 1688
mp 1045 1653 1689
intro 1690
mp 1651 1652 1691
intro 1692
mp 1645 1021 1693
intro 1694
gen 1695
mp 1227 1635 1696
intro 1697
dne 1698
intro 1699
mp 1059 1021 1021
intro 1701
intro 1702
mp 1061 1021 1703
intro 1704
dne 1705
mp 1059 1700 1706
intro 1707
mp 521 1021 1021
intro 1709
intro 1710
mp 1061 1021 1711
intro 1712
dne 1713
mp 521 1708 1714
intro 1715
mp 1062 1716 1021
mp 1223 1021 1717
intro 1718
gen 1719
mp 1064 1213 1720
intro 1721
dne 1722
mp 1051 1021 1723
intro 1724
gen 1725
mp 1024 1041 1726
intro 1727
dne 1728
mp 1020 1021 1729
intro 1730
= 302 122
imp 1732 89
all 1733
imp 1734 89
imp 354 358
imp 358 1736
all 1737
imp 1738 89
imp 384 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
imp 663 235
spec 1745 17 1021
= 455 137
imp 1747 89
all 1748
imp 1749 89
= 455 5
imp 1751 89
all 1752
imp 1753 89
imp 235 493
imp 493 1755
all 1756
imp 1757 89
imp 1754 1758
imp 1759 89
imp 1760 89
imp 1750 1761
imp 1762 89
refl 5
law 1764
subst 321 5 0 1021 1765
spec 1008 17 1021
subst 1763 0 5 1766 1767
mp 1744 1746 1768
spec 1049 1 1021
* 0 17
+ 1012 1771
= 1772 5
spec 1015 0 1021
* 0 122
+ 1011 1775
= 1776 1
= 1 453
= 455 1043
spec 66 122 1021
spec 1779 1 1780
refl 302
law 1782
subst 1778 302 1012 1781 1783
+ 1012 0
add0 1012
law 1786
+ 1011 1
= 1776 1788
spec 49 17 1021
refl 1772
law 1791
subst 1789 1771 0 1790 1792
subst 1777 1785 1012 1787 1793
subst 1777 1012 302 1784 1794
subst 1777 302 5 1021 1795
mp 1773 1774 1796
intro 1797
mp 1017 1770 1798
intro 1799
mp 1051 1021 1800
intro 1801
gen 1802
mp 391 1769 1803
intro 1804
dne 1805
mp 1020 1021 1806
intro 1807
mp 1022 1731 1808
intro 1809
dne 1810
mp 1020 1021 1811
intro 1812
= 70 17
imp 1814 89
all 1815
imp 1816 89
imp 354 354
imp 358 1818
all 1819
imp 1820 89
imp 1817 1821
imp 1822 89
imp 1823 89
imp 711 1824
imp 1825 89
spec 1745 5 1021
imp 358 358
imp 235 1828
all 1829
imp 1830 89
imp 1735 1831
imp 1832 89
imp 1833 89
imp 392 1834
imp 1835 89
refl 17
law 1837
subst 296 17 0 1021 1838
spec 244 5 1021
subst 1836 0 17 1839 1840
mp 1826 1827 1841
* 0 137
+ 1843 1012
= 1844 17
imp 1845 89
all 1846
imp 1847 89
spec 1049 0 1021
* 1 17
+ 1775 1850
= 1851 5
spec 1846 1 1021
* 5 122
+ 1843 1854
= 1855 1
= 1 158
= 302 1012
spec 66 17 1021
spec 1858 1 1859
refl 70
law 1861
subst 1857 70 1850 1860 1862
+ 0 1850
spec 3 1850 1021
+ 1 1854
= 1855 1866
spec 49 122 1021
refl 1851
law 1869
subst 1867 1775 0 1868 1870
subst 1856 1864 1850 1865 1871
subst 1856 1850 70 1863 1872
subst 1856 70 5 1021 1873
mp 1852 1853 1874
intro 1875
mp 1848 1849 1876
intro 1877
mp 1051 1021 1878
intro 1879
gen 1880
mp 414 1842 1881
intro 1882
dne 1883
mp 1020 1021 1884
intro 1885
mp 1010 1813 1886
intro 1887
dne 1888
intro 1889
intro 1890
gen 1891
gen 1892
gen 1893
intro 1894
imp 97 359
all 1896
imp 1897 89
imp 235 1898
imp 1899 89
imp 1900 89
imp 97 1901
imp 1902 89
imp 354 1000
all 1904
imp 1905 89
imp 97 1906
imp 1907 89
imp 1908 89
imp 235 1909
imp 1910 89
imp 1903 1911
all 1912
spec 379 0 1021
spec 1913 1 1914
spec 1912 1 1915
spec 244 1 1021
mp 244 1916 1917
gen 1918
mp 1009 1895 1919
intro 1920
s 768
+ 1922 1
= 1923 983
imp 1924 89
all 1925
imp 1926 89
= 982 1922
imp 1928 89
all 1929
imp 1930 89
* 730 137
s 1932
+ 1933 1
s 1078
= 1934 1935
imp 1936 89
all 1937
imp 1938 89
+ 1935 1
= 1940 5
imp 1941 89
all 1942
imp 1943 89
= 1934 5
imp 1945 89
all 1946
imp 1947 89
imp 1944 1948
imp 1939 1949
s 728
+ 1951 1
= 1952 17
imp 1953 89
all 1954
imp 1955 89
= 1952 5
imp 1957 89
all 1958
imp 1959 89
imp 118 1960
imp 1956 1961
all 1962
s 422
s 766
spec 135 1965 1021
spec 1963 1964 1966
spec 1950 1288 1967
+ 765 1
= 1969 768
imp 1970 89
all 1971
imp 1972 89
+ 1932 1
= 1974 5
imp 1975 89
all 1976
imp 1977 89
= 1934 6
imp 1979 89
all 1980
imp 1981 89
imp 1978 1982
spec 185 766 1021
spec 1983 422 1984
= 954 736
imp 1986 89
all 1987
imp 1988 89
= 1327 730
imp 1990 89
all 1991
imp 1992 89
= 138 5
imp 1994 89
all 1995
imp 1996 89
= 1974 746
imp 1998 89
all 1999
imp 2000 89
imp 1997 2001
imp 1993 2002
= 1385 727
imp 2004 89
all 2005
imp 2006 89
+ 732 1
* 727 5
= 2008 2009
imp 2010 89
all 2011
imp 2012 89
imp 118 2013
imp 2007 2014
all 2015
= 1430 122
imp 2017 89
all 2018
imp 2019 89
+ 1156 1
= 2021 158
imp 2022 89
all 2023
imp 2024 89
imp 118 2025
imp 2020 2026
all 2027
all 2028
spec 167 419 1021
spec 2029 419 2030
spec 2016 17 2031
spec 2003 1 2032
spec 102 419 1021
mp 1989 2033 2034
= 575 6
imp 2036 89
all 2037
imp 2038 89
= 554 6
imp 2040 89
all 2041
imp 2042 89
imp 2043 1997
spec 349 17 1021
spec 2044 1 2045
= 554 5
imp 2047 89
all 2048
imp 2049 89
= 419 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1021
spec 14 51 2055
+ 5 51
= 1 2057
= 2057 1
+ 1 0
s 2060
+ 5 0
s 2062
= 2063 203
add0 1
law 2065
refl 2061
law 2067
subst 2064 2060 1 2066 2068
addS 1 0
law 2070
subst 2059 2061 203 2069 2071
refl 2054
law 2073
subst 2058 2054 203 2072 2074
subst 2053 2054 246 2056 2075
refl 203
law 2077
subst 2052 203 246 2076 2078
= 1 951
mp 967 1021 1021
intro 2081
intro 2082
mp 975 1021 2083
intro 2084
dne 2085
= 0 137
imp 2087 89
= 2 419
imp 2089 89
all 2090
imp 2091 89
spec 1202 137 1203
spec 107 137 1021
mp 2092 2093 2094
subst 201 0 137 1021 1208
mp 945 1021 2096
intro 2097
mp 2088 2095 2098
mp 966 2086 2099
refl 246
law 2101
subst 2080 246 137 2100 2102
subst 2051 246 203 2079 2103
subst 2050 137 203 2104 1021
mp 2039 2046 2105
mp 131 2035 2106
mp 1973 1985 2107
mp 1931 1968 2108
+ 69 951
+ 2110 1
= 2111 983
imp 2112 89
all 2113
imp 2114 89
= 1923 2110
imp 2116 89
all 2117
imp 2118 89
+ 522 1382
= 1940 2120
imp 2121 89
all 2122
imp 2123 89
+ 2120 1
= 2125 5
imp 2126 89
all 2127
imp 2128 89
imp 2129 1944
imp 2124 2130
* 727 122
s 2132
+ 2133 1
= 2134 17
imp 2135 89
all 2136
imp 2137 89
= 2134 5
imp 2139 89
all 2140
imp 2141 89
imp 118 2142
imp 2138 2143
all 2144
+ 59 246
spec 135 1964 1021
spec 2145 2146 2147
spec 2131 1288 2148
= 1964 2146
= 1922 1
imp 2151 1944
spec 120 1964 1021
spec 2152 2146 2153
* 951 1
s 2155
* 1382 5
s 2157
= 2158 1
+ 1 64
+ 51 2160
= 1 2110
= 2110 1
+ 64 246
* 5 17
+ 2165 951
= 2166 1
+ 64 1
+ 51 2168
+ 2165 5
+ 51 2170
= 2171 246
+ 2165 1
+ 1 2165
= 2173 2174
spec 15 64 1021
spec 2175 1 2176
refl 2169
law 2178
subst 2172 2168 2160 2177 2179
+ 2165 246
+ 51 2173
= 2181 2182
+ 811 8
+ 811 1
+ 5 2185
= 2184 2186
all 2187
spec 34 64 1021
spec 2188 51 2189
spec 2183 1 2190
subst 2167 2169 2161 2180 2191
+ 1 951
= 2110 2193
= 70 1850
spec 66 5 1021
spec 2195 1 2196
refl 2146
law 2198
subst 2194 59 64 2197 2199
subst 2163 2164 2161 2192 2200
subst 2162 2146 2161 2201 2199
+ 2160 51
+ 5 2165
+ 2204 51
= 2205 1
+ 51 64
+ 1 2207
+ 5 246
+ 51 8
= 2209 2210
spec 34 1 1021
spec 33 51 2212
spec 2211 64 2213
+ 64 51
+ 1 2215
+ 2165 51
+ 5 2217
= 2218 8
spec 2175 51 2176
refl 2216
law 2221
subst 2219 2215 2207 2220 2222
+ 2204 1
+ 5 2173
= 2224 2225
spec 23 1 1021
spec 22 64 2227
spec 2226 51 2228
subst 2206 2216 2208 2223 2229
subst 2206 2208 2161 2214 2230
s 2160
= 1 2205
+ 2160 0
s 2234
+ 2204 0
s 2236
= 2237 203
add0 2160
law 2239
refl 2235
law 2241
subst 2238 2234 2160 2240 2242
addS 2160 0
law 2244
subst 2206 2235 2232 2243 2245
refl 2203
law 2247
subst 2233 2203 2232 2246 2248
= 2158 203
= 2157 1
+ 55 59
* 51 5
+ 2253 69
= 2254 1
+ 1 59
+ 5 69
= 2257 8
refl 2256
law 2259
subst 2258 59 64 2197 2260
+ 1 69
= 2254 2262
spec 56 1 1021
refl 2252
law 2265
subst 2263 55 1 2264 2266
subst 2255 2256 2160 2261 2267
* 1382 1
+ 55 70
= 2269 2270
= 2155 2252
all 2272
spec 80 51 1021
spec 2273 5 2274
spec 2271 1 2275
subst 2251 2252 2160 2268 2276
refl 2156
law 2278
subst 2250 2155 2160 2277 2279
subst 2159 2232 2203 2249 2280
subst 2159 2203 2161 2231 2281
subst 2159 2161 2146 2202 2282
= 1922 203
= 768 64
= 1 1382
mp 953 1021 1021
intro 2287
intro 2288
mp 961 1021 2289
intro 2290
dne 2291
= 0 419
imp 2293 89
= 2 736
imp 2295 89
all 2296
imp 2297 89
spec 1202 419 1203
spec 107 419 1021
mp 2298 2299 2300
subst 201 0 419 1021 1208
mp 943 1021 2302
intro 2303
mp 2294 2301 2304
mp 950 2292 2305
refl 951
law 2307
subst 2286 951 419 2306 2308
refl 422
law 2310
subst 2285 419 951 2309 2311
refl 1964
law 2313
subst 2284 422 2155 2312 2314
subst 2151 2156 2146 2283 2315
mp 2150 2154 2316
mp 2119 2149 2317
+ 983 1
= 2319 983
imp 2320 89
all 2321
imp 2322 89
= 2125 1347
imp 2324 89
all 2325
imp 2326 89
+ 1347 1
= 2328 5
imp 2329 89
all 2330
imp 2331 89
imp 2332 2129
imp 2327 2333
+ 51 122
+ 580 2335
+ 2336 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
= 2337 5
imp 2342 89
all 2343
imp 2344 89
imp 118 2345
imp 2341 2346
all 2347
spec 135 2146 1021
spec 2348 1288 2349
spec 2334 1288 2350
+ 951 1
= 2352 419
imp 2353 89
all 2354
imp 2355 89
= 523 419
imp 2357 89
all 2358
imp 2359 89
+ 1382 1
= 2361 5
imp 2362 89
all 2363
imp 2364 89
+ 419 5
= 2125 2366
imp 2367 89
all 2368
imp 2369 89
imp 2365 2370
imp 2360 2371
+ 580 1
= 2373 736
imp 2374 89
all 2375
imp 2376 89
+ 581 1
+ 736 5
= 2378 2379
imp 2380 89
all 2381
imp 2382 89
imp 118 2383
imp 2377 2384
all 2385
* 419 137
+ 2387 1
= 2388 122
imp 2389 89
all 2390
imp 2391 89
+ 2387 17
+ 2393 1
= 2394 145
imp 2395 89
all 2396
imp 2397 89
imp 118 2398
imp 2392 2399
all 2400
all 2401
spec 154 59 1021
spec 2402 122 2403
spec 2386 246 2404
spec 2372 137 2405
mp 980 2406 1021
= 951 1
imp 2408 2365
spec 120 246 1021
spec 2409 137 2410
mp 636 2411 2100
mp 2356 2407 2412
mp 2115 2351 2413
= 1288 1288
= 983 1
imp 2416 2332
spec 120 1288 1021
spec 2417 1288 2418
refl 1288
law 2420
mp 2415 2419 2421
mp 2323 2414 2422
mp 2115 2318 2423
mp 1927 2109 2424
intro 2425
intro 2426
intro 2427
intro 2428
intro 2429
intro 2430
gen 2431
gen 2432
gen 2433
gen 2434
gen 2435
gen 2436
mp 999 1921 2437
intro 2438
imp 131 89
= 8 122
imp 2441 89
all 2442
imp 2443 89
imp 2440 2444
spec 216 5 1021
spec 2445 1 2446
mp 210 2447 1021
imp 764 670
imp 142 201
imp 2450 89
imp 2449 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
spec 2454 1 1021
intro 1021
mp 933 1021 2458
mp 127 1021 1021
intro 2460
dne 2461
intro 2462
mp 934 2459 2463
intro 2464
mp 937 2457 2465
intro 2466
mp 2456 1021 2467
intro 2468
gen 2469
mp 213 2448 2470
intro 2471
dne 2472
mp 940 1021 2473
intro 2474
= 2060 5
imp 214 2476
= 0 0
imp 118 2478
imp 2479 89
imp 2477 2480
imp 2481 89
spec 938 0 1021
= 2062 1
spec 224 1 1021
spec 223 5 2485
mp 214 2486 1021
mp 118 2487 1021
subst 2484 1 5 2488 2066
intro 2489
mp 2477 1021 2490
intro 1208
mp 2479 2491 2492
intro 2493
mp 2482 2483 2494
intro 2495
mp 940 1021 2496
intro 2497
mp 210 2475 2498
intro 2499
dne 2500
gen 2501
gen 2502
mp 942 2439 2503
intro 2504
= 179 17
imp 2506 89
all 2507
imp 2508 89
spec 191 5 1021
+ 923 1
= 2511 17
imp 2512 89
all 2513
imp 2514 89
= 575 861
imp 2516 89
all 2517
imp 2518 89
+ 861 1
= 2520 5
imp 2521 89
all 2522
imp 2523 89
= 575 5
imp 2525 89
all 2526
imp 2527 89
imp 2524 2528
imp 2519 2529
= 554 17
imp 2531 89
all 2532
imp 2533 89
imp 118 2050
imp 2534 2535
all 2536
spec 135 6 1021
spec 2537 42 2538
spec 2530 5 2539
mp 927 2540 1021
imp 196 2524
imp 439 2542
+ 122 768
= 2544 1244
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
+ 17 419
+ 2552 1
= 2553 5
imp 2554 89
all 2555
imp 2556 89
imp 196 2557
imp 2551 2558
all 2559
spec 921 17 1021
spec 2560 1 2561
spec 2543 5 2562
= 739 1052
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 446 2570
+ 17 768
= 2572 1081
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2551 2579
all 2580
spec 475 17 1021
spec 2581 5 2582
spec 2571 1 2583
mp 463 2584 1021
mp 472 2563 2585
imp 2440 280
spec 551 5 1021
spec 2587 1 2588
mp 210 2589 1021
mp 330 2586 2590
mp 2515 2541 2591
mp 2509 2510 2592
intro 2593
dne 2594
intro 2595
intro 2596
gen 2597
gen 2598
gen 2599
mp 932 2505 2600
intro 2601
= 25 178
imp 2603 89
all 2604
imp 2605 89
= 123 258
imp 2607 89
all 2608
imp 2609 89
imp 2528 131
imp 2610 2611
= 138 17
imp 2613 89
all 2614
imp 2615 89
imp 118 1997
imp 2616 2617
all 2618
spec 135 5 1021
spec 2619 6 2620
spec 2612 1 2621
spec 112 5 1021
mp 2606 2622 2623
mp 196 2624 1021
+ 1288 1
= 2626 17
imp 2627 89
all 2628
imp 2629 89
= 169 17
imp 2631 89
all 2632
imp 2633 89
= 2626 145
imp 2635 89
all 2636
imp 2637 89
= 2319 143
imp 2639 89
all 2640
imp 2641 89
= 144 5
imp 2643 89
all 2644
imp 2645 89
= 2319 5
imp 2647 89
all 2648
imp 2649 89
imp 2646 2650
imp 2642 2651
= 2328 17
imp 2653 89
all 2654
imp 2655 89
imp 118 2332
imp 2656 2657
all 2658
spec 135 863 1021
spec 2659 25 2660
spec 2652 5 2661
= 123 122
imp 2663 89
all 2664
imp 2665 89
= 138 137
imp 2667 89
all 2668
imp 2669 89
= 968 5
imp 2671 89
all 2672
imp 2673 89
+ 137 5
= 2319 2675
imp 2676 89
all 2677
imp 2678 89
imp 2674 2679
imp 2670 2680
= 968 419
imp 2682 89
all 2683
imp 2684 89
+ 419 17
+ 2686 1
= 2687 2366
imp 2688 89
all 2689
imp 2690 89
imp 118 2691
imp 2685 2692
all 2693
= 954 122
imp 2695 89
all 2696
imp 2697 89
+ 736 17
+ 2699 1
= 2700 145
imp 2701 89
all 2702
imp 2703 89
imp 118 2704
imp 2698 2705
all 2706
all 2707
spec 154 17 1021
spec 2708 17 2709
spec 2694 122 2710
spec 2681 1 2711
spec 102 17 1021
mp 2666 2712 2713
= 422 5
imp 2715 89
all 2716
imp 2717 89
imp 202 2674
imp 2718 2719
spec 692 122 1021
spec 2720 1 2721
+ 143 422
= 421 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 1754
imp 1754 2730
imp 2732 89
imp 2731 2733
+ 419 768
+ 2686 1080
= 2735 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 2718
imp 2718 2743
imp 2745 89
imp 2744 2746
imp 2747 89
+ 882 1120
= 1263 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
= 1080 5
imp 2757 89
all 2758
imp 2759 89
imp 2756 2760
imp 2760 2756
imp 2762 89
imp 2761 2763
imp 2764 89
all 2765
spec 897 122 1021
spec 2766 17 2767
spec 2748 1 2768
mp 2731 1021 1021
intro 2770
intro 2771
mp 2734 2769 2772
intro 2773
dne 2774
= 2735 1244
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
= 1 145
refl 25
law 2784
subst 2783 25 5 1021 2785
subst 2782 5 25 2786 1021
mp 2730 2775 2787
mp 1754 2722 2788
mp 202 2789 1021
mp 1997 2714 2790
mp 2638 2662 2791
= 145 1
imp 2793 2646
spec 120 25 1021
spec 2794 5 2795
mp 115 2796 1021
mp 2634 2792 2797
intro 2798
= 575 17
imp 2800 89
all 2801
imp 2802 89
= 122 1
imp 2804 89
imp 2050 2805
spec 199 17 1021
spec 2806 5 2807
mp 2803 2808 1021
+ 17 0
+ 122 0
= 2811 1
= 2811 123
= 1 5
refl 1
law 2815
subst 2814 1 0 1021 2816
refl 2810
law 2818
subst 2813 0 1 2817 2819
subst 2812 25 5 1021 2820
= 1 2811
add0 17
law 2823
subst 2822 2810 17 2824 2819
subst 2804 2810 5 2821 2825
mp 37 2809 2826
intro 2827
mp 202 2799 2828
mp 2630 1021 2829
intro 2830
gen 2831
mp 117 2625 2832
intro 2833
dne 2834
intro 2835
intro 2836
gen 2837
gen 2838
gen 2839
mp 922 2602 2840
intro 2841
= 17 465
imp 2843 89
all 2844
imp 2845 89
= 122 1052
imp 2847 89
all 2848
imp 2849 89
spec 2848 1 1021
= 143 138
= 1 420
refl 455
law 2854
subst 2853 455 5 1021 2855
refl 145
law 2857
subst 2852 5 455 2856 2858
= 1 143
subst 2860 145 17 1021 2858
subst 2804 145 465 2859 2861
mp 2843 2851 2862
intro 2863
mp 2850 1021 2864
intro 2865
gen 2866
mp 1753 2788 2867
intro 2868
dne 2869
mp 2846 1021 2870
intro 2871
gen 2872
mp 117 1021 2873
intro 2874
dne 2875
intro 2876
mp 904 1021 2877
subst 321 5 899 1021 1765
= 455 453
imp 2880 89
all 2881
imp 2882 89
+ 137 766
+ 2884 422
= 421 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 2883
imp 2883 2892
imp 2894 89
imp 2893 2895
spec 2748 302 2768
mp 2894 1021 1021
intro 2898
intro 2899
mp 2896 2897 2900
intro 2901
dne 2902
= 302 302
spec 2881 1 1021
mp 2904 2905 1783
intro 2906
mp 2883 2903 2907
subst 2782 899 5 2879 2908
mp 430 1021 2909
intro 2910
gen 2911
mp 902 1021 2912
intro 2913
dne 2914
intro 2915
mp 905 2878 2916
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
mp 912 2842 2922
intro 2923
+ 0 455
= 464 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
+ 0 422
= 739 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 1754
spec 417 17 1021
spec 2941 1 2942
+ 882 453
+ 2811 455
= 2944 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
+ 863 420
+ 2810 422
= 2953 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
= 431 2933
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2961 2968
+ 861 768
+ 863 1080
= 2970 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
+ 137 768
= 2979 1081
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2978 2986
all 2987
+ 861 746
+ 863 1120
= 2989 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
+ 137 746
= 2998 1121
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2997 3005
all 3006
all 3007
spec 875 17 1021
spec 3008 1 3009
spec 2988 0 3010
spec 2969 5 3011
+ 137 122
+ 3013 420
= 3014 432
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
= 1 2810
add0 5
law 3023
refl 2062
law 3025
subst 3022 2062 5 3024 3026
refl 8
law 3028
spec 2571 8 2583
mp 890 3030 1021
subst 2570 8 8 3029 3031
subst 3021 5 2062 3027 3032
mp 2952 3012 3033
mp 2932 2943 3034
intro 3035
mp 891 1021 3036
= 2944 465
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
+ 3013 422
= 739 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3021 3052
spec 2581 8 2582
spec 3053 5 3054
+ 137 0
+ 3056 422
= 739 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 2968 2961
imp 2986 2978
all 3066
imp 3005 2997
all 3068
all 3069
spec 880 17 1021
spec 3070 1 3071
spec 3067 0 3072
spec 3065 5 3073
imp 1754 2940
spec 488 17 1021
spec 3075 1 3076
mp 392 3077 1021
mp 2932 3074 3078
subst 3064 8 8 3029 3079
subst 3021 2062 5 3024 3080
mp 3044 3055 3081
intro 3082
mp 892 3037 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 898 2924 3088
intro 3089
+ 122 419
+ 3091 768
+ 1288 1080
= 3092 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 137 736
+ 3101 746
+ 983 1120
= 3102 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
+ 3091 839
= 3111 3093
imp 3112 89
all 3113
imp 3114 89
spec 3108 5 1021
spec 3113 1 1021
= 3111 1
+ 17 421
+ 419 839
+ 122 3120
= 3121 1
+ 17 423
+ 122 2979
= 3124 1
+ 1215 863
+ 1288 768
= 1 3127
= 3127 1
+ 863 1215
+ 1288 1214
= 3131 1
+ 1215 122
+ 17 3133
+ 1214 1
+ 122 3135
+ 1214 123
= 3136 3137
+ 137 8
+ 5 138
= 3139 3140
all 3141
spec 34 17 1021
spec 3142 1215 3143
spec 3138 122 3144
+ 122 1215
+ 17 3146
+ 137 1214
+ 122 3148
= 3149 123
+ 1 137
= 138 3151
spec 15 122 1021
spec 3152 1215 3153
refl 3147
law 3155
subst 3150 3146 3133 3154 3156
+ 122 138
= 2626 3158
+ 2675 1
= 3160 3139
all 3161
spec 23 17 1021
spec 3162 122 3163
spec 3159 1215 3164
subst 3132 3147 3134 3157 3165
subst 3132 3134 3126 3145 3166
= 3127 2626
spec 1679 1 1680
refl 864
law 3170
subst 3168 422 1215 3169 3171
subst 3129 3130 3126 3167 3172
subst 3128 864 3126 3173 3171
= 3124 123
= 2979 1
= 2979 138
refl 423
law 3178
subst 3177 422 1215 3169 3179
subst 3176 3146 3133 3154 3180
refl 3123
law 3182
subst 3175 423 3133 3181 3183
subst 3125 3134 3126 3145 3184
subst 3125 3126 864 3174 3185
= 3121 123
refl 3119
law 3188
subst 3187 421 423 1021 3189
subst 3122 3123 864 3186 3190
+ 1042 861
= 1 3121
+ 1042 137
+ 17 3194
+ 122 1663
+ 1646 123
= 3196 3197
spec 3142 1042 3143
spec 3198 137 3199
= 3120 1
+ 137 1042
+ 1 419
= 968 3203
spec 15 137 1021
spec 3204 1042 3205
= 3120 968
refl 421
law 3208
subst 3207 420 1042 1681 3209
subst 3201 3202 3194 3206 3210
subst 3187 421 3194 3211 3189
subst 3122 3195 3192 3200 3212
subst 3193 3119 3192 3213 3189
+ 861 1042
+ 3091 1646
= 3216 1
+ 17 3202
+ 419 1646
+ 122 3219
= 3220 123
refl 3218
law 3222
subst 3221 3202 3194 3206 3223
+ 3091 1
+ 122 968
= 3225 3226
spec 3162 137 3163
spec 3227 1042 3228
subst 3217 3218 3195 3224 3229
subst 3217 3195 3192 3200 3230
= 3111 3225
refl 862
law 3233
subst 3232 420 1042 1681 3234
subst 3118 3215 3192 3231 3235
subst 3118 3192 3119 3214 3236
subst 3118 3119 864 3191 3237
mp 865 3117 3238
intro 3239
mp 3115 3116 3240
intro 3241
mp 3110 1021 3242
intro 3243
gen 3244
mp 426 1021 3245
intro 3246
dne 3247
mp 3100 1021 3248
intro 3249
gen 3250
mp 429 1021 3251
intro 3252
dne 3253
intro 3254
gen 3255
gen 3256
gen 3257
gen 3258
mp 881 3090 3259
intro 3260
+ 137 1080
= 2735 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
+ 736 746
+ 419 1120
= 3270 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
= 3120 3262
imp 3279 89
all 3280
imp 3281 89
spec 3276 5 1021
spec 3280 1 1021
= 3119 3123
+ 1 3120
+ 1 2979
= 3286 3287
= 3120 2979
imp 3288 3289
+ 736 741
+ 1 3291
= 3292 13
= 3291 5
imp 3293 3294
all 3295
spec 46 421 1021
spec 3296 423 3297
spec 3290 17 3298
= 1 3124
subst 3300 3123 3126 3185 3183
subst 3129 3126 3123 3301 3173
subst 3118 864 3123 3302 1021
= 1 3111
subst 3304 862 3192 3236 3234
subst 3122 3192 862 3305 3213
subst 3122 862 3123 3303 3306
mp 3285 3299 3307
mp 424 3284 3308
intro 3309
mp 3282 3283 3310
intro 3311
mp 3278 1021 3312
intro 3313
gen 3314
mp 867 1021 3315
intro 3316
dne 3317
mp 3269 1021 3318
intro 3319
gen 3320
mp 870 1021 3321
intro 3322
dne 3323
intro 3324
gen 3325
gen 3326
gen 3327
gen 3328
mp 876 3261 3329
intro 3330
= 1079 3262
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 589 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
+ 419 1080
= 1079 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
= 302 419
imp 3355 89
all 3356
imp 3357 89
= 302 137
imp 3359 89
all 3360
imp 3361 89
imp 493 358
imp 1028 3363
all 3364
imp 3365 89
imp 3362 3366
imp 3367 89
imp 3368 89
imp 3358 3369
imp 3370 89
imp 1028 235
imp 1105 3372
all 3373
imp 3374 89
imp 493 3375
imp 3376 89
imp 3377 89
imp 1028 3378
imp 3379 89
all 1129
imp 3381 89
imp 966 3382
imp 3380 3383
imp 1146 359
all 3385
imp 3386 89
imp 235 3387
imp 3388 89
imp 3389 89
imp 1105 3390
imp 3391 89
+ 1156 453
= 3393 465
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 326 3403
imp 3392 3404
all 3405
spec 807 137 1021
spec 3406 122 3407
spec 3384 17 3408
mp 3371 3409 1021
mp 639 3410 1021
= 1119 3271
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 1118 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 1 2165
imp 943 3425
+ 1080 5
= 3427 811
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 1118 3432
imp 3433 89
imp 950 3434
imp 3435 89
imp 3426 3436
imp 3437 89
imp 3438 89
all 3439
= 1 811
imp 320 3441
* 122 137
= 331 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 330 3448
imp 3449 89
imp 326 3450
imp 3451 89
imp 3442 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
spec 346 64 1021
spec 3457 137 3458
= 7 730
imp 3460 89
all 3461
imp 3462 89
+ 1156 2009
+ 736 734
= 3464 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3463 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
spec 3476 1 1021
mp 3435 1021 1021
intro 3480
intro 3481
mp 3437 1021 3482
intro 3483
dne 3484
mp 950 3485 1021
mp 1118 1021 1021
intro 3487
intro 3488
mp 3433 3486 3489
intro 3490
dne 3491
mp 1118 1021 3492
* 727 3443
+ 3494 746
= 3495 3271
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
+ 3494 1120
= 1119 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 1155 122
+ 3511 2009
* 137 419
* 1155 3513
+ 3514 734
= 3512 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
+ 3514 2009
+ 17 734
= 3523 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
= 3512 3524
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3531 3538
imp 3522 3539
* 1470 137
* 1155 5
+ 3541 3542
* 1155 1
+ 122 3544
= 3543 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
+ 122 3542
+ 17 3544
= 3553 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 3543 3554
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3561 3568
imp 3552 3569
all 3570
* 736 2165
* 1470 5
+ 137 3573
* 1470 1
+ 122 3575
= 3574 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
+ 122 3573
+ 17 3575
= 3584 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 3574 3585
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3592 3599
imp 3583 3600
all 3601
all 3602
spec 451 419 1021
spec 3603 1080 3604
spec 3571 3572 3605
spec 3540 122 3606
+ 17 746
+ 3443 1120
= 3608 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
+ 122 2009
+ 3513 734
= 3617 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
+ 811 2009
* 17 3513
+ 3627 734
= 3626 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3625 3635
+ 137 3542
= 3637 3545
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
+ 809 3542
+ 811 3544
= 3645 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3644 3653
all 3654
+ 809 3573
+ 811 3575
= 3656 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3583 3664
all 3665
all 3666
spec 823 419 1021
spec 3667 1 3668
spec 3655 2165 3669
spec 3636 736 3670
imp 1374 3441
+ 1120 5
= 3673 3443
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3463 3678
imp 3679 89
imp 1363 3680
imp 3681 89
imp 3672 3682
imp 3683 89
+ 17 2009
= 3685 3618
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3684 3692
= 1 3443
imp 320 3694
= 331 3513
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 330 3700
imp 3701 89
imp 326 3702
imp 3703 89
imp 3695 3704
imp 3705 89
* 419 736
+ 3707 302
= 403 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3706 3715
all 3716
spec 631 2165 1021
spec 3717 419 3718
spec 3693 1 3719
mp 3438 3720 1021
mp 3616 3671 3721
mp 3510 3607 3722
* 730 419
+ 3724 734
= 3685 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
* 768 17
* 1078 122
= 3734 1
* 5 1646
* 730 811
= 1 3737
= 3737 1
* 5 839
* 17 741
= 3741 70
* 1 730
= 1120 3743
spec 66 736 1021
spec 3744 17 3745
refl 3740
law 3747
subst 3742 839 1646 3746 3748
* 1214 17
* 17 730
* 3751 1
* 17 1120
= 3752 3753
* 158 1
* 122 59
= 3755 3756
all 3757
spec 86 5 1021
spec 3758 736 3759
spec 3754 17 3760
= 3734 1012
spec 3744 5 3745
refl 3733
law 3764
subst 3762 768 1214 3763 3765
= 1 3734
* 1078 1
* 730 70
= 3768 3769
* 2009 1
* 727 59
= 3771 3772
all 3773
spec 86 736 1021
spec 3774 5 3775
spec 3770 17 3776
subst 3767 3733 3572 3777 3765
subst 3739 3733 3750 3766 3778
subst 3739 3750 3740 3761 3779
subst 3739 3740 3736 3749 3780
refl 3572
law 3782
subst 3738 3572 3736 3781 3783
* 3751 122
= 3785 1
subst 3786 3740 3736 3749 3761
subst 3735 3750 3736 3787 3766
subst 3735 3736 3572 3784 3788
+ 2132 746
+ 736 1120
= 3790 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
* 1155 137
+ 3799 2009
+ 730 734
= 3800 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
* 3799 17
+ 3809 2009
+ 1078 734
= 3810 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3808 3818
* 1470 419
+ 3820 3542
= 3821 3545
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
* 3820 17
+ 3829 3542
+ 522 3544
= 3830 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3828 3838
all 3839
+ 156 3573
+ 522 3575
= 3841 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3583 3849
all 3850
all 3851
spec 837 419 1021
spec 3852 768 3853
spec 3840 137 3854
spec 3819 17 3855
mp 3798 3856 1021
subst 3732 3733 3572 3789 3857
subst 3531 156 122 1021 3858
mp 3502 3723 3859
mp 3418 3493 3860
intro 3861
mp 3421 3479 3862
intro 3863
mp 3478 1021 3864
intro 3865
gen 3866
mp 3440 3459 3867
intro 3868
dne 3869
mp 3424 1021 3870
intro 3871
gen 3872
mp 3354 3411 3873
intro 3874
dne 3875
mp 3344 1021 3876
intro 3877
gen 3878
mp 414 1021 3879
intro 3880
dne 3881
intro 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
gen 3888
mp 860 3331 3889
intro 3890
+ 743 768
+ 580 1080
= 3892 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
* 736 137
+ 3901 746
+ 2387 1120
= 3902 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
* 736 522
+ 743 3911
= 3912 3893
imp 3913 89
all 3914
imp 3915 89
spec 3908 69 1021
* 419 69
+ 156 3918
* 419 70
+ 522 3920
= 3919 3921
spec 3914 70 1021
= 3912 1
* 421 17
* 3120 122
= 3926 1
* 423 17
* 2979 122
= 3929 1
* 17 419
* 1 3931
+ 3932 811
* 736 158
+ 580 3934
= 1 3935
= 3935 1
+ 811 3932
+ 3443 1
+ 1 3443
= 3939 3940
spec 15 811 1021
spec 3941 3932 3942
+ 811 3920
+ 3443 3934
= 3945 3939
= 3934 1
* 419 1850
* 736 1854
= 3949 1
* 1 766
* 5 765
= 3952 59
spec 1679 17 1680
refl 3951
law 3955
subst 3953 766 3931 3954 3956
* 1215 17
* 1214 1
* 5 1080
= 3959 3960
spec 86 1 1021
spec 85 419 3962
spec 3961 17 3963
* 422 17
* 768 122
= 3966 1012
refl 3965
law 3968
subst 3967 422 1215 3169 3969
= 1 3966
* 768 1
* 736 59
= 3972 3973
* 746 1
* 730 59
= 3975 3976
all 3977
spec 86 419 1021
spec 3978 1 3979
spec 3974 17 3980
subst 3971 3965 3948 3981 3969
subst 3950 3965 3958 3970 3982
subst 3950 3958 3951 3964 3983
subst 3950 3951 3932 3957 3984
= 3934 1080
refl 3920
law 3987
subst 3986 70 1850 1860 3988
subst 3947 3948 3932 3985 3989
refl 3944
law 3991
subst 3946 3920 3932 3990 3992
+ 1 3934
= 3935 3994
spec 1779 17 1780
refl 3921
law 3997
subst 3995 522 811 3996 3998
subst 3937 3944 3938 3993 3999
subst 3937 3938 3933 3943 4000
subst 3936 3921 3933 4001 3998
* 3133 17
+ 1214 137
* 4004 122
= 4005 1
+ 3958 522
* 1214 122
+ 4008 580
= 4009 1
+ 3932 522
* 122 736
* 5 4012
+ 4013 580
+ 4013 1
= 4014 4015
refl 4011
law 4017
subst 4016 522 811 3996 4018
+ 1 580
= 4009 4020
= 4008 1
subst 4022 3951 3932 3957 3964
refl 4007
law 4024
subst 4021 3958 3932 4023 4025
subst 4010 4011 3933 4019 4026
* 4004 1
+ 3959 455
= 4028 4029
+ 3751 5
* 4031 1
+ 3752 59
= 4032 4033
all 4034
spec 80 1215 1021
spec 4035 122 4036
spec 4030 17 4037
subst 4006 4007 3933 4027 4038
= 3929 1012
refl 3928
law 4041
subst 4040 423 3133 3181 4042
subst 3930 4003 3933 4039 4043
subst 3930 3933 3921 4002 4044
= 3926 1012
refl 3925
law 4047
subst 4046 421 423 1021 4048
subst 3927 3928 3921 4045 4049
* 5 3931
+ 4051 809
= 1 3926
* 3194 17
+ 1646 419
* 4055 122
= 4056 1
* 1042 17
+ 4058 156
* 1646 122
+ 4060 743
= 4061 1
+ 4051 156
* 17 4012
+ 4064 743
+ 4064 1
= 4065 4066
spec 1671 17 1672
refl 4063
law 4069
subst 4067 156 809 4068 4070
= 4061 744
= 4060 1
* 5 766
* 17 765
= 4075 70
refl 4074
law 4077
subst 4076 766 3931 3954 4078
* 1646 1
* 17 1080
= 4080 4081
spec 3758 419 3759
spec 4082 17 4083
subst 4073 4074 4051 4079 4084
refl 4059
law 4086
subst 4072 4058 4051 4085 4087
subst 4062 4063 4052 4071 4088
* 4055 1
+ 4080 422
= 4090 4091
* 122 730
+ 4093 5
* 4094 1
* 4093 1
+ 4096 59
= 4095 4097
all 4098
spec 80 1042 1021
spec 4099 137 4100
spec 4092 17 4101
subst 4057 4059 4052 4089 4102
subst 4046 421 3194 3211 4048
subst 3927 4054 4052 4103 4104
subst 4053 3925 4052 4105 4048
+ 809 4051
* 122 419
+ 4108 1
+ 1 4108
= 4109 4110
spec 15 809 1021
spec 4111 4051 4112
+ 809 3918
+ 4108 3911
= 4115 4109
= 3911 1
* 419 2165
* 736 811
= 4119 1
* 420 17
* 839 122
= 4122 1012
refl 4121
law 4124
subst 4123 420 1042 1681 4125
= 1 4122
* 839 1
* 736 70
= 4128 4129
spec 3978 5 3979
spec 4130 17 4131
subst 4127 4121 4118 4132 4125
subst 4120 4121 4058 4126 4133
subst 4120 4058 4074 4084 4134
subst 4120 4074 4051 4079 4135
= 3911 1080
spec 1858 5 1859
refl 3918
law 4139
subst 4137 69 2165 4138 4140
subst 4117 4118 4051 4136 4141
refl 4114
law 4143
subst 4116 3918 4051 4142 4144
+ 1 3911
= 3912 4146
refl 3919
law 4148
subst 4147 156 809 4068 4149
subst 3924 4114 4107 4145 4150
subst 3924 4107 4052 4113 4151
subst 3924 4052 3925 4106 4152
subst 3924 3925 3921 4050 4153
mp 3922 3923 4154
intro 4155
mp 3916 3917 4156
intro 4157
mp 3910 1021 4158
intro 4159
gen 4160
mp 426 1021 4161
intro 4162
dne 4163
mp 3900 1021 4164
intro 4165
gen 4166
mp 429 1021 4167
intro 4168
dne 4169
intro 4170
gen 4171
gen 4172
gen 4173
gen 4174
mp 838 3891 4175
intro 4176
+ 4108 768
+ 3443 1080
= 4178 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
* 137 736
+ 4187 746
+ 3513 1120
= 4188 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 4115 4179
imp 4197 89
all 4198
imp 4199 89
spec 4194 69 1021
= 4114 3944
spec 4198 70 1021
= 4115 1
* 17 421
* 122 3120
= 4206 1
* 17 423
* 122 2979
= 4209 1
= 1 3945
= 3945 1
subst 4212 3938 3933 3943 3993
subst 4211 3944 3933 4213 3992
* 17 3133
* 122 4004
= 4216 1
* 17 1215
+ 4218 811
* 122 1214
+ 4220 3443
= 4221 3940
= 4220 1
* 1850 419
* 1854 1
* 5 302
= 4225 4226
spec 85 17 3962
spec 4227 419 4228
* 70 419
* 158 736
= 4231 1637
refl 4230
law 4233
subst 4232 70 1850 1860 4234
= 1 4231
* 453 1
* 137 59
= 4237 4238
all 4239
spec 86 17 1021
spec 4240 1 4241
spec 3757 419 4242
subst 4236 4230 4218 4243 4234
subst 4223 4230 4224 4235 4244
subst 4223 4224 3932 4229 4245
refl 4219
law 4247
subst 4222 4218 3932 4246 4248
* 122 3135
+ 4220 302
= 4250 4251
* 137 8
+ 453 455
= 4253 4254
all 4255
spec 74 17 1021
spec 4256 1215 4257
spec 4252 122 4258
subst 4217 4219 3933 4249 4259
= 4209 302
refl 4208
law 4262
subst 4261 423 3133 3181 4263
subst 4210 4215 3933 4260 4264
subst 4210 3933 3944 4214 4265
= 4206 302
refl 4205
law 4268
subst 4267 421 423 1021 4269
subst 4207 4208 3944 4266 4270
= 1 4206
* 17 3194
* 122 4055
= 4274 1
* 17 1042
+ 4276 809
* 122 1646
+ 4278 4108
= 4279 4110
= 4278 1
* 2165 419
* 811 1
* 17 302
= 4283 4284
spec 3758 17 3759
spec 4285 419 4286
* 69 419
* 522 736
= 4289 1637
refl 4288
law 4291
subst 4290 69 2165 4138 4292
= 1 4289
* 522 1
* 122 70
= 4295 4296
spec 4240 5 4241
spec 4297 419 4298
subst 4294 4288 4276 4299 4292
subst 4281 4288 4282 4293 4300
subst 4281 4282 4051 4287 4301
refl 4277
law 4303
subst 4280 4276 4051 4302 4304
* 122 1663
+ 4278 302
= 4306 4307
spec 4256 1042 4257
spec 4308 137 4309
subst 4275 4277 4052 4305 4310
subst 4267 421 3194 3211 4269
subst 4207 4273 4052 4311 4312
subst 4272 4205 4052 4313 4269
subst 4204 4107 4052 4113 4145
subst 4204 4052 4205 4314 4315
subst 4204 4205 3944 4271 4316
mp 4202 4203 4317
intro 4318
mp 4200 4201 4319
intro 4320
mp 4196 1021 4321
intro 4322
gen 4323
mp 426 1021 4324
intro 4325
dne 4326
mp 4186 1021 4327
intro 4328
gen 4329
mp 429 1021 4330
intro 4331
dne 4332
intro 4333
gen 4334
gen 4335
gen 4336
gen 4337
mp 824 4177 4338
intro 4339
+ 741 839
+ 746 1080
+ 4342 137
= 4341 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 663 4356
+ 2132 766
+ 2009 422
+ 4359 137
= 4358 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 1036 4373
all 4374
spec 791 17 1021
spec 4375 5 4376
spec 4357 1 4377
mp 367 4378 1021
all 1060
imp 4380 89
imp 3354 89
= 1119 3791
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 3464 3801
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
= 736 203
imp 4403 89
all 4404
spec 251 419 1021
mp 950 4406 1021
* 1470 17
+ 4408 3542
+ 727 3544
= 4409 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
+ 736 809
* 1155 4421
+ 4422 2009
= 4423 3801
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
+ 137 1850
spec 4418 4431 1021
+ 419 1854
* 727 4433
+ 4434 1932
= 4435 3791
imp 4436 89
all 4437
imp 4438 89
spec 4428 122 1021
* 730 4431
+ 4441 765
+ 1078 5
* 736 4443
+ 419 4444
= 4442 4445
spec 4437 4443 1021
= 4435 1
+ 1932 765
* 1120 17
+ 4449 4450
+ 728 1932
* 2009 122
+ 4452 4453
= 4454 1
+ 1079 419
+ 4456 4450
+ 2132 1850
+ 4458 736
+ 4459 4453
+ 2132 17
* 1 4461
+ 736 4462
= 4460 4463
= 1 730
refl 736
law 4466
subst 4465 736 203 1021 4467
* 6 17
+ 2132 4469
+ 4470 736
+ 4471 4453
= 4472 1
* 1 3751
+ 3751 419
+ 5 4475
+ 4474 4476
+ 64 4477
* 203 4443
+ 419 4479
* 6 4461
+ 736 4481
= 1 4482
= 4482 1
+ 5 3751
+ 4474 4485
+ 64 4486
+ 419 4487
* 122 727
* 5 4489
+ 17 4489
+ 4490 4491
+ 2165 4492
+ 736 4493
= 4494 1
+ 419 4486
+ 64 4496
+ 736 4492
+ 2165 4498
= 4499 2173
= 4498 1
+ 419 4485
+ 4474 4502
+ 736 4491
+ 4490 4504
+ 4490 1
= 4505 4506
= 4504 1
+ 419 3751
+ 5 4509
+ 736 4489
+ 17 4511
= 4512 25
+ 1 736
= 954 4514
spec 15 419 1021
spec 4515 3751 4516
refl 4510
law 4518
subst 4513 4509 4475 4517 4519
+ 736 25
+ 17 954
= 4521 4522
+ 730 8
+ 5 1327
= 4524 4525
all 4526
spec 34 419 1021
spec 4527 5 4528
spec 4523 3751 4529
subst 4508 4510 4476 4520 4530
refl 4503
law 4532
subst 4507 4502 4476 4531 4533
+ 736 4506
+ 4490 954
= 4535 4536
spec 4527 4474 4528
spec 4537 4485 4538
subst 4501 4503 4477 4534 4539
refl 4497
law 4541
subst 4500 4496 4477 4540 4542
+ 736 2173
+ 2165 954
= 4544 4545
spec 4527 64 4528
spec 4546 4486 4547
subst 4495 4497 4478 4543 4548
= 4482 954
= 4481 1
* 246 4485
* 951 4491
= 4553 1
+ 64 4474
+ 4485 4555
+ 2165 4490
+ 4491 4557
= 4558 1
+ 4474 3751
+ 64 4560
+ 5 4561
+ 4490 4489
+ 2165 4563
+ 17 4564
= 4565 1
+ 5 4560
+ 64 4567
+ 17 4563
+ 2165 4569
= 4570 2173
+ 17 4506
+ 4490 25
= 4572 4573
+ 122 8
+ 5 123
= 4575 4576
all 4577
spec 34 5 1021
spec 4578 4474 4579
spec 4574 3751 4580
refl 4568
law 4582
subst 4571 4567 4486 4581 4583
+ 17 2173
+ 2165 25
= 4585 4586
spec 4578 64 4579
spec 4587 4560 4588
subst 4566 4568 4487 4584 4589
+ 3751 4555
+ 5 4591
+ 4489 4557
+ 17 4593
= 4594 25
= 4593 1
+ 3751 4474
+ 64 4597
+ 4489 4490
+ 2165 4599
= 4600 2173
+ 4489 1
+ 1 4489
= 4602 4603
spec 15 3751 1021
spec 4604 4474 4605
refl 4598
law 4607
subst 4601 4597 4560 4606 4608
+ 4489 2173
+ 2165 4602
= 4610 4611
* 137 1155
+ 4613 8
+ 4613 1
+ 5 4615
= 4614 4616
all 4617
spec 34 3751 1021
spec 4618 64 4619
spec 4612 4474 4620
subst 4596 4598 4561 4609 4621
refl 4592
law 4623
subst 4595 4591 4561 4622 4624
+ 4491 1
+ 17 4602
= 4626 4627
= 169 4575
all 4629
spec 23 5 1021
spec 4630 3751 4631
spec 4628 4555 4632
subst 4559 4592 4562 4625 4633
subst 4559 4562 4487 4590 4634
* 51 4485
* 1 4485
+ 4636 4637
* 51 4491
* 5 4491
+ 4639 4640
= 4641 1
+ 4485 4637
+ 4491 4640
= 4644 4626
* 5 25
+ 2165 59
= 4646 4647
spec 74 1 1021
spec 73 5 4649
spec 4648 3751 4650
refl 4643
law 4652
subst 4645 4637 4555 4651 4653
+ 1 4640
= 4641 4655
= 4639 1
* 51 3751
+ 2253 4658
* 51 17
* 51 4489
+ 4660 4661
= 4662 1
+ 5 4658
+ 17 4661
= 4665 25
spec 56 3751 1021
refl 4664
law 4668
subst 4666 4658 3751 4667 4669
+ 1 4661
= 4662 4671
spec 56 5 1021
refl 4659
law 4674
subst 4672 2253 5 4673 4675
subst 4663 4664 4485 4670 4676
* 51 25
+ 4660 55
= 4678 4679
* 51 8
+ 2253 55
= 4681 4682
all 4683
spec 74 51 1021
spec 4684 5 4685
spec 4680 3751 4686
subst 4657 4659 4485 4677 4687
refl 4638
law 4689
subst 4656 4636 4485 4688 4690
subst 4642 4643 4556 4654 4691
spec 2273 1 2274
spec 2272 4485 4693
subst 4554 4638 4556 4692 4694
subst 4554 4556 4487 4635 4695
* 246 4443
* 951 4461
= 4698 2155
= 4461 1
spec 4604 5 4605
= 4461 42
* 1 727
= 734 4703
spec 66 730 1021
spec 4704 17 4705
refl 4443
law 4707
subst 4702 1078 3751 4706 4708
subst 4700 4031 4485 4701 4709
refl 4697
law 4711
subst 4699 4443 4485 4710 4712
= 4481 4462
refl 4479
law 4715
subst 4714 203 246 2076 4716
subst 4551 4697 4552 4713 4717
subst 4551 4552 4487 4696 4718
refl 4480
law 4720
subst 4550 4479 4487 4719 4721
subst 4484 4488 4478 4549 4722
subst 4483 4480 4478 4723 4721
+ 64 4476
+ 4725 4474
+ 4489 736
+ 17 4727
+ 2165 4728
+ 4729 4490
= 4730 1
+ 4476 4474
+ 64 4732
+ 4728 4490
+ 2165 4734
= 4735 2173
= 4734 1
+ 4474 4475
+ 5 4738
spec 4574 4475 4580
+ 4475 4474
+ 5 4741
+ 4727 4490
+ 17 4743
= 4744 25
= 4743 1
+ 4474 419
+ 3751 4747
+ 4489 4506
+ 4490 4602
= 4749 4750
spec 4618 4474 4619
spec 4751 419 4752
+ 419 4474
+ 3751 4754
+ 736 4490
+ 4489 4756
= 4757 4602
spec 4515 4474 4516
refl 4755
law 4760
subst 4758 4754 4747 4759 4761
+ 4727 1
+ 4489 954
= 4763 4764
+ 4613 5
+ 4766 1
= 4767 4614
all 4768
spec 23 3751 1021
spec 4769 419 4770
spec 4765 4474 4771
subst 4746 4755 4748 4762 4772
subst 4746 4748 4738 4753 4773
refl 4742
law 4775
subst 4745 4741 4738 4774 4776
+ 4728 1
+ 17 4763
= 4778 4779
spec 4630 4475 4631
spec 4780 4474 4781
subst 4737 4742 4739 4777 4782
subst 4737 4739 4477 4740 4783
refl 4733
law 4785
subst 4736 4732 4477 4784 4786
+ 4729 1
+ 2165 4778
= 4788 4789
+ 811 5
+ 4791 1
= 4792 2184
all 4793
spec 23 64 1021
spec 4794 4476 4795
spec 4790 4474 4796
subst 4731 4733 4478 4787 4797
+ 4725 4450
+ 4729 4453
= 4800 4788
= 4453 1
* 3743 17
* 5 727
* 4804 122
= 4805 1
* 1 1078
* 5 2132
= 4808 59
refl 4807
law 4810
subst 4809 1078 3751 4706 4811
* 4804 1
* 5 734
= 4813 4814
spec 85 730 3962
spec 4815 17 4816
subst 4806 4807 4474 4812 4817
= 4453 1012
spec 4704 1 4705
refl 4450
law 4821
subst 4819 1120 3743 4820 4822
subst 4802 4803 4474 4818 4823
refl 4799
law 4825
subst 4801 4450 4474 4824 4826
+ 1 4453
= 4472 4828
* 203 5
+ 1078 4830
+ 4831 419
= 4471 1
+ 64 4485
+ 4834 419
+ 2165 4491
+ 4836 736
= 4837 1
+ 4485 419
+ 64 4839
+ 4491 736
+ 2165 4841
= 4842 2173
spec 4628 419 4632
refl 4840
law 4845
subst 4843 4839 4476 4844 4846
+ 4836 1
+ 2165 4626
= 4848 4849
spec 4794 4485 4795
spec 4850 419 4851
subst 4838 4840 4725 4847 4852
= 4471 4514
= 4470 1
+ 64 5
+ 3751 4856
+ 2165 17
+ 4489 4858
= 4859 1
+ 64 4031
+ 4489 17
+ 2165 4862
= 4863 2173
refl 4861
law 4865
subst 4864 4031 4485 4701 4866
spec 4612 5 4620
subst 4860 4861 4834 4867 4868
+ 3751 4830
+ 4489 4469
= 4871 4602
= 4469 1
* 246 5
* 951 17
= 4875 1
+ 5 64
= 25 42
spec 15 5 1021
spec 4878 64 4879
+ 2253 64
+ 4660 2165
= 4882 2174
refl 4881
law 4884
subst 4883 2253 5 4673 4885
spec 2272 5 4693
subst 4876 4881 4877 4886 4887
subst 4876 4877 4856 4880 4888
= 4469 1850
refl 4830
law 4891
subst 4890 203 246 2076 4892
subst 4873 4874 4856 4889 4893
refl 4870
law 4895
subst 4872 4830 4856 4894 4896
+ 1 4469
= 4470 4898
refl 4831
law 4900
subst 4899 1078 3751 4706 4901
subst 4855 4870 4857 4897 4902
subst 4855 4857 4834 4869 4903
refl 4832
law 4905
subst 4854 4831 4834 4904 4906
subst 4833 4835 4725 4853 4907
+ 4832 4450
refl 4909
law 4910
subst 4829 4832 4725 4908 4911
subst 4473 4799 4726 4827 4912
subst 4473 4726 4478 4798 4913
subst 4473 4478 4480 4724 4914
subst 4464 203 736 4468 4915
= 4454 4828
refl 4451
law 4918
subst 4917 4449 4456 1021 4919
subst 4455 4457 4445 4916 4920
* 137 730
+ 4012 4922
+ 4474 4923
= 1 4454
+ 4923 4474
* 419 727
+ 4922 4927
+ 4928 4490
= 4929 1
+ 4474 4922
+ 4012 4931
+ 4922 4506
+ 4922 1
+ 4490 4934
= 4933 4935
+ 4927 8
+ 4927 1
+ 5 4938
= 4937 4939
all 4940
spec 34 4012 1021
spec 4941 4474 4942
spec 4936 4922 4943
+ 4922 4474
+ 4012 4945
+ 4927 4490
+ 4922 4947
= 4948 4934
+ 1 4927
= 4938 4950
spec 15 4922 1021
spec 4951 4474 4952
refl 4946
law 4954
subst 4949 4945 4931 4953 4955
+ 4928 1
+ 4922 4938
= 4957 4958
+ 4927 5
+ 4960 1
= 4961 4937
all 4962
spec 23 4012 1021
spec 4963 4922 4964
spec 4959 4474 4965
subst 4930 4946 4932 4956 4966
subst 4930 4932 4924 4944 4967
+ 4923 4450
+ 4928 4453
= 4970 4957
refl 4969
law 4972
subst 4971 4450 4474 4824 4973
= 4452 1
+ 4922 4012
spec 4951 4012 4952
+ 4922 765
+ 4927 1932
= 4979 4938
spec 3744 122 3745
refl 4978
law 4982
subst 4980 765 4012 4981 4983
+ 1 1932
= 4452 4985
spec 4704 137 4705
refl 4449
law 4988
subst 4986 1932 4922 4987 4989
subst 4975 4978 4976 4984 4990
subst 4975 4976 4923 4977 4991
subst 4917 4449 4923 4992 4919
subst 4455 4969 4926 4974 4993
subst 4455 4926 4924 4968 4994
subst 4925 4451 4924 4995 4919
+ 4931 4012
+ 4490 4927
+ 4998 4922
= 4999 1
+ 4474 4976
+ 4927 4922
+ 4490 5002
= 5003 4506
refl 5001
law 5005
subst 5004 4976 4923 4977 5006
+ 4998 1
+ 4490 4938
= 5008 5009
* 17 4613
+ 5011 5
+ 5012 1
+ 5011 8
= 5013 5014
all 5015
spec 23 4474 1021
spec 5016 4922 5017
spec 5010 4012 5018
subst 5000 5001 4924 5007 5019
+ 4931 765
+ 4998 1932
= 5022 5008
refl 5021
law 5024
subst 5023 765 4012 4981 5025
= 4435 4985
= 4434 1
+ 1850 137
* 730 5029
+ 1854 419
* 727 5031
= 5032 1
* 730 1850
+ 5034 1932
* 727 1854
+ 5036 728
= 5037 1
+ 4474 1932
+ 4490 728
= 5040 4506
refl 5039
law 5042
subst 5041 1932 4922 4987 5043
+ 1 728
= 5037 5045
= 5036 1
= 1 4453
* 3542 1
* 1155 59
= 5049 5050
all 5051
spec 86 730 1021
spec 5052 1 5053
spec 3773 17 5054
subst 5048 4450 5034 5055 4822
subst 5047 4450 4803 4823 5056
subst 5047 4803 4807 4817 5057
subst 5047 4807 4474 4812 5058
refl 5035
law 5060
subst 5046 5034 4474 5059 5061
subst 5038 5039 4931 5044 5062
+ 1854 1
* 727 5064
+ 5036 734
= 5065 5066
* 1155 8
+ 3542 3544
= 5068 5069
all 5070
spec 74 730 1021
spec 5071 1850 5072
spec 5067 137 5073
subst 5033 5035 4931 5063 5074
= 4434 734
spec 3204 1850 3205
refl 4441
law 5078
subst 5076 4431 5029 5077 5079
subst 5028 5030 4931 5075 5080
refl 4442
law 5082
subst 5027 4441 4931 5081 5083
subst 4448 5021 4997 5026 5084
subst 4448 4997 4924 5020 5085
subst 4448 4924 4451 4996 5086
subst 4448 4451 4445 4921 5087
mp 4446 4447 5088
intro 5089
mp 4439 4440 5090
intro 5091
mp 4430 4432 5092
intro 5093
mp 4420 1021 5094
intro 5095
gen 5096
mp 4405 4407 5097
intro 5098
dne 5099
mp 4402 1021 5100
intro 5101
gen 5102
mp 773 1021 5103
intro 5104
dne 5105
mp 4392 1021 5106
intro 5107
gen 5108
mp 776 1021 5109
intro 5110
dne 5111
mp 4382 1021 5112
intro 5113
gen 5114
mp 779 1021 5115
intro 5116
dne 5117
mp 4381 1021 5118
intro 5119
gen 5120
mp 782 4379 5121
intro 5122
dne 5123
intro 5124
intro 5125
gen 5126
gen 5127
gen 5128
mp 808 4340 5129
intro 5130
imp 2670 4357
imp 2685 4374
all 5133
= 123 736
imp 5135 89
all 5136
imp 5137 89
imp 5138 784
all 5139
all 5140
spec 788 17 1021
spec 5141 17 5142
spec 5134 5 5143
spec 5132 1 5144
mp 2666 5145 2713
mp 367 5146 1021
intro 5147
gen 5148
gen 5149
gen 5150
mp 792 5131 5151
intro 5152
= 123 553
imp 5154 89
all 5155
imp 5156 89
imp 5157 784
all 5158
all 5159
all 5160
imp 788 5161
all 5162
= 123 0
imp 5164 89
all 5165
imp 5166 89
imp 5167 784
all 5168
all 5169
all 5170
ind 788
* 419 0
+ 5173 156
+ 1224 122
= 5174 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
spec 781 0 1021
* 137 0
* 122 51
+ 5187 5188
+ 453 302
+ 5190 17
= 5189 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
spec 5183 51 1021
* 122 0
* 17 51
+ 5200 5201
+ 5200 70
+ 5203 5
= 5202 5204
imp 5205 89
all 5206
imp 5207 89
spec 5196 0 1021
* 17 0
* 5 51
+ 5210 5211
* 5 0
+ 5210 5213
+ 5214 1
= 5212 5215
spec 5206 0 1021
+ 5200 5210
+ 5218 1
= 5202 5219
imp 1188 114
imp 1077 5221
all 5222
imp 1105 712
all 5224
imp 5225 89
imp 711 5226
imp 5227 89
imp 5228 89
imp 1101 5229
imp 5230 89
imp 1105 368
all 5232
imp 5233 89
imp 354 5234
imp 5235 89
imp 5236 89
imp 1028 5237
imp 5238 89
imp 5239 114
imp 5231 5240
all 5241
all 5242
spec 725 17 1021
spec 5243 5 5244
spec 5223 1 5245
spec 722 5 5246
mp 367 5247 1021
spec 230 17 1021
mp 5167 5249 1021
subst 296 17 0 5250 1838
subst 1836 0 17 5251 1840
mp 1826 5248 5252
subst 2814 1 5 5253 2816
= 5202 1
+ 5214 5
+ 5218 17
= 1 5257
= 5257 1
+ 0 5
spec 3 5 1021
= 5257 42
= 5218 1
+ 0 0
add0 0
law 5265
+ 0 5213
+ 0 5210
= 5268 2
mul0 5
law 5270
refl 5267
law 5272
subst 5269 5213 0 5271 5273
+ 1 5210
= 5218 5275
mul0 17
law 5277
refl 5214
law 5279
subst 5276 5210 0 5278 5280
subst 5263 5267 5264 5274 5281
subst 5263 5264 0 5266 5282
refl 5256
law 5284
subst 5262 5214 0 5283 5285
subst 5259 5260 5 5261 5286
subst 5258 5256 5 5287 5285
+ 0 5211
+ 0 5201
= 5290 2
spec 53 5 1021
refl 5289
law 5293
subst 5291 5211 5 5292 5294
+ 1 5201
= 5202 5296
refl 5212
law 5298
subst 5297 5210 0 5278 5299
subst 5255 5289 5260 5295 5300
subst 5255 5260 5 5261 5301
subst 5255 5 5256 5288 5302
subst 5220 5 1 5254 5303
mp 5216 5217 5304
intro 5305
mp 5208 5209 5306
intro 5307
mp 5198 5199 5308
intro 5309
mp 5185 5186 5310
intro 5311
intro 5312
intro 5313
gen 5314
gen 5315
gen 5316
mp 5171 5172 5317
imp 633 321
+ 455 5
= 5320 122
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 521 5325
imp 5326 89
imp 639 5327
imp 5328 89
imp 5319 5329
imp 5330 89
imp 5331 89
all 5332
imp 320 296
= 331 137
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 330 5339
imp 5340 89
imp 326 5341
imp 5342 89
imp 5334 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
spec 346 5 1021
spec 5348 17 5349
+ 4342 419
= 4341 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
+ 2132 1078
+ 2009 1120
+ 5366 736
= 5365 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
= 179 419
imp 5381 89
all 5382
imp 5383 89
imp 5384 5322
imp 5385 89
+ 743 732
+ 420 734
+ 5388 736
= 5387 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 1028 358
imp 354 5402
all 5403
imp 5404 89
imp 3358 5405
imp 5406 89
imp 5407 89
imp 384 5408
imp 5409 89
= 25 736
imp 5411 89
all 5412
imp 5413 89
= 123 730
imp 5415 89
all 5416
imp 5417 89
imp 1105 235
imp 358 5419
all 5420
imp 5421 89
imp 1028 5422
imp 5423 89
imp 5424 89
imp 354 5425
imp 5426 89
+ 765 1156
+ 768 3544
+ 5429 137
= 5428 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5427 5443
imp 5418 5444
= 138 727
imp 5446 89
all 5447
imp 5448 89
imp 493 359
all 5450
imp 5451 89
imp 235 5452
imp 5453 89
imp 5454 89
imp 358 5455
imp 5456 89
+ 741 766
+ 746 422
+ 5459 137
= 5458 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5457 5473
imp 5449 5474
all 5475
= 123 1155
imp 5477 89
all 5478
imp 5479 89
imp 5480 784
all 5481
all 5482
spec 5483 5 1021
spec 5476 137 5484
spec 5445 17 5485
s 736
= 179 5487
imp 5488 89
all 5489
imp 5490 89
imp 2039 131
spec 349 5 1021
spec 5492 419 5493
= 968 5487
imp 5495 89
all 5496
imp 5497 89
= 954 5
imp 5499 89
all 5500
imp 5501 89
imp 5502 2528
imp 1355 5503
spec 2537 137 2538
spec 5504 555 5505
mp 5384 5506 1021
mp 5498 5507 1021
mp 5491 5494 5508
mp 5414 5486 5509
imp 493 5402
all 5511
imp 5512 89
imp 3358 5513
imp 5514 89
imp 5515 89
imp 3362 5516
imp 5517 89
= 2735 1081
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
+ 137 1120
= 3270 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 1028 5419
all 5534
imp 5535 89
imp 1028 5536
imp 5537 89
imp 5538 89
imp 493 5539
imp 5540 89
imp 5541 5427
imp 5533 5542
+ 730 2009
+ 122 734
= 5544 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 1146 235
imp 1105 5553
all 5554
imp 5555 89
imp 1105 5556
imp 5557 89
imp 5558 89
imp 1028 5559
imp 5560 89
imp 354 5553
all 5562
imp 5563 89
imp 1105 5564
imp 5565 89
imp 5566 89
imp 235 5567
imp 5568 89
imp 5561 5569
imp 5552 5570
all 5571
= 59 1155
imp 5573 89
all 5574
imp 5575 89
imp 5576 235
imp 358 5577
all 5578
imp 5579 89
imp 1146 5580
imp 5581 89
imp 5582 89
imp 354 5583
imp 5584 89
imp 354 5577
all 5586
imp 5587 89
imp 1146 5588
imp 5589 89
imp 5590 89
imp 235 5591
imp 5592 89
imp 5585 5593
imp 3644 5594
all 5595
all 5596
spec 515 137 1021
spec 5597 122 5598
spec 5572 5 5599
spec 5543 17 5600
= 2544 3345
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
= 2998 1264
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
= 3608 5526
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5615 5622
= 3617 3524
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
= 3685 5545
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5630 5637
all 5638
spec 475 137 1021
spec 5639 5 5640
spec 5623 122 5641
= 5 122
imp 945 5643
+ 422 17
= 5645 137
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5384 5650
imp 5651 89
imp 966 5652
imp 5653 89
imp 5644 5654
imp 5655 89
imp 943 1656
= 3427 419
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 1118 5662
imp 5663 89
imp 950 5664
imp 5665 89
imp 5657 5666
imp 5667 89
= 3608 3791
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5668 5675
= 1 419
imp 320 5677
= 331 736
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 330 5683
imp 5684 89
imp 326 5685
imp 5686 89
imp 5678 5687
imp 5688 89
+ 730 302
= 403 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5689 5697
all 5698
spec 631 122 1021
spec 5699 137 5700
spec 5676 5 5701
mp 5656 5702 1021
mp 5608 5642 5703
mp 5525 5601 5704
imp 3380 5541
imp 3392 5569
all 5707
spec 379 137 1021
spec 5708 122 5709
spec 5706 17 5710
mp 3371 5711 1021
mp 5518 5705 5712
mp 5410 5510 5713
+ 3511 732
+ 3542 734
+ 5716 730
= 5715 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
+ 1499 1156
+ 3573 3544
+ 5732 727
= 5731 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
+ 1542 4408
* 1517 5
+ 5748 3575
+ 5749 1155
= 5747 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
* 1517 17
+ 1577 5764
* 1561 5
* 1517 1
+ 5766 5767
+ 5768 1470
= 5765 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
+ 419 1932
* 1517 5783
+ 5784 4408
= 5785 5750
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
spec 5780 464 1021
+ 137 765
* 1470 5797
+ 5798 1453
= 5799 5733
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
spec 5793 122 1021
+ 122 766
* 1155 5808
+ 5809 1408
+ 5 2387
* 1155 5811
+ 5812 734
+ 5813 730
= 5810 5814
imp 5815 89
all 5816
imp 5817 89
spec 5804 4020 1021
* 727 464
+ 5820 741
* 727 4020
+ 5822 746
+ 5823 736
= 5821 5824
spec 5816 5 1021
+ 1408 419
= 5827 730
+ 1453 736
= 5829 727
+ 3901 3511
+ 839 3544
+ 5832 730
= 5831 5833
+ 1 2387
* 1155 5835
+ 5836 732
+ 5837 730
= 5810 5838
imp 5834 5839
imp 5830 5840
* 1470 736
+ 5842 730
= 5843 1155
+ 3724 3541
+ 746 3575
+ 5846 727
= 5845 5847
* 1470 2979
+ 5849 1453
* 736 419
+ 1 5851
* 1470 5852
+ 5853 3542
+ 5854 727
= 5850 5855
imp 5848 5856
imp 5844 5857
all 5858
* 1517 730
+ 5860 727
= 5861 1470
* 727 736
+ 5863 5764
+ 2009 5767
+ 5865 1155
= 5864 5866
* 1517 3608
+ 5868 5842
* 730 736
+ 1 5870
* 1517 5871
+ 5872 3573
+ 5873 1155
= 5869 5874
imp 5867 5875
imp 5862 5876
all 5877
all 5878
* 1561 727
+ 5880 1155
= 5881 1517
* 1561 17
+ 3511 5883
* 1561 1
+ 3542 5885
+ 5886 1470
= 5884 5887
* 1561 3685
+ 5889 1542
+ 1 2132
* 1561 5891
+ 5892 5748
+ 5893 1470
= 5890 5894
imp 5888 5895
imp 5882 5896
all 5897
all 5898
all 5899
v n13
* 5901 1155
+ 5902 137
= 5903 1561
* 5901 17
+ 580 5905
* 5901 1
+ 453 5907
+ 5908 1517
= 5906 5909
+ 17 3542
* 5901 5911
+ 5912 1577
+ 1 3511
* 5901 5914
+ 5915 5766
+ 5916 1517
= 5913 5917
imp 5910 5918
imp 5904 5919
all 5920
all 5921
all 5922
all 5923
v n14
* 5925 419
+ 5926 137
= 5927 5901
* 5925 17
+ 580 5929
* 5925 1
+ 453 5931
+ 5932 1561
= 5930 5933
* 5925 739
* 5901 122
+ 5935 5936
* 5925 744
* 5901 5
+ 5938 5939
+ 5940 1561
= 5937 5941
imp 5934 5942
imp 5928 5943
all 5944
all 5945
all 5946
all 5947
all 5948
v n15
* 5950 419
+ 5951 137
= 5952 5925
* 5950 17
+ 580 5954
* 5950 1
+ 453 5956
+ 5957 736
= 5955 5958
* 5950 739
* 5925 122
+ 5960 5961
* 5950 744
* 5925 5
+ 5963 5964
+ 5965 736
= 5962 5966
imp 5959 5967
imp 5953 5968
all 5969
all 5970
all 5971
all 5972
all 5973
all 5974
v n16
* 5976 419
+ 5977 137
= 5978 730
* 5976 17
+ 580 5980
* 5976 1
+ 453 5982
+ 5983 736
= 5981 5984
* 5976 739
+ 5986 741
* 5976 744
+ 5988 746
+ 5989 736
= 5987 5990
imp 5985 5991
imp 5979 5992
all 5993
all 5994
all 5995
all 5996
all 5997
all 5998
all 5999
spec 759 727 1021
spec 6000 730 6001
spec 5975 736 6002
spec 5949 137 6003
spec 5924 419 6004
spec 5900 122 6005
spec 5879 17 6006
spec 5859 5 6007
spec 5841 1 6008
mp 5828 6009 1021
mp 5390 6010 1021
mp 5825 5826 6011
intro 6012
mp 5818 5819 6013
intro 6014
mp 5806 5807 6015
intro 6016
mp 5795 5796 6017
intro 6018
mp 5782 1021 6019
intro 6020
gen 6021
mp 5392 1021 6022
intro 6023
dne 6024
mp 5763 1021 6025
intro 6026
gen 6027
mp 5395 1021 6028
intro 6029
dne 6030
mp 5746 1021 6031
intro 6032
gen 6033
mp 5398 1021 6034
intro 6035
dne 6036
mp 5730 1021 6037
intro 6038
gen 6039
mp 5401 5714 6040
intro 6041
dne 6042
intro 6043
mp 5384 1021 1021
mp 5321 6045 1021
intro 6046
mp 5386 6044 6047
mp 5380 1021 6048
intro 6049
gen 6050
mp 5323 1021 6051
intro 6052
dne 6053
intro 6054
mp 5324 1021 1021
intro 6056
intro 6057
mp 5326 1021 6058
intro 6059
dne 6060
mp 5324 6055 6061
intro 6062
mp 5326 1021 1711
intro 6064
dne 6065
mp 521 6063 6066
intro 6067
mp 5328 1021 1021
intro 6069
intro 6070
mp 5330 1021 6071
intro 6072
dne 6073
= 0 122
imp 6075 89
= 2 137
imp 6077 89
all 6078
imp 6079 89
spec 1202 122 1203
spec 107 122 1021
mp 6080 6081 6082
subst 201 0 122 1021 1208
mp 633 1021 6084
intro 6085
mp 6076 6083 6086
mp 639 6074 6087
mp 5327 6068 6088
mp 5364 1021 6089
intro 6090
gen 6091
mp 5333 5350 6092
intro 6093
dne 6094
mp 783 1021 6095
intro 6096
mp 1826 5248 1841
subst 2814 1 5 6098 2816
subst 5220 5 1 6099 5303
mp 5216 5217 6100
intro 6101
mp 5208 5209 6102
intro 6103
mp 5198 5199 6104
intro 6105
mp 5185 5186 6106
intro 6107
mp 783 1021 6108
intro 6109
mp 1010 6097 6110
intro 6111
dne 6112
intro 6113
intro 6114
gen 6115
gen 6116
gen 6117
intro 6118
gen 6119
mp 5163 5318 6120
mp 789 5153 6121
intro 6122
+ 122 839
* 1155 6124
+ 6125 1043
+ 5 3901
* 1155 6127
+ 6128 1850
+ 6129 730
= 6126 6130
= 1 727
* 1155 736
+ 6133 419
= 1 6134
refl 729
law 6136
subst 6135 729 730 1021 6137
refl 730
law 6139
subst 6132 730 729 6138 6140
* 6134 137
+ 6125 6142
= 6143 1
* 728 145
+ 733 6145
* 729 5
+ 745 6147
+ 6148 736
+ 2387 3511
* 6133 143
+ 6150 6151
= 6152 1
+ 737 6145
+ 766 3542
+ 6155 730
+ 6156 6151
= 6157 1
* 5 4927
* 122 4927
+ 6160 736
+ 6159 6161
+ 1011 6162
+ 4703 6163
* 6134 17
+ 6128 6165
+ 6166 730
= 1 6167
= 6167 1
+ 6159 6160
+ 1011 6170
+ 4703 6171
+ 6172 736
* 5 1155
* 736 1155
* 17 6175
* 137 6175
+ 6176 6177
+ 3931 6178
+ 6174 6179
+ 6180 730
= 6181 1
+ 6171 736
+ 4703 6183
+ 6179 730
+ 6174 6185
+ 6174 1
= 6186 6187
= 6185 1
+ 6170 736
+ 1011 6190
+ 6178 730
+ 3931 6192
+ 3931 1
= 6193 6194
+ 6178 1
+ 6177 1
+ 6176 6197
= 6196 6198
* 730 1470
* 122 6200
+ 6201 5
+ 6202 1
+ 6201 8
= 6203 6204
all 6205
spec 23 6159 1021
spec 6206 6160 6207
spec 6199 736 6208
refl 6191
law 6210
subst 6195 6190 6162 6209 6211
+ 6179 1
+ 3931 6196
= 6213 6214
+ 4012 5
+ 6216 1
+ 4012 8
= 6217 6218
all 6219
spec 23 1011 1021
spec 6220 6170 6221
spec 6215 736 6222
subst 6189 6191 6163 6212 6223
refl 6184
law 6225
subst 6188 6183 6163 6224 6226
+ 6180 1
+ 6174 6213
= 6228 6229
* 17 1470
+ 6231 5
+ 6232 1
+ 6231 8
= 6233 6234
all 6235
spec 23 4703 1021
spec 6236 6171 6237
spec 6230 736 6238
subst 6182 6184 6164 6227 6239
+ 1 730
= 6167 6241
= 6166 1
+ 4703 6160
+ 1011 6159
+ 6244 6245
+ 6174 6177
+ 3931 6176
+ 6247 6248
= 6249 1
+ 6160 6245
+ 4703 6251
+ 6177 6248
+ 6174 6253
= 6254 6187
= 6253 1
+ 6160 6159
+ 1011 6257
+ 6177 6176
+ 3931 6259
= 6260 6194
+ 1 6177
= 6197 6262
spec 15 6160 1021
spec 6263 6159 6264
refl 6258
law 6266
subst 6261 6257 6170 6265 6267
+ 6177 6194
+ 3931 6197
= 6269 6270
* 419 6200
+ 6272 8
+ 6272 1
+ 5 6274
= 6273 6275
all 6276
spec 34 6160 1021
spec 6277 1011 6278
spec 6271 6159 6279
subst 6256 6258 6171 6268 6280
refl 6252
law 6282
subst 6255 6251 6171 6281 6283
+ 6247 1
+ 6174 6197
= 6285 6286
spec 6236 6160 6237
spec 6287 6245 6288
subst 6250 6252 6172 6284 6289
+ 6244 6147
+ 6247 6165
= 6292 6285
= 6165 1
+ 137 4927
* 6295 5
+ 419 6175
* 6297 17
= 6298 1
* 4927 5
+ 453 6300
* 6175 17
+ 766 6302
= 6303 1
+ 1011 6300
+ 3931 6302
= 6306 6194
= 6302 1
* 419 4804
* 17 1155
* 736 6310
= 6311 1
* 1042 727
spec 4082 727 4083
* 420 727
* 839 1155
* 1 1155
= 6316 6317
refl 6315
law 6319
subst 6318 420 1042 1681 6320
= 1 6316
spec 4130 727 4131
subst 6322 6315 6309 6323 6320
subst 6312 6315 6313 6321 6324
subst 6312 6313 6159 6314 6325
* 419 2009
* 736 1156
= 6328 1080
= 3544 6317
spec 66 727 1021
spec 6330 5 6331
refl 6327
law 6333
subst 6329 2009 4804 6332 6334
* 6175 1
* 736 3544
= 6336 6337
spec 3978 727 3979
spec 6338 5 6339
subst 6308 6327 6309 6335 6340
subst 6308 6309 6159 6326 6341
refl 6305
law 6343
subst 6307 6300 6159 6342 6344
+ 1 6302
= 6303 6346
spec 1671 5 1672
refl 6301
law 6349
subst 6347 453 1011 6348 6350
subst 6304 6305 6245 6345 6351
* 6297 1
+ 422 6336
= 6353 6354
* 2379 1
+ 1080 59
= 6356 6357
all 6358
spec 80 137 1021
spec 6359 4927 6360
spec 6355 5 6361
subst 6299 6301 6245 6352 6362
= 6165 1850
= 6134 1
+ 4927 137
+ 6175 1
+ 1 6175
= 6367 6368
spec 15 4927 1021
spec 6369 137 6370
= 6134 3203
spec 6330 419 6331
subst 6372 728 4927 6373 6137
subst 6365 6366 6295 6371 6374
refl 6147
law 6376
subst 6364 729 6295 6375 6377
subst 6294 6296 6245 6363 6378
refl 6291
law 6380
subst 6293 6147 6245 6379 6381
+ 1 6165
= 6166 6383
= 6128 1
* 727 4110
+ 5 4187
* 1155 6387
= 6388 1
* 727 4108
+ 734 6390
* 1155 4187
+ 3542 6392
= 6393 1
+ 4703 6390
+ 6174 6392
= 6396 6187
= 6392 1
* 122 728
* 137 6133
= 6400 455
refl 6399
law 6402
subst 6401 728 4927 6373 6403
* 4489 419
* 4613 1
* 137 3544
= 6406 6407
* 420 1
* 419 59
= 6409 6410
all 6411
spec 86 122 1021
spec 6412 727 6413
spec 6408 419 6414
* 2132 419
* 3799 736
= 6417 1637
spec 6330 122 6331
refl 6416
law 6420
subst 6418 2132 4489 6419 6421
= 1 6417
* 3799 1
* 1155 455
= 6424 6425
* 3573 1
* 1470 59
= 6427 6428
all 6429
spec 86 727 1021
spec 6430 122 6431
spec 6426 419 6432
subst 6423 6416 6390 6433 6421
subst 6398 6416 6405 6422 6434
subst 6398 6405 6399 6415 6435
subst 6398 6399 6160 6404 6436
refl 6395
law 6438
subst 6397 6390 6160 6437 6439
+ 1 6392
= 6393 6441
spec 6330 1 6331
refl 6391
law 6444
subst 6442 734 4703 6443 6445
subst 6394 6395 6244 6440 6446
* 1470 8
+ 3573 3575
= 6448 6449
all 6450
spec 74 727 1021
spec 6451 1 6452
spec 5070 4108 6453
subst 6389 6391 6244 6447 6454
= 6128 3544
= 6127 8
spec 1679 122 1680
refl 744
law 6459
subst 6457 743 4108 6458 6460
refl 745
law 6462
subst 6456 744 4110 6461 6463
subst 6385 6386 6244 6455 6464
refl 6148
law 6466
subst 6384 745 6244 6465 6467
subst 6243 6291 6246 6382 6468
subst 6243 6246 6172 6290 6469
refl 6149
law 6471
subst 6242 6148 6172 6470 6472
subst 6169 6173 6164 6240 6473
subst 6168 6149 6164 6474 6472
+ 1011 736
+ 4703 6476
+ 6477 6170
+ 3931 730
+ 6174 6479
+ 6480 6178
= 6481 1
+ 6476 6170
+ 4703 6483
+ 6479 6178
+ 6174 6485
= 6486 6187
= 6485 1
+ 736 6170
+ 1011 6489
+ 730 6178
+ 3931 6491
= 6492 6194
= 6491 1
+ 736 6160
+ 6159 6495
+ 730 6177
+ 6176 6497
+ 6176 1
= 6498 6499
= 1327 6241
spec 15 736 1021
spec 6501 6160 6502
refl 6496
law 6504
subst 6500 6495 6161 6503 6505
+ 730 6499
+ 6176 1327
= 6507 6508
+ 727 8
+ 5 1385
= 6510 6511
all 6512
spec 34 736 1021
spec 6513 6159 6514
spec 6509 6160 6515
subst 6494 6496 6162 6506 6516
refl 6490
law 6518
subst 6493 6489 6162 6517 6519
+ 6479 1
+ 3931 1327
= 6521 6522
spec 6220 736 6221
spec 6523 6170 6524
subst 6488 6490 6163 6520 6525
refl 6484
law 6527
subst 6487 6483 6163 6526 6528
+ 6480 1
+ 6174 6521
= 6530 6531
spec 6236 6476 6237
spec 6532 6170 6533
subst 6482 6484 6164 6529 6534
+ 6477 6145
+ 6480 6151
= 6537 6530
= 6151 1
* 4927 923
* 6175 861
= 6541 1
* 4927 122
+ 6300 6543
* 6175 137
+ 6302 6545
= 6546 1
+ 6159 6543
+ 6176 6545
= 6549 6499
= 6545 1
* 419 4489
* 736 4613
= 6553 1
* 4108 727
* 4187 1
* 137 1080
= 6556 6557
spec 6412 419 6413
spec 6558 727 6559
* 743 727
* 3901 1155
= 6562 6317
refl 6561
law 6564
subst 6563 743 4108 6458 6565
= 1 6562
* 3901 1
* 736 455
= 6568 6569
spec 3978 122 3979
spec 6570 727 6571
subst 6567 6561 6552 6572 6565
subst 6554 6561 6555 6566 6573
subst 6554 6555 6160 6560 6574
* 419 2132
* 736 3799
= 6577 1080
refl 6576
law 6579
subst 6578 2132 4489 6419 6580
spec 6338 122 6339
subst 6551 6576 6552 6581 6582
subst 6551 6552 6160 6575 6583
refl 6548
law 6585
subst 6550 6543 6160 6584 6586
+ 1 6545
= 6546 6588
refl 6544
law 6590
subst 6589 6300 6159 6342 6591
subst 6547 6548 6170 6587 6592
* 6175 25
+ 6302 6336
= 6594 6595
* 6200 8
* 6200 5
* 6200 1
+ 6598 6599
= 6597 6600
all 6601
spec 74 4927 1021
spec 6602 5 6603
spec 6596 122 6604
subst 6542 6544 6170 6593 6605
* 4927 145
* 6175 143
= 6608 6336
spec 3152 5 3153
refl 6607
law 6611
subst 6609 145 923 6610 6612
* 1 143
= 6151 6614
refl 6145
law 6616
subst 6615 728 4927 6373 6617
subst 6539 6607 6540 6613 6618
subst 6539 6540 6170 6606 6619
refl 6536
law 6621
subst 6538 6145 6170 6620 6622
+ 1 6151
= 6157 6624
= 6156 1
+ 4703 1011
+ 6627 736
+ 6174 3931
+ 6629 1
+ 6174 6194
= 6630 6631
spec 6236 1011 6237
spec 6632 736 6633
= 6156 6241
= 6155 1
+ 1011 4703
+ 1 3931
= 6194 6638
spec 15 1011 1021
spec 6639 4703 6640
+ 1011 734
+ 3931 3542
= 6643 6194
refl 6642
law 6645
subst 6644 734 4703 6443 6646
+ 1 3542
= 6155 6648
refl 735
law 6650
subst 6649 453 1011 6348 6651
subst 6636 6642 6637 6647 6652
subst 6636 6637 6627 6641 6653
refl 737
law 6655
subst 6635 735 6627 6654 6656
subst 6626 6628 6477 6634 6657
refl 6154
law 6659
subst 6625 737 6477 6658 6660
subst 6158 6536 6478 6623 6661
subst 6158 6478 6164 6535 6662
subst 6158 6164 6149 6475 6663
= 6152 6624
refl 6146
law 6666
subst 6665 733 737 1021 6667
subst 6153 6154 6149 6664 6668
* 17 727
+ 3443 6160
+ 6670 6671
+ 6159 6672
= 1 6152
+ 6670 3443
+ 6675 6170
* 122 1155
+ 6677 3513
+ 6678 6178
= 6679 1
+ 6159 6671
+ 6670 6681
+ 6677 6499
+ 6677 1
+ 6176 6684
= 6683 6685
* 137 1470
+ 6687 8
+ 6687 1
+ 5 6689
= 6688 6690
all 6691
spec 34 6670 1021
spec 6692 6159 6693
spec 6686 6671 6694
+ 3443 6170
+ 6670 6696
+ 3513 6178
+ 6677 6698
= 6699 6684
+ 3513 6499
+ 3513 1
+ 6176 6702
= 6701 6703
+ 3707 8
+ 3707 1
+ 5 6706
= 6705 6707
all 6708
spec 34 3443 1021
spec 6709 6159 6710
spec 6704 6160 6711
refl 6697
law 6713
subst 6700 6696 6681 6712 6714
+ 6678 1
+ 6677 6702
= 6716 6717
+ 6687 5
+ 6719 1
= 6720 6688
all 6721
spec 23 6670 1021
spec 6722 3443 6723
spec 6718 6170 6724
subst 6680 6697 6682 6715 6725
subst 6680 6682 6673 6695 6726
+ 6675 6145
+ 6678 6151
= 6729 6716
refl 6728
law 6731
subst 6730 6145 6170 6620 6732
= 6150 1
+ 3443 6670
+ 1 3513
= 6702 6736
spec 15 3443 1021
spec 6737 6670 6738
+ 3443 732
+ 3513 3511
= 6741 6702
spec 6330 17 6331
refl 6740
law 6744
subst 6742 732 6670 6743 6745
= 6150 5914
spec 1671 122 1672
refl 733
law 6749
subst 6747 580 3443 6748 6750
subst 6734 6740 6735 6746 6751
subst 6734 6735 6675 6739 6752
subst 6665 733 6675 6753 6667
subst 6153 6728 6676 6733 6754
subst 6153 6676 6673 6727 6755
subst 6674 6146 6673 6756 6667
+ 6159 6670
+ 6758 6671
+ 6176 6677
+ 6760 1
= 6761 6685
spec 6206 6670 6207
spec 6762 6671 6763
* 729 122
+ 6758 6765
+ 6760 6142
= 6767 6761
= 6142 1
* 6295 122
* 6297 137
= 6771 1
+ 580 6543
+ 2387 6545
= 6774 1
+ 3443 6543
+ 3513 6545
= 6777 6702
refl 6776
law 6779
subst 6778 6543 6160 6584 6780
= 6774 6588
refl 6773
law 6783
subst 6782 580 3443 6748 6784
subst 6775 6776 6671 6781 6785
spec 6355 122 6361
subst 6772 6773 6671 6786 6787
= 6142 1043
refl 6765
law 6790
subst 6789 729 6295 6375 6791
subst 6769 6770 6671 6788 6792
refl 6766
law 6794
subst 6768 6765 6671 6793 6795
+ 1 6142
= 6143 6797
= 6125 1
+ 1042 17
* 727 6800
+ 1646 122
* 1155 6802
= 6803 1
* 727 1042
+ 6805 732
* 1155 1646
+ 6807 3511
= 6808 1
+ 6159 732
+ 6176 3511
= 6811 6499
refl 6810
law 6813
subst 6812 732 6670 6743 6814
= 6808 5914
= 6807 1
* 5 728
* 17 6133
= 6819 70
refl 6818
law 6821
subst 6820 728 4927 6373 6822
* 4804 419
* 6310 1
* 17 3544
= 6825 6826
spec 3758 727 3759
spec 6827 419 6828
* 2009 419
* 1156 736
= 6831 1637
refl 6830
law 6833
subst 6832 2009 4804 6332 6834
= 1 6831
* 1156 1
* 1155 70
= 6837 6838
spec 6430 5 6431
spec 6839 419 6840
subst 6836 6830 6805 6841 6834
subst 6817 6830 6824 6835 6842
subst 6817 6824 6818 6829 6843
subst 6817 6818 6159 6823 6844
refl 6806
law 6846
subst 6816 6805 6159 6845 6847
subst 6809 6810 6758 6815 6848
* 1155 1663
+ 6807 3544
= 6850 6851
spec 6451 1042 6452
spec 6852 17 6853
subst 6804 6806 6758 6849 6854
= 6125 3544
= 6124 1
+ 17 1042
+ 1 122
= 123 6859
spec 15 17 1021
spec 6860 1042 6861
= 6124 123
refl 739
law 6864
subst 6863 420 1042 1681 6865
subst 6857 6858 6800 6862 6866
refl 740
law 6868
subst 6856 739 6800 6867 6869
subst 6799 6801 6758 6855 6870
+ 740 6765
refl 6872
law 6873
subst 6798 740 6758 6871 6874
subst 6144 6766 6759 6796 6875
subst 6144 6759 6673 6764 6876
subst 6144 6673 6146 6757 6877
subst 6144 6146 6149 6669 6878
subst 6131 729 730 6141 6879
intro 6880
intro 6881
gen 6882
gen 6883
gen 6884
gen 6885
gen 6886
gen 6887
gen 6888
gen 6889
gen 6890
mp 760 6123 6891
intro 6892
imp 354 596
imp 392 6894
spec 702 5 1021
spec 6895 1 6896
mp 660 1021 1021
intro 6898
intro 6899
mp 662 1021 6900
intro 6901
dne 6902
mp 657 1021 1021
intro 6904
intro 6905
mp 659 6903 6906
intro 6907
dne 6908
spec 656 5 6909
mp 707 1021 1021
intro 6911
intro 6912
mp 719 1021 6913
intro 6914
dne 6915
mp 707 6910 6916
mp 717 1021 1021
intro 6918
intro 6919
mp 719 1021 6920
intro 6921
dne 6922
mp 711 1021 1021
intro 6924
intro 6925
mp 716 6923 6926
intro 6927
dne 6928
mp 711 6917 6929
mp 415 6897 6930
mp 714 1021 1021
intro 6932
intro 6933
mp 716 6923 6934
intro 6935
dne 6936
spec 713 1 6937
mp 358 1021 1021
intro 6939
intro 6940
mp 662 1021 6941
intro 6942
dne 6943
mp 358 6938 6944
mp 354 1021 1021
intro 6946
intro 6947
mp 659 6903 6948
intro 6949
dne 6950
mp 354 6945 6951
mp 235 6931 6952
intro 6953
intro 6954
gen 6955
gen 6956
gen 6957
gen 6958
mp 726 6893 6959
intro 6960
imp 2444 596
imp 131 6962
spec 224 5 1021
spec 6963 1 6964
imp 202 131
imp 392 6966
spec 692 5 1021
spec 6967 1 6968
mp 415 6969 1021
mp 202 6970 1021
mp 118 6965 6971
spec 692 1 1021
spec 691 5 6973
mp 235 6974 1021
mp 1022 6975 1021
mp 214 6972 6976
mp 114 1021 6977
intro 6978
subst 114 0 5 1766 1021
intro 6980
= 48 17
imp 6982 89
all 6983
imp 6984 89
spec 698 5 1021
subst 354 1 0 1021 1021
mp 6985 6986 6987
mp 320 6981 6988
subst 2814 1 5 6989 2816
mp 114 1021 6990
intro 6991
mp 202 6979 6992
intro 6993
dne 6994
mp 114 1021 6995
intro 6996
subst 596 0 1 2817 1021
intro 6998
spec 698 1 1021
subst 235 5 0 1021 1021
mp 697 7000 7001
mp 201 6999 7002
mp 114 1021 7003
intro 7004
mp 1022 6997 7005
intro 7006
dne 7007
intro 7008
intro 7009
gen 7010
gen 7011
mp 703 6961 7012
intro 7013
spec 49 1 1021
* 0 5
= 1 7016
refl 48
law 7018
subst 7017 48 5 1021 7019
subst 596 48 0 7015 7020
mp 320 1021 7021
intro 7022
gen 7023
mp 696 1021 7024
intro 7025
dne 7026
intro 7027
gen 7028
mp 699 7014 7029
intro 7030
= 1399 17
imp 7032 89
all 7033
imp 7034 89
= 123 158
imp 7036 89
all 7037
imp 7038 89
= 138 156
imp 7040 89
all 7041
imp 7042 89
= 157 5
imp 7044 89
all 7045
imp 7046 89
imp 7047 1997
imp 7043 7048
= 968 17
imp 7050 89
all 7051
imp 7052 89
imp 118 2674
imp 7053 7054
all 7055
spec 135 17 1021
spec 7056 70 7057
spec 7049 5 7058
= 138 453
imp 7060 89
all 7061
imp 7062 89
imp 250 7063
spec 688 17 1021
spec 7064 1 7065
spec 1202 1 1203
spec 107 1 1021
mp 107 7067 7068
subst 201 0 1 1021 1208
mp 201 1021 7070
intro 7071
mp 1200 7069 7072
mp 250 7066 7073
mp 7039 7059 7074
= 158 1
imp 7076 7047
spec 120 70 1021
spec 7077 5 7078
mp 412 7079 1021
mp 7035 7075 7080
intro 7081
= 158 302
subst 7083 1 0 1021 1862
subst 7076 5210 0 5278 7084
subst 1857 70 5 1021 1862
subst 596 70 0 7085 7086
mp 320 1021 7087
intro 7088
mp 202 7082 7089
mp 127 1021 7090
intro 7091
gen 7092
mp 414 1021 7093
intro 7094
dne 7095
intro 7096
intro 7097
gen 7098
gen 7099
mp 693 7031 7100
intro 7101
+ 5201 1
= 7103 69
imp 7104 89
all 7105
imp 7106 89
= 25 5201
imp 7108 89
all 7109
imp 7110 89
= 123 5188
imp 7112 89
all 7113
imp 7114 89
+ 5188 1
= 7116 5
imp 7117 89
all 7118
imp 7119 89
imp 7120 131
imp 7115 7121
spec 2619 5211 2620
spec 7122 59 7123
= 5 5211
imp 596 131
spec 120 5 1021
spec 7126 5211 7127
= 1 5201
refl 5211
law 7130
subst 7129 5211 5 5292 7131
mp 7125 7128 7132
mp 7111 7124 7133
= 25 17
imp 7135 89
all 7136
imp 7137 89
= 7116 158
imp 7139 89
all 7140
imp 7141 89
imp 250 7142
imp 2666 7143
= 157 453
imp 7145 89
all 7146
imp 7147 89
imp 118 7148
imp 2670 7149
all 7150
= 968 122
imp 7152 89
all 7153
imp 7154 89
+ 766 1
= 7156 158
imp 7157 89
all 7158
imp 7159 89
imp 118 7160
imp 7155 7161
all 7162
all 7163
spec 167 5 1021
spec 7164 5 7165
spec 7151 51 7166
spec 7144 1 7167
spec 102 5 1021
mp 7138 7168 7169
mp 250 7170 1021
mp 7107 7134 7171
intro 7172
gen 7173
gen 7174
mp 689 7102 7175
intro 7176
imp 5457 89
all 7178
imp 7179 89
imp 2666 7180
= 25 137
imp 7182 89
all 7183
imp 7184 89
imp 7185 676
all 7186
spec 679 5 1021
spec 7187 5 7188
spec 7181 1 7189
mp 7138 7190 7169
gen 7191
gen 7192
mp 682 7177 7193
intro 7194
= 25 258
imp 7196 89
all 7197
imp 7198 89
imp 7199 676
all 7200
all 7201
imp 679 7202
all 7203
= 25 0
imp 7205 89
all 7206
imp 7207 89
imp 7208 676
all 7209
all 7210
ind 679
imp 354 236
all 7213
imp 7214 89
imp 92 7215
imp 7216 89
imp 7217 89
imp 235 7218
imp 7219 89
spec 674 1 1021
imp 235 1818
all 7222
imp 7223 89
imp 1817 7224
imp 7225 89
imp 7226 89
imp 415 7227
imp 7228 89
spec 230 5 1021
mp 7208 7230 1021
subst 321 5 0 7231 1765
subst 7229 0 5 7232 1917
mp 7220 7221 7233
intro 7234
intro 7235
gen 7236
gen 7237
mp 7211 7212 7238
imp 295 2814
= 303 17
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 280 7245
imp 7246 89
imp 301 7247
imp 7248 89
imp 7240 7249
imp 7250 89
imp 7251 89
all 7252
spec 346 1 1021
spec 345 5 7254
imp 1024 89
imp 510 89
all 7257
= 8 137
imp 7259 89
all 7260
imp 7261 89
= 25 419
imp 7263 89
all 7264
imp 7265 89
imp 7266 676
imp 5414 676
all 7268
spec 7269 1 1021
spec 7267 17 7270
= 7 553
imp 7272 89
all 7273
imp 7274 89
spec 349 1 1021
spec 348 122 7276
imp 1997 196
imp 643 7278
imp 118 2528
imp 2803 7280
all 7281
spec 135 203 1021
spec 7282 17 7283
spec 7279 258 7284
mp 7248 1021 1021
intro 7286
intro 7287
mp 7250 1021 7288
intro 7289
dne 7290
mp 301 7291 1212
mp 280 1021 1021
intro 7293
intro 7294
mp 7246 7292 7295
intro 7296
dne 7297
mp 280 7285 7298
mp 5157 7299 1021
mp 7275 7277 7300
mp 7262 7271 7301
imp 1188 89
all 7303
imp 7304 89
spec 7303 1 1021
= 17 122
imp 945 7307
+ 422 122
= 7309 137
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 579 7314
imp 7315 89
imp 966 7316
imp 7317 89
imp 7308 7318
imp 7319 89
imp 358 3372
all 7321
imp 7322 89
imp 493 7323
imp 7324 89
imp 7325 89
imp 354 7326
imp 7327 89
imp 7328 1188
imp 7320 7329
= 5 137
imp 943 7331
= 179 736
imp 7333 89
all 7334
imp 7335 89
+ 1080 17
= 7337 419
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
imp 950 7344
imp 7345 89
imp 7332 7346
imp 7347 89
imp 354 5419
all 7349
imp 7350 89
imp 1028 7351
imp 7352 89
imp 7353 89
imp 235 7354
imp 7355 89
imp 7356 3380
imp 7348 7357
all 7358
imp 1374 634
= 179 730
imp 7361 89
all 7362
imp 7363 89
+ 1120 17
= 7365 122
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 1363 7372
imp 7373 89
imp 7360 7374
imp 7375 89
imp 1146 368
all 7377
imp 7378 89
imp 354 7379
imp 7380 89
imp 7381 89
imp 1105 7382
imp 7383 89
imp 5569 7384
imp 7376 7385
all 7386
all 7387
spec 668 122 1021
spec 7388 17 7389
spec 7359 5 7390
spec 7330 1 7391
mp 655 7392 1021
mp 510 7393 1021
mp 663 7306 7394
intro 7395
mp 7305 1021 7396
intro 7397
gen 7398
mp 7258 7302 7399
intro 7400
dne 7401
mp 7256 1021 7402
intro 7403
gen 7404
mp 7253 7255 7405
intro 7406
dne 7407
mp 676 1021 7408
intro 7409
subst 7229 0 5 1766 1917
mp 7220 7221 7411
intro 7412
mp 676 1021 7413
intro 7414
mp 1022 7410 7415
intro 7416
dne 7417
intro 7418
gen 7419
gen 7420
intro 7421
gen 7422
mp 7204 7239 7423
mp 680 7195 7424
intro 7425
imp 493 3372
all 7427
imp 7428 89
imp 493 7429
imp 7430 89
imp 7431 89
imp 358 7432
imp 7433 89
imp 7434 1188
imp 354 3372
all 7436
imp 7437 89
imp 493 7438
imp 7439 89
imp 7440 89
imp 235 7441
imp 7442 89
imp 1036 7443
all 7444
spec 379 17 1021
spec 7445 122 7446
spec 7435 1 7447
= 431 1052
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
= 2979 3345
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7328 7434
imp 7462 7463
+ 419 746
= 7465 1121
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 493 5419
all 7473
imp 7474 89
imp 1028 7475
imp 7476 89
imp 7477 89
imp 358 7478
imp 7479 89
imp 7480 7356
imp 7472 7481
all 7482
+ 137 2009
= 7484 5545
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 358 5553
all 7492
imp 7493 89
imp 1105 7494
imp 7495 89
imp 7496 89
imp 354 7497
imp 7498 89
imp 7499 5569
imp 7491 7500
all 7501
all 7502
spec 515 122 1021
spec 7503 5 7504
spec 7483 17 7505
spec 7464 1 7506
imp 945 296
+ 422 5
= 7509 137
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 589 7514
imp 7515 89
imp 966 7516
imp 7517 89
imp 7508 7518
imp 7519 89
= 2572 3345
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7520 7527
imp 320 1656
= 331 419
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 330 7534
imp 7535 89
imp 326 7536
imp 7537 89
imp 7529 7538
imp 7539 89
+ 736 302
= 403 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7540 7548
all 7549
spec 631 17 1021
spec 7550 122 7551
spec 7528 5 7552
mp 655 7553 1021
mp 7455 7507 7554
mp 510 7555 1021
mp 502 7448 7556
intro 7557
intro 7558
gen 7559
gen 7560
gen 7561
gen 7562
mp 669 7426 7563
intro 7564
imp 295 201
= 1399 137
imp 7567 89
imp 521 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 301 7573
imp 7574 89
imp 7566 7575
imp 7576 89
imp 7577 89
all 7578
imp 280 1357
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 326 7584
imp 7585 89
imp 540 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
spec 548 17 1021
spec 7591 5 7592
+ 419 455
= 454 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
spec 7599 1 1021
+ 5 70
+ 122 5210
= 7603 7604
spec 623 0 1021
= 403 1
+ 158 17
= 7608 1
+ 137 5200
= 1 7610
= 7610 1
add0 122
law 7613
= 7610 138
refl 7604
law 7616
subst 7615 5210 0 5278 7617
subst 7612 2811 122 7614 7618
subst 7611 7604 122 7619 7617
imp 295 5643
= 179 122
imp 7622 89
all 7623
imp 7624 89
+ 302 17
= 7626 137
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
imp 301 7633
imp 7634 89
imp 7621 7635
imp 7636 89
imp 633 320
= 157 419
imp 7639 89
imp 589 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 639 7645
imp 7646 89
imp 7638 7647
imp 7648 89
imp 633 1656
= 5320 419
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 521 7655
imp 7656 89
imp 639 7657
imp 7658 89
imp 7650 7659
imp 7660 89
imp 7661 7567
imp 7649 7662
imp 945 320
= 7156 736
imp 7665 89
imp 1118 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 966 7671
imp 7672 89
imp 7664 7673
imp 7674 89
imp 945 5677
= 7509 736
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 589 7681
imp 7682 89
imp 966 7683
imp 7684 89
imp 7676 7685
imp 7686 89
imp 7687 591
imp 7675 7688
all 7689
= 523 730
imp 7691 89
imp 521 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 301 7697
imp 7698 89
imp 517 7699
imp 7700 89
= 1 736
imp 295 7702
= 303 730
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 280 7708
imp 7709 89
imp 301 7710
imp 7711 89
imp 7703 7712
imp 7713 89
= 281 736
imp 7714 7715
imp 7701 7716
all 7717
all 7718
spec 619 122 1021
spec 7719 17 7720
spec 7690 1 7721
spec 7663 5 7722
mp 7577 7723 1021
mp 7637 7724 1021
subst 7609 122 7604 7620 7725
+ 1850 5
= 1 7608
= 7608 42
refl 331
law 7730
subst 7729 70 1850 1860 7731
subst 7728 331 7727 7732 7731
+ 5 1850
spec 4878 1850 4879
= 403 25
refl 7603
law 7737
subst 7736 70 1850 1860 7738
subst 7607 7734 7727 7735 7739
subst 7607 7727 331 7733 7740
subst 7607 331 7604 7726 7741
mp 7605 7606 7742
intro 7743
mp 625 7602 7744
intro 7745
mp 7601 1021 7746
intro 7747
gen 7748
mp 7579 7593 7749
intro 7750
dne 7751
intro 7752
gen 7753
gen 7754
gen 7755
mp 632 7565 7756
intro 7757
imp 633 295
= 2373 419
imp 7760 89
imp 589 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 639 7766
imp 7767 89
imp 7759 7768
imp 7769 89
imp 7661 527
imp 7770 7771
imp 639 7772
imp 7687 594
imp 7675 7774
imp 966 7775
all 7776
imp 7715 89
imp 280 7778
imp 7779 89
imp 7714 7780
imp 7701 7781
imp 301 7782
all 7783
all 7784
spec 613 122 1021
spec 7785 17 7786
spec 7777 5 7787
spec 7773 1 7788
mp 301 7789 1212
mp 534 7790 1021
mp 314 7791 1021
mp 282 1021 1021
intro 7793
intro 7794
mp 284 7792 7795
intro 7796
dne 7797
mp 282 1021 7798
intro 7799
+ 522 5
= 7801 1
mp 297 1021 1021
intro 7803
intro 7804
mp 313 1021 7805
intro 7806
dne 7807
mp 295 7808 1021
spec 3 1 1021
= 7801 13
= 522 1
spec 49 5 1021
= 522 1850
refl 69
law 7815
subst 7814 17 0 1021 7816
subst 7812 7016 0 7813 7817
refl 281
law 7819
subst 7811 69 0 7818 7820
subst 7802 2 1 7810 7821
subst 7802 1 122 7809 7822
mp 282 1021 7823
intro 7824
mp 1010 7800 7825
intro 7826
dne 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
gen 7833
mp 620 7758 7834
intro 7835
mp 531 1021 1021
intro 7837
intro 7838
mp 533 1021 7839
intro 7840
dne 7841
mp 301 7842 1021
= 7801 137
imp 7844 89
imp 643 7845
imp 7846 89
= 644 419
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 643 7852
imp 7853 89
imp 579 7849
imp 7855 89
= 2388 736
imp 7857 89
imp 1118 7858
imp 7859 89
imp 634 89
imp 2804 7861
+ 580 5
= 7863 419
imp 7864 89
imp 5384 7865
imp 7866 89
= 2393 736
imp 7868 89
imp 1355 7869
imp 7870 89
= 1233 736
imp 7872 89
imp 1118 7873
imp 7874 89
= 137 5
imp 7876 597
imp 7877 89
imp 7875 7878
imp 7871 7879
+ 5851 122
= 7881 730
imp 7882 89
imp 1407 7883
imp 7884 89
+ 768 1
= 7886 730
imp 7887 89
imp 3463 7888
imp 7889 89
= 419 5
imp 7891 2805
imp 7892 89
imp 7890 7893
imp 7885 7894
all 7895
= 575 727
imp 7897 89
all 7898
imp 7899 89
+ 5870 17
= 7901 727
imp 7902 89
imp 7900 7903
imp 7904 89
= 7 727
imp 7906 89
all 7907
imp 7908 89
+ 746 1
= 7910 727
imp 7911 89
imp 7909 7912
imp 7913 89
= 736 5
imp 7915 597
imp 7916 89
imp 7914 7917
imp 7905 7918
all 7919
all 7920
= 4461 1155
imp 7922 89
imp 1498 7923
imp 7924 89
= 7 1155
imp 7926 89
all 7927
imp 7928 89
+ 2009 1
= 7930 1155
imp 7931 89
imp 7929 7932
imp 7933 89
imp 7934 599
imp 7925 7935
all 7936
all 7937
all 7938
= 581 1470
imp 7940 89
imp 579 7941
imp 7942 89
= 590 1470
imp 7944 89
imp 589 7945
imp 7946 89
imp 7947 599
imp 7943 7948
all 7949
all 7950
all 7951
all 7952
spec 606 419 1021
spec 7953 137 7954
spec 7939 122 7955
spec 7921 5 7956
spec 7896 1 7957
spec 7880 17 7958
mp 7867 7959 1021
mp 7856 7960 1021
mp 634 1021 1021
intro 7962
intro 7963
mp 7862 7961 7964
intro 7965
dne 7966
subst 7860 5 17 7967 1021
intro 7968
mp 579 1021 1021
mp 7848 7970 1021
intro 7971
mp 7856 7969 7972
mp 585 1021 7973
intro 7974
gen 7975
mp 7850 1021 7976
intro 7977
dne 7978
intro 7979
mp 7851 1021 1021
intro 7981
intro 7982
mp 7853 1021 7983
intro 7984
dne 7985
mp 7851 7980 7986
intro 7987
mp 643 1021 1021
intro 7989
intro 7990
mp 7853 1021 7991
intro 7992
dne 7993
mp 643 7988 7994
intro 7995
imp 633 7331
imp 639 7854
imp 7998 89
imp 7997 7999
mp 7998 1021 1021
intro 8001
intro 8002
mp 8000 1021 8003
intro 8004
dne 8005
mp 639 8006 1021
mp 7854 7996 8007
intro 8008
mp 524 1021 1021
intro 8010
intro 8011
mp 526 1021 8012
intro 8013
dne 8014
mp 524 8009 8015
intro 8016
mp 526 1021 1711
intro 8018
dne 8019
mp 521 8017 8020
intro 8021
mp 527 8022 1021
mp 7847 1021 8023
intro 8024
gen 8025
mp 529 7843 8026
intro 8027
dne 8028
intro 8029
intro 8030
intro 8031
gen 8032
gen 8033
gen 8034
gen 8035
mp 614 7836 8036
intro 8037
= 419 203
imp 8039 89
all 8040
spec 251 137 1021
= 246 258
imp 8043 89
all 8044
imp 8045 89
= 246 553
imp 8047 89
all 8048
imp 8049 89
imp 2050 250
imp 8050 8051
imp 118 250
imp 326 8053
all 8054
spec 135 51 1021
spec 8055 178 8056
spec 8052 137 8057
imp 107 256
spec 185 0 1021
spec 8059 17 8060
mp 1198 8061 1205
mp 8046 8058 8062
intro 7970
intro 8064
mp 584 1021 8065
intro 8066
dne 8067
mp 579 8063 8068
mp 966 8042 8069
= 137 17
imp 595 89
imp 8071 8072
imp 8073 89
* 203 137
+ 8075 122
= 8076 736
imp 8077 89
imp 2043 8078
imp 8079 89
* 203 17
+ 8081 5
= 8082 736
imp 8083 89
imp 183 8084
imp 8085 89
= 123 419
imp 8087 89
all 8088
imp 8089 89
imp 1325 89
all 8091
imp 8092 89
imp 8093 2051
imp 5502 8094
spec 224 137 1021
spec 8095 17 8096
= 575 178
imp 8098 89
all 8099
imp 8100 89
* 6 122
+ 8102 17
= 8103 730
+ 58 137
= 8105 730
imp 8106 7262
imp 8104 8107
imp 8101 8108
= 554 258
imp 8110 89
all 8111
imp 8112 89
* 178 5
+ 8114 122
= 8115 727
* 178 1
+ 8117 419
= 8118 727
imp 8119 214
imp 8116 8120
imp 8113 8121
all 8122
= 1448 553
imp 8124 89
all 8125
imp 8126 89
* 258 5
+ 8128 137
= 8129 1155
+ 263 17
= 8131 1155
imp 8132 214
imp 8130 8133
imp 8127 8134
all 8135
all 8136
= 561 1470
= 564 1470
imp 8139 214
imp 8138 8140
imp 559 8141
all 8142
all 8143
all 8144
= 561 1517
= 564 1517
imp 8147 214
imp 8146 8148
imp 559 8149
all 8150
all 8151
all 8152
all 8153
spec 573 736 1021
spec 8154 1 8155
spec 8145 5 8156
spec 8137 122 8157
spec 8123 17 8158
spec 8109 137 8159
mp 183 8160 1021
mp 8083 8161 1021
mp 8077 8162 1021
mp 7155 8097 8163
= 1448 178
imp 8165 89
all 8166
imp 8167 89
* 6 419
+ 8169 137
= 8170 730
+ 58 17
= 8172 730
imp 8173 8093
imp 8171 8174
imp 8168 8175
+ 5487 1
= 8177 258
imp 8178 89
all 8179
imp 8180 89
+ 8114 419
= 8182 727
+ 8117 122
= 8184 727
imp 8185 214
imp 8183 8186
imp 8181 8187
all 8188
s 730
+ 8190 1
= 8191 553
imp 8192 89
all 8193
imp 8194 89
+ 8128 736
= 8196 1155
imp 8197 8133
imp 8195 8198
all 8199
all 8200
spec 8145 122 8156
spec 8201 5 8202
spec 8189 137 8203
spec 8176 17 8204
mp 2043 8205 1021
mp 8077 8206 1021
mp 8083 8207 1021
mp 8090 8164 8208
mp 8071 1021 8209
+ 8075 5
= 8076 8211
= 3151 42
imp 8213 8071
= 3203 13
imp 8215 7891
all 8216
spec 46 122 1021
spec 8217 5 8218
spec 8214 8075 8219
= 8170 1
= 730 1
= 8103 8172
refl 137
law 8224
subst 5677 137 17 8209 8225
refl 8082
law 8227
subst 8223 17 137 8226 8228
= 1 8103
subst 8230 8082 736 1021 8228
subst 8222 8082 8211 8229 8231
subst 8221 736 8211 8232 1021
mp 8212 8220 8233
mp 595 8210 8234
intro 8235
intro 8236
mp 8083 1021 1021
intro 8238
intro 8239
mp 8085 1021 8240
intro 8241
dne 8242
mp 8083 8237 8243
intro 8244
mp 183 1021 1021
intro 8246
intro 8247
mp 8085 1021 8248
intro 8249
dne 8250
mp 183 8245 8251
intro 8252
+ 1012 17
= 8254 730
imp 8255 89
imp 2528 8256
imp 8257 89
subst 8258 419 203 1021 1021
mp 8086 8253 8259
intro 8260
mp 8077 1021 1021
intro 8262
intro 8263
mp 8079 1021 8264
intro 8265
dne 8266
mp 8077 8261 8267
intro 8268
mp 2043 1021 1021
intro 8270
intro 8271
mp 8079 1021 8272
intro 8273
dne 8274
mp 2043 8269 8275
intro 8276
= 1448 5
imp 8278 89
all 8279
imp 8280 89
+ 1215 137
= 8282 730
imp 8283 89
imp 8281 8284
imp 8285 89
subst 8286 419 203 1021 1021
mp 8080 8277 8287
mp 8074 1021 8288
intro 8289
gen 8290
mp 8041 8070 8291
intro 8292
dne 8293
intro 8294
intro 8295
gen 8296
gen 8297
gen 8298
gen 8299
gen 8300
gen 8301
mp 607 8038 8302
intro 8303
* 555 17
+ 8305 137
s 8306
+ 8307 1
= 8308 8306
imp 8309 89
all 8310
imp 8311 89
spec 191 561 1021
* 555 5
+ 8314 122
+ 8315 1
= 8316 8306
imp 8317 89
all 8318
imp 8319 89
= 8308 8315
imp 8321 89
all 8322
imp 8323 89
* 5487 122
+ 8325 419
s 8326
+ 8327 1
* 5487 17
+ 8329 137
= 8328 8330
imp 8331 89
all 8332
imp 8333 89
+ 8330 1
= 8335 5
imp 8336 89
all 8337
imp 8338 89
= 8328 5
imp 8340 89
all 8341
imp 8342 89
imp 8339 8343
imp 8334 8344
* 8190 137
+ 8346 736
s 8347
+ 8348 1
= 8349 17
imp 8350 89
all 8351
imp 8352 89
= 8349 5
imp 8354 89
all 8355
imp 8356 89
imp 118 8357
imp 8353 8358
all 8359
s 561
spec 135 8361 1021
spec 8360 564 8362
spec 8345 561 8363
+ 8305 555
+ 8365 1
= 8366 8315
imp 8367 89
all 8368
imp 8369 89
= 8308 8365
imp 8371 89
all 8372
imp 8373 89
+ 8325 5487
= 8328 8375
imp 8376 89
all 8377
imp 8378 89
+ 8375 1
= 8380 5
imp 8381 89
all 8382
imp 8383 89
imp 8384 8343
imp 8379 8385
+ 560 553
spec 8360 8387 8362
spec 8386 564 8388
+ 8305 553
+ 8390 1
= 8391 8365
imp 8392 89
all 8393
imp 8394 89
= 8308 8390
imp 8396 89
all 8397
imp 8398 89
+ 8325 555
= 8328 8400
imp 8401 89
all 8402
imp 8403 89
+ 8400 1
= 8405 5
imp 8406 89
all 8407
imp 8408 89
imp 8409 8343
imp 8404 8410
+ 560 258
spec 8360 8412 8362
spec 8411 8387 8413
= 8361 8412
= 8307 1
imp 8416 8343
spec 120 8361 1021
spec 8417 8412 8418
= 1 8390
addS 560 122
law 8421
refl 8412
law 8423
subst 8420 8412 8361 8422 8424
mp 8415 8419 8425
mp 8399 8414 8426
+ 8305 1
= 8428 8305
imp 8429 89
all 8430
imp 8431 89
+ 8325 1
= 8433 8325
imp 8434 89
all 8435
imp 8436 89
+ 8325 5
= 8405 8438
imp 8439 89
all 8440
imp 8441 89
imp 8281 8442
imp 8437 8443
+ 8346 1
= 8445 8346
imp 8446 89
all 8447
imp 8448 89
+ 8346 17
+ 8450 1
+ 8346 5
= 8451 8452
imp 8453 89
all 8454
imp 8455 89
imp 118 8456
imp 8449 8457
all 8458
s 727
* 8460 419
+ 8461 1
= 8462 122
imp 8463 89
all 8464
imp 8465 89
+ 8461 17
+ 8467 1
= 8468 145
imp 8469 89
all 8470
imp 8471 89
imp 118 8472
imp 8466 8473
all 8474
all 8475
spec 154 560 1021
spec 8476 560 8477
spec 8459 258 8478
spec 8444 553 8479
spec 102 560 1021
mp 8432 8480 8481
mp 559 8482 1021
mp 8395 8427 8483
mp 8374 8389 8484
+ 8314 1
= 8486 8315
imp 8487 89
all 8488
imp 8489 89
= 8366 8314
imp 8491 89
all 8492
imp 8493 89
= 8380 8329
imp 8495 89
all 8496
imp 8497 89
+ 8329 1
= 8499 5
imp 8500 89
all 8501
imp 8502 89
imp 8503 8384
imp 8498 8504
+ 8346 8190
+ 8506 1
= 8507 17
imp 8508 89
all 8509
imp 8510 89
= 8507 5
imp 8512 89
all 8513
imp 8514 89
imp 118 8515
imp 8511 8516
all 8517
spec 135 8387 1021
spec 8518 563 8519
spec 8505 564 8520
* 555 178
+ 8522 1
= 8523 8314
imp 8524 89
all 8525
imp 8526 89
= 8366 8522
imp 8528 89
all 8529
imp 8530 89
* 5487 258
= 8380 8532
imp 8533 89
all 8534
imp 8535 89
+ 8532 1
= 8537 5
imp 8538 89
all 8539
imp 8540 89
imp 8541 8384
imp 8536 8542
* 553 6
spec 8518 8544 8519
spec 8543 563 8545
= 8387 8544
= 8365 1
imp 8548 8384
spec 120 8387 1021
spec 8549 8544 8550
= 1 8522
mulS 553 5
law 8553
refl 8544
law 8555
subst 8552 8544 8387 8554 8556
mp 8547 8551 8557
mp 8531 8546 8558
= 1448 555
imp 8560 89
all 8561
imp 8562 89
= 8177 5487
imp 8564 89
all 8565
imp 8566 89
* 5487 5
= 8537 8568
imp 8569 89
all 8570
imp 8571 89
imp 2528 8572
imp 8567 8573
= 8191 8190
imp 8575 89
all 8576
imp 8577 89
* 8190 17
+ 8579 1
* 8190 5
= 8580 8581
imp 8582 89
all 8583
imp 8584 89
imp 118 8585
imp 8578 8586
all 8587
+ 8460 1
= 8589 122
imp 8590 89
all 8591
imp 8592 89
* 8460 17
+ 8594 1
= 8595 158
imp 8596 89
all 8597
imp 8598 89
imp 118 8599
imp 8593 8600
all 8601
all 8602
spec 167 553 1021
spec 8603 553 8604
spec 8588 6 8605
spec 8574 1 8606
spec 102 553 1021
mp 8563 8607 8608
mp 196 8609 1021
mp 8527 8559 8610
mp 8494 8521 8611
= 564 564
spec 8488 17 1021
refl 564
law 8615
mp 8613 8614 8616
intro 8617
mp 8490 8612 8618
mp 8370 8485 8619
mp 8324 8364 8620
= 564 561
= 8315 1
imp 8623 8339
spec 120 564 1021
spec 8624 561 8625
= 1 8306
refl 561
law 8628
subst 8627 561 419 1021 8629
subst 8623 419 561 8630 1021
mp 8622 8626 8631
mp 8320 8621 8632
mp 8312 8313 8633
intro 8634
imp 214 89
spec 551 1 1021
spec 550 5 8637
mp 8636 8638 1021
mp 196 8635 8639
intro 8640
dne 8641
intro 8642
intro 8643
intro 8644
gen 8645
gen 8646
gen 8647
gen 8648
gen 8649
gen 8650
mp 574 8304 8651
intro 8652
imp 2814 89
spec 220 1 1021
spec 219 5 8655
mp 214 8656 2448
spec 7126 1 7127
subst 2814 1 5 1021 2816
mp 114 8658 8659
mp 118 1021 8660
intro 8661
mp 8654 8657 8662
intro 8663
gen 8664
gen 8665
mp 552 8653 8666
intro 8667
imp 280 978
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 250 8676
spec 293 5 1021
spec 8677 1 8678
mp 250 8679 7073
imp 7579 89
imp 633 201
imp 594 89
all 8683
imp 8684 89
imp 639 8685
imp 8686 89
imp 8682 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
spec 8690 5 1021
imp 527 7770
imp 594 7675
all 8695
imp 7780 7701
all 8697
all 8698
spec 538 122 1021
spec 8699 17 8700
spec 8696 5 8701
spec 8694 1 8702
mp 285 8703 1021
mp 534 8693 8704
intro 8705
mp 8692 1021 8706
intro 8707
gen 8708
mp 287 1021 8709
intro 8710
dne 8711
mp 8681 1021 8712
intro 8713
gen 8714
mp 290 8680 8715
intro 8716
dne 8717
mp 547 1021 8718
intro 8719
imp 201 2478
+ 5213 1
= 8722 17
imp 8723 89
imp 330 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 250 8729
imp 8730 89
imp 8721 8731
imp 8732 89
spec 545 0 1021
mp 8721 1021 2492
imp 250 1200
spec 199 0 1021
spec 8736 1 8737
mp 250 8738 1021
mp 1199 8739 2817
intro 8740
dne 8741
intro 8742
mp 8730 8735 8743
intro 8744
mp 8733 8734 8745
intro 8746
mp 547 1021 8747
intro 8748
mp 202 8720 8749
intro 8750
dne 8751
gen 8752
gen 8753
mp 549 8668 8754
intro 8755
spec 8736 17 8737
= 246 178
imp 8758 89
all 8759
imp 8760 89
imp 196 250
imp 8761 8762
spec 8055 203 8056
spec 8763 17 8764
spec 8059 1 8060
mp 107 8766 7068
mp 256 8765 8767
mp 284 1021 7295
intro 8769
dne 8770
mp 280 8768 8771
mp 301 8757 8772
mp 1193 8773 1839
intro 8774
dne 8775
intro 8776
mp 517 1021 8777
spec 528 1 1021
mp 285 8779 1021
intro 8780
intro 8781
mp 531 8778 8782
intro 8783
intro 8784
gen 8785
gen 8786
gen 8787
gen 8788
mp 539 8756 8789
intro 8790
+ 122 69
+ 0 70
= 8792 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
spec 417 1 1021
spec 416 5 8801
+ 137 69
= 8803 8793
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
+ 137 70
= 8792 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
+ 137 158
+ 419 302
= 8819 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
+ 419 158
= 8828 899
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
= 8819 899
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8835 8842
imp 8827 8843
+ 419 453
= 8845 465
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
= 8845 456
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 463 8859
imp 8852 8860
all 8861
spec 451 1 1021
spec 450 5 8863
spec 8862 17 8864
spec 8844 0 8865
+ 122 70
= 8803 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
= 403 8820
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8835 8881
spec 475 1 1021
spec 474 17 8883
spec 8882 5 8884
imp 2782 8835
imp 1068 8886
= 302 736
imp 8888 89
all 8889
imp 8890 89
imp 1271 463
imp 8891 8892
all 8893
spec 485 1 1021
spec 484 122 8895
spec 8894 17 8896
spec 8887 5 8897
mp 499 1021 1021
intro 8899
intro 8900
mp 501 1021 8901
intro 8902
dne 8903
mp 498 8904 6941
intro 8905
dne 8906
mp 358 8898 8907
mp 430 8908 1021
mp 8874 8885 8909
mp 8818 8866 8910
spec 488 1 1021
spec 487 17 8912
mp 501 1021 6948
intro 8914
dne 8915
mp 354 8913 8916
mp 8810 8911 8917
mp 8800 8802 8918
mp 235 1021 8919
mp 358 1021 8907
imp 493 1106
all 8922
imp 8923 89
imp 1068 8924
imp 8925 89
imp 8926 89
imp 707 8927
mp 8926 1021 1021
intro 8929
intro 8930
mp 8928 1021 8931
intro 8932
dne 8933
mp 8923 1021 1021
intro 8935
intro 8936
mp 8925 8934 8937
intro 8938
dne 8939
spec 8922 1 8940
+ 419 69
= 8942 8793
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
spec 416 122 8801
= 8942 8811
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
+ 736 158
= 8958 8820
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
= 8958 899
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8835 8972
imp 8965 8973
+ 730 453
= 8975 465
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 8975 456
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 463 8989
imp 8982 8990
all 8991
spec 450 122 8863
spec 8992 17 8993
spec 8974 0 8994
+ 419 70
= 8803 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
spec 8882 122 8884
= 7465 1264
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 8835
imp 1101 9012
= 302 730
imp 9014 89
all 9015
imp 9016 89
imp 5630 463
imp 9017 9018
all 9019
spec 484 137 8895
spec 9020 17 9021
spec 9013 122 9022
mp 493 9023 1021
= 3270 1264
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 5675
spec 5639 122 5640
spec 9032 17 9033
mp 3269 9034 1021
mp 7462 9024 9035
mp 9003 9004 9036
mp 8957 8995 9037
mp 354 8913 1021
mp 8810 9038 9039
mp 8949 8950 9040
mp 358 8941 9041
mp 493 9042 1021
intro 9043
intro 9044
gen 9045
mp 504 8921 9046
intro 9047
mp 507 8920 9048
intro 9049
intro 9050
intro 9051
gen 9052
gen 9053
gen 9054
gen 9055
mp 516 8791 9056
intro 9057
= 454 2925
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
+ 17 5200
= 9066 404
imp 9067 89
all 9068
imp 9069 89
spec 9063 0 1021
+ 5 5210
= 9072 8793
spec 9068 1 1021
= 9066 1
+ 0 158
= 1 9076
= 9076 1
= 9076 2
refl 8793
law 9080
subst 9079 70 1850 1860 9081
subst 9078 1864 1850 1865 9082
subst 9077 8793 1850 9083 9081
subst 7076 1850 8793 9084 1860
subst 596 70 8793 9085 7086
= 9066 25
refl 9072
law 9088
subst 9087 5210 0 5278 9089
subst 9075 2062 5 3024 9090
subst 9075 5 8793 9086 9091
mp 9073 9074 9092
intro 9093
mp 9070 9071 9094
intro 9095
mp 9065 1021 9096
intro 9097
gen 9098
mp 414 1021 9099
intro 9100
dne 9101
intro 9102
gen 9103
gen 9104
mp 489 9058 9105
intro 9106
= 7465 5526
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
+ 736 2009
+ 419 734
= 9115 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
* 730 522
+ 419 9124
= 9125 5526
imp 9126 89
all 9127
imp 9128 89
spec 9121 69 1021
* 736 69
+ 137 9131
+ 122 4129
= 9132 9133
spec 9127 70 1021
= 9125 1
* 839 5
+ 137 9137
* 741 17
+ 419 9139
= 9140 1
+ 122 4128
* 741 5
+ 137 9143
= 9144 1
* 1 1646
+ 9146 122
* 730 158
+ 137 9148
= 1 9149
= 9149 1
+ 122 9146
spec 3152 9146 3153
= 9149 138
= 9148 1
* 736 1850
* 730 1854
= 9157 1
* 1 839
* 5 741
= 9160 59
refl 9159
law 9162
subst 9161 839 1646 3746 9163
* 1637 17
* 1636 1
* 5 1120
= 9166 9167
spec 85 736 3962
spec 9168 17 9169
* 1080 17
* 746 122
= 9172 1012
spec 3744 1 3745
refl 9171
law 9175
subst 9173 1080 1637 9174 9176
= 1 9172
spec 3774 1 3775
spec 3977 17 9179
subst 9178 9171 9156 9180 9176
subst 9158 9171 9165 9177 9181
subst 9158 9165 9159 9170 9182
subst 9158 9159 9146 9164 9183
= 9148 1120
refl 4129
law 9186
subst 9185 70 1850 1860 9187
subst 9155 9156 9146 9184 9188
refl 9133
law 9190
subst 9154 4129 9146 9189 9191
subst 9151 9152 9147 9153 9192
subst 9150 9133 9147 9193 9191
= 9144 138
= 9143 1
* 4093 5
= 9197 1
* 17 1637
* 122 1636
= 9200 1
* 1850 736
spec 4227 736 4228
* 70 736
* 158 730
= 9205 3743
refl 9204
law 9207
subst 9206 70 1850 1860 9208
= 1 9205
spec 3757 736 4242
subst 9210 9204 9199 9211 9208
subst 9201 9204 9202 9209 9212
subst 9201 9202 9146 9203 9213
* 122 746
= 9215 302
refl 4081
law 9217
subst 9216 1080 1637 9174 9218
* 122 1120
= 4096 9220
spec 4240 736 4241
spec 9221 1 9222
subst 9198 4081 9199 9219 9223
subst 9198 9199 9146 9214 9224
= 9143 64
refl 4128
law 9227
subst 9226 839 1646 3746 9228
subst 9196 4080 9146 9225 9229
refl 9142
law 9231
subst 9195 4128 9146 9230 9232
subst 9145 9152 9147 9153 9233
subst 9145 9147 9133 9194 9234
+ 137 64
= 2979 9236
= 1 741
refl 839
law 9239
subst 9238 839 419 1021 9240
subst 9237 419 839 9241 3179
subst 3176 9142 9133 9235 9242
subst 3201 423 9133 9243 1021
+ 419 1850
= 9140 9245
refl 9138
law 9247
subst 9246 839 419 1021 9248
subst 9141 421 9133 9244 9249
+ 3736 137
= 1 9140
+ 137 3736
spec 3204 3736 3205
= 9140 968
= 9139 1
* 1646 5
* 4093 17
= 9258 1
* 17 1214
* 122 3751
= 9261 1
* 2165 736
spec 4285 736 4286
* 69 736
* 522 730
= 9266 3743
refl 9265
law 9268
subst 9267 69 2165 4138 9269
= 1 9266
spec 4297 736 4298
subst 9271 9265 9260 9272 9269
subst 9262 9265 9263 9270 9273
subst 9262 9263 3736 9264 9274
* 17 768
* 122 1078
= 9277 302
refl 9276
law 9279
subst 9278 768 1214 3763 9280
spec 9221 5 9222
subst 9259 9276 9260 9281 9282
subst 9259 9260 3736 9275 9283
= 9139 1850
refl 9137
law 9286
subst 9285 839 1646 3746 9287
subst 9256 9257 3736 9284 9288
subst 9255 9137 3736 9289 9248
subst 9141 9253 9251 9254 9290
subst 9252 9138 9251 9291 9248
= 9125 968
= 9124 1
= 9124 1120
refl 9131
law 9296
subst 9295 69 2165 4138 9297
subst 9294 3572 3736 3781 9298
refl 9132
law 9300
subst 9293 9131 3736 9299 9301
subst 9136 9253 9251 9254 9302
subst 9136 9251 9138 9292 9303
subst 9136 9138 9133 9250 9304
mp 9134 9135 9305
intro 9306
mp 9129 9130 9307
intro 9308
mp 9123 1021 9309
intro 9310
gen 9311
mp 426 1021 9312
intro 9313
dne 9314
mp 9114 1021 9315
intro 9316
gen 9317
mp 429 1021 9318
intro 9319
dne 9320
mp 2986 1021 9321
intro 9322
gen 9323
mp 479 1021 9324
intro 9325
dne 9326
intro 9327
intro 9328
gen 9329
gen 9330
gen 9331
gen 9332
mp 486 9107 9333
intro 9334
spec 7460 1 1021
= 456 454
spec 7450 5 1021
= 1 2884
refl 454
law 9340
subst 9339 454 456 1021 9341
mp 9337 9338 9342
intro 9343
mp 7452 9336 9344
intro 9345
mp 7462 1021 9346
intro 9347
gen 9348
mp 459 1021 9349
intro 9350
dne 9351
mp 7455 1021 9352
intro 9353
gen 9354
mp 462 1021 9355
intro 9356
dne 9357
intro 9358
gen 9359
gen 9360
gen 9361
mp 476 9335 9362
intro 9363
= 5544 9116
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
+ 727 3542
+ 736 3544
= 9372 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
* 727 143
+ 730 9381
= 9382 9116
imp 9383 89
all 9384
imp 9385 89
spec 9378 145 1021
* 730 145
+ 736 9388
* 730 25
+ 137 9390
= 9389 9391
spec 9384 25 1021
= 9382 1
+ 3291 746
+ 730 1408
+ 9396 732
= 9397 1
+ 419 1078
+ 9399 746
+ 736 2132
+ 9401 732
= 9402 1
+ 7465 1078
+ 736 732
+ 9405 2132
= 9406 1
+ 5526 1078
+ 419 2009
+ 9409 2132
= 9410 1
+ 3751 137
+ 3743 9412
* 727 145
+ 419 9414
= 1 9415
= 9415 1
+ 3743 3751
+ 137 9418
+ 4804 4489
+ 419 9420
= 9421 1
+ 137 3751
+ 3743 9423
+ 419 4489
+ 4804 9425
+ 4804 1
= 9426 9427
spec 3204 3751 3205
refl 9424
law 9430
subst 9428 9423 9412 9429 9431
+ 419 9427
+ 4804 968
= 9433 9434
+ 736 8
+ 5 954
= 9436 9437
all 9438
spec 34 137 1021
spec 9439 3743 9440
spec 9435 3751 9441
subst 9422 9424 9413 9432 9442
= 9415 968
= 9414 1
* 730 42
* 727 923
= 9447 1
+ 1120 1078
+ 2009 2132
= 9450 1
+ 3743 1078
+ 4804 2132
= 9453 9427
refl 9452
law 9455
subst 9454 1078 3751 4706 9456
= 9450 5891
refl 9449
law 9459
subst 9458 1120 3743 4820 9460
subst 9451 9452 9418 9457 9461
* 727 8
+ 2009 734
= 9463 9464
spec 5071 1 5072
spec 9465 17 9466
subst 9448 9449 9418 9462 9467
= 9414 734
spec 6860 1 6861
refl 9390
law 9471
subst 9469 25 42 9470 9472
subst 9445 9446 9418 9468 9473
refl 9391
law 9475
subst 9444 9390 9418 9474 9476
subst 9417 9419 9413 9443 9477
subst 9416 9391 9413 9478 9476
+ 3743 137
+ 9480 3751
+ 4804 419
+ 9482 4489
= 9483 1
+ 9482 1
= 9485 9434
+ 6310 5
+ 9487 1
+ 6310 8
= 9488 9489
all 9490
spec 23 3743 1021
spec 9491 137 9492
spec 9486 3751 9493
subst 9484 9424 9413 9432 9494
+ 9480 1078
+ 9482 2132
= 9497 9485
refl 9496
law 9499
subst 9498 1078 3751 4706 9500
= 9410 5891
= 9409 1
+ 137 3743
spec 3204 3743 3205
= 9409 968
refl 5526
law 9507
subst 9506 1120 3743 4820 9508
subst 9503 9504 9480 9505 9509
refl 9408
law 9511
subst 9502 5526 9480 9510 9512
subst 9411 9496 9481 9501 9513
subst 9411 9481 9413 9495 9514
subst 9411 9413 9391 9479 9515
= 9406 5891
refl 9404
law 9518
subst 9517 7465 5526 1021 9519
subst 9407 9408 9391 9516 9520
+ 1636 4475
= 1 9406
+ 1636 419
+ 9524 3751
+ 6670 736
+ 9526 4489
= 9527 1
+ 1636 4509
+ 6670 4511
+ 6670 1
= 9530 9531
refl 9529
law 9533
subst 9532 4509 4475 4517 9534
+ 9526 1
+ 6670 954
= 9536 9537
+ 6677 5
+ 9539 1
+ 6677 8
= 9540 9541
all 9542
spec 23 1636 1021
spec 9543 419 9544
spec 9538 3751 9545
subst 9528 9529 9522 9535 9546
+ 9524 1078
+ 9526 2132
= 9549 9536
refl 9548
law 9551
subst 9550 1078 3751 4706 9552
= 9405 1
+ 419 1636
spec 4515 1636 4516
= 9405 954
spec 4704 5 4705
refl 7465
law 9559
subst 9557 746 1636 9558 9560
subst 9554 9555 9524 9556 9561
subst 9517 7465 9524 9562 9519
subst 9407 9548 9525 9553 9563
subst 9407 9525 9522 9547 9564
subst 9523 9404 9522 9565 9519
+ 4475 1636
+ 4727 6670
= 9568 1
+ 3751 9524
+ 4489 9531
+ 6670 4602
= 9571 9572
spec 4618 1636 4619
spec 9573 419 9574
+ 3751 9555
+ 736 6670
+ 4489 9577
= 9578 4602
refl 9576
law 9580
subst 9579 9555 9524 9556 9581
spec 4765 1636 4771
subst 9569 9576 9570 9582 9583
subst 9569 9570 9522 9575 9584
+ 4475 746
+ 4727 732
= 9587 4763
refl 9586
law 9589
subst 9588 746 1636 9558 9590
+ 1 732
= 9402 9592
= 9401 1
= 9401 954
refl 9399
law 9596
subst 9595 1078 3751 4706 9597
subst 9594 4509 4475 4517 9598
refl 9400
law 9600
subst 9593 9399 4475 9599 9601
subst 9403 9586 9567 9591 9602
subst 9403 9567 9522 9585 9603
subst 9403 9522 9404 9566 9604
subst 9403 9404 9391 9521 9605
= 9397 9592
refl 9395
law 9608
subst 9607 3291 9399 1021 9609
subst 9398 9400 9391 9606 9610
+ 4093 736
+ 1636 9612
= 1 9397
+ 9612 1636
* 137 727
+ 9616 730
+ 9617 6670
= 9618 1
+ 1636 736
+ 4093 9620
+ 9616 9531
+ 9616 1
+ 6670 9623
= 9622 9624
* 419 1155
+ 9626 8
+ 9626 1
+ 5 9628
= 9627 9629
all 9630
spec 34 4093 1021
spec 9631 1636 9632
spec 9625 736 9633
+ 736 1636
+ 4093 9635
+ 730 6670
+ 9616 9637
= 9638 9623
spec 6501 1636 6502
refl 9636
law 9641
subst 9639 9635 9620 9640 9642
+ 9617 1
+ 9616 1327
= 9644 9645
+ 9626 5
+ 9647 1
= 9648 9627
all 9649
spec 23 4093 1021
spec 9650 736 9651
spec 9646 1636 9652
subst 9619 9636 9621 9643 9653
subst 9619 9621 9613 9634 9654
+ 9612 746
+ 9617 732
= 9657 9644
refl 9656
law 9659
subst 9658 746 1636 9558 9660
= 9396 1
+ 736 4093
spec 6501 4093 6502
= 9396 1327
spec 4704 122 4705
refl 3291
law 9667
subst 9665 741 4093 9666 9668
subst 9662 9663 9612 9664 9669
subst 9607 3291 9612 9670 9609
subst 9398 9656 9615 9661 9671
subst 9398 9615 9613 9655 9672
subst 9614 9395 9613 9673 9609
+ 1636 4093
+ 736 9675
+ 6670 9616
+ 730 9677
= 9678 1
+ 1636 9663
+ 730 9616
+ 6670 9681
= 9682 9531
refl 9680
law 9684
subst 9683 9663 9612 9664 9685
+ 730 9531
+ 6670 1327
= 9687 9688
spec 6513 1636 6514
spec 9689 4093 9690
subst 9679 9680 9613 9686 9691
= 9382 1327
= 9381 1
* 730 923
* 727 861
= 9696 1
+ 746 741
+ 732 1408
= 9699 1
+ 1636 741
+ 6670 1408
= 9702 9531
refl 9701
law 9704
subst 9703 741 4093 9666 9705
+ 1 1408
= 9699 9707
refl 9698
law 9709
subst 9708 746 1636 9558 9710
subst 9700 9701 9675 9706 9711
* 727 25
+ 732 734
= 9713 9714
spec 5071 5 5072
spec 9715 122 9716
subst 9697 9698 9675 9712 9717
= 9381 734
refl 9388
law 9720
subst 9719 145 923 6610 9721
subst 9694 9695 9675 9718 9722
refl 9389
law 9724
subst 9693 9388 9675 9723 9725
subst 9394 9676 9613 9692 9726
subst 9394 9613 9395 9674 9727
subst 9394 9395 9391 9611 9728
mp 9392 9393 9729
intro 9730
mp 9386 9387 9731
intro 9732
mp 9380 1021 9733
intro 9734
gen 9735
mp 9110 1021 9736
intro 9737
dne 9738
mp 9371 1021 9739
intro 9740
gen 9741
mp 9113 1021 9742
intro 9743
dne 9744
mp 5533 1021 9745
intro 9746
gen 9747
mp 426 1021 9748
intro 9749
dne 9750
mp 5525 1021 9751
intro 9752
gen 9753
mp 429 1021 9754
intro 9755
dne 9756
intro 9757
intro 9758
gen 9759
gen 9760
gen 9761
gen 9762
mp 452 9364 9763
intro 9764
+ 122 156
= 455 9766
imp 9767 89
all 9768
imp 9769 89
= 455 156
imp 9771 89
all 9772
imp 9773 89
= 422 2675
imp 9775 89
all 9776
imp 9777 89
= 422 137
imp 9779 89
all 9780
imp 9781 89
imp 9778 9782
imp 2718 9783
= 1080 18
imp 9785 89
all 9786
imp 9787 89
= 1080 17
imp 9789 89
all 9790
imp 9791 89
imp 9788 9792
imp 2760 9793
all 9794
spec 401 122 1021
spec 9795 17 9796
spec 9784 158 9797
= 158 158
spec 9772 5 1021
refl 158
law 9801
mp 9799 9800 9802
intro 9803
mp 9774 9798 9804
= 302 403
spec 9768 1 1021
= 453 1
= 1 9766
refl 403
law 9810
subst 9809 403 404 1021 9811
+ 0 453
= 1 9813
= 9813 1
+ 0 1012
spec 3 1012 1021
= 9813 2
refl 404
law 9819
subst 9818 302 1012 1781 9820
subst 9815 9816 1012 9817 9821
subst 9814 404 1012 9822 9820
subst 9808 1012 404 9823 1781
subst 9808 404 403 9812 9824
mp 9806 9807 9825
intro 9826
mp 9770 9805 9827
mp 480 1021 9828
intro 9829
gen 9830
mp 407 1021 9831
intro 9832
dne 9833
mp 384 1021 9834
intro 9835
gen 9836
mp 410 1021 9837
intro 9838
dne 9839
intro 9840
gen 9841
gen 9842
mp 418 9765 9843
intro 9844
+ 5 17
= 302 9846
imp 9847 89
all 9848
imp 9849 89
= 455 17
imp 9851 89
all 9852
imp 9853 89
= 455 18
imp 9855 89
all 9856
imp 9857 89
imp 9858 1754
imp 9854 9859
= 422 17
imp 9861 89
all 9862
imp 9863 89
= 422 18
imp 9865 89
all 9866
imp 9867 89
imp 9868 2718
imp 9864 9869
all 9870
spec 396 17 1021
spec 9871 1 9872
spec 9860 5 9873
mp 392 9874 1021
spec 4878 1 4879
subst 1754 8 13 9876 1021
mp 9850 9875 9877
intro 9878
intro 9879
gen 9880
gen 9881
gen 9882
mp 402 9845 9883
intro 9884
= 455 882
imp 9886 89
all 9887
= 422 122
imp 9889 89
all 9890
imp 9891 89
+ 3013 1
= 9893 137
imp 9894 89
all 9895
imp 9896 89
spec 97 137 1021
subst 2760 0 17 1839 9898
intro 9899
+ 0 137
= 2626 9901
imp 9902 89
all 9903
imp 9904 89
= 3160 5260
imp 9906 89
all 9907
imp 9908 89
= 138 0
imp 9910 89
all 9911
imp 9912 89
imp 9909 9913
+ 2366 1
= 9915 18
imp 9916 89
all 9917
imp 9918 89
imp 9919 7053
all 9920
spec 176 17 1021
spec 9921 0 9922
spec 9914 122 9923
= 9893 9901
imp 9925 89
all 9926
imp 9927 89
= 2626 3013
imp 9929 89
all 9930
imp 9931 89
+ 419 137
= 2319 9933
imp 9934 89
all 9935
imp 9936 89
+ 9933 1
= 9938 5
imp 9939 89
all 9940
imp 9941 89
imp 9942 2650
imp 9937 9943
+ 0 122
spec 2659 882 2660
spec 9944 9945 9946
= 863 882
= 1288 1
imp 9949 2650
spec 120 863 1021
spec 9950 882 9951
= 1 3013
spec 3152 17 3153
refl 882
law 9955
subst 9953 882 863 9954 9956
mp 9948 9952 9957
mp 9932 9947 9958
= 138 9901
imp 9960 89
all 9961
imp 9962 89
= 9938 419
imp 9964 89
all 9965
imp 9966 89
imp 2674 9942
imp 9967 9968
+ 736 419
+ 9970 1
= 9971 17
imp 9972 89
all 9973
imp 9974 89
= 9971 5
imp 9976 89
all 9977
imp 9978 89
imp 118 9979
imp 9975 9980
all 9981
spec 135 882 1021
spec 9982 122 9983
spec 9969 9945 9984
mp 9897 9985 1021
= 122 9945
= 137 1
imp 9988 2674
spec 120 122 1021
spec 9989 9945 9990
= 1 9901
spec 3 122 1021
refl 9945
law 9994
subst 9992 9945 122 9993 9995
mp 9987 9991 9996
mp 9963 9986 9997
mp 9928 9959 9998
mp 9905 9924 9999
mp 5167 5249 10000
mp 295 9900 10001
intro 10002
= 1233 137
imp 10004 89
all 10005
imp 10006 89
= 9893 420
imp 10008 89
all 10009
imp 10010 89
= 9938 839
imp 10012 89
all 10013
imp 10014 89
imp 1242 9942
imp 10015 10016
spec 9982 455 9983
spec 10017 122 10018
= 882 455
= 3013 1
imp 10021 9942
spec 120 882 1021
spec 10022 455 10023
subst 2853 455 882 1021 2855
mp 10020 10024 10025
mp 10011 10019 10026
= 7156 137
imp 10028 89
all 10029
imp 10030 89
= 1233 766
imp 10032 89
all 10033
imp 10034 89
= 1238 765
imp 10036 89
all 10037
imp 10038 89
= 1969 5
imp 10040 89
all 10041
imp 10042 89
imp 10043 1242
imp 10039 10044
+ 741 1
= 10046 17
imp 10047 89
all 10048
imp 10049 89
= 10046 5
imp 10051 89
all 10052
imp 10053 89
imp 118 10054
imp 10050 10055
all 10056
spec 135 455 1021
spec 10057 453 10058
spec 10045 122 10059
= 1238 768
imp 10061 89
all 10062
imp 10063 89
imp 118 10064
imp 1989 10065
+ 1078 1
= 10067 746
imp 10068 89
all 10069
imp 10070 89
imp 118 10071
imp 1993 10072
all 10073
= 1385 122
imp 10075 89
all 10076
imp 10077 89
= 2008 158
imp 10079 89
all 10080
imp 10081 89
imp 118 10082
imp 10078 10083
all 10084
all 10085
spec 167 137 1021
spec 10086 137 10087
spec 10074 1 10088
spec 10066 5 10089
spec 102 137 1021
mp 2685 10090 10091
mp 214 10092 2448
mp 10035 10060 10093
= 453 122
= 766 1
imp 10096 10043
spec 120 453 1021
spec 10097 122 10098
mp 10095 10099 1021
mp 10031 10094 10100
mp 10007 10027 10101
mp 9897 10003 10102
mp 9892 1021 10103
intro 10104
= 1080 137
imp 10106 89
all 10107
imp 10108 89
spec 10107 1 1021
= 1052 3013
+ 1 768
= 10112 3151
= 768 137
imp 10113 10114
+ 1 1078
= 10116 13
= 1078 5
imp 10117 10118
all 10119
spec 46 422 1021
spec 10120 122 10121
spec 10115 137 10122
= 2735 1
+ 766 422
+ 765 768
= 10126 1
* 419 25
* 736 145
= 10129 1
= 10129 1080
refl 10128
law 10132
subst 10131 25 5 1021 10133
subst 10130 420 3013 1021 10134
= 1 10129
* 736 123
+ 765 1080
= 10137 10138
* 730 8
+ 746 1120
= 10140 10141
all 10142
spec 74 419 1021
spec 10143 17 10144
spec 10139 1 10145
subst 10136 10128 10125 10146 10133
subst 10127 10128 3013 10135 10147
= 2735 10112
= 1 765
refl 766
law 10151
subst 10150 766 137 1021 10152
refl 1052
law 10154
subst 10149 137 766 10153 10155
subst 10124 10125 3013 10148 10156
mp 10111 10123 10157
mp 9889 10110 10158
intro 10159
mp 10109 1021 10160
intro 10161
gen 10162
mp 117 1021 10163
intro 10164
dne 10165
mp 9892 1021 10166
intro 10167
mp 210 10105 10168
intro 10169
dne 10170
mp 9892 1021 10171
intro 10172
gen 10173
mp 9888 1021 10174
intro 10175
dne 10176
mp 9854 1021 10177
intro 10178
gen 10179
mp 383 1021 10180
intro 10181
dne 10182
intro 10183
intro 10184
gen 10185
gen 10186
gen 10187
mp 397 9885 10188
intro 10189
mp 364 1021 1021
intro 10191
intro 10192
mp 366 1021 10193
intro 10194
dne 10195
mp 235 1021 1021
intro 10197
intro 10198
mp 363 10196 10199
intro 10200
dne 10201
mp 235 1021 10202
mp 366 1021 6948
intro 10204
dne 10205
mp 354 1021 10206
mp 358 6938 1021
mp 354 10208 1021
intro 10209
intro 10210
gen 10211
mp 370 10207 10212
intro 10213
mp 373 10203 10214
intro 10215
intro 10216
gen 10217
gen 10218
gen 10219
mp 380 10190 10220
intro 10221
+ 17 51
+ 10223 1
= 10224 2057
imp 10225 89
all 10226
imp 10227 89
= 3160 18
imp 10229 89
all 10230
imp 10231 89
imp 10232 2616
all 10233
spec 176 5 1021
spec 10234 1 10235
spec 174 51 10236
= 179 2057
imp 10238 89
all 10239
imp 10240 89
= 10224 178
imp 10242 89
all 10243
imp 10244 89
+ 122 51
+ 10246 1
= 10247 258
imp 10248 89
all 10249
imp 10250 89
= 10247 5
imp 10252 89
all 10253
imp 10254 89
imp 2528 10255
imp 10251 10256
+ 137 51
+ 10258 1
= 10259 17
imp 10260 89
all 10261
imp 10262 89
= 10259 5
imp 10264 89
all 10265
imp 10266 89
imp 118 10267
imp 10263 10268
all 10269
spec 135 2057 1021
spec 10270 6 10271
spec 10257 2054 10272
= 2057 6
= 10223 1
imp 10275 10255
spec 120 2057 1021
spec 10276 6 10277
= 1 178
= 178 1
spec 4878 51 4879
= 1 10223
s 2810
= 10283 203
refl 2063
law 10285
subst 10284 2062 5 3024 10286
addS 5 0
law 10288
subst 10275 2063 6 10287 10289
refl 2057
law 10291
subst 10282 2057 6 10290 10292
subst 10280 2057 951 10281 10293
refl 6
law 10295
subst 10279 6 951 10294 10296
subst 10275 951 6 10297 10281
mp 10274 10278 10298
mp 10245 10273 10299
= 7 2057
imp 10301 89
all 10302
imp 10303 89
imp 196 2528
imp 8101 10305
spec 2537 203 2538
spec 10306 2054 10307
mp 183 10308 1021
= 203 2054
imp 2053 196
spec 120 203 1021
spec 10311 2054 10312
subst 2058 2054 246 2056 2074
subst 2053 246 2054 10314 2076
mp 10310 10313 10315
mp 10304 10309 10316
mp 10241 10300 10317
mp 10228 10237 10318
intro 10319
gen 10320
gen 10321
mp 350 10222 10322
intro 10323
imp 314 89
all 10325
imp 10326 89
imp 7661 89
all 10328
imp 10329 89
spec 10328 1 1021
imp 527 7661
imp 594 7687
all 10333
imp 7780 7714
all 10335
all 10336
spec 318 122 1021
spec 10337 17 10338
spec 10334 5 10339
spec 10332 1 10340
mp 285 10341 1021
mp 314 10331 10342
intro 10343
mp 10330 1021 10344
intro 10345
gen 10346
mp 287 1021 10347
intro 10348
dne 10349
mp 10327 1021 10350
intro 10351
gen 10352
mp 290 8680 10353
intro 10354
dne 10355
mp 345 1021 10356
intro 10357
= 5 5
imp 201 10359
+ 59 17
= 10361 17
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 196 10366
imp 10367 89
imp 250 10368
imp 10369 89
imp 10360 10370
imp 10371 89
spec 343 5 1021
intro 1765
mp 10360 1021 10374
mp 10369 10375 8743
intro 10376
mp 10372 10373 10377
intro 10378
mp 345 1021 10379
intro 10380
mp 202 10358 10381
intro 10382
dne 10383
gen 10384
gen 10385
mp 347 10324 10386
intro 10387
mp 297 1021 8777
mp 280 1021 8771
spec 305 5 1021
mp 284 1021 7795
intro 10392
dne 10393
mp 282 10391 10394
intro 10395
mp 307 10390 10396
intro 10397
intro 10398
mp 311 10389 10399
intro 10400
intro 10401
gen 10402
gen 10403
gen 10404
gen 10405
mp 319 10388 10406
intro 10407
spec 251 1 1021
mp 250 10409 1021
imp 7573 89
all 10411
imp 10412 89
imp 7584 89
all 10414
imp 10415 89
subst 321 5 203 1021 1765
= 7 178
imp 10418 89
all 10419
imp 10420 89
+ 8117 5
= 10422 137
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 10429 89
all 10430
spec 275 1 1021
spec 274 17 10432
+ 8128 1
= 10434 419
imp 10435 89
imp 7275 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
= 7 555
imp 10445 89
all 10446
imp 10447 89
+ 560 1
= 10449 736
imp 10450 89
imp 10448 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
spec 10457 1 1021
= 179 258
imp 10461 89
all 10462
imp 10463 89
imp 10464 10424
imp 10465 89
spec 10439 5 1021
mp 10464 1021 1021
mp 10423 10468 1021
intro 10469
mp 10466 10467 10470
intro 10471
mp 10441 10460 10472
intro 10473
mp 10459 1021 10474
intro 10475
gen 10476
mp 10425 1021 10477
intro 10478
dne 10479
intro 10480
mp 10426 1021 1021
intro 10482
intro 10483
mp 10428 1021 10484
intro 10485
dne 10486
mp 10426 10481 10487
intro 10488
mp 10421 1021 1021
intro 10490
intro 10491
mp 10428 1021 10492
intro 10493
dne 10494
mp 10421 10489 10495
intro 10496
mp 10429 10497 1021
mp 10444 1021 10498
intro 10499
gen 10500
mp 10431 10433 10501
intro 10502
dne 10503
subst 10416 203 5 10417 10504
mp 10413 1021 10505
intro 10506
gen 10507
mp 206 10410 10508
intro 10509
dne 10510
intro 10511
gen 10512
gen 10513
mp 294 10408 10514
intro 10515
= 264 178
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 262 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 274 10526
all 10527
= 10422 0
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10421 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
ind 274
+ 58 0
= 10540 0
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 256 10545
imp 10546 89
spec 10536 0 1021
spec 256 1 1021
mp 256 1021 10549
* 203 0
+ 10551 0
= 10552 0
spec 10542 0 1021
* 6 0
+ 10555 0
= 10556 1
mul0 203
law 10558
add0 10551
law 10560
subst 10557 10551 0 10559 10561
mp 10553 10554 10562
intro 10563
mp 10544 10550 10564
intro 10565
mp 10547 10548 10566
intro 10567
mp 10538 10539 10568
+ 563 5
= 10570 258
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 7275 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
mp 268 1021 1021
intro 10581
intro 10582
mp 270 1021 10583
intro 10584
dne 10585
* 555 1
+ 10587 5
= 10588 553
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10448 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
= 6 258
imp 10599 89
s 178
+ 10601 1
= 10602 553
imp 10603 89
all 10604
imp 10605 89
+ 563 178
= 10607 258
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10606 10612
imp 10613 89
spec 10596 6 1021
= 179 553
imp 10616 89
all 10617
imp 10618 89
imp 10280 89
s 258
+ 10621 1
= 10622 5
imp 10623 89
all 10624
imp 10625 89
imp 10620 10626
imp 2528 10627
spec 220 6 1021
spec 10628 258 10629
mp 10619 10630 1021
mp 10600 10631 1021
mp 10606 1021 10632
+ 263 6
= 10634 178
spec 10609 1 1021
+ 560 178
= 10637 1
s 264
+ 560 17
s 10640
= 10641 203
refl 10639
law 10643
subst 10642 264 17 1021 10644
addS 263 5
law 10646
subst 10638 10639 178 10645 10647
mp 10635 10636 10648
intro 10649
mp 10611 10633 10650
intro 10651
mp 10614 10615 10652
intro 10653
mp 10598 1021 10654
intro 10655
+ 563 0
= 10657 258
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 8050 10662
imp 10663 89
spec 10596 0 1021
spec 256 122 1021
mp 8050 1021 10666
* 258 203
+ 10668 0
= 10669 178
spec 10659 203 1021
+ 8544 0
= 10672 1
+ 263 258
= 8387 1
+ 64 178
= 2168 10676
= 1 553
subst 10279 6 258 1021 10296
refl 258
law 10680
subst 10678 258 6 10679 10681
+ 58 6
refl 10683
law 10684
subst 10677 6 258 10682 10685
subst 10675 10634 178 10648 10686
mulS 258 1
law 10688
add0 10668
law 10690
subst 10673 10668 10674 10689 10691
subst 10673 10674 178 10687 10692
mp 10670 10671 10693
intro 10694
mp 10661 10667 10695
intro 10696
mp 10664 10665 10697
intro 10698
mp 10598 1021 10699
intro 10700
mp 10600 10656 10701
intro 10702
dne 10703
mp 10598 1021 10704
intro 10705
gen 10706
mp 267 10586 10707
intro 10708
dne 10709
intro 10710
mp 262 1021 1021
intro 10712
intro 10713
mp 270 1021 10714
intro 10715
dne 10716
mp 262 10711 10717
mp 10580 1021 10718
intro 10719
gen 10720
mp 273 1021 10721
intro 10722
dne 10723
intro 10724
gen 10725
mp 10528 10569 10726
gen 10727
mp 276 10516 10728
intro 10729
gen 8767
mp 257 10730 10731
intro 10732
spec 208 1 1021
mp 202 10734 8741
intro 10735
gen 10736
mp 252 10733 10737
intro 10738
spec 97 1 1021
mp 97 1021 10740
spec 92 1 1021
mp 92 1021 10742
intro 2458
gen 10744
mp 238 10743 10745
intro 10746
mp 241 10741 10747
intro 10748
gen 10749
mp 245 10739 10750
intro 10751
spec 223 0 2485
mp 229 10753 1021
mp 107 10754 7068
intro 10755
gen 10756
mp 231 10752 10757
intro 10758
spec 2537 1 2538
spec 7281 5 10760
imp 597 2528
imp 131 10762
spec 220 5 1021
spec 10763 1 10764
mp 118 10765 1021
mp 197 10766 1021
mp 196 10761 10767
mp 214 10768 1021
mp 2509 2510 10769
intro 10770
dne 10771
intro 10772
intro 10773
gen 10774
gen 10775
mp 225 10759 10776
intro 10777
mp 202 10734 1021
= 554 122
imp 10780 89
all 10781
imp 10782 89
spec 10781 1 1021
+ 553 5
= 10785 1
subst 296 17 145 2861 1838
= 10785 138
+ 51 6859
+ 122 203
+ 137 6
= 1 10791
= 10791 1
+ 122 246
+ 137 951
= 10795 1
+ 51 123
+ 51 2675
= 10798 246
spec 3152 1 3153
refl 10797
law 10801
subst 10799 123 6859 10800 10802
+ 137 246
+ 51 138
= 10804 10805
+ 419 8
+ 5 968
= 10807 10808
all 10809
spec 34 122 1021
spec 10810 51 10811
spec 10806 1 10812
subst 10796 10797 10789 10803 10813
= 10791 138
refl 10790
law 10816
subst 10815 203 246 2076 10817
subst 10793 10794 10789 10814 10818
subst 10792 10790 10789 10819 10817
+ 2335 1
+ 51 137
+ 10822 5
= 10823 1
+ 10822 1
= 10825 10805
= 2352 2210
all 10827
spec 23 51 1021
spec 10828 122 10829
spec 10826 1 10830
subst 10824 10797 10789 10803 10831
= 10785 13
= 553 1
spec 3152 51 3153
= 1 10258
= 10258 1
s 2811
s 3056
= 10839 203
refl 10838
law 10841
subst 10840 2811 122 7614 10842
addS 122 0
law 10844
subst 10837 10838 258 10843 10845
refl 10246
law 10847
subst 10836 10246 258 10846 10848
subst 10834 10246 2335 10835 10849
refl 575
law 10851
subst 10833 258 2335 10850 10852
subst 10786 10821 10789 10832 10853
subst 10786 10789 10790 10820 10854
subst 10788 203 5 10417 10855
subst 10786 145 17 10787 10856
mp 2800 10784 10857
intro 10858
mp 10783 1021 10859
intro 10860
gen 10861
mp 206 10779 10862
intro 10863
dne 10864
mp 2803 1021 10865
intro 10866
= 122 123
subst 10868 0 1 2817 2825
subst 2804 25 5 1021 10869
mp 37 1021 10870
intro 10871
dne 10872
mp 2803 1021 10873
intro 10874
mp 202 10867 10875
intro 10876
dne 10877
mp 2803 1021 10878
intro 10879
gen 10880
mp 117 1021 10881
intro 10882
dne 10883
intro 10884
intro 10885
gen 10886
gen 10887
mp 221 10778 10888
intro 10889
imp 196 89
= 8 178
imp 10892 89
all 10893
imp 10894 89
imp 10891 10895
all 10896
imp 216 10897
all 10898
imp 107 89
imp 10900 229
all 10901
ind 216
mp 107 1021 7068
intro 10904
dne 10905
intro 10906
gen 10907
mp 10902 10903 10908
= 8 553
imp 10910 89
all 10911
imp 10912 89
spec 185 1 1021
spec 184 17 10914
imp 1997 89
imp 10916 7262
spec 10917 1 1021
imp 1997 2043
spec 185 17 1021
spec 10919 1 10920
mp 131 10921 1021
subst 2050 203 5 10417 10922
mp 2803 1021 10923
intro 10924
mp 2440 10918 10925
mp 2444 10915 10926
subst 10913 203 5 10417 10927
mp 7199 1021 10928
intro 10929
gen 10930
mp 206 10779 10931
intro 10932
dne 10933
mp 10895 1021 10934
intro 10935
= 8 258
imp 10937 89
all 10938
imp 10939 89
spec 107 6 1021
subst 10940 0 1 2817 10941
mp 10895 1021 10942
intro 10943
mp 202 10936 10944
intro 10945
dne 10946
intro 10947
gen 10948
intro 10949
gen 10950
mp 10899 10909 10951
mp 217 10890 10952
intro 10953
= 203 0
imp 10955 89
= 6 203
imp 10957 89
all 10958
imp 10959 89
imp 10956 10960
imp 208 10961
all 10962
imp 2478 89
= 0 203
imp 10965 89
all 10966
imp 10967 89
imp 10964 10968
ind 208
mp 2478 1021 1208
intro 10971
dne 10972
intro 10973
mp 10969 10970 10974
= 203 203
spec 10958 1 1021
mp 10976 10977 2078
intro 10978
intro 10979
intro 10980
gen 10981
mp 10963 10975 10982
mp 209 10954 10983
intro 10984
mp 196 10761 1021
spec 120 1 1021
spec 119 5 10987
subst 321 5 1 1021 1765
mp 2814 10988 10989
mp 214 10986 10990
mp 2509 2510 10991
intro 10992
intro 10993
gen 10994
gen 10995
mp 200 10985 10996
intro 10997
nz 1
law 10999
+ 5 203
= 11001 2062
+ 1 6
= 11003 2060
= 6 0
imp 11004 11005
+ 1 178
= 11007 13
= 178 5
imp 11008 11009
all 11010
spec 46 203 1021
spec 11011 0 11012
spec 11006 5 11013
+ 17 6
= 11015 1
+ 178 5
= 11017 1
subst 11018 5 2062 3027 1021
+ 51 13
= 1 11017
+ 1382 5
= 11022 1
+ 51 18
= 11024 246
refl 2210
law 11026
subst 11025 8 13 9876 11027
+ 51 25
= 2361 11029
spec 10828 5 10829
spec 11030 1 11031
subst 11023 2210 11020 11028 11032
= 11017 13
refl 7
law 11035
subst 11034 6 951 10294 11036
subst 11018 2352 11020 11033 11037
subst 11021 7 11020 11038 11036
+ 17 951
= 11040 1
+ 17 246
= 11042 11029
spec 4578 51 4579
spec 11043 1 11044
subst 11041 2210 11020 11028 11045
= 11015 25
refl 11001
law 11048
subst 11047 203 246 2076 11049
subst 11016 2209 11020 11046 11050
subst 11016 11020 7 11039 11051
subst 11016 7 2062 11019 11052
mp 11002 11014 11053
mp 10955 11000 11054
mp 89 1021 11055
intro 11056
gen 11057
mp 189 1021 11058
intro 11059
dne 11060
intro 11061
gen 11062
mp 192 10998 11063
intro 11064
spec 8099 1 1021
+ 258 5
= 11067 203
subst 321 5 25 2786 1765
= 11067 1
+ 51 42
s 25
s 145
= 1 11073
= 11073 1
+ 42 51
+ 923 51
= 11077 1
+ 1 1382
spec 2211 17 2213
+ 1 10223
+ 5 10246
= 11082 8
spec 6860 51 6861
refl 11081
law 11085
subst 11083 10223 1382 11084 11086
= 2511 4576
spec 22 17 2227
spec 11088 51 11089
subst 11078 11081 11079 11087 11090
subst 11078 11079 11071 11080 11091
s 42
= 1 11077
+ 42 0
s 11095
+ 923 0
s 11097
= 11098 203
add0 42
law 11100
refl 11096
law 11102
subst 11099 11095 42 11101 11103
addS 42 0
law 11105
subst 11078 11096 11093 11104 11106
refl 11076
law 11108
subst 11094 11076 11093 11107 11109
= 11073 203
refl 11072
law 11112
subst 11111 25 42 9470 11113
subst 11075 11093 11076 11110 11114
subst 11075 11076 11071 11092 11115
subst 11074 11072 11071 11116 11113
+ 2335 5
= 11118 1
+ 51 145
= 11120 246
refl 11029
law 11122
subst 11121 25 42 9470 11123
= 10821 10797
spec 10828 17 10829
spec 11125 1 11126
subst 11119 11029 11071 11124 11127
= 11067 13
= 258 1
= 1 10246
= 10246 1
= 10838 203
refl 10283
law 11134
subst 11133 2810 17 2824 11135
addS 17 0
law 11137
subst 11132 10283 178 11136 11138
refl 10223
law 11140
subst 11131 10223 178 11139 11141
subst 11130 10223 1382 11084 11142
refl 179
law 11144
subst 11129 178 1382 11143 11145
subst 11070 2361 11071 11128 11146
subst 11070 11071 11072 11117 11147
subst 11068 25 5 11069 11148
mp 180 11066 11149
intro 11150
mp 8101 1021 11151
intro 11152
gen 11153
mp 117 1021 11154
intro 11155
dne 11156
intro 11157
gen 11158
gen 11159
mp 186 11065 11160
intro 11161
spec 140 1 1021
+ 123 5
= 11164 18
= 3160 123
= 2675 122
imp 11166 11167
= 2687 8
= 2686 5
imp 11169 11170
all 11171
spec 40 123 1021
spec 11172 17 11173
spec 11168 5 11174
+ 2675 17
= 11176 1
+ 1 923
+ 143 5
= 1 11179
= 11179 1
+ 861 5
= 11182 1
+ 5 6859
spec 4578 1 4579
spec 32 122 11185
+ 17 2675
= 11187 25
refl 4576
law 11189
subst 11188 123 6859 10800 11190
+ 17 138
= 2520 11192
spec 4630 122 4631
spec 11193 1 11194
subst 11183 4576 11184 11191 11195
subst 11183 11184 11178 11186 11196
= 11179 13
refl 169
law 11199
subst 11198 145 923 6610 11200
subst 11181 2511 11178 11197 11201
subst 11180 169 11178 11202 11200
+ 6859 5
+ 5 137
+ 11205 17
= 11206 1
+ 1 145
+ 5 143
= 11209 8
refl 11208
law 11211
subst 11210 145 923 6610 11212
+ 11205 1
= 11214 3140
spec 22 122 2227
spec 11215 5 11216
subst 11207 11208 11178 11213 11217
= 11176 42
refl 11164
law 11220
subst 11219 123 6859 10800 11221
subst 11177 11204 11178 11218 11222
subst 11177 11178 169 11203 11223
subst 11177 169 18 1021 11224
mp 11165 11175 11225
mp 124 11163 11226
intro 11227
mp 142 1021 11228
intro 11229
gen 11230
mp 172 1021 11231
intro 11232
dne 11233
intro 11234
gen 11235
gen 11236
gen 11237
mp 177 11162 11238
intro 11239
+ 743 1
= 11241 156
imp 11242 89
all 11243
imp 11244 89
+ 3901 1
= 11246 743
imp 11247 89
all 11248
imp 11249 89
+ 1854 455
+ 743 11251
= 11252 156
spec 11248 11251 1021
+ 809 64
+ 3901 11255
= 11256 1012
= 1 2699
refl 2366
law 11259
subst 11258 2366 137 1021 11260
subst 5677 137 2366 11261 8225
* 2699 5
+ 809 11263
+ 3901 11264
* 2699 1
= 11265 11266
= 1 2675
refl 123
law 11269
subst 11268 123 17 1021 11270
subst 296 17 123 11271 1838
= 11265 1
+ 1854 4108
+ 1215 11274
+ 64 11275
* 2366 123
* 2699 2675
= 1 11278
= 11278 1
* 1295 6859
+ 17 736
* 11282 11205
= 11283 1
+ 64 1854
+ 1215 4108
+ 11285 11286
+ 2165 809
+ 1214 4187
+ 11288 11289
= 11290 1
+ 1854 11286
+ 64 11292
+ 809 11289
+ 2165 11294
= 11295 2173
+ 809 3135
+ 809 1
+ 1214 11298
= 11297 11299
+ 4108 8
+ 5 4109
= 11301 11302
all 11303
spec 34 1854 1021
spec 11304 1215 11305
spec 11300 4108 11306
refl 11293
law 11308
subst 11296 11292 11275 11307 11309
+ 11288 1
+ 2165 11298
= 11311 11312
spec 4794 1854 4795
spec 11313 11286 11314
subst 11291 11293 11276 11310 11315
* 5 6859
* 419 6859
+ 11317 11318
* 17 11205
* 736 11205
+ 11320 11321
= 11322 1
+ 11285 11318
+ 11288 11321
= 11325 11311
= 11321 1
+ 422 743
+ 768 3901
= 11329 1
+ 1215 743
+ 1214 3901
= 11332 3135
refl 11331
law 11334
subst 11333 743 4108 6458 11335
+ 1 3901
= 11329 11337
refl 11328
law 11339
subst 11338 422 1215 3169 11340
subst 11330 11331 11286 11336 11341
* 736 8
+ 768 1080
= 11343 11344
spec 10143 1 10144
spec 11345 122 11346
subst 11327 11328 11286 11342 11347
refl 11324
law 11349
subst 11326 11318 11286 11348 11350
+ 1 11321
= 11322 11352
= 11320 1
+ 59 1854
+ 69 809
+ 1 809
= 11356 11357
refl 11355
law 11359
subst 11358 59 64 2197 11360
* 122 8
+ 158 302
= 11362 11363
all 11364
spec 74 5 1021
spec 11365 1 11366
spec 72 122 11367
subst 11354 11355 11285 11361 11368
refl 11319
law 11370
subst 11353 11317 11285 11369 11371
subst 11323 11324 11287 11351 11372
* 11282 1
+ 70 1080
= 11374 11375
* 145 1
+ 302 59
= 11377 11378
all 11379
spec 80 5 1021
spec 11380 419 11381
spec 11376 6859 11382
subst 11284 11319 11287 11373 11383
subst 11284 11287 11276 11316 11384
* 1295 123
* 11282 2675
= 11387 11374
refl 11386
law 11389
subst 11388 123 6859 10800 11390
* 1 2675
= 11278 11392
spec 4515 5 4516
refl 11277
law 11395
subst 11393 2366 1295 11394 11396
subst 11280 11386 11281 11391 11397
subst 11280 11281 11276 11385 11398
subst 11279 11277 11276 11399 11396
+ 1215 1854
+ 64 11401
+ 4108 11402
+ 1214 809
+ 2165 11404
+ 4187 11405
= 11406 1
+ 4108 11401
+ 64 11408
+ 4187 11404
+ 2165 11410
= 11411 2173
= 11410 1
+ 4108 1854
+ 1215 11414
+ 4187 809
+ 1214 11416
= 11417 3135
+ 4187 1
+ 1 4187
= 11419 11420
spec 15 4108 1021
spec 11421 1854 11422
refl 11415
law 11424
subst 11418 11414 11274 11423 11425
+ 4187 3135
+ 1214 11419
= 11427 11428
* 419 730
+ 11430 8
+ 11430 1
+ 5 11432
= 11431 11433
all 11434
spec 34 4108 1021
spec 11435 1215 11436
spec 11429 1854 11437
subst 11413 11415 11275 11426 11438
refl 11409
law 11440
subst 11412 11408 11275 11439 11441
+ 4187 2173
+ 2165 11419
= 11443 11444
spec 11435 64 11436
spec 11445 11401 11446
subst 11407 11409 11276 11442 11447
* 2366 1
+ 1854 11449
+ 4108 11450
+ 4187 11264
= 11452 11419
= 11264 1
+ 64 1215
+ 1854 11455
+ 2165 1214
+ 809 11457
= 11458 1
+ 1854 1215
+ 64 11460
+ 809 1214
+ 2165 11462
= 11463 2173
= 11298 11357
spec 15 1854 1021
spec 11465 1215 11466
refl 11461
law 11468
subst 11464 11460 11401 11467 11469
+ 809 2173
= 11471 11312
spec 11304 64 11305
spec 11472 1215 11473
subst 11459 11461 11402 11470 11474
= 11264 11298
= 11263 1
* 1295 1
* 11282 5
= 11479 1
+ 59 422
+ 69 768
= 11482 1
+ 64 422
+ 2165 768
= 11485 2173
refl 11484
law 11487
subst 11486 422 1215 3169 11488
= 11482 10112
refl 11481
law 11491
subst 11490 59 64 2197 11492
subst 11483 11484 11455 11489 11493
spec 11376 1 11382
subst 11480 11481 11455 11494 11495
= 11263 64
refl 11449
law 11498
subst 11497 2366 1295 11394 11499
subst 11477 11478 11455 11496 11500
refl 11450
law 11502
subst 11476 11449 11455 11501 11503
subst 11454 11456 11402 11475 11504
refl 11451
law 11506
subst 11453 11450 11402 11505 11507
+ 1 11264
= 11265 11509
+ 743 11450
refl 11511
law 11512
subst 11510 743 4108 6458 11513
subst 11273 11451 11403 11508 11514
subst 11273 11403 11276 11448 11515
subst 11273 11276 11277 11400 11516
subst 11267 123 17 11272 11517
subst 11257 2366 137 11262 11518
mp 11253 11254 11519
intro 11520
mp 11250 1021 11521
intro 11522
gen 11523
mp 126 1021 11524
intro 11525
dne 11526
mp 11245 1021 11527
intro 11528
gen 11529
mp 141 1021 11530
intro 11531
dne 11532
intro 11533
intro 11534
gen 11535
gen 11536
gen 11537
gen 11538
mp 168 11240 11539
intro 11540
+ 419 122
+ 11542 1
= 11543 143
imp 11544 89
all 11545
imp 11546 89
+ 736 137
+ 11548 1
= 11549 11542
imp 11550 89
all 11551
imp 11552 89
+ 11542 8
= 11554 143
spec 11551 8 1021
+ 11548 18
= 11557 6859
= 11557 2700
= 11557 1
+ 5 3091
+ 1 11561
+ 2366 123
+ 2699 2675
= 1 11564
= 11564 1
+ 1295 6859
+ 11282 11205
= 11568 1
+ 1 3091
+ 5 11570
spec 32 3091 11185
+ 419 6859
+ 5 11573
+ 736 11205
+ 17 11575
= 11576 25
= 11575 1
+ 1 11542
+ 5 11548
= 11580 8
spec 4515 122 4516
refl 11579
law 11583
subst 11581 11542 3091 11582 11584
spec 4527 1 4528
spec 9438 122 11586
subst 11578 11579 11570 11585 11587
refl 11574
law 11589
subst 11577 11573 11570 11588 11590
+ 11282 1
= 11592 4522
spec 4630 419 4631
spec 11593 6859 11594
subst 11569 11574 11571 11591 11595
subst 11569 11571 11562 11572 11596
+ 1295 123
+ 11282 2675
= 11599 11592
refl 11598
law 11601
subst 11600 123 6859 10800 11602
+ 1 2675
= 11564 11604
refl 11563
law 11606
subst 11605 2366 1295 11394 11607
subst 11566 11598 11567 11603 11608
subst 11566 11567 11562 11597 11609
subst 11565 11563 11562 11610 11607
+ 3091 13
+ 3101 9846
= 11613 1
+ 1 1295
+ 122 11615
+ 5 11282
+ 137 11617
= 11618 1
+ 122 1295
+ 1 11620
+ 137 11282
+ 5 11622
= 11623 8
+ 137 25
= 11625 11192
spec 10810 5 10811
spec 11626 419 11627
refl 11621
law 11629
subst 11624 11620 11561 11628 11630
spec 10810 1 10811
spec 3141 1295 11632
subst 11619 11621 11562 11631 11633
+ 419 13
+ 122 11635
+ 736 9846
+ 137 11637
= 11638 138
= 11637 1
+ 1 2366
+ 5 2699
= 11642 8
refl 11641
law 11644
subst 11643 2366 1295 11394 11645
spec 9438 5 11586
subst 11640 11641 11615 11646 11647
refl 11636
law 11649
subst 11639 11635 11615 11648 11650
+ 3101 1
+ 137 954
= 11652 11653
= 9915 10807
all 11655
spec 23 122 1021
spec 11656 419 11657
spec 11654 13 11658
subst 11614 11636 11616 11651 11659
subst 11614 11616 11562 11634 11660
+ 3091 8
+ 3101 18
= 11663 11652
refl 11662
law 11665
subst 11664 8 13 9876 11666
+ 1 18
= 11557 11668
refl 11554
law 11670
subst 11669 11542 3091 11582 11671
subst 11560 11662 11612 11667 11672
subst 11560 11612 11562 11661 11673
subst 11560 11562 11563 11611 11674
subst 11559 123 17 11272 11675
subst 11558 2366 137 11262 11676
mp 11555 11556 11677
intro 11678
mp 11553 1021 11679
intro 11680
gen 11681
mp 126 1021 11682
intro 11683
dne 11684
mp 11547 1021 11685
intro 11686
gen 11687
mp 141 1021 11688
intro 11689
dne 11690
intro 11691
intro 11692
gen 11693
gen 11694
gen 11695
gen 11696
mp 155 11541 11697
intro 11698
= 3139 17
spec 7153 8 1021
+ 419 18
= 11702 1
= 11702 13
= 1 2686
refl 2675
law 11706
subst 11705 2675 122 1021 11707
subst 1656 122 2675 11708 1658
+ 1 11205
+ 2686 5
= 1 11711
= 11711 1
+ 2552 5
= 11714 1
+ 5 3151
spec 32 137 11185
+ 17 2366
= 11718 25
spec 3204 1 3205
refl 3140
law 11721
subst 11719 138 3151 11720 11722
+ 17 968
= 2553 11724
spec 4630 137 4631
spec 11725 1 11726
subst 11715 3140 11716 11723 11727
subst 11715 11716 11710 11717 11728
= 11711 13
spec 3204 5 3205
refl 3160
law 11732
subst 11730 2675 11205 11731 11733
subst 11713 11214 11710 11729 11734
subst 11712 3160 11710 11735 11733
+ 137 13
+ 419 9846
= 11738 1
+ 5 2686
= 11740 8
refl 11604
law 11742
subst 11741 2675 11205 11731 11743
spec 9439 1 9440
spec 10809 5 11745
subst 11739 11604 11710 11744 11746
= 11702 968
refl 3139
law 11749
subst 11748 8 13 9876 11750
subst 11703 11737 11710 11747 11751
subst 11703 11710 3160 11736 11752
subst 11704 2675 122 11709 11753
subst 11703 123 17 11272 11754
mp 11700 11701 11755
intro 11756
mp 7155 1021 11757
intro 11758
gen 11759
mp 126 1021 11760
intro 11761
dne 11762
mp 2616 1021 11763
intro 11764
gen 11765
mp 126 1021 11766
intro 11767
dne 11768
intro 11769
intro 11770
gen 11771
gen 11772
gen 11773
mp 136 11699 11774
intro 11775
spec 116 0 1021
= 2810 1
subst 11778 5 1 1021 3024
mp 2484 11777 11779
intro 11780
intro 11781
gen 11782
gen 11783
mp 121 11776 11784
intro 11785
= 2054 203
spec 110 51 1021
subst 2059 246 203 2079 2056
mp 11787 11788 11789
intro 11790
gen 11791
mp 113 11786 11792
intro 11793
spec 105 1 1021
mp 3 11795 7810
intro 11796
gen 11797
mp 108 11794 11798
intro 11799
= 2060 1
spec 100 0 1021
mp 11801 11802 2066
intro 11803
gen 11804
mp 103 11800 11805
intro 11806
* 1 0
= 11808 0
spec 95 0 1021
mul0 1
law 11811
mp 11809 11810 11812
intro 11813
gen 11814
mp 98 11807 11815
intro 11816
spec 90 51 1021
spec 53 1 1021
mp 53 11818 11819
intro 11820
gen 11821
mp 93 11817 11822
intro 11823
* 69 203
* 5 203
* 17 11826
= 11825 11827
imp 84 11828
all 11829
* 59 0
* 5 11808
= 11831 11832
ind 84
* 69 0
= 11835 1
= 5210 70
= 1 5213
refl 11808
law 11839
subst 11838 11808 0 11812 11840
refl 5213
law 11842
subst 11837 0 11808 11841 11843
= 1 5210
subst 11845 5213 0 5271 11843
subst 1199 5213 11832 11844 11846
mul0 59
law 11848
subst 11836 0 11832 11847 11849
mp 11833 11834 11850
* 522 6
= 11852 1
+ 82 69
* 522 5
+ 11855 522
= 11856 1
+ 83 69
* 122 69
+ 11859 522
= 11860 1
+ 59 5
* 17 11862
+ 69 17
* 122 11864
= 11865 302
* 17 6
= 1 11867
mulS 5 1
law 11869
refl 11826
law 11871
subst 11868 11826 11862 11870 11872
refl 11863
law 11874
subst 11866 11862 11826 11873 11875
= 1 11865
* 122 281
+ 11859 302
= 11878 11879
spec 4256 59 4257
spec 11880 5 11881
subst 11877 11863 11858 11882 11875
subst 11861 11863 11827 11876 11883
+ 1 522
= 11856 11885
refl 11854
law 11887
subst 11886 82 83 1021 11888
subst 11857 11858 11827 11884 11889
mulS 69 1
law 11891
subst 11853 11854 11827 11890 11892
intro 11893
gen 11894
mp 11830 11851 11895
gen 11896
gen 11897
mp 87 11824 11898
intro 11899
* 882 5
= 11901 1
* 1 18
* 5 882
= 11904 1
+ 1850 64
+ 1854 2165
= 11907 1
+ 70 64
+ 158 2165
= 11910 1399
spec 66 1 1021
spec 65 5 11912
refl 11909
law 11914
subst 11911 64 59 11913 11915
= 11907 2174
spec 65 17 11912
refl 11906
law 11919
subst 11917 1850 70 11918 11920
subst 11908 11909 77 11916 11921
* 5 123
+ 1854 59
= 11923 11924
spec 73 17 4649
spec 11925 5 11926
subst 11905 11906 77 11922 11927
* 882 1
* 1 882
= 11929 11930
spec 66 18 1021
spec 11931 1 11932
subst 11902 11903 77 11928 11933
gen 11934
gen 11935
gen 11936
mp 81 11900 11937
intro 11938
* 17 11001
* 17 203
+ 69 11941
= 11940 11942
imp 72 11943
all 11944
* 5 2060
+ 59 5213
= 11946 11947
ind 72
* 17 2062
= 11950 1
= 69 1
+ 59 0
+ 69 0
= 11954 281
refl 11953
law 11956
subst 11955 0 5213 11846 11957
= 1 11954
add0 59
law 11960
subst 11959 11953 59 11961 11957
subst 11952 11953 11947 11958 11962
= 11950 70
refl 11946
law 11965
subst 11964 2060 1 2066 11966
subst 11951 59 11947 11963 11967
mp 11948 11949 11968
* 122 11015
= 11970 1
* 17 9
s 18
* 122 11973
= 11974 1
+ 68 17
* 122 18
+ 11977 122
= 11978 1
+ 71 17
+ 522 158
+ 11981 122
= 11982 1
+ 70 17
+ 69 11984
+ 158 122
+ 522 11986
= 11987 523
* 122 6
= 1 11989
mulS 17 1
law 11991
refl 11941
law 11993
subst 11990 11941 11984 11992 11994
refl 11985
law 11996
subst 11988 11984 11941 11995 11997
+ 11981 1
+ 522 1399
= 11999 12000
+ 7863 1
+ 580 8
= 12002 12003
all 12004
spec 23 69 1021
spec 12005 70 12006
spec 12001 17 12007
subst 11983 11985 11942 11998 12008
= 11978 6859
refl 11976
law 12011
subst 12010 68 71 1021 12012
subst 11979 11980 11942 12009 12013
mulS 17 8
law 12015
subst 11975 11976 11942 12014 12016
= 11970 302
addS 5 1
law 12019
refl 11940
law 12021
subst 12018 11001 9 12020 12022
subst 11971 11972 11942 12017 12023
intro 12024
gen 12025
mp 11945 11969 12026
gen 12027
gen 12028
mp 75 11939 12029
intro 12030
= 11826 4830
imp 65 12032
all 12033
= 11808 48
ind 65
= 5213 1
subst 7017 48 0 7015 7019
subst 12037 0 48 12038 11812
mp 12035 12036 12039
= 11867 1
= 11864 1
= 1 4469
spec 62 1 1021
spec 61 5 12044
subst 12043 4830 4856 12045 4892
= 11864 42
refl 11862
law 12048
subst 12047 59 64 1021 12049
subst 12042 4856 4830 12046 12050
subst 12041 11862 4830 12051 11870
intro 12052
gen 12053
mp 12034 12040 12054
gen 12055
mp 67 12031 12056
intro 12057
* 6 203
+ 11826 203
= 12059 12060
imp 61 12061
all 12062
+ 11808 0
= 10551 12064
ind 61
= 10555 1
+ 5213 0
= 1 12068
add0 11808
law 12070
refl 12064
law 12072
subst 12069 12064 11808 12071 12073
subst 1199 11808 12064 12074 11841
subst 12067 0 12064 12075 10559
mp 12065 12066 12076
* 178 6
= 12078 1
+ 8114 178
= 12080 1
+ 60 6
+ 69 5
+ 12083 178
= 12084 1
+ 60 5
s 12086
+ 12083 17
s 12088
= 12089 1
+ 11862 1
s 12091
+ 11864 5
s 12093
= 12094 1
+ 11862 203
+ 11864 6
= 12097 11003
refl 12096
law 12099
subst 12098 11862 11826 11873 12100
= 1 12097
addS 11862 1
law 12103
subst 12102 12096 12092 12104 12100
subst 12095 12096 12060 12101 12105
= 12089 203
+ 12083 1
+ 281 5
= 12108 12109
+ 7801 1
+ 523 5
= 12111 12112
all 12113
spec 29 59 1021
spec 12114 1 12115
spec 12110 5 12116
refl 12087
law 12118
subst 12107 12086 12091 12117 12119
subst 12090 12092 12060 12106 12120
addS 60 5
law 12122
subst 12085 12087 12060 12121 12123
= 12080 11007
subst 12125 58 60 1021 10685
subst 12081 12082 12060 12124 12126
mulS 6 1
law 12128
subst 12079 10683 12060 12127 12129
intro 12130
gen 12131
mp 12063 12077 12132
gen 12133
mp 63 12058 12134
intro 12135
* 51 203
= 12137 203
imp 56 12138
all 12139
* 51 0
= 12141 0
ind 56
mul0 51
law 12144
mp 12142 12143 12145
* 51 6
= 12147 1
+ 55 51
+ 2253 51
= 12150 1
+ 55 0
s 12152
+ 2253 0
s 12154
= 12155 1
s 55
s 2253
= 12158 203
refl 12157
law 12160
subst 12159 55 1 1021 12161
= 12155 203
add0 55
law 12164
refl 12153
law 12166
subst 12163 12152 55 12165 12167
subst 12156 12157 203 12162 12168
addS 55 0
law 12170
subst 12151 12153 203 12169 12171
mulS 51 1
law 12173
subst 12148 12149 203 12172 12174
intro 12175
gen 12176
mp 12140 12146 12177
mp 57 12136 12178
intro 12179
= 5211 1
+ 11808 1
+ 5213 5
= 12183 1
= 12183 13
refl 12182
law 12186
subst 12185 11808 0 11812 12187
subst 12184 2 1 7810 12188
mulS 1 0
law 12190
subst 12181 12182 1 12189 12191
gen 12192
mp 54 12180 12193
intro 12194
* 0 203
= 12196 0
imp 49 12197
all 12198
* 0 0
= 12200 0
ind 49
mul0 0
law 12203
mp 12201 12202 12204
* 0 6
= 12206 1
+ 48 0
+ 7016 0
= 12209 1
add0 48
law 12211
subst 12210 48 0 1021 12212
mulS 0 1
law 12214
subst 12207 12208 0 12213 12215
intro 12216
gen 12217
mp 12199 12205 12218
mp 50 12195 12219
intro 12220
= 123 25
= 122 17
imp 12222 12223
= 138 8
imp 12225 7876
all 12226
spec 40 17 1021
spec 12227 5 12228
spec 12224 1 12229
= 923 1
spec 14 5 2055
subst 12231 13 8 12232 1021
subst 2793 42 8 12233 9470
mp 36 12230 12234
intro 12235
gen 12236
gen 12237
gen 12238
mp 47 12221 12239
intro 12240
+ 17 203
= 12242 11001
imp 12243 37
imp 38 12244
all 12245
= 2062 2060
imp 12247 114
ind 38
subst 11778 2060 1 2066 1021
subst 596 2062 1 12250 3027
intro 12251
mp 12248 12249 12252
= 11072 9
inj 25 8
law 12255
+ 122 6
= 12257 1
subst 12258 11001 9 12020 1021
= 1 12257
addS 17 1
law 12261
refl 12242
law 12263
subst 12260 12242 11072 12262 12264
subst 11075 12242 9 12259 12265
mp 12254 12256 12266
mp 36 1021 12267
intro 12268
intro 12269
gen 12270
mp 12246 12253 12271
gen 12272
gen 12273
mp 41 12241 12274
intro 12275
+ 122 18
= 12277 1
+ 882 5
= 12279 1
+ 9846 1
+ 17 123
= 913 12282
spec 4630 17 4631
spec 12283 1 12284
= 12279 13
spec 6860 5 6861
refl 19
law 12288
subst 12286 18 9846 12287 12289
subst 12280 12281 31 12285 12290
= 1 12279
+ 882 1
+ 122 25
= 12293 12294
spec 3162 5 3163
spec 12295 1 12296
subst 12292 19 20 12297 12289
subst 12278 19 31 12291 12298
gen 12299
gen 12300
gen 12301
mp 35 12276 12302
intro 12303
+ 17 13
+ 145 17
= 1 12306
spec 3162 1 3163
spec 4629 5 12308
refl 26
law 12310
subst 12307 26 12305 12309 12311
= 12277 123
refl 20
law 12314
subst 12313 8 13 9876 12315
subst 12278 12305 26 12312 12316
subst 12280 20 26 12317 12297
gen 12318
gen 12319
gen 12320
mp 30 12304 12321
intro 12322
+ 18 203
+ 17 11001
= 12324 12325
imp 21 12326
all 12327
+ 8 0
+ 5 2060
= 12329 12330
ind 21
+ 18 0
= 12333 1
= 18 25
= 1 2062
refl 2060
law 12337
subst 12336 2060 1 2066 12338
subst 12335 1 2060 12339 3029
add0 8
law 12341
subst 12334 8 12330 12340 12342
mp 12331 12332 12343
+ 882 6
= 12345 1
s 19
s 12279
= 12348 1
s 20
s 12277
= 12351 1
+ 17 9
+ 122 11973
= 12354 123
= 1 11015
subst 12356 11001 9 12020 11049
refl 12353
law 12358
subst 12355 9 11001 12357 12359
= 1 12354
addS 17 8
law 12362
subst 12361 12353 12350 12363 12359
subst 12352 12353 12325 12360 12364
= 12348 203
refl 12347
law 12367
subst 12366 19 20 1021 12368
subst 12349 12350 12325 12365 12369
addS 18 1
law 12371
subst 12346 12347 12325 12370 12372
intro 12373
gen 12374
mp 12328 12344 12375
gen 12376
gen 12377
mp 24 12323 12378
intro 12379
+ 203 5
= 11001 12381
imp 14 12382
all 12383
= 2060 2
ind 14
= 1 5260
refl 2
law 12388
subst 12387 2 1 7810 12389
subst 2484 1 2 12390 2066
mp 12385 12386 12391
= 11973 1
s 13
+ 6 17
= 1 12395
spec 11 1 1021
spec 10 5 12397
refl 12381
law 12399
subst 12396 12381 12394 12398 12400
= 11973 203
refl 9
law 12403
subst 12402 8 13 1021 12404
subst 12393 12394 12381 12401 12405
subst 11016 9 12381 12406 12020
intro 12407
gen 12408
mp 12384 12392 12409
gen 12410
mp 16 12380 12411
intro 12412
+ 6 203
s 11001
= 12414 12415
imp 10 12416
all 12417
+ 203 0
= 12419 2061
ind 10
+ 6 0
= 12422 1
subst 10957 1 2060 12339 2078
add0 203
law 12425
subst 12423 203 2061 12424 12426
mp 12420 12421 12427
+ 178 6
= 12429 1
s 7
s 11017
= 12432 1
s 9
s 11973
= 12435 203
refl 12434
law 12437
subst 12436 9 11001 12357 12438
= 12432 203
refl 12431
law 12441
subst 12440 7 9 1021 12442
subst 12433 12434 12415 12439 12443
addS 6 1
law 12445
subst 12430 12431 12415 12444 12446
intro 12447
gen 12448
mp 12418 12428 12449
gen 12450
mp 12 12413 12451
intro 12452
+ 0 203
= 12454 203
imp 3 12455
all 12456
= 5264 0
ind 3
mp 12458 12459 5266
+ 0 6
= 12461 1
s 2
s 5260
= 12464 203
refl 12463
law 12466
subst 12465 2 1 1021 12467
addS 0 1
law 12469
subst 12462 12463 203 12468 12470
intro 12471
gen 12472
mp 12457 12460 12473
mp 4 12453 12474"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, ((((n3 * n4) + n5) = n2) → False)) → False))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 * n0) + (n4 * n1)) = n2) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0))) → (∃ n5 : Nat, (((n3 * n4) + n5) = n2)))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((n3 * n0) + (n4 * n1)) = n2)))))))) :=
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
