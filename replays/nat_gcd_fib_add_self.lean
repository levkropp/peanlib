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
v n13
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
v n8
s 109
+ 110 2
v n10
s 112
* 113 4
s 114
= 111 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 109
= 12 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 108 129
imp 130 8
imp 131 8
imp 38 132
imp 133 8
imp 134 8
imp 21 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
v n12
+ 144 43
= 42 145
imp 146 8
all 147
imp 148 8
imp 149 104
all 150
all 151
all 152
v n7
s 154
+ 155 2
v n9
+ 157 112
s 158
* 159 4
s 160
= 156 161
imp 162 8
all 163
imp 164 8
* 2 161
+ 166 154
= 12 167
imp 168 8
all 169
imp 170 8
imp 171 8
imp 165 172
imp 173 8
imp 174 8
imp 153 175
imp 176 8
imp 177 8
imp 38 178
imp 179 8
imp 180 8
imp 21 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
* 50 2
v n6
= 190 191
imp 192 8
all 193
imp 194 8
= 190 57
imp 196 8
all 197
imp 198 8
* 4 2
= 200 154
imp 201 8
all 202
imp 203 8
= 200 191
imp 205 8
all 206
imp 207 8
= 200 57
imp 209 8
all 210
imp 211 8
imp 208 212
imp 204 213
all 214
imp 215 8
imp 199 216
imp 217 8
imp 218 8
imp 195 219
imp 220 8
s 57
+ 222 2
= 223 115
imp 224 8
all 225
imp 226 8
+ 120 57
= 12 228
imp 229 8
all 230
imp 231 8
imp 232 8
imp 227 233
imp 234 8
imp 235 8
imp 108 236
imp 237 8
imp 238 8
imp 38 239
imp 240 8
imp 241 8
imp 21 242
imp 243 8
imp 244 8
all 245
imp 246 8
imp 247 8
all 248
imp 249 8
= 42 144
imp 251 8
all 252
imp 253 8
imp 254 104
all 255
all 256
all 257
s 50
+ 259 2
s 157
* 261 4
s 262
= 260 263
imp 264 8
all 265
imp 266 8
* 2 263
+ 268 50
= 12 269
imp 270 8
all 271
imp 272 8
imp 273 8
imp 267 274
imp 275 8
imp 276 8
imp 258 277
imp 278 8
imp 279 8
imp 38 280
imp 281 8
imp 282 8
imp 21 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
= 200 39
imp 292 8
all 293
imp 294 8
= 200 12
imp 296 8
all 297
imp 298 8
= 200 50
imp 300 8
all 301
imp 302 8
imp 295 299
imp 303 304
all 305
imp 306 8
imp 299 307
imp 308 8
imp 309 8
imp 295 310
imp 311 8
= 39 2
imp 312 313
imp 291 314
imp 250 315
imp 221 316
imp 189 317
imp 143 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 70 142
imp 280 89
all 281
imp 282 89
= 70 127
imp 284 89
all 285
imp 286 89
v n5
= 59 288
imp 289 89
all 290
imp 291 89
= 59 142
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
imp 296 300
imp 292 301
all 302
imp 303 89
imp 287 304
imp 305 89
imp 306 89
imp 283 307
imp 308 89
imp 296 275
imp 292 310
all 311
imp 312 89
imp 300 313
imp 314 89
imp 315 89
imp 296 316
imp 317 89
imp 318 119
imp 309 319
all 320
all 321
all 322
all 323
* 51 5
s 325
= 246 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
s 51
+ 340 1
* 340 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 51
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 127
s 357
+ 358 1
= 359 0
imp 360 89
all 361
imp 362 89
* 357 142
s 364
= 184 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 17
= 288 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
* 358 142
s 379
= 7 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 5
= 288 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
s 18
+ 394 1
s 358
* 396 142
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 18
= 288 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 393 411
imp 378 412
imp 363 413
all 414
all 415
all 416
imp 339 89
imp 417 418
imp 419 89
imp 420 89
imp 356 421
imp 422 89
imp 423 89
imp 339 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
= 246 6
imp 433 89
all 434
imp 435 89
all 436
= 359 51
imp 438 89
all 439
imp 440 89
imp 441 413
all 442
all 443
all 444
imp 356 89
imp 445 446
imp 447 89
imp 448 89
imp 356 449
imp 450 89
imp 451 89
imp 339 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
= 7 357
imp 461 89
all 462
imp 463 89
* 357 1
+ 465 5
= 466 17
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
* 183 127
s 479
= 7 480
imp 481 89
all 482
imp 483 89
* 480 1
+ 485 5
= 486 142
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
* 1 480
+ 494 5
= 142 495
imp 496 89
all 497
imp 498 89
imp 499 89
imp 484 500
imp 501 89
imp 493 502
all 503
all 504
all 505
all 506
imp 502 89
all 508
imp 509 89
all 510
all 511
all 512
= 246 17
imp 514 89
all 515
imp 516 89
= 246 69
imp 518 89
all 519
imp 520 89
imp 250 521
imp 517 522
all 523
all 524
* 127 1
= 526 17
imp 527 89
all 528
imp 529 89
= 526 69
imp 531 89
all 532
imp 533 89
imp 530 534
all 535
all 536
all 537
imp 188 123
all 539
all 540
= 8 127
imp 542 89
all 543
imp 544 89
imp 545 275
imp 250 546
all 547
imp 136 89
imp 548 549
imp 550 89
imp 551 89
imp 250 552
imp 553 89
imp 554 89
all 555
imp 556 89
all 557
all 558
imp 250 212
all 560
* 5 5
* 5 562
s 563
= 58 564
imp 565 89
all 566
imp 567 89
imp 250 568
all 569
* 127 17
* 571 59
* 163 70
= 572 573
all 574
all 575
all 576
all 577
= 246 142
imp 579 89
all 580
imp 581 89
= 8 142
imp 583 89
all 584
imp 585 89
imp 586 292
imp 250 587
all 588
= 25 127
imp 590 89
all 591
imp 592 89
= 7 17
imp 594 89
all 595
imp 596 89
* 183 288
s 598
* 599 5
* 357 288
s 601
* 602 1
s 603
= 600 604
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 597 611
imp 593 612
imp 589 613
imp 582 614
all 615
all 616
all 617
all 618
s 70
* 5 620
+ 621 1
* 17 622
s 623
s 69
* 625 620
= 624 626
all 627
all 628
all 629
imp 219 300
imp 250 631
all 632
= 7 127
imp 634 89
all 635
imp 636 89
* 6 142
s 638
* 639 1
* 365 17
s 641
= 640 642
imp 643 89
all 644
imp 645 89
imp 637 646
all 647
imp 648 89
all 649
imp 650 89
imp 633 651
imp 517 652
all 653
all 654
s 465
+ 571 5
* 656 657
+ 17 658
* 1 657
+ 660 17
* 661 357
+ 662 5
= 659 663
all 664
all 665
all 666
all 667
* 365 1
= 669 5
imp 670 89
all 671
imp 672 89
+ 288 5
= 674 371
imp 675 89
all 676
imp 677 89
imp 678 89
imp 369 679
imp 680 89
imp 673 681
imp 378 682
all 683
all 684
all 685
all 686
all 687
= 246 127
imp 689 89
all 690
imp 691 89
imp 545 296
imp 250 693
all 694
= 5 371
imp 696 89
all 697
imp 698 89
imp 699 89
imp 369 700
imp 701 89
= 184 288
imp 703 89
all 704
imp 705 89
v n6
* 183 707
s 708
= 7 709
imp 710 89
all 711
imp 712 89
v n7
* 1 709
+ 715 5
= 714 716
imp 717 89
all 718
imp 719 89
imp 720 89
imp 713 721
imp 722 89
= 127 716
imp 724 89
all 725
imp 726 89
imp 727 89
imp 713 728
imp 729 89
imp 723 730
imp 706 731
all 732
all 733
imp 734 89
imp 702 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 545 740
imp 695 741
imp 692 742
all 743
all 744
all 745
all 746
imp 502 586
all 748
all 749
all 750
all 751
imp 215 597
all 753
all 754
s 142
+ 756 1
s 288
= 757 758
imp 759 89
all 760
imp 761 89
* 756 5
+ 763 127
= 764 288
* 756 1
+ 766 17
= 767 288
imp 768 219
imp 765 769
imp 762 770
all 771
all 772
all 773
all 774
all 775
all 776
= 184 357
imp 778 89
all 779
imp 780 89
+ 465 17
= 782 142
imp 783 89
all 784
imp 785 89
imp 786 89
imp 781 787
imp 788 89
= 466 142
imp 790 89
all 791
imp 792 89
imp 793 89
imp 464 794
imp 795 89
imp 796 119
imp 789 797
all 798
all 799
all 800
all 801
imp 502 493
all 803
all 804
all 805
all 806
= 7 365
imp 808 89
all 809
imp 810 89
+ 370 5
= 288 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 811 817
imp 818 89
imp 819 119
imp 378 820
all 821
all 822
all 823
all 824
all 825
= 143 5
imp 827 89
all 828
imp 829 89
* 183 142
s 831
= 7 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 5
= 127 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
imp 723 845
imp 706 846
all 847
all 848
imp 849 89
all 850
imp 851 89
imp 830 852
imp 548 853
imp 250 854
all 855
all 856
all 857
all 858
+ 357 1
s 763
= 860 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 127
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
= 184 707
imp 875 89
all 876
imp 877 89
* 183 714
s 879
= 7 880
imp 881 89
all 882
imp 883 89
v n8
* 1 880
+ 886 5
= 885 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 884 892
imp 893 89
imp 894 502
imp 878 895
all 896
all 897
imp 898 89
imp 874 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
all 907
all 908
all 909
all 910
* 183 885
s 912
= 7 913
imp 914 89
all 915
imp 916 89
v n9
* 1 913
+ 919 5
= 918 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 917 925
imp 926 89
imp 927 723
imp 706 928
all 929
all 930
= 184 127
imp 932 89
all 933
imp 934 89
= 288 838
imp 936 89
all 937
imp 938 89
imp 939 89
imp 836 940
imp 941 89
imp 942 723
imp 935 943
imp 931 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
s 714
= 359 953
imp 954 89
all 955
imp 956 89
imp 957 413
all 958
all 959
all 960
s 756
* 962 5
s 963
= 860 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 127
= 17 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
imp 977 89
imp 961 978
imp 979 89
imp 980 89
imp 356 981
imp 982 89
imp 983 89
imp 339 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 359 885
imp 993 89
all 994
imp 995 89
imp 996 413
all 997
all 998
all 999
* 758 5
s 1001
= 860 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 127
= 17 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 89
imp 1000 1016
imp 1017 89
imp 1018 89
imp 356 1019
imp 1020 89
imp 1021 89
imp 339 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
s 885
s 1031
= 359 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 413
all 1037
all 1038
all 1039
+ 127 142
s 1041
+ 1042 1
s 758
s 1044
* 1045 5
s 1046
= 1043 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 1041
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
imp 1060 89
imp 1040 1061
imp 1062 89
imp 1063 89
imp 356 1064
imp 1065 89
imp 1066 89
imp 339 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1030 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 992 1081
all 1082
all 1083
imp 992 89
all 1085
imp 1086 89
all 1087
= 359 714
imp 1089 89
all 1090
imp 1091 89
imp 1092 413
all 1093
all 1094
all 1095
imp 874 89
imp 1096 1097
imp 1098 89
imp 1099 89
imp 356 1100
imp 1101 89
imp 1102 89
imp 339 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
all 1114
imp 300 275
imp 296 1116
all 1117
imp 1118 89
imp 275 1119
imp 1120 89
imp 1121 89
imp 300 1122
imp 1123 89
imp 300 310
all 1125
imp 1126 89
imp 300 1127
imp 1128 89
imp 1129 89
imp 275 1130
imp 1131 89
imp 1124 1132
all 1133
all 1134
all 1135
imp 231 89
all 1137
imp 1138 89
imp 1139 206
all 1140
= 526 18
imp 1142 89
all 1143
imp 1144 89
= 526 5
imp 1146 89
all 1147
imp 1148 89
imp 1145 1149
imp 530 1150
all 1151
all 1152
all 1153
imp 1145 530
imp 1149 1155
all 1156
all 1157
all 1158
+ 17 163
+ 0 526
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 261
all 1169
all 1170
* 288 5
+ 142 1172
* 288 1
+ 127 1174
= 1173 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
+ 127 1172
+ 17 1174
= 1183 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
= 1173 1184
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1191 1198
imp 1182 1199
all 1200
all 1201
all 1202
all 1203
* 142 5
+ 127 1205
* 142 1
+ 17 1207
= 1206 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
+ 17 1205
+ 127 1207
= 1216 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1215 1224
all 1225
all 1226
all 1227
= 1207 127
imp 1229 89
all 1230
imp 1231 89
imp 1215 1191
imp 1232 1233
all 1234
all 1235
all 1236
all 1237
imp 261 1168
all 1239
all 1240
imp 292 275
imp 296 1242
all 1243
imp 1244 89
imp 296 1245
imp 1246 89
imp 1247 89
imp 300 1248
imp 1249 89
imp 300 1242
all 1251
imp 1252 89
imp 296 1253
imp 1254 89
imp 1255 89
imp 275 1256
imp 1257 89
imp 1250 1258
imp 1182 1259
all 1260
all 1261
all 1262
all 1263
= 860 326
imp 1265 89
all 1266
imp 1267 89
+ 331 127
= 17 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1276 89
imp 417 1277
imp 1278 89
imp 1279 89
imp 356 1280
imp 1281 89
imp 1282 89
imp 339 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 206
all 1292
= 860 343
imp 1294 89
all 1295
imp 1296 89
+ 348 127
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 1305 89
imp 445 1306
imp 1307 89
imp 1308 89
imp 356 1309
imp 1310 89
imp 1311 89
imp 339 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1 51
imp 1320 1321
all 1322
s 953
= 359 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 413
all 1329
all 1330
all 1331
s 962
* 1333 5
s 1334
= 860 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 89
imp 1332 1349
imp 1350 89
imp 1351 89
imp 356 1352
imp 1353 89
imp 1354 89
imp 339 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 359 918
imp 1364 89
all 1365
imp 1366 89
imp 1367 413
all 1368
all 1369
all 1370
s 707
* 1372 5
s 1373
= 757 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 142
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 89
imp 1371 1388
imp 1389 89
imp 1390 89
imp 356 1391
imp 1392 89
imp 1393 89
imp 339 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
s 918
= 359 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 413
all 1408
all 1409
all 1410
s 1372
* 1412 5
s 1413
= 860 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 127
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 89
imp 1411 1428
imp 1429 89
imp 1430 89
imp 356 1431
imp 1432 89
imp 1433 89
imp 339 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
= 17 8
imp 1443 89
imp 1442 1444
imp 1445 89
imp 1446 89
imp 1402 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1363 1455
all 1456
all 1457
= 757 1002
imp 1459 89
all 1460
imp 1461 89
+ 1007 142
= 17 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 1470 89
imp 1000 1471
imp 1472 89
imp 1473 89
imp 356 1474
imp 1475 89
imp 1476 89
imp 339 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1030 119
imp 1485 1486
all 1487
all 1488
= 359 1031
imp 1490 89
all 1491
imp 1492 89
imp 1493 413
all 1494
all 1495
all 1496
* 1044 5
s 1498
= 757 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 142
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
imp 1497 1513
imp 1514 89
imp 1515 89
imp 356 1516
imp 1517 89
imp 1518 89
imp 339 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
= 860 1499
imp 1528 89
all 1529
imp 1530 89
+ 1504 127
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1497 1540
imp 1541 89
imp 1542 89
imp 356 1543
imp 1544 89
imp 1545 89
imp 339 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 119
imp 1527 1555
all 1556
all 1557
imp 1558 89
imp 1489 1559
imp 1560 89
all 1561
all 1489
+ 142 127
s 1564
+ 1565 1
= 1566 1047
imp 1567 89
all 1568
imp 1569 89
+ 1052 1564
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 1578 89
imp 1040 1579
imp 1580 89
imp 1581 89
imp 356 1582
imp 1583 89
imp 1584 89
imp 339 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1554 1593
imp 1485 1594
all 1595
all 1596
all 1597
+ 758 1
= 1599 1374
imp 1600 89
all 1601
imp 1602 89
+ 1379 288
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 89
imp 1371 1612
imp 1613 89
imp 1614 89
imp 356 1615
imp 1616 89
imp 1617 89
imp 339 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 757 1414
imp 1627 89
all 1628
imp 1629 89
+ 1419 142
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 1638 89
imp 1411 1639
imp 1640 89
imp 1641 89
imp 356 1642
imp 1643 89
imp 1644 89
imp 339 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
s 1403
= 359 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 413
all 1659
all 1660
all 1661
s 1412
* 1663 5
s 1664
= 860 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 127
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 356 1682
imp 1683 89
imp 1684 89
imp 339 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 1 18
imp 1693 1694
imp 1653 1695
imp 1626 1696
all 1697
all 1698
all 1699
all 1700
v n11
+ 1702 885
s 1703
= 359 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 413
all 1709
all 1710
all 1711
* 714 142
* 707 127
+ 1713 1714
s 1715
+ 1716 1
+ 885 288
s 1718
s 1719
* 1720 5
s 1721
= 1717 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 1715
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1712 1736
imp 1737 89
imp 1738 89
imp 356 1739
imp 1740 89
imp 1741 89
imp 339 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
s 1704
= 359 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 413
all 1756
all 1757
all 1758
* 714 127
* 707 1564
+ 1760 1761
s 1762
+ 1763 1
s 1720
* 1765 5
s 1766
= 1764 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 1762
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1759 1781
imp 1782 89
imp 1783 89
imp 356 1784
imp 1785 89
imp 1786 89
imp 339 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1750 1796
imp 1797 89
imp 1554 1798
imp 1485 1799
all 1800
all 1801
all 1802
imp 1554 1803
imp 1485 1804
all 1805
all 1806
all 1807
imp 275 275
imp 102 1809
all 1810
imp 1811 89
imp 92 1812
imp 1813 89
imp 1814 89
imp 102 1815
imp 1816 89
all 1817
+ 69 1
= 1819 127
imp 1820 89
imp 637 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 250 1829
all 1830
all 1831
= 17 0
= 1 127
imp 1833 1834
+ 526 5
= 1836 142
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 637 1841
imp 1842 89
imp 692 1843
imp 1844 89
imp 1835 1845
imp 1846 89
imp 1823 1847
all 1848
all 1849
all 1850
all 1851
= 5 0
= 1 17
imp 1853 1854
+ 70 5
= 1856 127
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 597 1861
imp 1862 89
imp 517 1863
imp 1864 89
imp 1855 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
all 1870
all 1871
imp 1833 1853
= 7 142
imp 1874 89
all 1875
imp 1876 89
+ 571 1
= 1878 142
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 692 1885
imp 1886 89
imp 1873 1887
imp 1888 89
imp 1823 1889
all 1890
all 1891
all 1892
all 1893
imp 1853 206
imp 517 1826
imp 1896 89
imp 1895 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
all 1902
all 1903
= 860 288
imp 1905 89
all 1906
imp 1907 89
* 142 127
+ 1909 17
= 1910 288
imp 1911 89
imp 1908 1912
imp 1913 89
= 7 288
imp 1915 89
all 1916
imp 1917 89
+ 1205 1
= 1919 288
imp 1920 89
imp 1918 1921
imp 1922 89
= 127 5
= 17 1
imp 1925 89
imp 1924 1926
imp 1927 89
imp 1923 1928
imp 1914 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1847 1823
imp 1889 1937
imp 692 1938
all 1939
all 1940
all 1941
all 1942
imp 1847 1820
imp 1889 1944
all 1945
all 1946
all 1947
all 1948
+ 142 526
= 1160 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1867 1957
all 1958
all 1959
all 1960
= 127 0
= 5 17
imp 1962 1963
= 184 142
imp 1965 89
all 1966
imp 1967 89
+ 1207 17
= 1969 127
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 582 1976
imp 1977 89
imp 1964 1978
imp 1979 89
imp 1258 318
imp 1980 1981
all 1982
all 1983
all 1984
all 1985
imp 1124 89
all 1987
imp 1988 89
imp 593 1989
all 1990
all 1991
all 1992
all 1989
all 1994
imp 261 1149
imp 530 1996
all 1997
all 1998
all 1999
* 571 1
= 2001 163
imp 2002 89
all 2003
imp 2004 89
imp 261 2005
all 2006
all 2007
all 2008
imp 1833 89
imp 2005 261
imp 2010 2011
all 2012
all 2013
all 2014
= 526 288
imp 2016 89
all 2017
imp 2018 89
= 526 142
imp 2020 89
all 2021
imp 2022 89
= 59 707
imp 2024 89
all 2025
imp 2026 89
imp 292 296
imp 2027 2028
all 2029
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
imp 2019 2034
imp 2035 89
* 17 288
= 59 2037
imp 2038 89
all 2039
imp 2040 89
* 17 142
= 59 2042
imp 2043 89
all 2044
imp 2045 89
* 17 127
= 59 2047
imp 2048 89
all 2049
imp 2050 89
imp 2046 2051
imp 2041 2052
imp 2036 2053
all 2054
all 2055
all 2056
all 2057
all 2058
imp 119 261
all 2060
all 2061
imp 275 1321
imp 300 2063
all 2064
= 55 17
imp 2066 89
all 2067
imp 2068 89
= 59 51
imp 2070 89
all 2071
imp 2072 89
imp 275 2073
imp 300 2074
all 2075
imp 2076 89
imp 97 2077
imp 2078 89
imp 2079 89
imp 2069 2080
imp 2081 89
imp 2065 2082
all 2083
all 2084
imp 300 1321
imp 275 2086
all 2087
= 59 571
imp 2089 89
all 2090
imp 2091 89
imp 2092 300
imp 300 2092
imp 2094 89
imp 2093 2095
imp 2096 89
imp 2088 2097
all 2098
all 2099
all 2100
imp 296 2063
all 2102
imp 2065 2103
imp 530 2104
all 2105
all 2106
all 2107
imp 292 2086
all 2109
= 59 1909
imp 2111 89
all 2112
imp 2113 89
imp 2114 275
imp 292 2115
all 2116
imp 2117 89
imp 2092 2118
imp 2119 89
imp 2120 89
imp 296 2121
imp 2122 89
imp 318 2123
imp 2110 2124
all 2125
all 2126
all 2127
all 2128
imp 2073 1321
all 2130
imp 2065 2088
all 2132
all 2133
imp 296 1321
imp 300 2135
all 2136
imp 275 2135
all 2138
imp 2137 2139
imp 1215 2140
all 2141
all 2142
all 2143
imp 1554 2065
imp 1485 2145
all 2146
all 2147
all 2148
= 359 1702
imp 2150 89
all 2151
imp 2152 89
imp 2153 413
all 2154
all 2155
all 2156
+ 1372 1
* 1031 5
s 2159
= 2158 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 707
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2157 2174
imp 2175 89
imp 2176 89
imp 356 2177
imp 2178 89
imp 2179 89
imp 339 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
v n10
= 359 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 413
all 2194
all 2195
all 2196
* 953 5
s 2198
= 1599 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 288
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2197 2213
imp 2214 89
imp 2215 89
imp 356 2216
imp 2217 89
imp 2218 89
imp 339 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
+ 2189 1702
= 359 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 413
all 2233
all 2234
all 2235
+ 714 885
s 2237
* 2238 5
s 2239
= 757 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 142
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2256 89
imp 356 2257
imp 2258 89
imp 2259 89
imp 339 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 292 1116
all 2269
imp 2270 89
imp 275 2271
imp 2272 89
imp 2273 89
imp 296 2274
imp 2275 89
imp 318 2276
imp 2268 2277
imp 2227 2278
imp 2188 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
= 59 714
imp 2287 89
all 2288
imp 2289 89
imp 2027 275
imp 2290 2291
all 2292
imp 2293 89
imp 292 2294
imp 2295 89
imp 2296 89
imp 2027 2297
imp 2298 89
= 1207 707
imp 2300 89
all 2301
imp 2302 89
= 1207 288
imp 2304 89
all 2305
imp 2306 89
imp 2027 292
imp 2290 2308
all 2309
imp 2310 89
imp 2307 2311
imp 2312 89
imp 2313 89
imp 2303 2314
imp 2315 89
= 1174 714
imp 2317 89
all 2318
imp 2319 89
= 1174 707
imp 2321 89
all 2322
imp 2323 89
= 59 885
imp 2325 89
all 2326
imp 2327 89
imp 2290 2027
imp 2328 2329
all 2330
imp 2331 89
imp 2324 2332
imp 2333 89
imp 2334 89
imp 2320 2335
imp 2336 89
imp 2290 275
imp 2328 2338
all 2339
imp 2340 89
imp 2027 2341
imp 2342 89
imp 2343 89
imp 2290 2344
imp 2345 89
= 142 1
imp 2346 2347
imp 2337 2348
= 70 885
imp 2350 89
all 2351
imp 2352 89
= 70 714
imp 2354 89
all 2355
imp 2356 89
= 59 918
imp 2358 89
all 2359
imp 2360 89
imp 2328 300
imp 2361 2362
all 2363
imp 2364 89
imp 2357 2365
imp 2366 89
imp 2367 89
imp 2353 2368
imp 2369 89
imp 2328 275
imp 2361 2371
all 2372
imp 2373 89
imp 2290 2374
imp 2375 89
imp 2376 89
imp 2328 2377
imp 2378 89
imp 2379 119
imp 2370 2380
all 2381
= 70 918
imp 2383 89
all 2384
imp 2385 89
= 59 2189
imp 2387 89
all 2388
imp 2389 89
imp 2390 301
all 2391
imp 2392 89
imp 287 2393
imp 2394 89
imp 2395 89
imp 2386 2396
imp 2397 89
imp 2390 310
all 2399
imp 2400 89
imp 300 2401
imp 2402 89
imp 2403 89
imp 2361 2404
imp 2405 89
imp 2406 119
imp 2398 2407
all 2408
all 2409
hyp
spec 323 288 2411
spec 2410 142 2412
spec 2382 127 2413
spec 2349 1 2414
mp 2316 2415 2411
imp 2290 1116
all 2417
imp 2418 89
imp 275 2419
imp 2420 89
imp 2421 89
imp 2027 2422
imp 2423 89
v n12
v n13
+ 2425 2426
= 359 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 413
all 2432
all 2433
all 2434
+ 953 1
+ 918 2189
s 2437
* 2438 5
s 2439
= 2436 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 714
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
imp 2453 89
imp 2435 2454
imp 2455 89
imp 2456 89
imp 356 2457
imp 2458 89
imp 2459 89
imp 339 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
= 359 2425
imp 2469 89
all 2470
imp 2471 89
imp 2472 413
all 2473
all 2474
all 2475
* 1403 5
s 2477
= 757 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 142
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2476 2492
imp 2493 89
imp 2494 89
imp 356 2495
imp 2496 89
imp 2497 89
imp 339 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
= 359 2426
imp 2507 89
all 2508
imp 2509 89
imp 2510 413
all 2511
all 2512
all 2513
+ 1031 1
s 2189
* 2516 5
s 2517
= 2515 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 885
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 89
imp 2514 2532
imp 2533 89
imp 2534 89
imp 356 2535
imp 2536 89
imp 2537 89
imp 339 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
v n14
= 359 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 413
all 2552
all 2553
all 2554
+ 1403 1
s 1702
* 2557 5
s 2558
= 2556 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 918
= 17 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
imp 2555 2573
imp 2574 89
imp 2575 89
imp 356 2576
imp 2577 89
imp 2578 89
imp 339 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
= 1599 2518
imp 2588 89
all 2589
imp 2590 89
+ 2523 288
= 17 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
imp 2599 89
imp 2514 2600
imp 2601 89
imp 2602 89
imp 356 2603
imp 2604 89
imp 2605 89
imp 339 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
+ 2426 2547
= 359 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 413
all 2620
all 2621
all 2622
s 2228
* 2624 5
s 2625
= 2515 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 885
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
imp 2639 89
imp 2623 2640
imp 2641 89
imp 2642 89
imp 356 2643
imp 2644 89
imp 2645 89
imp 339 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2328 310
all 2655
imp 2656 89
imp 300 2657
imp 2658 89
imp 2659 89
imp 2290 2660
imp 2661 89
imp 2662 2346
imp 2654 2663
imp 2614 2664
imp 2587 2665
v n15
= 359 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 413
all 2672
all 2673
all 2674
+ 2516 1
s 2425
* 2677 5
s 2678
= 2676 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 2189
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2675 2693
imp 2694 89
imp 2695 89
imp 356 2696
imp 2697 89
imp 2698 89
imp 339 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
= 2158 2559
imp 2708 89
all 2709
imp 2710 89
+ 2564 707
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2555 2720
imp 2721 89
imp 2722 89
imp 356 2723
imp 2724 89
imp 2725 89
imp 339 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
+ 2547 2667
= 359 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 413
all 2740
all 2741
all 2742
+ 1702 2425
s 2744
* 2745 5
s 2746
= 757 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 142
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
imp 2760 89
imp 2743 2761
imp 2762 89
imp 2763 89
imp 356 2764
imp 2765 89
imp 2766 89
imp 339 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2361 1242
all 2776
imp 2777 89
imp 296 2778
imp 2779 89
imp 2780 89
imp 2328 2781
imp 2782 89
imp 2361 1116
all 2784
imp 2785 89
imp 275 2786
imp 2787 89
imp 2788 89
imp 2328 2789
imp 2790 89
imp 2783 2791
imp 2775 2792
imp 2734 2793
imp 2707 2794
all 2795
v n16
= 359 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 413
all 2802
all 2803
all 2804
+ 2557 1
s 2426
* 2807 5
s 2808
= 2806 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 1702
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2805 2823
imp 2824 89
imp 2825 89
imp 356 2826
imp 2827 89
imp 2828 89
imp 339 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
= 1599 2679
imp 2838 89
all 2839
imp 2840 89
+ 2684 288
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 2675 2850
imp 2851 89
imp 2852 89
imp 356 2853
imp 2854 89
imp 2855 89
imp 339 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
+ 2667 2797
= 359 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 413
all 2870
all 2871
all 2872
s 2427
* 2874 5
s 2875
= 757 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 142
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 356 2893
imp 2894 89
imp 2895 89
imp 339 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2390 1116
all 2905
imp 2906 89
imp 275 2907
imp 2908 89
imp 2909 89
imp 2361 2910
imp 2911 89
imp 2406 2912
imp 2904 2913
imp 2864 2914
imp 2837 2915
all 2916
all 2917
v n17
= 359 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 413
all 2924
all 2925
all 2926
s 2547
* 2928 5
s 2929
= 2158 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 707
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
imp 2927 2944
imp 2945 89
imp 2946 89
imp 356 2947
imp 2948 89
imp 2949 89
imp 339 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
= 1599 2809
imp 2959 89
all 2960
imp 2961 89
+ 2814 288
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
imp 2970 89
imp 2805 2971
imp 2972 89
imp 2973 89
imp 356 2974
imp 2975 89
imp 2976 89
imp 339 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
+ 2797 2919
= 359 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 413
all 2991
all 2992
all 2993
s 2615
* 2995 5
s 2996
= 757 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 142
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
imp 3010 89
imp 2994 3011
imp 3012 89
imp 3013 89
imp 356 3014
imp 3015 89
imp 3016 89
imp 339 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 2277
imp 2985 3026
imp 2958 3027
all 3028
all 3029
all 3030
v n18
= 359 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 413
all 3037
all 3038
all 3039
s 2667
* 3041 5
s 3042
= 2158 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 707
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 3056 89
imp 3040 3057
imp 3058 89
imp 3059 89
imp 356 3060
imp 3061 89
imp 3062 89
imp 339 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
+ 2189 3032
= 359 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 413
all 3077
all 3078
all 3079
+ 714 2667
s 3081
* 3082 5
s 3083
= 757 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 142
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 89
imp 3080 3098
imp 3099 89
imp 3100 89
imp 356 3101
imp 3102 89
imp 3103 89
imp 339 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 2277
imp 2227 3113
imp 3071 3114
all 3115
all 3116
all 3117
all 3118
spec 2285 714 2411
spec 3119 707 3120
spec 3031 288 3121
spec 2918 5 3122
spec 2796 142 3123
spec 2666 1 3124
mp 2546 3125 2411
mp 2506 3126 2411
mp 2468 3127 2411
imp 275 301
all 3129
imp 3130 89
imp 287 3131
imp 3132 89
imp 3133 89
imp 261 3134
imp 3135 89
= 860 2559
imp 3137 89
all 3138
imp 3139 89
+ 2564 127
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3140 3146
imp 3147 89
imp 3148 89
imp 2555 3149
imp 3150 89
imp 3151 89
imp 356 3152
imp 3153 89
imp 3154 89
imp 339 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 127 1
imp 3163 3164
imp 2734 3165
= 757 2679
imp 3167 89
all 3168
imp 3169 89
+ 2684 142
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 2675 3179
imp 3180 89
imp 3181 89
imp 356 3182
imp 3183 89
imp 3184 89
imp 339 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
= 860 2679
imp 3194 89
all 3195
imp 3196 89
+ 2684 127
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
imp 3205 89
imp 2675 3206
imp 3207 89
imp 3208 89
imp 356 3209
imp 3210 89
imp 3211 89
imp 339 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 119
imp 3193 3221
all 3222
spec 1489 714 2411
spec 3223 17 3224
spec 3166 288 3225
mp 2614 3226 2411
mp 2546 3227 2411
subst 3136 17 288 3228 2411
mp 2424 3128 3229
mp 2299 2416 3230
intro 3231
intro 3232
intro 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
gen 3243
gen 3244
intro 3245
= 142 0
imp 3247 89
= 288 208
imp 3249 89
all 3250
spec 213 142 2411
mp 3248 3252 2411
= 70 288
imp 3254 89
all 3255
imp 3256 89
imp 2027 301
all 3258
imp 3259 89
imp 287 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
spec 1114 1 2411
= 526 707
imp 3267 89
all 3268
imp 3269 89
imp 2290 2028
all 3271
imp 3272 89
imp 2023 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
= 359 2928
imp 3279 89
all 3280
imp 3281 89
imp 3282 413
all 3283
all 3284
all 3285
s 2557
* 3287 5
s 3288
= 860 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 127
= 17 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 89
imp 3286 3303
imp 3304 89
imp 3305 89
imp 356 3306
imp 3307 89
imp 3308 89
imp 339 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
spec 1114 953 2411
= 1207 714
imp 3321 89
all 3322
imp 3323 89
imp 2328 2308
all 3325
imp 3326 89
imp 2307 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 2328 292
imp 2027 3333
all 3334
imp 3335 89
imp 3324 3336
imp 3337 89
imp 3338 89
imp 2307 3339
imp 3340 89
imp 2361 275
imp 2290 3342
all 3343
imp 3344 89
imp 2328 3345
imp 3346 89
imp 3347 89
imp 2027 3348
imp 3349 89
imp 2361 2338
all 3351
imp 3352 89
imp 2027 3353
imp 3354 89
imp 3355 89
imp 2328 3356
imp 3357 89
imp 3350 3358
imp 2328 1116
all 3360
imp 3361 89
imp 275 3362
imp 3363 89
imp 3364 89
imp 2290 3365
imp 3366 89
imp 300 2371
all 3368
imp 3369 89
imp 2290 3370
imp 3371 89
imp 3372 89
imp 275 3373
imp 3374 89
imp 3367 3375
all 3376
spec 1135 142 2411
spec 3377 707 3378
spec 3359 127 3379
* 707 5
= 1207 3381
imp 3382 89
all 3383
imp 3384 89
* 714 17
= 59 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 3333
all 3391
imp 3392 89
imp 3324 3393
imp 3394 89
imp 3395 89
imp 3385 3396
imp 3397 89
* 885 5
+ 3386 3399
* 885 1
+ 707 3401
= 3400 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
* 885 127
* 918 5
+ 3410 3411
* 918 1
+ 714 3413
= 3412 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 59 3410
imp 3422 89
all 3423
imp 3424 89
imp 3425 3342
all 3426
imp 3427 89
imp 2328 3428
imp 3429 89
imp 3430 89
imp 3390 3431
imp 3432 89
imp 3433 3350
imp 3421 3434
* 918 142
* 2189 5
+ 3436 3437
* 2189 1
+ 127 3439
= 3438 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 59 3436
imp 3448 89
all 3449
imp 3450 89
imp 2390 275
imp 3451 3452
all 3453
imp 3454 89
imp 2361 3455
imp 3456 89
imp 3457 89
imp 3425 3458
imp 3459 89
imp 300 3452
all 3461
imp 3462 89
imp 2361 3463
imp 3464 89
imp 3465 89
imp 275 3466
imp 3467 89
imp 3460 3468
imp 3447 3469
all 3470
* 1702 5
+ 142 3472
* 1702 1
+ 127 3474
= 3473 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 59 1702
imp 3483 89
all 3484
imp 3485 89
imp 3486 275
imp 296 3487
all 3488
imp 3489 89
imp 2390 3490
imp 3491 89
imp 3492 89
imp 300 3493
imp 3494 89
imp 300 3487
all 3496
imp 3497 89
imp 2390 3498
imp 3499 89
imp 3500 89
imp 275 3501
imp 3502 89
imp 3495 3503
imp 3482 3504
all 3505
all 3506
spec 1263 707 2411
spec 3507 1174 3508
spec 3471 142 3509
spec 3435 127 3510
+ 3381 3386
* 714 1
+ 288 3513
= 3512 3514
imp 3515 89
all 3516
imp 3517 89
spec 3407 5 2411
+ 1174 3381
* 707 0
+ 142 3521
= 3520 3522
spec 3516 0 2411
* 714 0
+ 1 3525
= 3512 3526
* 1 288
+ 3381 3528
= 1 288
+ 2547 885
s 3531
= 359 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 413
all 3537
all 3538
all 3539
* 127 885
+ 3436 3541
s 3542
+ 3543 1
+ 1702 288
s 3545
s 3546
* 3547 5
s 3548
= 3544 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 3542
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
imp 3562 89
imp 3540 3563
imp 3564 89
imp 3565 89
imp 356 3566
imp 3567 89
imp 3568 89
imp 339 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 2436 3549
imp 3578 89
all 3579
imp 3580 89
+ 3554 714
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3540 3590
imp 3591 89
imp 3592 89
imp 356 3593
imp 3594 89
imp 3595 89
imp 339 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
+ 2667 918
s 3605
= 359 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 413
all 3611
all 3612
all 3613
+ 2425 707
s 3615
s 3616
* 3617 5
s 3618
= 2515 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 885
= 17 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
imp 3632 89
imp 3614 3633
imp 3634 89
imp 3635 89
imp 356 3636
imp 3637 89
imp 3638 89
imp 339 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
= 860 3619
imp 3648 89
all 3649
imp 3650 89
+ 3624 127
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
imp 3659 89
imp 3614 3660
imp 3661 89
imp 3662 89
imp 356 3663
imp 3664 89
imp 3665 89
imp 339 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 288 1
imp 3674 3675
imp 3647 3676
+ 2797 2189
s 3678
= 359 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 413
all 3684
all 3685
all 3686
+ 2426 714
s 3688
s 3689
* 3690 5
s 3691
= 757 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 142
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 89
imp 3687 3706
imp 3707 89
imp 3708 89
imp 356 3709
imp 3710 89
imp 3711 89
imp 339 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 860 3692
imp 3721 89
all 3722
imp 3723 89
+ 3697 127
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 3687 3733
imp 3734 89
imp 3735 89
imp 356 3736
imp 3737 89
imp 3738 89
imp 339 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 119
imp 3720 3748
all 3749
+ 885 17
s 3751
spec 1489 3752 2411
spec 3750 142 3753
spec 3677 3529 3754
= 359 707
imp 3756 89
all 3757
imp 3758 89
imp 3759 413
all 3760
all 3761
all 3762
* 357 5
s 3764
= 2515 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 885
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
imp 3778 89
imp 3763 3779
imp 3780 89
imp 3781 89
imp 356 3782
imp 3783 89
imp 3784 89
imp 339 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
+ 1 918
+ 918 127
s 3795
= 3794 3796
= 1 885
refl 714
law 3799
subst 3798 714 183 2411 3800
+ 357 918
= 3802 1
+ 17 885
+ 51 3804
= 1 3796
= 3796 1
+ 3804 51
+ 127 918
+ 3809 51
= 3810 1
+ 51 885
+ 17 3812
+ 127 246
+ 51 128
= 3814 3815
+ 142 8
+ 5 143
= 3817 3818
all 3819
spec 34 17 2411
spec 3820 51 3821
spec 3816 885 3822
+ 885 51
+ 17 3824
+ 918 51
+ 127 3826
= 3827 128
+ 918 1
= 3829 3794
spec 15 885 2411
spec 3830 51 3831
refl 3825
law 3833
subst 3828 3824 3812 3832 3834
+ 3809 1
+ 127 3829
= 3836 3837
+ 142 5
+ 3839 1
= 3840 3817
all 3841
spec 23 17 2411
spec 3842 885 3843
spec 3838 51 3844
subst 3811 3825 3813 3835 3845
subst 3811 3813 3805 3823 3846
s 3804
= 1 3810
+ 3804 0
s 3850
+ 3809 0
s 3852
= 3853 208
add0 3804
law 3855
refl 3851
law 3857
subst 3854 3850 3804 3856 3858
addS 3804 0
law 3860
subst 3811 3851 3848 3859 3861
refl 3808
law 3863
subst 3849 3808 3848 3862 3864
= 3796 208
spec 3830 17 3831
refl 3752
law 3868
subst 3866 3751 3804 3867 3869
subst 3807 3848 3808 3865 3870
subst 3807 3808 3805 3847 3871
subst 3806 3752 3805 3872 3869
+ 51 17
+ 3874 885
+ 51 127
+ 3876 1
= 3877 3815
+ 51 5
+ 3879 1
+ 51 8
= 3880 3881
all 3882
spec 23 51 2411
spec 3883 17 3884
spec 3878 885 3885
= 3802 3794
= 357 1
+ 17 51
+ 1 127
= 128 3890
spec 15 17 2411
spec 3891 51 3892
+ 127 51
= 1 3894
= 3894 1
+ 17 0
s 3897
+ 127 0
s 3899
= 3900 208
add0 17
law 3902
refl 3898
law 3904
subst 3901 3897 17 3903 3905
addS 17 0
law 3907
subst 3896 3898 183 3906 3908
refl 3889
law 3910
subst 3895 3889 183 3909 3911
subst 3888 3889 3874 3893 3912
+ 183 885
refl 3914
law 3915
subst 3887 183 3874 3913 3916
subst 3803 3875 3805 3886 3917
subst 3803 3805 3752 3873 3918
subst 3797 183 714 3801 3919
subst 3793 2237 3752 3920 2411
mp 3604 3755 3921
s 3532
= 359 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 413
all 3928
all 3929
all 3930
* 918 885
+ 142 885
* 127 3933
+ 3932 3934
s 3935
+ 3936 1
s 3547
* 3938 5
s 3939
= 3937 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 3935
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3931 3954
imp 3955 89
imp 3956 89
imp 356 3957
imp 3958 89
imp 3959 89
imp 339 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3577 3969
= 2515 1499
imp 3971 89
all 3972
imp 3973 89
+ 1504 885
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 1497 3983
imp 3984 89
imp 3985 89
imp 356 3986
imp 3987 89
imp 3988 89
imp 339 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
* 2189 288
+ 3998 1909
s 3999
+ 4000 1
= 4001 3619
imp 4002 89
all 4003
imp 4004 89
+ 3624 3999
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 3614 4014
imp 4015 89
imp 4016 89
imp 356 4017
imp 4018 89
imp 4019 89
imp 339 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
s 3606
= 359 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 413
all 4034
all 4035
all 4036
* 2189 127
+ 288 127
* 142 4039
+ 4038 4040
s 4041
+ 4042 1
s 3617
* 4044 5
s 4045
= 4043 4046
imp 4047 89
all 4048
imp 4049 89
* 1 4046
+ 4051 4041
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4050 4057
imp 4058 89
imp 4059 89
imp 4037 4060
imp 4061 89
imp 4062 89
imp 356 4063
imp 4064 89
imp 4065 89
imp 339 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4028 4075
imp 4076 89
imp 1442 4077
imp 1626 4078
= 757 2199
imp 4080 89
all 4081
imp 4082 89
+ 2204 142
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4083 4089
imp 4090 89
imp 4091 89
imp 2197 4092
imp 4093 89
imp 4094 89
imp 356 4095
imp 4096 89
imp 4097 89
imp 339 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
= 359 2516
imp 4107 89
all 4108
imp 4109 89
imp 4110 413
all 4111
all 4112
all 4113
* 1324 5
s 4115
= 860 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 127
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4114 4130
imp 4131 89
imp 4132 89
imp 356 4133
imp 4134 89
imp 4135 89
imp 339 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
* 1702 142
* 288 127
+ 4145 4146
s 4147
+ 4148 1
= 4149 3692
imp 4150 89
all 4151
imp 4152 89
+ 3697 4147
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 3687 4162
imp 4163 89
imp 4164 89
imp 356 4165
imp 4166 89
imp 4167 89
imp 339 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
s 3679
= 359 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 413
all 4182
all 4183
all 4184
* 1702 127
* 288 1564
+ 4186 4187
s 4188
+ 4189 1
s 3690
* 4191 5
s 4192
= 4190 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 4188
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
imp 4185 4207
imp 4208 89
imp 4209 89
imp 356 4210
imp 4211 89
imp 4212 89
imp 339 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4176 4222
imp 4223 89
imp 4144 4224
imp 4106 4225
all 4226
+ 2919 885
s 4228
= 359 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 413
all 4234
all 4235
all 4236
* 2425 142
+ 4238 1714
s 4239
+ 4240 1
+ 2547 288
s 4242
s 4243
* 4244 5
s 4245
= 4241 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 4239
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
imp 4259 89
imp 4237 4260
imp 4261 89
imp 4262 89
imp 356 4263
imp 4264 89
imp 4265 89
imp 339 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
s 4229
= 359 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 413
all 4280
all 4281
all 4282
* 2425 127
+ 4284 1761
s 4285
+ 4286 1
s 4244
* 4288 5
s 4289
= 4287 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 4285
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
imp 4283 4304
imp 4305 89
imp 4306 89
imp 356 4307
imp 4308 89
imp 4309 89
imp 339 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4274 4319
imp 4320 89
imp 1554 4321
imp 1485 4322
all 4323
all 4324
= 359 3041
imp 4326 89
all 4327
imp 4328 89
imp 4329 413
all 4330
all 4331
all 4332
s 2677
* 4334 5
s 4335
= 860 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 127
= 17 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
imp 4349 89
imp 4333 4350
imp 4351 89
imp 4352 89
imp 356 4353
imp 4354 89
imp 4355 89
imp 339 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
+ 3032 885
s 4365
= 359 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 413
all 4371
all 4372
all 4373
* 2426 142
+ 4375 1714
s 4376
+ 4377 1
+ 2667 288
s 4379
s 4380
* 4381 5
s 4382
= 4378 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 4376
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4374 4397
imp 4398 89
imp 4399 89
imp 356 4400
imp 4401 89
imp 4402 89
imp 339 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
s 4366
= 359 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 413
all 4417
all 4418
all 4419
* 2426 127
+ 4421 1761
s 4422
+ 4423 1
s 4381
* 4425 5
s 4426
= 4424 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 4422
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4420 4441
imp 4442 89
imp 4443 89
imp 356 4444
imp 4445 89
imp 4446 89
imp 339 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4411 4456
imp 4457 89
imp 1554 4458
imp 1485 4459
all 4460
all 4461
all 4462
imp 4364 4463
imp 2707 4464
= 757 2809
imp 4466 89
all 4467
imp 4468 89
+ 2814 142
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 89
imp 2805 4478
imp 4479 89
imp 4480 89
imp 356 4481
imp 4482 89
imp 4483 89
imp 339 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
s 2797
= 359 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 413
all 4498
all 4499
all 4500
s 2807
* 4502 5
s 4503
= 860 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 127
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4501 4518
imp 4519 89
imp 4520 89
imp 356 4521
imp 4522 89
imp 4523 89
imp 339 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
v n19
+ 4533 885
s 4534
= 359 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 413
all 4540
all 4541
all 4542
+ 2797 288
s 4544
s 4545
* 4546 5
s 4547
= 1717 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 1715
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4543 4562
imp 4563 89
imp 4564 89
imp 356 4565
imp 4566 89
imp 4567 89
imp 339 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
s 4535
= 359 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 413
all 4582
all 4583
all 4584
s 4546
* 4586 5
s 4587
= 1764 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 1762
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4585 4602
imp 4603 89
imp 4604 89
imp 356 4605
imp 4606 89
imp 4607 89
imp 339 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4576 4617
imp 4618 89
imp 1554 4619
imp 1485 4620
all 4621
all 4622
all 4623
imp 4532 4624
imp 4492 4625
all 4626
spec 1807 885 2411
spec 4627 707 4628
spec 4465 1 4629
mp 2587 4630 2411
mp 3317 4631 2411
spec 4325 17 4632
spec 4227 5 4633
spec 4079 288 4634
mp 1485 4635 2411
= 2556 3765
imp 4637 89
all 4638
imp 4639 89
+ 3770 918
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 3763 4649
imp 4650 89
imp 4651 89
imp 356 4652
imp 4653 89
imp 4654 89
imp 339 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
subst 4663 714 183 2411 2411
mp 3997 4636 4664
mp 3577 2411 2411
intro 4666
intro 4667
mp 3970 4665 4668
intro 4669
dne 4670
mp 3577 3922 4671
refl 142
law 4673
subst 3530 142 3529 4672 4674
= 3512 1
* 5 707
+ 3528 4677
+ 3529 3521
+ 3386 4677
+ 4680 3525
= 1 4681
= 4681 1
+ 4678 0
add0 4678
law 4685
+ 4678 3521
* 17 714
+ 4677 4688
+ 4689 3525
+ 4689 1
= 4690 4691
mul0 707
law 4693
refl 4687
law 4695
subst 4692 3521 0 4694 4696
= 4681 3526
= 4680 1
+ 4677 3528
+ 4688 1
+ 1 4688
= 4701 4702
spec 15 4677 2411
spec 4703 3528 4704
+ 1 4677
= 4680 4706
* 1 714
= 3513 4708
spec 66 707 2411
spec 4709 5 4710
refl 3529
law 4712
subst 4707 3381 4677 4711 4713
subst 4699 4700 4678 4705 4714
refl 4679
law 4716
subst 4698 3529 4678 4715 4717
subst 4683 4687 4684 4697 4718
subst 4683 4684 4678 4686 4719
subst 4682 4679 4678 4720 4717
+ 3528 3381
+ 4677 3386
+ 4677 1
= 4723 4724
refl 4722
law 4726
subst 4725 3381 4677 4711 4727
+ 1 3386
= 3512 4729
* 707 1
* 1 707
= 4731 4732
spec 66 288 2411
spec 4733 1 4734
refl 3520
law 4736
subst 4730 1174 3528 4735 4737
subst 4676 4722 4678 4728 4738
subst 4676 4678 4679 4721 4739
subst 3527 3529 142 4675 4740
mp 3523 3524 4741
intro 4742
mp 3518 3519 4743
intro 4744
mp 3409 3511 4745
imp 3390 292
imp 2328 4747
all 4748
imp 4749 89
imp 3385 4750
imp 4751 89
imp 4752 89
imp 3324 4753
imp 4754 89
imp 3425 275
imp 2361 4756
all 4757
imp 4758 89
imp 3390 4759
imp 4760 89
imp 4761 89
imp 2328 4762
imp 4763 89
imp 4764 3433
imp 2912 3468
all 4766
spec 1135 707 2411
spec 4767 1174 4768
spec 4765 127 4769
imp 2290 292
imp 2328 4771
all 4772
imp 4773 89
imp 2303 4774
imp 4775 89
imp 4776 89
imp 3324 4777
imp 4778 89
imp 2328 2063
all 4780
imp 2361 2086
all 4782
imp 2379 4764
imp 4783 4784
imp 2390 2086
all 4786
imp 2390 3342
all 4788
imp 4789 89
imp 2328 4790
imp 4791 89
imp 4792 89
imp 2361 4793
imp 4794 89
* 885 17
= 59 4796
imp 4797 89
all 4798
imp 4799 89
* 918 127
= 59 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 275
imp 2390 4806
all 4807
imp 4808 89
imp 4800 4809
imp 4810 89
imp 4811 89
imp 2361 4812
imp 4813 89
imp 4795 4814
imp 4787 4815
all 4816
imp 3486 2086
all 4818
imp 3486 310
all 4820
imp 4821 89
imp 300 4822
imp 4823 89
imp 4824 89
imp 2390 4825
imp 4826 89
imp 3486 2115
all 4828
imp 4829 89
imp 2092 4830
imp 4831 89
imp 4832 89
imp 2390 4833
imp 4834 89
imp 4827 4835
imp 4819 4836
all 4837
all 4838
spec 2128 707 2411
spec 4839 288 4840
spec 4817 1 4841
spec 4785 127 4842
imp 2361 2063
all 4844
imp 4364 4845
imp 2707 4846
imp 4532 2065
imp 4492 4848
all 4849
spec 2148 885 2411
spec 4850 707 4851
spec 4847 1 4852
mp 2587 4853 2411
mp 3317 4854 2411
mp 4781 4843 4855
mp 4779 4856 2411
mp 4755 4770 4857
mp 3398 4746 4858
mp 3341 3380 4859
mp 3332 2411 4860
intro 4861
gen 4862
mp 3319 3320 4863
intro 4864
dne 4865
mp 3278 2411 4866
intro 4867
gen 4868
mp 1113 3266 4869
intro 4870
dne 4871
mp 3265 2411 4872
intro 4873
gen 4874
mp 3251 3253 4875
intro 4876
dne 4877
mp 2276 2411 4878
intro 4879
imp 296 2291
all 4881
imp 4882 89
imp 292 4883
imp 4884 89
imp 4885 89
imp 300 4886
imp 4887 89
imp 2027 310
all 4889
imp 4890 89
imp 300 4891
imp 4892 89
imp 4893 89
imp 292 4894
imp 4895 89
imp 4888 4896
imp 2276 1258
all 4898
spec 1135 5 2411
spec 4899 127 4900
spec 4897 1 4901
+ 288 3381
+ 142 4731
= 4903 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 292 2291
all 4912
imp 4913 89
imp 292 4914
imp 4915 89
imp 4916 89
imp 296 4917
imp 4918 89
imp 4919 4888
imp 4911 4920
* 714 5
+ 707 4922
+ 127 3513
= 4923 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 2027 2338
all 4932
imp 4933 89
imp 2027 4934
imp 4935 89
imp 4936 89
imp 292 4937
imp 4938 89
imp 300 2338
all 4940
imp 4941 89
imp 2027 4942
imp 4943 89
imp 4944 89
imp 275 4945
imp 4946 89
imp 4939 4947
imp 4931 4948
all 4949
+ 142 3399
+ 127 3401
= 4951 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 296 2371
all 4960
imp 4961 89
imp 2290 4962
imp 4963 89
imp 4964 89
imp 300 4965
imp 4966 89
imp 4967 3375
imp 4959 4968
all 4969
all 4970
spec 1263 127 2411
spec 4971 17 4972
spec 4950 5 4973
spec 4921 1 4974
* 142 51
+ 127 4976
= 4977 1208
imp 4978 89
all 4979
imp 4980 89
spec 1180 51 2411
* 127 51
+ 17 4983
* 127 0
+ 5 4985
= 4984 4986
spec 4979 0 2411
+ 1 4976
* 142 0
+ 17 4990
= 4989 4991
= 1599 326
imp 4993 89
all 4994
imp 4995 89
+ 331 288
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 417 5005
imp 5006 89
imp 5007 89
imp 356 5008
imp 5009 89
imp 5010 89
imp 339 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
spec 1292 17 2411
= 2158 3765
imp 5021 89
all 5022
imp 5023 89
+ 3770 707
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 3763 5033
imp 5034 89
imp 5035 89
imp 356 5036
imp 5037 89
imp 5038 89
imp 339 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
subst 5047 142 0 2411 2411
mp 5019 5020 5048
refl 17
law 5050
subst 1834 17 0 5049 5051
+ 0 4976
+ 1 4990
= 5053 5054
= 757 2160
imp 5056 89
all 5057
imp 5058 89
+ 2165 142
= 17 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5059 5065
imp 5066 89
imp 5067 89
imp 2157 5068
imp 5069 89
imp 5070 89
imp 356 5071
imp 5072 89
imp 5073 89
imp 339 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
= 1599 2478
imp 5083 89
all 5084
imp 5085 89
+ 2483 288
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 5094 89
imp 2476 5095
imp 5096 89
imp 5097 89
imp 356 5098
imp 5099 89
imp 5100 89
imp 339 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
= 860 2478
imp 5110 89
all 5111
imp 5112 89
+ 2483 127
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 2476 5122
imp 5123 89
imp 5124 89
imp 356 5125
imp 5126 89
imp 5127 89
imp 339 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 1925
imp 5109 5137
= 757 2518
imp 5139 89
all 5140
imp 5141 89
+ 2523 142
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 2514 5151
imp 5152 89
imp 5153 89
imp 356 5154
imp 5155 89
imp 5156 89
imp 339 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 860 2518
imp 5166 89
all 5167
imp 5168 89
+ 2523 127
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5169 5175
imp 5176 89
imp 5177 89
imp 2514 5178
imp 5179 89
imp 5180 89
imp 356 5181
imp 5182 89
imp 5183 89
imp 339 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 119
imp 5165 5193
all 5194
spec 1489 288 2411
spec 5195 5 5196
spec 5138 127 5197
= 1599 3765
imp 5199 89
all 5200
imp 5201 89
+ 3770 288
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 3763 5211
imp 5212 89
imp 5213 89
imp 356 5214
imp 5215 89
imp 5216 89
imp 339 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
+ 142 288
+ 1 707
= 5227 707
subst 3530 142 0 2411 4674
spec 3 288 2411
subst 5228 0 142 5229 5230
subst 5225 5226 288 5231 2411
mp 5082 5198 5232
mp 2188 5233 2411
refl 5
law 5235
subst 1854 5 127 5234 5236
= 5053 1
+ 127 4985
+ 142 4990
= 1 5240
= 5240 1
add0 127
law 5243
= 5240 143
mul0 127
law 5246
refl 5239
law 5248
subst 5245 4985 0 5247 5249
subst 5242 3899 127 5244 5250
subst 5241 5239 127 5251 5249
+ 0 127
spec 3 127 2411
= 5053 2
spec 53 127 2411
+ 0 4983
refl 5257
law 5258
subst 5255 4983 127 5256 5259
subst 5238 5253 127 5254 5260
subst 5238 127 5239 5252 5261
subst 5055 127 5 5237 5262
subst 4992 0 17 5052 5263
mp 4987 4988 5264
intro 5265
mp 4981 4982 5266
intro 5267
mp 1182 4975 5268
imp 2027 1242
all 5270
imp 5271 89
imp 296 5272
imp 5273 89
imp 5274 89
imp 292 5275
imp 5276 89
imp 5277 4919
imp 2424 4947
all 5279
spec 1135 127 2411
spec 5280 17 5281
spec 5278 1 5282
mp 318 5283 2411
mp 1250 5269 5284
mp 1258 4902 5285
mp 2276 2411 5286
intro 5287
mp 3248 4880 5288
intro 5289
dne 5290
intro 5291
intro 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
gen 5299
gen 5300
mp 2286 3246 5301
intro 5302
= 860 1047
imp 5304 89
all 5305
imp 5306 89
+ 1052 127
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 5315 89
imp 1040 5316
imp 5317 89
imp 5318 89
imp 356 5319
imp 5320 89
imp 5321 89
imp 339 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 2065
imp 1527 5331
all 5332
all 5333
imp 2148 5334
all 5335
= 757 326
imp 5337 89
all 5338
imp 5339 89
+ 331 142
= 17 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 89
imp 417 5349
imp 5350 89
imp 5351 89
imp 356 5352
imp 5353 89
imp 5354 89
imp 339 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 1320 2065
imp 5363 5364
all 5365
all 5366
ind 2148
= 1 5
spec 1322 1 2411
mp 1320 5370 2411
refl 1
law 5372
subst 5369 1 51 5371 5373
spec 2130 1 2411
mp 2073 5375 2411
intro 5376
intro 5377
gen 5378
subst 2103 51 1 5374 5379
intro 5380
intro 5381
gen 5382
gen 5383
mp 5367 5368 5384
= 860 1374
imp 5386 89
all 5387
imp 5388 89
+ 1379 127
= 17 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 5397 89
imp 1371 5398
imp 5399 89
imp 5400 89
imp 356 5401
imp 5402 89
imp 5403 89
imp 339 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
spec 1114 17 2411
imp 296 2086
all 5416
imp 2103 2139
spec 2133 5 2411
spec 5418 17 5419
imp 292 1321
imp 300 5421
all 5422
imp 275 5421
all 5424
imp 5423 5425
imp 1191 5426
+ 127 3381
+ 17 4731
= 5428 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 2027 1321
imp 300 5437
all 5438
imp 275 5437
all 5440
imp 5439 5441
imp 5436 5442
all 5443
spec 2143 17 2411
spec 5444 1 5445
spec 5427 5 5446
+ 5 4983
+ 17 526
= 5448 5449
imp 5450 89
all 5451
imp 5452 89
spec 1222 51 2411
* 17 51
+ 1 5455
* 17 0
+ 5 5457
= 5456 5458
spec 5451 0 2411
= 5448 1
+ 5 127
= 5462 1
+ 17 4985
= 1 5464
= 5464 1
+ 5 0
add0 5
law 5468
= 5464 25
mul0 17
law 5471
refl 5458
law 5473
subst 5470 5457 0 5472 5474
subst 5466 5467 5 5469 5475
subst 5465 5458 5 5476 5474
= 757 1665
imp 5478 89
all 5479
imp 5480 89
+ 1670 142
= 17 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
imp 5489 89
imp 1662 5490
imp 5491 89
imp 5492 89
imp 356 5493
imp 5494 89
imp 5495 89
imp 339 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 1599 1414
imp 5505 89
all 5506
imp 5507 89
+ 1419 288
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 89
imp 1411 5517
imp 5518 89
imp 5519 89
imp 356 5520
imp 5521 89
imp 5522 89
imp 339 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
= 2158 4116
imp 5532 89
all 5533
imp 5534 89
+ 4121 707
= 17 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5535 5541
imp 5542 89
imp 5543 89
imp 4114 5544
imp 5545 89
imp 5546 89
imp 356 5547
imp 5548 89
imp 5549 89
imp 339 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
s 2516
= 359 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 413
all 5564
all 5565
all 5566
s 1324
* 5568 5
s 5569
= 860 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 127
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 5567 5584
imp 5585 89
imp 5586 89
imp 356 5587
imp 5588 89
imp 5589 89
imp 339 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 1 5462
imp 5598 5599
imp 5558 5600
imp 4106 5601
= 1599 2160
imp 5603 89
all 5604
imp 5605 89
+ 2165 288
= 17 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 89
imp 2157 5615
imp 5616 89
imp 5617 89
imp 356 5618
imp 5619 89
imp 5620 89
imp 339 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 359 2557
imp 5630 89
all 5631
imp 5632 89
imp 5633 413
all 5634
all 5635
all 5636
* 1032 5
s 5638
= 757 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 142
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
imp 5652 89
imp 5637 5653
imp 5654 89
imp 5655 89
imp 356 5656
imp 5657 89
imp 5658 89
imp 339 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
= 359 3287
imp 5668 89
all 5669
imp 5670 89
imp 5671 413
all 5672
all 5673
all 5674
s 1032
* 5676 5
s 5677
= 860 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 127
= 17 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
imp 5691 89
imp 5675 5692
imp 5693 89
imp 5694 89
imp 356 5695
imp 5696 89
imp 5697 89
imp 339 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 1694
imp 5667 5707
imp 5629 5708
all 5709
= 359 2677
imp 5711 89
all 5712
imp 5713 89
imp 5714 413
all 5715
all 5716
all 5717
* 1654 5
s 5719
= 757 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 142
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5718 5734
imp 5735 89
imp 5736 89
imp 356 5737
imp 5738 89
imp 5739 89
imp 339 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
= 359 4334
imp 5749 89
all 5750
imp 5751 89
imp 5752 413
all 5753
all 5754
all 5755
s 1654
* 5757 5
s 5758
= 860 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 127
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
imp 5772 89
imp 5756 5773
imp 5774 89
imp 5775 89
imp 356 5776
imp 5777 89
imp 5778 89
imp 339 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 1694
imp 5748 5788
imp 5109 5789
all 5790
all 5791
spec 1700 127 2411
spec 5792 1 5793
spec 5710 17 5794
spec 5602 5 5795
mp 5412 5796 2411
mp 5531 5797 2411
mp 5504 5798 2411
subst 1854 5 42 5799 5236
subst 5463 5 5458 5477 5800
= 5448 8
spec 53 17 2411
refl 5456
law 5804
subst 5802 5455 17 5803 5805
subst 5461 42 5458 5801 5806
mp 5459 5460 5807
intro 5808
mp 5453 5454 5809
intro 5810
mp 1224 5447 5811
imp 4144 2065
imp 4106 5813
= 860 5639
imp 5815 89
all 5816
imp 5817 89
+ 5644 127
= 17 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 5826 89
imp 5637 5827
imp 5828 89
imp 5829 89
imp 356 5830
imp 5831 89
imp 5832 89
imp 339 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 2065
imp 5082 5842
all 5843
spec 5844 1 2411
spec 5814 17 5845
mp 5412 5846 2411
mp 5531 5847 2411
mp 2139 5812 5848
mp 2137 5420 5849
mp 5417 2411 5850
intro 5851
gen 5852
mp 5414 5415 5853
intro 5854
dne 5855
intro 5856
intro 5857
gen 5858
gen 5859
intro 5860
gen 5861
mp 5336 5385 5862
mp 2149 5303 5863
intro 5864
imp 296 5421
spec 5866 1 2411
+ 142 69
+ 0 70
= 5868 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
spec 1170 1 2411
spec 1169 17 5877
+ 127 69
= 5879 5869
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
+ 127 70
= 5868 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
+ 288 163
= 5895 1950
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
+ 142 163
= 5903 5449
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
= 5895 5449
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5910 5917
imp 5902 5918
+ 707 1205
= 5920 1217
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
= 5920 1208
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 1215 5934
imp 5927 5935
all 5936
spec 1203 1 2411
spec 1202 17 5938
spec 5937 5 5939
spec 5919 0 5940
+ 142 70
= 5879 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5910 1957
spec 1227 1 2411
spec 1226 5 5951
spec 5950 17 5952
+ 142 1174
= 1183 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
+ 142 3381
= 5962 5429
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 5910
imp 3257 5970
+ 127 4922
+ 17 3513
= 5972 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 1215
imp 3270 5981
all 5982
spec 1237 1 2411
spec 1236 127 5984
spec 5983 5 5985
spec 5971 17 5986
mp 296 5987 2411
= 4903 5429
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
+ 17 3381
+ 288 4731
= 5996 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5995 6004
+ 17 4922
= 6006 4924
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5980 6013
all 6014
spec 1227 127 2411
spec 6015 17 6016
spec 6005 5 6017
mp 1182 6018 2411
mp 5961 5988 6019
mp 5949 5953 6020
mp 5894 5941 6021
spec 1240 1 2411
spec 1239 5 6023
mp 275 6024 2411
mp 5886 6022 6025
mp 5876 5878 6026
mp 300 5867 6027
mp 296 6028 2411
intro 6029
intro 6030
gen 6031
intro 6032
intro 6033
gen 6034
gen 6035
gen 6036
mp 2144 5865 6037
intro 6038
spec 5416 1 2411
mp 300 6040 2411
mp 275 6041 2411
intro 6042
intro 6043
gen 6044
intro 6045
gen 6046
gen 6047
mp 2134 6039 6048
intro 6049
spec 278 1 2411
spec 277 51 6051
mp 2073 6052 2411
spec 97 1 2411
mp 97 6053 6054
intro 6055
gen 6056
mp 2131 6050 6057
intro 6058
mp 296 2411 2411
intro 6060
intro 6061
mp 317 2411 6062
intro 6063
dne 6064
mp 296 2411 6065
= 70 1205
imp 6067 89
all 6068
imp 6069 89
imp 283 6070
spec 537 1 2411
spec 536 17 6072
spec 6071 5 6073
mp 315 2411 2411
intro 6075
intro 6076
mp 317 2411 6077
intro 6078
dne 6079
mp 300 2411 2411
intro 6081
intro 6082
mp 314 6080 6083
intro 6084
dne 6085
mp 300 6074 6086
mp 2092 2411 6087
imp 292 300
imp 2027 6089
all 6090
imp 6091 89
imp 283 6092
imp 6093 89
imp 6094 89
imp 3257 6095
mp 6094 2411 2411
intro 6097
intro 6098
mp 6096 2411 6099
intro 6100
dne 6101
mp 6091 2411 2411
intro 6103
intro 6104
mp 6093 6102 6105
intro 6106
dne 6107
spec 6090 1 6108
mp 292 6109 2411
imp 2114 296
imp 296 2114
imp 6112 89
imp 6111 6113
* 288 142
= 59 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 292
imp 292 6119
imp 6121 89
imp 6120 6122
imp 6123 89
imp 5425 6124
* 707 17
= 59 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 2027
imp 2027 6130
imp 6132 89
imp 6131 6133
imp 6134 89
imp 2088 6135
all 6136
spec 2100 127 2411
spec 6137 17 6138
spec 6125 1 6139
imp 2027 2135
all 6141
= 70 707
imp 6143 89
all 6144
imp 6145 89
imp 2290 2063
all 6147
imp 6148 2065
imp 6146 6149
spec 2107 1 2411
spec 2106 142 6151
spec 6150 17 6152
mp 292 6153 2411
mp 6142 6154 2411
mp 2139 6140 6155
mp 6111 2411 2411
intro 6157
intro 6158
mp 6114 6156 6159
intro 6160
dne 6161
mp 2114 6162 2411
mp 296 6110 6163
intro 6164
intro 6165
gen 6166
mp 2117 6088 6167
intro 6168
mp 2120 6066 6169
intro 6170
intro 6171
intro 6172
gen 6173
gen 6174
gen 6175
gen 6176
mp 2129 6059 6177
intro 6178
= 1174 5
imp 6180 89
all 6181
imp 6182 89
imp 6183 261
imp 3257 6184
spec 1999 1 2411
spec 1998 127 6186
spec 6185 17 6187
mp 296 6188 2411
mp 1232 6189 2411
mp 300 6040 6190
mp 275 6191 2411
intro 6192
intro 6193
gen 6194
intro 6195
intro 6196
gen 6197
gen 6198
gen 6199
mp 2108 6179 6200
intro 6201
= 59 163
imp 6203 89
all 6204
imp 6205 89
imp 300 2073
imp 275 6207
all 6208
imp 6209 89
imp 2069 6210
imp 6211 89
imp 6212 89
imp 97 6213
imp 6214 89
= 55 127
imp 6216 89
all 6217
imp 6218 89
imp 296 2073
imp 300 6220
all 6221
imp 6222 89
imp 6219 6223
imp 6224 89
imp 6225 89
imp 2069 6226
imp 6227 89
= 59 161
imp 6229 89
all 6230
imp 6231 89
= 59 4976
imp 6233 89
all 6234
imp 6235 89
imp 2114 6236
imp 6232 6237
imp 6228 6238
= 55 142
imp 6240 89
all 6241
imp 6242 89
imp 292 2073
imp 296 6244
all 6245
imp 6246 89
imp 6243 6247
imp 6248 89
imp 6249 89
imp 6219 6250
imp 6251 89
= 59 5455
imp 6253 89
all 6254
imp 6255 89
imp 2046 6256
imp 2051 6257
imp 6252 6258
all 6259
imp 2027 296
imp 292 6261
all 6262
imp 6263 89
imp 2019 6264
imp 6265 89
imp 6266 89
imp 2023 6267
imp 6268 89
imp 2041 2051
imp 2046 6270
imp 6269 6271
all 6272
all 6273
spec 2058 1 2411
spec 2057 5 6275
spec 6274 51 6276
spec 6260 17 6277
spec 6239 1 6278
spec 2084 1 2411
spec 2083 5 6280
mp 2088 6281 2411
mp 6215 6279 6282
* 1 17
= 6284 70
spec 6204 17 2411
= 1 163
* 1 127
= 526 6288
spec 66 17 2411
spec 6289 1 6290
refl 70
law 6292
subst 6287 70 6284 6291 6293
mp 6285 6286 6294
intro 6295
mp 6206 6283 6296
mp 2092 6297 2411
subst 261 5455 17 5803 6298
intro 6299
mp 2093 2411 6300
mp 300 6074 2411
intro 6302
mp 2094 6301 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
mp 2101 6202 6309
intro 6310
spec 97 5 2411
mp 2069 2411 6312
mp 97 2411 6054
spec 2061 1 2411
spec 2060 51 6315
mp 1321 6316 6042
intro 6317
intro 6318
gen 6319
mp 2076 6314 6320
intro 6321
mp 2079 6313 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 2085 6311 6327
intro 6328
spec 92 5 2411
subst 1149 5 1 2411 6330
intro 6331
gen 6332
gen 6333
mp 2062 6329 6334
intro 6335
imp 1853 89
* 127 707
= 59 6338
imp 6339 89
all 6340
imp 6341 89
* 127 288
= 59 6343
imp 6344 89
all 6345
imp 6346 89
* 142 714
= 59 6348
imp 6349 89
all 6350
imp 6351 89
* 142 707
= 59 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 275
imp 6352 6358
all 6359
imp 6360 89
imp 6347 6361
imp 6362 89
imp 6363 89
imp 6342 6364
imp 6365 89
imp 6366 89
all 6367
* 288 885
= 59 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 1116
all 6374
imp 6375 89
imp 275 6376
imp 6377 89
imp 6378 89
imp 6352 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
* 5 127
* 5 142
spec 1994 6386 2411
spec 6384 6385 6387
* 127 142
= 70 6389
imp 6390 89
all 6391
imp 6392 89
= 526 6343
imp 6394 89
all 6395
imp 6396 89
= 526 6338
imp 6398 89
all 6399
imp 6400 89
mp 6363 2411 2411
intro 6402
intro 6403
mp 6365 2411 6404
intro 6405
dne 6406
mp 6360 2411 2411
intro 6408
intro 6409
mp 6362 6407 6410
intro 6411
dne 6412
spec 6359 17 6413
= 2037 2037
spec 6399 288 2411
refl 2037
law 6417
mp 6415 6416 6418
intro 6419
mp 6401 6414 6420
= 2042 2042
spec 6395 142 2411
refl 2042
law 6424
mp 6422 6423 6425
intro 6426
mp 6397 6421 6427
* 142 288
= 526 6429
imp 6430 89
all 6431
imp 6432 89
= 70 6429
imp 6434 89
all 6435
imp 6436 89
= 1207 5
imp 6438 89
all 6439
imp 6440 89
imp 1149 6441
imp 1232 6442
= 1174 17
imp 6444 89
all 6445
imp 6446 89
imp 261 6183
imp 6447 6448
all 6449
spec 1999 17 2411
spec 6450 5 6451
spec 6443 6389 6452
= 526 6353
imp 6454 89
all 6455
imp 6456 89
= 526 6348
imp 6458 89
all 6459
imp 6460 89
* 288 714
= 59 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 300
imp 6373 6467
= 70 6353
imp 6469 89
all 6470
imp 6471 89
all 6468
imp 6473 89
imp 6472 6474
= 70 6348
imp 6476 89
all 6477
imp 6478 89
imp 6475 89
imp 6480 89
imp 6479 6481
mp 6480 2411 2411
intro 6483
intro 6484
mp 6482 2411 6485
intro 6486
dne 6487
mp 6473 2411 2411
intro 6489
intro 6490
mp 6475 6488 6491
intro 6492
dne 6493
spec 6468 17 6494
mp 6461 6495 2411
mp 6457 6496 2411
mp 530 6453 6497
* 288 707
= 59 6499
imp 6500 89
all 6501
imp 6502 89
* 288 17
* 6504 1
= 6505 1172
imp 6506 89
all 6507
imp 6508 89
imp 261 6509
* 6126 1
= 6511 3381
imp 6512 89
all 6513
imp 6514 89
imp 261 6515
all 6516
spec 2008 127 2411
spec 6517 1 6518
spec 6510 142 6519
mp 2334 2411 2411
intro 6521
intro 6522
mp 2336 2411 6523
intro 6524
dne 6525
mp 2331 2411 2411
intro 6527
intro 6528
mp 2333 6526 6529
intro 6530
dne 6531
spec 2330 1 6532
* 1205 1
= 6534 6348
imp 6535 89
all 6536
imp 6537 89
imp 1962 89
imp 6509 261
imp 3248 6540
= 288 0
imp 6542 89
imp 6515 261
imp 6543 6544
all 6545
spec 2014 127 2411
spec 6546 1 6547
spec 6541 707 6548
mp 6539 6549 2411
= 1 1205
refl 526
law 6552
subst 6551 526 5 2411 6553
mp 6479 2411 2411
intro 6555
intro 6556
mp 6482 2411 6557
intro 6558
dne 6559
subst 6373 5 526 6554 6560
mp 6538 6550 6561
mp 2290 6533 6562
= 6534 6353
imp 6564 89
all 6565
imp 6566 89
spec 6541 288 6548
mp 6539 6568 2411
mp 6472 2411 2411
intro 6570
intro 6571
mp 6475 6488 6572
intro 6573
dne 6574
subst 6466 5 526 6554 6575
mp 6567 6569 6576
mp 2027 6563 6577
mp 292 6520 6578
subst 6503 526 5 2411 6579
mp 6437 6498 6580
mp 6433 2411 6581
intro 6582
gen 6583
mp 1148 6428 6584
intro 6585
dne 6586
mp 6393 2411 6587
intro 6588
gen 6589
mp 6368 6388 6590
intro 6591
dne 6592
mp 2051 2411 6593
intro 6594
* 5 17
= 1 2047
= 6288 0
subst 1854 5 0 2411 5236
spec 49 17 2411
subst 6598 0 5 6599 6600
refl 6596
law 6602
subst 6597 6596 0 6601 6603
spec 102 1 2411
subst 261 0 6596 6604 6605
mp 2051 2411 6606
intro 6607
mp 6337 6595 6608
intro 6609
dne 6610
intro 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
gen 6618
mp 2059 6336 6619
intro 6620
spec 528 1 2411
= 142 208
imp 6623 89
all 6624
spec 213 127 2411
mp 6539 6626 2411
= 163 17
* 163 208
= 6629 235
* 161 208
* 127 208
= 6631 6632
= 161 127
imp 6633 6634
* 4146 208
= 6636 236
= 4146 5
imp 6637 6638
all 6639
spec 244 163 2411
spec 6640 17 6641
spec 6635 1 6642
* 161 1
= 6644 526
* 161 288
= 6646 1
* 1909 5
* 6115 17
= 6649 1
= 1174 3528
spec 66 142 2411
spec 6651 17 6652
subst 6650 161 2042 6653 2411
* 5 6389
= 1 6649
* 6389 5
* 6429 17
= 6658 1
* 127 6386
* 142 2037
= 6661 1
* 6385 142
* 2042 1
* 17 1207
= 6664 6665
* 163 1
* 127 59
= 6667 6668
all 6669
spec 86 5 2411
spec 6670 127 6671
spec 6666 142 6672
* 163 142
= 6646 3528
* 1 142
= 1207 6676
spec 66 127 2411
spec 6677 5 6678
refl 6674
law 6680
subst 6675 163 6385 6679 6681
= 1 6646
* 142 70
= 6644 6684
* 1172 1
* 288 59
= 6686 6687
all 6688
spec 86 127 2411
spec 6689 5 6690
spec 6685 142 6691
subst 6683 6674 6660 6692 6681
subst 6662 6674 6663 6682 6693
subst 6662 6663 6655 6673 6694
* 127 1205
* 142 6504
= 6697 1207
spec 6651 5 6652
refl 6696
law 6700
subst 6698 1205 6386 6699 6701
* 6429 1
* 142 1174
= 6703 6704
spec 6689 142 6690
spec 6705 5 6706
subst 6659 6696 6660 6702 6707
subst 6659 6660 6655 6695 6708
= 6649 6284
spec 6651 127 6652
refl 6648
law 6712
subst 6710 1909 6389 6711 6713
subst 6650 6657 6655 6709 6714
subst 6656 6648 6655 6715 6713
subst 6647 6663 6655 6673 6682
subst 6647 6655 6648 6716 6717
subst 6647 6648 2042 6654 6718
subst 6645 142 208 2411 6719
mp 6630 6643 6720
mp 6628 2411 6721
intro 6722
gen 6723
mp 6625 6627 6724
intro 6725
dne 6726
mp 258 6622 6727
intro 6728
mp 530 2411 6729
intro 6730
gen 6731
mp 2004 2411 6732
intro 6733
dne 6734
intro 6735
intro 6736
gen 6737
gen 6738
gen 6739
mp 2015 6621 6740
intro 6741
* 1909 1
= 6743 161
imp 6744 89
all 6745
imp 6746 89
spec 6745 1 2411
= 6648 1
* 127 70
* 142 163
= 6751 1207
refl 6750
law 6753
subst 6752 70 5 2411 6754
* 1 2047
= 1 6751
= 6751 1
* 127 6284
* 142 6385
= 6760 1
* 1 571
* 5 1909
= 6763 59
spec 6677 17 6678
refl 6762
law 6766
subst 6764 571 2047 6765 6767
* 6288 17
* 6386 1
* 5 1207
= 6770 6771
spec 86 1 2411
spec 85 127 6773
spec 6772 17 6774
* 526 17
* 1205 127
= 6777 6288
spec 6677 1 6678
refl 6776
law 6780
subst 6778 526 6288 6779 6781
= 1 6777
* 142 59
= 6534 6784
spec 6689 1 6690
spec 6785 17 6786
subst 6783 6776 6759 6787 6781
subst 6761 6776 6769 6782 6788
subst 6761 6769 6762 6775 6789
subst 6761 6762 6756 6768 6790
subst 6752 70 6284 6291 6754
subst 6758 6759 6756 6791 6792
subst 6757 6750 6756 6793 6754
* 2047 1
= 6657 1
* 17 6288
= 6660 1
* 6284 127
* 6385 1
* 5 526
= 6800 6801
spec 85 17 6773
spec 6802 127 6803
* 70 127
= 6674 6676
refl 6805
law 6807
subst 6806 70 6284 6291 6808
= 1 6674
all 6785
spec 86 17 2411
spec 6811 1 6812
spec 6669 127 6813
subst 6810 6805 6797 6814 6808
subst 6798 6805 6799 6809 6815
subst 6798 6799 6756 6804 6816
* 17 526
= 6696 526
refl 6818
law 6820
subst 6819 526 6288 6779 6821
* 6389 1
* 127 1207
= 6823 6824
spec 6811 127 6812
spec 6825 1 6826
subst 6796 6818 6797 6822 6827
subst 6796 6797 6756 6817 6828
= 6648 64
refl 2001
law 6831
subst 6830 571 2047 6765 6832
subst 6749 6795 6756 6829 6833
subst 6749 6756 6750 6794 6834
subst 6749 6750 163 6755 6835
mp 2002 6748 6836
intro 6837
mp 6747 2411 6838
intro 6839
gen 6840
mp 260 2411 6841
intro 6842
dne 6843
intro 6844
gen 6845
gen 6846
gen 6847
mp 2009 6742 6848
intro 6849
= 1207 17
imp 6851 89
all 6852
imp 6853 89
= 1174 127
imp 6855 89
all 6856
imp 6857 89
= 6784 17
spec 6856 59 2411
* 288 69
= 6861 1
* 6504 5
= 6863 1
= 6863 64
refl 6534
law 6866
subst 6865 1205 127 2411 6867
subst 6864 526 17 2411 6868
= 1 6863
* 288 70
= 6505 6871
* 3381 1
* 707 59
= 6873 6874
all 6875
spec 86 142 2411
spec 6876 5 6877
spec 6872 1 6878
subst 6870 6534 6784 6879 6867
subst 6862 6534 17 6869 6880
mp 6859 6860 6881
intro 6882
mp 6858 2411 6883
intro 6884
gen 6885
mp 529 2411 6886
intro 6887
dne 6888
mp 6854 2411 6889
intro 6890
gen 6891
mp 529 2411 6892
intro 6893
dne 6894
intro 6895
intro 6896
gen 6897
gen 6898
gen 6899
mp 2000 6850 6900
intro 6901
= 25 17
imp 6903 89
all 6904
imp 6905 89
= 128 127
imp 6907 89
all 6908
imp 6909 89
imp 2276 89
all 6911
imp 6912 89
imp 6910 6913
= 25 142
imp 6915 89
all 6916
imp 6917 89
imp 6918 1989
all 6919
spec 1992 5 2411
spec 6920 5 6921
spec 6914 1 6922
spec 107 5 2411
mp 6906 6923 6924
gen 6925
gen 6926
mp 1995 6902 6927
intro 6928
= 25 357
imp 6930 89
all 6931
imp 6932 89
imp 6933 1989
all 6934
all 6935
imp 1992 6936
all 6937
= 25 0
imp 6939 89
all 6940
imp 6941 89
imp 6942 1989
all 6943
all 6944
ind 1992
imp 300 1809
all 6947
imp 6948 89
imp 92 6949
imp 6950 89
imp 6951 89
imp 275 6952
imp 6953 89
spec 1987 1 2411
= 70 17
imp 6956 89
all 6957
imp 6958 89
imp 300 300
imp 275 6960
all 6961
imp 6962 89
imp 6959 6963
imp 6964 89
imp 6965 89
imp 261 6966
imp 6967 89
spec 1140 5 2411
mp 6942 6969 2411
subst 1854 5 0 6970 5236
spec 1817 1 2411
subst 6968 0 5 6971 6972
mp 6954 6955 6973
intro 6974
intro 6975
gen 6976
gen 6977
mp 6945 6946 6978
imp 1833 5369
= 1836 17
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 637 6985
imp 6986 89
imp 692 6987
imp 6988 89
imp 6980 6989
imp 6990 89
imp 6991 89
all 6992
spec 1871 1 2411
spec 1870 5 6994
imp 318 89
all 6996
imp 6997 89
imp 1258 89
all 6999
= 25 288
imp 7001 89
all 7002
imp 7003 89
imp 7004 1989
= 25 707
imp 7006 89
all 7007
imp 7008 89
imp 7009 1989
all 7010
spec 7011 1 2411
spec 7005 17 7012
= 7 756
imp 7014 89
all 7015
imp 7016 89
spec 540 1 2411
spec 539 127 7018
= 128 756
imp 7020 89
all 7021
imp 7022 89
imp 830 201
imp 1968 7024
= 860 17
imp 7026 89
all 7027
imp 7028 89
= 860 5
imp 7030 89
all 7031
imp 7032 89
imp 123 7033
imp 7029 7034
all 7035
spec 140 208 2411
spec 7036 17 7037
spec 7025 357 7038
mp 6988 2411 2411
intro 7040
intro 7041
mp 6990 2411 7042
intro 7043
dne 7044
= 0 17
imp 7046 89
= 2 127
imp 7048 89
all 7049
imp 7050 89
= 0 1
imp 7052 89
imp 7053 250
imp 112 7054
spec 225 0 2411
spec 7055 17 7056
spec 112 17 2411
mp 7051 7057 7058
refl 0
law 7060
subst 206 0 17 2411 7061
mp 1833 2411 7062
intro 7063
mp 7047 7059 7064
mp 692 7045 7065
mp 637 2411 2411
intro 7067
intro 7068
mp 6986 7066 7069
intro 7070
dne 7071
mp 637 7039 7072
mp 7023 7073 2411
mp 7017 7019 7074
mp 586 7013 7075
imp 5277 89
all 7077
imp 7078 89
spec 7077 1 2411
= 17 127
imp 3247 7081
= 246 288
imp 7083 89
all 7084
imp 7085 89
+ 1174 127
= 7087 142
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 1908 7092
imp 7093 89
imp 7086 7094
imp 7095 89
imp 7082 7096
imp 7097 89
imp 4888 5277
imp 7098 7099
= 5 142
imp 6542 7101
= 246 707
imp 7103 89
all 7104
imp 7105 89
+ 4731 17
= 7107 288
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 878 7112
imp 7113 89
imp 7106 7114
imp 7115 89
imp 7102 7116
imp 7117 89
imp 4947 2299
imp 7118 7119
all 7120
= 707 0
imp 7122 1963
= 246 714
imp 7124 89
all 7125
imp 7126 89
= 184 714
imp 7128 89
all 7129
imp 7130 89
+ 3513 17
= 7132 127
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7127 7139
imp 7140 89
imp 7123 7141
imp 7142 89
imp 3375 2662
imp 7143 7144
all 7145
all 7146
spec 1985 127 2411
spec 7147 17 7148
spec 7121 5 7149
spec 7100 1 7150
mp 1980 7151 2411
mp 1258 7152 2411
mp 318 7080 7153
intro 7154
mp 7079 2411 7155
intro 7156
gen 7157
mp 7000 7076 7158
intro 7159
dne 7160
mp 6998 2411 7161
intro 7162
gen 7163
mp 6993 6995 7164
intro 7165
dne 7166
mp 1989 2411 7167
intro 7168
subst 6968 0 5 6599 6972
mp 6954 6955 7170
intro 7171
mp 1989 2411 7172
intro 7173
mp 6337 7169 7174
intro 7175
dne 7176
intro 7177
gen 7178
gen 7179
intro 7180
gen 7181
mp 6938 6979 7182
mp 1993 6929 7183
intro 7184
imp 4919 5277
imp 2027 1116
all 7187
imp 7188 89
imp 275 7189
imp 7190 89
imp 7191 89
imp 292 7192
imp 7193 89
imp 300 2291
all 7195
imp 7196 89
imp 292 7197
imp 7198 89
imp 7199 89
imp 275 7200
imp 7201 89
imp 7194 7202
all 7203
spec 1135 17 2411
spec 7204 127 7205
spec 7186 1 7206
= 5962 5997
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 4888 4919
imp 7214 7215
+ 288 4922
= 7217 4924
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 292 2338
all 7225
imp 7226 89
imp 2027 7227
imp 7228 89
imp 7229 89
imp 296 7230
imp 7231 89
imp 7232 4947
imp 7224 7233
all 7234
spec 4971 5 4972
spec 7235 17 7236
spec 7216 1 7237
imp 3247 1834
+ 1174 5
= 7240 142
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 1918 7245
imp 7246 89
imp 7086 7247
imp 7248 89
imp 7239 7249
imp 7250 89
imp 7251 6004
= 1 142
imp 1853 7253
= 1856 288
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 597 7259
imp 7260 89
imp 517 7261
imp 7262 89
imp 7254 7263
imp 7264 89
+ 707 526
= 1160 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7265 7273
all 7274
spec 1960 17 2411
spec 7275 127 7276
spec 7252 5 7277
mp 1980 7278 2411
mp 5961 7238 7279
mp 1258 7280 2411
mp 1250 7207 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 1986 7185 7288
intro 7289
imp 1833 206
+ 163 1
= 7292 142
imp 7293 89
imp 1877 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 692 7299
imp 7300 89
imp 7291 7301
imp 7302 89
imp 7303 89
all 7304
= 1819 288
imp 7306 89
imp 637 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 517 7312
imp 7313 89
imp 1895 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
spec 1903 17 2411
spec 7319 5 7320
+ 288 1207
= 1206 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
spec 7327 1 2411
+ 5 70
+ 127 5457
= 7331 7332
spec 1952 0 2411
= 1160 1
+ 163 17
= 7336 1
+ 142 4985
= 1 7338
= 7338 1
= 7338 143
refl 7332
law 7342
subst 7341 5457 0 5472 7343
subst 7340 3899 127 5244 7344
subst 7339 7332 127 7345 7343
= 5 127
imp 1833 7347
+ 526 17
= 7349 142
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 935 7354
imp 7355 89
imp 692 7356
imp 7357 89
imp 7348 7358
imp 7359 89
imp 1962 1853
= 162 288
imp 7362 89
imp 1918 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 582 7368
imp 7369 89
imp 7361 7370
imp 7371 89
imp 1962 7253
+ 1207 5
= 7374 288
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 1877 7379
imp 7380 89
imp 582 7381
imp 7382 89
imp 7373 7383
imp 7384 89
imp 7385 7293
imp 7372 7386
imp 3247 1853
= 7 707
imp 7389 89
all 7390
imp 7391 89
+ 6504 1
= 7393 707
imp 7394 89
imp 7392 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7086 7400
imp 7401 89
imp 7388 7402
imp 7403 89
imp 3247 3530
= 7240 707
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 1918 7410
imp 7411 89
imp 7086 7412
imp 7413 89
imp 7405 7414
imp 7415 89
imp 7416 1920
imp 7404 7417
all 7418
= 1878 714
imp 7420 89
imp 1877 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 692 7426
imp 7427 89
imp 1873 7428
imp 7429 89
= 1 707
imp 1833 7431
= 1836 714
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 637 7437
imp 7438 89
imp 692 7439
imp 7440 89
imp 7432 7441
imp 7442 89
= 1819 707
imp 7443 7444
imp 7430 7445
all 7446
all 7447
spec 1948 127 2411
spec 7448 17 7449
spec 7419 1 7450
spec 7387 5 7451
mp 7303 7452 2411
mp 7360 7453 2411
subst 7337 127 7332 7346 7454
+ 6284 5
= 1 7336
= 7336 42
refl 1856
law 7459
subst 7458 70 6284 6291 7460
subst 7457 1856 7456 7461 7460
+ 5 6284
= 25 42
spec 15 5 2411
spec 7464 6284 7465
= 1160 25
refl 7331
law 7468
subst 7467 70 6284 6291 7469
subst 7335 7463 7456 7466 7470
subst 7335 7456 1856 7462 7471
subst 7335 1856 7332 7455 7472
mp 7333 7334 7473
intro 7474
mp 1954 7330 7475
intro 7476
mp 7329 2411 7477
intro 7478
gen 7479
mp 7305 7321 7480
intro 7481
dne 7482
intro 7483
gen 7484
gen 7485
gen 7486
mp 1961 7290 7487
intro 7488
imp 1962 1833
+ 1909 1
= 7491 288
imp 7492 89
imp 1918 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 582 7498
imp 7499 89
imp 7490 7500
imp 7501 89
imp 7385 1882
imp 7502 7503
imp 582 7504
imp 7416 1923
imp 7404 7506
imp 7086 7507
all 7508
imp 7444 89
imp 637 7510
imp 7511 89
imp 7443 7512
imp 7430 7513
imp 692 7514
all 7515
all 7516
spec 1942 127 2411
spec 7517 17 7518
spec 7509 5 7519
spec 7505 1 7520
mp 692 7521 7065
mp 1889 7522 2411
mp 1847 7523 2411
mp 1820 2411 2411
intro 7525
intro 7526
mp 1822 7524 7527
intro 7528
dne 7529
mp 1820 2411 7530
intro 7531
= 657 1
mp 1835 2411 2411
intro 7534
intro 7535
mp 1846 2411 7536
intro 7537
dne 7538
mp 1833 7539 2411
spec 3 1 2411
= 657 13
= 571 1
* 0 5
spec 49 5 2411
= 571 6284
refl 69
law 7547
subst 7546 17 0 2411 7548
subst 7543 7544 0 7545 7549
refl 1819
law 7551
subst 7542 69 0 7550 7552
subst 7533 2 1 7541 7553
subst 7533 1 127 7540 7554
mp 1820 2411 7555
intro 7556
mp 2010 7532 7557
intro 7558
dne 7559
intro 7560
intro 7561
gen 7562
gen 7563
gen 7564
gen 7565
mp 1949 7489 7566
intro 7567
mp 1886 2411 2411
intro 7569
intro 7570
mp 1888 2411 7571
intro 7572
dne 7573
mp 692 7574 2411
= 657 142
imp 7576 89
imp 1968 7577
imp 7578 89
= 1969 288
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 1968 7584
imp 7585 89
imp 1908 7581
imp 7587 89
+ 6115 1
= 7589 707
imp 7590 89
imp 7392 7591
imp 7592 89
imp 1963 89
imp 3164 7594
+ 1909 5
= 7596 288
imp 7597 89
imp 706 7598
imp 7599 89
= 860 707
imp 7601 89
all 7602
imp 7603 89
+ 6115 17
= 7605 707
imp 7606 89
imp 7604 7607
imp 7608 89
+ 1172 1
= 7610 707
imp 7611 89
imp 7392 7612
imp 7613 89
= 142 5
imp 7615 1926
imp 7616 89
imp 7614 7617
imp 7609 7618
= 757 714
imp 7620 89
all 7621
imp 7622 89
* 707 288
+ 7624 127
= 7625 714
imp 7626 89
imp 7623 7627
imp 7628 89
= 7 714
imp 7630 89
all 7631
imp 7632 89
+ 3381 1
= 7634 714
imp 7635 89
imp 7633 7636
imp 7637 89
= 288 5
imp 3164 89
imp 7639 7640
imp 7641 89
imp 7638 7642
imp 7629 7643
all 7644
= 860 885
imp 7646 89
all 7647
imp 7648 89
* 714 707
+ 7650 17
= 7651 885
imp 7652 89
imp 7649 7653
imp 7654 89
= 7 885
imp 7656 89
all 7657
imp 7658 89
+ 4922 1
= 7660 885
imp 7661 89
imp 7659 7662
imp 7663 89
= 707 5
imp 7665 1926
imp 7666 89
imp 7664 7667
imp 7655 7668
all 7669
all 7670
= 860 918
imp 7672 89
all 7673
imp 7674 89
+ 3410 17
= 7676 918
imp 7677 89
imp 7675 7678
imp 7679 89
= 7 918
imp 7681 89
all 7682
imp 7683 89
+ 3399 1
= 7685 918
imp 7686 89
imp 7684 7687
imp 7688 89
imp 7689 1928
imp 7680 7690
all 7691
all 7692
all 7693
= 1910 2189
imp 7695 89
imp 1908 7696
imp 7697 89
= 1919 2189
imp 7699 89
imp 1918 7700
imp 7701 89
imp 7702 1928
imp 7698 7703
all 7704
all 7705
all 7706
all 7707
spec 1935 288 2411
spec 7708 142 7709
spec 7694 127 7710
spec 7671 5 7711
spec 7645 1 7712
spec 7619 17 7713
mp 7600 7714 2411
mp 7588 7715 2411
mp 1963 2411 2411
intro 7717
intro 7718
mp 7595 7716 7719
intro 7720
dne 7721
subst 7593 5 17 7722 2411
intro 7723
mp 1908 2411 2411
mp 7580 7725 2411
intro 7726
mp 7588 7724 7727
mp 1914 2411 7728
intro 7729
gen 7730
mp 7582 2411 7731
intro 7732
dne 7733
intro 7734
mp 7583 2411 2411
intro 7736
intro 7737
mp 7585 2411 7738
intro 7739
dne 7740
mp 7583 7735 7741
intro 7742
mp 1968 2411 2411
intro 7744
intro 7745
mp 7585 2411 7746
intro 7747
dne 7748
mp 1968 7743 7749
intro 7750
imp 1962 7101
imp 582 7586
imp 7753 89
imp 7752 7754
mp 7753 2411 2411
intro 7756
intro 7757
mp 7755 2411 7758
intro 7759
dne 7760
mp 582 7761 2411
mp 7586 7751 7762
intro 7763
mp 1879 2411 2411
intro 7765
intro 7766
mp 1881 2411 7767
intro 7768
dne 7769
mp 1879 7764 7770
intro 7771
mp 1877 2411 2411
intro 7773
intro 7774
mp 1881 2411 7775
intro 7776
dne 7777
mp 1877 7772 7778
intro 7779
mp 1882 7780 2411
mp 7579 2411 7781
intro 7782
gen 7783
mp 1884 7575 7784
intro 7785
dne 7786
intro 7787
intro 7788
intro 7789
gen 7790
gen 7791
gen 7792
gen 7793
mp 1943 7568 7794
intro 7795
spec 560 142 2411
= 246 357
imp 7798 89
all 7799
imp 7800 89
= 246 756
imp 7802 89
all 7803
imp 7804 89
= 757 5
imp 7806 89
all 7807
imp 7808 89
imp 7809 250
imp 7805 7810
imp 123 250
imp 517 7812
all 7813
spec 140 51 2411
spec 7814 183 7815
spec 7811 142 7816
imp 112 436
spec 190 0 2411
spec 7818 17 7819
mp 7051 7820 7058
mp 7801 7817 7821
intro 7725
intro 7823
mp 1913 2411 7824
intro 7825
dne 7826
mp 1908 7822 7827
mp 7086 7797 7828
= 142 17
imp 1924 89
imp 7830 7831
imp 7832 89
= 757 6
imp 7834 89
all 7835
imp 7836 89
* 208 142
+ 7838 127
= 7839 707
imp 7840 89
imp 7837 7841
imp 7842 89
* 208 17
+ 7844 5
= 7845 707
imp 7846 89
imp 188 7847
imp 7848 89
= 128 288
imp 7850 89
all 7851
imp 7852 89
+ 288 1
= 7854 127
imp 7855 89
all 7856
imp 7857 89
+ 707 1
= 7859 5
imp 7860 89
all 7861
imp 7862 89
= 8 707
imp 7864 89
all 7865
imp 7866 89
imp 7867 3675
imp 7863 7868
spec 229 142 2411
spec 7869 17 7870
= 860 183
imp 7872 89
all 7873
imp 7874 89
* 6 127
+ 7876 17
= 7877 714
+ 58 142
= 7879 714
imp 7880 586
imp 7878 7881
imp 7875 7882
= 757 357
imp 7884 89
all 7885
imp 7886 89
* 183 5
+ 7888 127
= 7889 885
* 183 1
+ 7891 288
= 7892 885
imp 7893 219
imp 7890 7894
imp 7887 7895
all 7896
= 1599 756
imp 7898 89
all 7899
imp 7900 89
+ 3764 142
= 7902 918
= 782 918
imp 7904 219
imp 7903 7905
imp 7901 7906
all 7907
all 7908
= 764 2189
= 767 2189
imp 7911 219
imp 7910 7912
imp 762 7913
all 7914
all 7915
all 7916
= 764 1702
= 767 1702
imp 7919 219
imp 7918 7920
imp 762 7921
all 7922
all 7923
all 7924
all 7925
spec 776 707 2411
spec 7926 1 7927
spec 7917 5 7928
spec 7909 127 7929
spec 7897 17 7930
spec 7883 142 7931
mp 188 7932 2411
mp 7846 7933 2411
mp 7840 7934 2411
mp 7858 7871 7935
= 1599 183
imp 7937 89
all 7938
imp 7939 89
* 6 288
+ 7941 142
= 7942 714
+ 58 17
= 7944 714
imp 7945 7867
imp 7943 7946
imp 7940 7947
= 2158 357
imp 7949 89
all 7950
imp 7951 89
+ 7888 288
= 7953 885
+ 7891 127
= 7955 885
imp 7956 219
imp 7954 7957
imp 7952 7958
all 7959
= 2436 756
imp 7961 89
all 7962
imp 7963 89
+ 3764 707
= 7965 918
imp 7966 7905
imp 7964 7967
all 7968
all 7969
spec 7917 127 7928
spec 7970 5 7971
spec 7960 142 7972
spec 7948 17 7973
mp 7837 7974 2411
mp 7840 7975 2411
mp 7846 7976 2411
mp 7853 7936 7977
mp 7830 2411 7978
+ 7838 5
= 7839 7980
+ 1 142
= 7982 42
imp 7983 7830
+ 1 288
= 7985 13
imp 7986 7639
all 7987
spec 46 127 2411
spec 7988 5 7989
spec 7984 7838 7990
= 7942 1
= 714 1
= 7877 7944
subst 3530 142 17 7978 4674
refl 7845
law 7996
subst 7994 17 142 7995 7997
= 1 7877
subst 7999 7845 707 2411 7997
subst 7993 7845 7980 7998 8000
subst 7992 707 7980 8001 2411
mp 7981 7991 8002
mp 1924 7979 8003
intro 8004
intro 8005
mp 7846 2411 2411
intro 8007
intro 8008
mp 7848 2411 8009
intro 8010
dne 8011
mp 7846 8006 8012
intro 8013
mp 188 2411 2411
intro 8015
intro 8016
mp 7848 2411 8017
intro 8018
dne 8019
mp 188 8014 8020
intro 8021
+ 6288 17
= 8023 714
imp 8024 89
imp 7033 8025
imp 8026 89
subst 8027 288 208 2411 2411
mp 7849 8022 8028
intro 8029
mp 7840 2411 2411
intro 8031
intro 8032
mp 7842 2411 8033
intro 8034
dne 8035
mp 7840 8030 8036
intro 8037
mp 7837 2411 2411
intro 8039
intro 8040
mp 7842 2411 8041
intro 8042
dne 8043
mp 7837 8038 8044
intro 8045
= 1599 5
imp 8047 89
all 8048
imp 8049 89
+ 3528 142
= 8051 714
imp 8052 89
imp 8050 8053
imp 8054 89
subst 8055 288 208 2411 2411
mp 7843 8046 8056
mp 7833 2411 8057
intro 8058
gen 8059
mp 3251 7829 8060
intro 8061
dne 8062
intro 8063
intro 8064
gen 8065
gen 8066
gen 8067
gen 8068
gen 8069
gen 8070
mp 1936 7796 8071
intro 8072
= 1819 142
imp 8074 89
imp 637 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 250 8083
spec 1831 5 2411
spec 8084 1 8085
spec 7055 1 7056
spec 112 1 2411
mp 112 8087 8088
subst 206 0 1 2411 7061
mp 206 2411 8090
intro 8091
mp 7053 8089 8092
mp 250 8086 8093
imp 7305 89
imp 1962 206
imp 1923 89
all 8097
imp 8098 89
imp 582 8099
imp 8100 89
imp 8096 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
spec 8104 5 2411
imp 1882 7502
imp 1923 7404
all 8109
imp 7512 7430
all 8111
all 8112
spec 1893 127 2411
spec 8113 17 8114
spec 8110 5 8115
spec 8108 1 8116
mp 1823 8117 2411
mp 1889 8107 8118
intro 8119
mp 8106 2411 8120
intro 8121
gen 8122
mp 1825 2411 8123
intro 8124
dne 8125
mp 8095 2411 8126
intro 8127
gen 8128
mp 1828 8094 8129
intro 8130
dne 8131
mp 1902 2411 8132
intro 8133
= 0 0
imp 206 8135
* 5 0
+ 8137 1
= 8138 17
imp 8139 89
imp 597 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 250 8145
imp 8146 89
imp 8136 8147
imp 8148 89
spec 1900 0 2411
intro 7061
mp 8136 2411 8151
imp 250 7053
spec 204 0 2411
spec 8153 1 8154
mp 250 8155 2411
subst 5369 1 0 2411 5373
mp 7052 8156 8157
intro 8158
dne 8159
intro 8160
mp 8146 8152 8161
intro 8162
mp 8149 8150 8163
intro 8164
mp 1902 2411 8165
intro 8166
mp 207 8134 8167
intro 8168
dne 8169
gen 8170
gen 8171
mp 1904 8073 8172
intro 8173
spec 8153 17 8154
= 246 183
imp 8176 89
all 8177
imp 8178 89
imp 201 250
imp 8179 8180
spec 7814 208 7815
spec 8181 17 8182
spec 7818 1 7819
mp 112 8184 8088
mp 436 8183 8185
mp 1822 2411 7069
intro 8187
dne 8188
mp 637 8186 8189
mp 692 8175 8190
subst 1834 17 0 2411 5051
mp 7046 8191 8192
intro 8193
dne 8194
intro 8195
mp 1873 2411 8196
spec 1883 1 2411
mp 1823 8198 2411
intro 8199
intro 8200
mp 1886 8197 8201
intro 8202
intro 8203
gen 8204
gen 8205
gen 8206
gen 8207
mp 1894 8174 8208
intro 8209
imp 1847 89
all 8211
imp 8212 89
imp 7385 89
all 8214
imp 8215 89
spec 8214 1 2411
imp 1882 7385
imp 1923 7416
all 8219
imp 7512 7443
all 8221
all 8222
spec 1851 127 2411
spec 8223 17 8224
spec 8220 5 8225
spec 8218 1 8226
mp 1823 8227 2411
mp 1847 8217 8228
intro 8229
mp 8216 2411 8230
intro 8231
gen 8232
mp 1825 2411 8233
intro 8234
dne 8235
mp 8213 2411 8236
intro 8237
gen 8238
mp 1828 8094 8239
intro 8240
dne 8241
mp 1870 2411 8242
intro 8243
= 5 5
imp 206 8245
+ 59 17
= 8247 17
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 201 8252
imp 8253 89
imp 250 8254
imp 8255 89
imp 8246 8256
imp 8257 89
spec 1868 5 2411
intro 5236
mp 8246 2411 8260
mp 8255 8261 8161
intro 8262
mp 8258 8259 8263
intro 8264
mp 1870 2411 8265
intro 8266
mp 207 8244 8267
intro 8268
dne 8269
gen 8270
gen 8271
mp 1872 8210 8272
intro 8273
mp 1835 2411 8196
mp 637 2411 8189
spec 1838 5 2411
mp 1822 2411 7527
intro 8278
dne 8279
mp 1820 8277 8280
intro 8281
mp 1840 8276 8282
intro 8283
intro 8284
mp 1844 8275 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 1852 8274 8292
intro 8293
spec 560 1 2411
mp 250 8295 2411
imp 7299 89
all 8297
imp 8298 89
imp 7312 89
all 8300
imp 8301 89
subst 1854 5 208 2411 5236
= 7 183
imp 8304 89
all 8305
imp 8306 89
+ 7891 5
= 8308 142
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 89
all 8316
spec 477 1 2411
spec 476 17 8318
+ 3764 1
= 8320 288
imp 8321 89
imp 7017 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
= 7 758
imp 8331 89
all 8332
imp 8333 89
+ 763 1
= 8335 707
imp 8336 89
imp 8334 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
spec 8343 1 2411
imp 781 8310
imp 8347 89
spec 8325 5 2411
mp 781 2411 2411
mp 8309 8350 2411
intro 8351
mp 8348 8349 8352
intro 8353
mp 8327 8346 8354
intro 8355
mp 8345 2411 8356
intro 8357
gen 8358
mp 8311 2411 8359
intro 8360
dne 8361
intro 8362
mp 8312 2411 2411
intro 8364
intro 8365
mp 8314 2411 8366
intro 8367
dne 8368
mp 8312 8363 8369
intro 8370
mp 8307 2411 2411
intro 8372
intro 8373
mp 8314 2411 8374
intro 8375
dne 8376
mp 8307 8371 8377
intro 8378
mp 8315 8379 2411
mp 8330 2411 8380
intro 8381
gen 8382
mp 8317 8319 8383
intro 8384
dne 8385
subst 8302 208 5 8303 8386
mp 8299 2411 8387
intro 8388
gen 8389
mp 211 8296 8390
intro 8391
dne 8392
intro 8393
gen 8394
gen 8395
mp 1832 8294 8396
intro 8397
mp 102 2411 6605
spec 92 1 2411
mp 92 2411 8400
intro 2411
intro 8402
gen 8403
mp 1811 8401 8404
intro 8405
mp 1814 8399 8406
intro 8407
gen 8408
mp 1818 8398 8409
intro 8410
+ 1702 1031
s 8412
= 359 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 413
all 8418
all 8419
all 8420
+ 885 758
s 8422
s 8423
* 8424 5
s 8425
= 1717 8426
imp 8427 89
all 8428
imp 8429 89
* 1 8426
+ 8431 1715
= 17 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8430 8437
imp 8438 89
imp 8439 89
imp 8421 8440
imp 8441 89
imp 8442 89
imp 356 8443
imp 8444 89
imp 8445 89
imp 339 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
s 8413
= 359 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 413
all 8460
all 8461
all 8462
s 8424
* 8464 5
s 8465
= 1764 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 1762
= 17 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
imp 8479 89
imp 8463 8480
imp 8481 89
imp 8482 89
imp 356 8483
imp 8484 89
imp 8485 89
imp 339 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8454 8495
imp 8496 89
imp 5330 8497
imp 1527 8498
all 8499
all 8500
imp 1802 8501
all 8502
+ 2189 0
s 8504
= 359 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 413
all 8510
all 8511
all 8512
* 707 142
+ 8514 4146
s 8515
+ 8516 1
+ 714 0
s 8518
s 8519
* 8520 5
s 8521
= 8517 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 8515
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 8535 89
imp 8513 8536
imp 8537 89
imp 8538 89
imp 356 8539
imp 8540 89
imp 8541 89
imp 339 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
s 8505
= 359 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 413
all 8556
all 8557
all 8558
+ 1714 4187
s 8560
+ 8561 1
s 8520
* 8563 5
s 8564
= 8562 8565
imp 8566 89
all 8567
imp 8568 89
* 1 8565
+ 8570 8560
= 17 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8569 8576
imp 8577 89
imp 8578 89
imp 8559 8579
imp 8580 89
imp 8581 89
imp 356 8582
imp 8583 89
imp 8584 89
imp 339 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 8550 8594
imp 8595 89
imp 1320 8596
imp 5363 8597
all 8598
all 8599
ind 1802
+ 1702 0
s 8602
= 359 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 413
all 8608
all 8609
all 8610
+ 885 0
s 8612
s 8613
* 8614 5
s 8615
= 860 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 127
= 17 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
imp 8629 89
imp 8611 8630
imp 8631 89
imp 8632 89
imp 356 8633
imp 8634 89
imp 8635 89
imp 339 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
+ 163 70
+ 161 163
= 1 8646
+ 1207 163
= 8648 127
spec 1292 5 2411
mp 5363 8650 2411
subst 1854 5 0 8651 5236
+ 4990 526
= 8653 127
+ 4990 4983
= 8655 1
+ 0 17
spec 3 17 2411
+ 0 5455
= 5257 2
refl 8659
law 8661
subst 8660 5455 17 5803 8662
+ 1 4983
= 8655 8664
+ 4985 5455
refl 8666
law 8667
subst 8665 4985 0 5247 8668
subst 8656 8659 8657 8663 8669
subst 8656 8657 17 8658 8670
subst 8654 51 1 5374 8671
subst 8649 0 5 8652 8672
refl 8645
law 8674
subst 8647 8645 17 8673 8675
+ 142 0
s 8677
= 758 1
+ 51 142
+ 288 0
s 8681
= 1 8682
= 8682 1
+ 142 51
= 7854 7985
spec 15 142 2411
spec 8686 51 8687
+ 288 51
= 1 8689
= 8689 1
= 8682 208
add0 142
law 8693
refl 8678
law 8695
subst 8692 8677 142 8694 8696
addS 142 0
law 8698
subst 8691 8678 756 8697 8699
refl 8685
law 8701
subst 8690 8685 756 8700 8702
subst 8684 756 8685 8703 8697
subst 8684 8685 8680 8688 8704
subst 8683 8678 8680 8705 8696
subst 8679 8685 8680 8688 8703
subst 8679 8680 8678 8706 8707
subst 5047 756 8678 8708 2411
subst 8644 17 8645 8676 8709
mp 8550 2411 8710
s 8603
= 359 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 413
all 8717
all 8718
all 8719
s 8614
* 8721 5
s 8722
= 860 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 127
= 17 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 89
imp 8720 8737
imp 8738 89
imp 8739 89
imp 356 8740
imp 8741 89
imp 8742 89
imp 339 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
+ 127 17
+ 526 68
* 127 18
+ 1205 8754
= 1 8755
* 127 13
+ 1205 8757
= 8758 1564
* 127 2
+ 1207 8760
= 8761 1564
+ 0 51
* 127 8763
+ 4976 8764
= 8765 1
+ 17 127
= 1 1564
= 143 7982
spec 15 127 2411
spec 8769 17 8770
refl 8752
law 8772
subst 8768 8752 8767 8771 8773
* 17 8763
+ 127 8775
+ 142 8764
= 8777 143
= 8764 1
= 8764 526
spec 3 51 2411
refl 8775
law 8782
subst 8780 8763 51 8781 8783
subst 8779 5455 17 5803 8784
refl 8776
law 8786
subst 8778 8775 17 8785 8787
+ 1 8764
= 8765 8789
+ 4983 8775
refl 8791
law 8792
subst 8790 4983 127 5256 8793
subst 8766 8776 8752 8788 8794
subst 8766 8752 8767 8771 8795
subst 8766 8767 8752 8774 8796
subst 8762 51 1 5374 8797
subst 8759 0 5 8652 8798
refl 8753
law 8800
subst 8756 8753 8752 8799 8801
+ 714 707
s 8803
+ 8804 1
= 8805 3765
imp 8806 89
all 8807
imp 8808 89
+ 3770 8803
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
imp 8817 89
imp 3763 8818
imp 8819 89
imp 8820 89
imp 356 8821
imp 8822 89
imp 8823 89
imp 339 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
s 8678
= 1044 1
+ 51 8680
s 8682
= 1 8836
= 8836 1
+ 8680 51
+ 51 288
+ 8840 51
= 8841 1
+ 51 8685
+ 51 8689
= 8844 246
refl 8843
law 8846
subst 8845 8685 8680 8688 8847
+ 8840 1
+ 51 7854
= 8849 8850
spec 3883 142 3884
spec 8851 51 8852
subst 8842 8843 8835 8848 8853
s 8680
= 1 8841
+ 8680 0
s 8857
+ 8840 0
s 8859
= 8860 208
add0 8680
law 8862
refl 8858
law 8864
subst 8861 8857 8680 8863 8865
addS 8680 0
law 8867
subst 8842 8858 8855 8866 8868
refl 8839
law 8870
subst 8856 8839 8855 8869 8871
= 8836 208
refl 8833
law 8874
subst 8873 8678 8680 8705 8875
subst 8838 8855 8839 8872 8876
subst 8838 8839 8835 8854 8877
subst 8837 8833 8835 8878 8875
= 1044 208
refl 962
law 8881
subst 8880 756 8680 8707 8882
subst 8834 8855 8839 8872 8883
subst 8834 8839 8835 8854 8884
subst 8834 8835 8833 8879 8885
= 1599 4116
imp 8887 89
all 8888
imp 8889 89
+ 4121 288
= 17 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
imp 8898 89
imp 4114 8899
imp 8900 89
imp 8901 89
imp 356 8902
imp 8903 89
imp 8904 89
imp 339 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
= 2158 2199
imp 8914 89
all 8915
imp 8916 89
+ 2204 707
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
imp 8925 89
imp 2197 8926
imp 8927 89
imp 8928 89
imp 356 8929
imp 8930 89
imp 8931 89
imp 339 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
= 2436 2160
imp 8941 89
all 8942
imp 8943 89
+ 2165 714
= 17 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8944 8950
imp 8951 89
imp 8952 89
imp 2157 8953
imp 8954 89
imp 8955 89
imp 356 8956
imp 8957 89
imp 8958 89
imp 339 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
+ 714 127
s 8968
+ 8969 1
= 8970 5678
imp 8971 89
all 8972
imp 8973 89
+ 5683 8968
= 17 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 8982 89
imp 5675 8983
imp 8984 89
imp 8985 89
imp 356 8986
imp 8987 89
imp 8988 89
imp 339 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 5841 8997
imp 8967 8998
= 860 5720
imp 9000 89
all 9001
imp 9002 89
+ 5725 127
= 17 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 89
imp 5718 9012
imp 9013 89
imp 9014 89
imp 356 9015
imp 9016 89
imp 9017 89
imp 339 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
= 1566 5759
imp 9027 89
all 9028
imp 9029 89
+ 5764 1564
= 17 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9030 9036
imp 9037 89
imp 9038 89
imp 5756 9039
imp 9040 89
imp 9041 89
imp 356 9042
imp 9043 89
imp 9044 89
imp 339 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9026 9053
imp 2506 9054
all 9055
spec 1597 142 2411
spec 9056 127 9057
spec 8999 17 9058
mp 8940 9059 2411
mp 8913 9060 2411
subst 8832 962 8833 8886 9061
subst 8751 8752 8753 8802 9062
mp 8593 8711 9063
intro 9064
intro 9065
intro 9066
gen 9067
gen 9068
mp 8600 8601 9069
+ 2425 1403
s 9071
= 359 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 413
all 9077
all 9078
all 9079
* 885 288
+ 9081 1713
s 9082
+ 9083 1
+ 918 1372
s 9085
s 9086
* 9087 5
s 9088
= 9084 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 9082
= 17 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
imp 9102 89
imp 9080 9103
imp 9104 89
imp 9105 89
imp 356 9106
imp 9107 89
imp 9108 89
imp 339 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
s 9072
= 359 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 413
all 9123
all 9124
all 9125
* 885 142
+ 288 142
* 714 9128
+ 9127 9129
s 9130
+ 9131 1
s 9087
* 9133 5
s 9134
= 9132 9135
imp 9136 89
all 9137
imp 9138 89
* 1 9135
+ 9140 9130
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9139 9146
imp 9147 89
imp 9148 89
imp 9126 9149
imp 9150 89
imp 9151 89
imp 356 9152
imp 9153 89
imp 9154 89
imp 339 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9117 9164
imp 9165 89
+ 2425 918
s 9167
= 359 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 413
all 9173
all 9174
all 9175
* 714 288
+ 3410 9177
s 9178
+ 9179 1
+ 918 707
s 9181
s 9182
* 9183 5
s 9184
= 9180 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 9178
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
imp 9198 89
imp 9176 9199
imp 9200 89
imp 9201 89
imp 356 9202
imp 9203 89
imp 9204 89
imp 339 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
s 9168
= 359 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 413
all 9219
all 9220
all 9221
+ 127 288
* 714 9223
+ 9081 9224
s 9225
+ 9226 1
s 9183
* 9228 5
s 9229
= 9227 9230
imp 9231 89
all 9232
imp 9233 89
* 1 9230
+ 9235 9225
= 17 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9234 9241
imp 9242 89
imp 9243 89
imp 9222 9244
imp 9245 89
imp 9246 89
imp 356 9247
imp 9248 89
imp 9249 89
imp 339 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9213 9259
imp 9260 89
+ 2426 2516
s 9262
= 359 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 413
all 9268
all 9269
all 9270
+ 2189 953
s 9272
s 9273
* 9274 5
s 9275
= 860 9276
imp 9277 89
all 9278
imp 9279 89
* 1 9276
+ 9281 127
= 17 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9280 9287
imp 9288 89
imp 9289 89
imp 9271 9290
imp 9291 89
imp 9292 89
imp 356 9293
imp 9294 89
imp 9295 89
imp 339 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
* 142 42
+ 6504 9305
+ 6504 1205
+ 1714 6504
= 1 9308
+ 1714 1174
* 288 5462
+ 1714 9311
= 9310 9312
refl 9306
law 9314
subst 9313 42 5 5800 9315
refl 9307
law 9317
subst 9309 9307 9306 9316 9318
* 918 707
+ 142 707
* 885 9321
+ 9320 9322
s 9323
+ 9324 1
= 9325 3765
imp 9326 89
all 9327
imp 9328 89
+ 3770 9323
= 17 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9329 9335
imp 9336 89
imp 9337 89
imp 3763 9338
imp 9339 89
imp 9340 89
imp 356 9341
imp 9342 89
imp 9343 89
imp 339 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
+ 707 127
s 9353
s 9354
+ 707 357
s 9356
+ 714 142
s 9358
s 9359
= 9360 1
+ 127 707
+ 51 9362
+ 51 9363
+ 714 756
s 9365
= 1 9366
= 9366 1
+ 9363 51
+ 142 714
+ 51 9370
+ 9371 51
= 9372 1
+ 9362 51
+ 51 9374
+ 9370 51
+ 51 9376
= 9377 246
= 9376 1
+ 51 707
+ 127 9380
+ 142 246
+ 51 143
= 9382 9383
+ 288 8
+ 5 7854
= 9385 9386
all 9387
spec 34 127 2411
spec 9388 51 9389
spec 9384 707 9390
+ 707 51
+ 127 9392
+ 714 51
+ 142 9394
= 9395 143
+ 714 1
+ 1 714
= 9397 9398
spec 15 707 2411
spec 9399 51 9400
refl 9393
law 9402
subst 9396 9392 9380 9401 9403
+ 9370 1
+ 142 9397
= 9405 9406
+ 674 1
= 9408 9385
all 9409
spec 23 127 2411
spec 9410 707 9411
spec 9407 51 9412
subst 9379 9393 9381 9404 9413
subst 9379 9381 9363 9391 9414
refl 9375
law 9416
subst 9378 9374 9363 9415 9417
+ 9371 1
+ 51 9405
= 9419 9420
spec 3883 9362 3884
spec 9421 51 9422
subst 9373 9375 9364 9418 9423
s 9363
= 1 9372
+ 9363 0
s 9427
+ 9371 0
s 9429
= 9430 208
add0 9363
law 9432
refl 9428
law 9434
subst 9431 9427 9363 9433 9435
addS 9363 0
law 9437
subst 9373 9428 9425 9436 9438
refl 9369
law 9440
subst 9426 9369 9425 9439 9441
= 9366 208
= 9365 1
+ 707 3876
+ 714 8680
= 9446 1
+ 51 9353
+ 51 9358
= 9449 246
spec 9399 127 9400
refl 9448
law 9452
subst 9450 9353 9362 9451 9453
+ 714 246
+ 51 9397
= 9455 9456
+ 885 8
+ 885 1
+ 5 9459
= 9458 9460
all 9461
spec 34 707 2411
spec 9462 51 9463
spec 9457 127 9464
subst 9447 9448 9363 9454 9465
= 9365 9397
= 756 1
spec 8769 51 8770
= 1 8685
= 8685 1
= 8678 208
refl 3900
law 9473
subst 9472 3899 127 5244 9474
addS 127 0
law 9476
subst 9471 3900 357 9475 9477
refl 3894
law 9479
subst 9470 3894 357 9478 9480
subst 9468 3894 3876 9469 9481
refl 9356
law 9483
subst 9467 357 3876 9482 9484
subst 9444 9445 9363 9466 9485
refl 9357
law 9487
subst 9443 9356 9363 9486 9488
subst 9368 9425 9369 9442 9489
subst 9368 9369 9364 9424 9490
subst 9367 9357 9364 9491 9488
= 9360 208
= 9359 1
s 9362
= 1 9376
+ 9362 0
s 9497
+ 9370 0
s 9499
= 9500 208
add0 9362
law 9502
refl 9498
law 9504
subst 9501 9497 9362 9503 9505
addS 9362 0
law 9507
subst 9379 9498 9495 9506 9508
refl 9374
law 9510
subst 9496 9374 9495 9509 9511
= 9359 208
refl 9354
law 9514
subst 9513 9353 9362 9451 9515
subst 9494 9495 9374 9512 9516
subst 9494 9374 9363 9415 9517
refl 9355
law 9519
subst 9493 9354 9363 9518 9520
subst 9361 9425 9369 9442 9521
subst 9361 9369 9364 9424 9522
subst 9361 9364 9357 9492 9523
mp 9258 2411 2411
intro 9525
intro 9526
mp 9260 2411 9527
intro 9528
dne 9529
subst 9352 9355 9357 9524 9530
subst 9304 9306 9307 9319 9531
mp 9117 2411 9532
s 9263
= 359 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 413
all 9539
all 9540
all 9541
s 9274
* 9543 5
s 9544
= 860 9545
imp 9546 89
all 9547
imp 9548 89
* 1 9545
+ 9550 127
= 17 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9549 9556
imp 9557 89
imp 9558 89
imp 9542 9559
imp 9560 89
imp 9561 89
imp 356 9562
imp 9563 89
imp 9564 89
imp 339 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
+ 1174 161
+ 9574 9306
* 142 18
+ 1172 9576
* 288 8752
+ 6126 9578
= 1 9579
* 288 128
+ 4731 9581
+ 3381 4146
+ 9583 9312
= 9582 9584
* 707 5462
+ 127 5462
* 288 9587
+ 9586 9588
= 9589 1
+ 2042 2037
+ 2042 9591
+ 3528 9592
+ 6676 9593
= 1 9584
= 9584 1
+ 3528 2042
+ 6676 9591
+ 9597 9598
+ 4677 6343
* 5 288
+ 6343 6338
+ 9601 9602
+ 9600 9603
= 9604 1
+ 6676 9592
+ 3528 9606
+ 9601 1
+ 4677 9608
+ 9601 4724
= 9609 9610
+ 4688 8
+ 5 4701
= 9612 9613
all 9614
spec 34 3528 2411
spec 9615 6676 9616
spec 9611 9592 9617
+ 2042 9598
+ 3528 9619
+ 6343 9603
+ 4677 9621
= 9622 4724
+ 6343 9608
+ 6343 1
+ 9601 9625
= 9624 9626
+ 6353 8
+ 6353 1
+ 5 9629
= 9628 9630
all 9631
spec 34 2042 2411
spec 9632 6676 9633
spec 9627 9591 9634
refl 9620
law 9636
subst 9623 9619 9606 9635 9637
+ 9600 1
+ 4677 9625
= 9639 9640
+ 4688 5
+ 9642 1
= 9643 9612
all 9644
spec 23 3528 2411
spec 9645 2042 9646
spec 9641 9598 9647
subst 9605 9620 9607 9638 9648
subst 9605 9607 9594 9618 9649
+ 9597 9306
+ 9600 9312
= 9652 9639
= 9312 1
+ 6676 2042
+ 2037 9655
+ 9601 6343
+ 6338 9657
= 9658 1
+ 2037 2042
+ 6676 9660
+ 6338 6343
+ 9601 9662
= 9663 9608
+ 6338 1
+ 1 6338
= 9665 9666
spec 15 2037 2411
spec 9667 2042 9668
refl 9661
law 9670
subst 9664 9660 9591 9669 9671
+ 6338 9608
+ 9601 9665
= 9673 9674
+ 6348 8
+ 6348 1
+ 5 9677
= 9676 9678
all 9679
spec 34 2037 2411
spec 9680 6676 9681
spec 9675 2042 9682
subst 9659 9661 9598 9672 9683
+ 2037 9305
+ 6338 9311
= 9686 9665
= 9311 1
+ 1207 161
+ 1172 4146
= 9690 1
+ 6676 161
+ 9601 4146
= 9693 9608
refl 9692
law 9695
subst 9694 161 2042 6653 9696
+ 1 4146
= 9690 9698
spec 6651 1 6652
refl 9689
law 9701
subst 9699 1207 6676 9700 9702
subst 9691 9692 9655 9697 9703
* 288 8
+ 1172 1174
= 9705 9706
* 707 8
+ 3381 4731
= 9708 9709
all 9710
spec 74 142 2411
spec 9711 1 9712
spec 9707 17 9713
subst 9688 9689 9655 9704 9714
refl 9685
law 9716
subst 9687 9305 9655 9715 9717
+ 1 9311
= 9312 9719
spec 4733 17 4734
subst 9720 6504 2037 9721 9315
subst 9654 9685 9656 9718 9722
subst 9654 9656 9598 9684 9723
refl 9651
law 9725
subst 9653 9306 9598 9724 9726
+ 1 9312
= 9584 9728
= 9583 1
+ 3528 161
+ 4677 4146
= 9732 4724
refl 9731
law 9734
subst 9733 161 2042 6653 9735
= 9583 9698
refl 9574
law 9738
subst 9737 1174 3528 4735 9739
subst 9730 9731 9597 9736 9740
refl 9575
law 9742
subst 9729 9574 9597 9741 9743
subst 9596 9651 9599 9727 9744
subst 9596 9599 9594 9650 9745
subst 9595 9575 9594 9746 9743
+ 3528 2037
+ 2042 2042
+ 6676 9749
+ 9748 9750
+ 4677 6338
+ 6343 6343
+ 9601 9753
+ 9752 9754
= 9755 1
+ 2037 9750
+ 3528 9757
+ 6338 9754
+ 4677 9759
= 9760 4724
= 9759 1
+ 2037 9749
+ 6676 9763
+ 6338 9753
+ 9601 9765
= 9766 9608
= 9765 1
+ 2042 9660
+ 6343 9662
= 9770 9625
refl 9769
law 9772
subst 9771 9660 9591 9669 9773
+ 6338 9625
+ 6343 9665
= 9775 9776
spec 9680 2042 9681
spec 9777 2042 9778
subst 9768 9769 9592 9774 9779
refl 9764
law 9781
subst 9767 9763 9592 9780 9782
spec 9675 9749 9682
subst 9762 9764 9606 9783 9784
refl 9758
law 9786
subst 9761 9757 9606 9785 9787
+ 9752 1
+ 4677 9665
= 9789 9790
spec 9645 2037 9646
spec 9791 9750 9792
subst 9756 9758 9607 9788 9793
subst 9756 9607 9594 9618 9794
+ 17 42
* 142 9796
+ 9748 9797
+ 9752 9588
= 9799 9789
= 9588 1
+ 17 17
+ 1 9802
* 142 9803
+ 127 127
+ 5 9805
* 288 9806
= 9807 1
* 142 9802
+ 1207 9809
* 288 9805
+ 1172 9811
= 9812 1
+ 6676 9809
+ 9601 9811
= 9815 9608
= 9811 1
+ 161 161
+ 4146 4146
= 9819 1
+ 2042 161
+ 6343 4146
= 9822 9625
refl 9821
law 9824
subst 9823 161 2042 6653 9825
= 9819 9698
refl 9818
law 9828
subst 9827 161 2042 6653 9829
subst 9820 9821 9749 9826 9830
+ 4146 1174
= 9581 9832
spec 9711 17 9712
spec 9833 17 9834
subst 9817 9818 9749 9831 9835
refl 9814
law 9837
subst 9816 9809 9749 9836 9838
+ 1 9811
= 9812 9840
refl 9810
law 9842
subst 9841 1207 6676 9700 9843
subst 9813 9814 9750 9839 9844
spec 9707 9802 9713
subst 9808 9810 9750 9845 9846
= 9588 1174
+ 127 8
+ 5 128
= 9849 9850
spec 3820 1 3821
spec 9851 17 9852
refl 9797
law 9854
subst 9848 9796 9803 9853 9855
subst 9801 9804 9750 9847 9856
refl 9798
law 9858
subst 9800 9797 9750 9857 9859
+ 1 9588
= 9589 9861
* 288 42
= 9586 1
+ 1174 6504
+ 3381 1714
= 9866 1
+ 3528 6504
+ 4677 1714
= 9869 4724
refl 9868
law 9871
subst 9870 6504 2037 9721 9872
+ 1 1714
= 9866 9874
refl 9865
law 9876
subst 9875 1174 3528 4735 9877
subst 9867 9868 9748 9873 9878
* 714 8
+ 4922 3513
= 9880 9881
all 9882
spec 74 288 2411
spec 9883 1 9884
spec 9710 17 9885
subst 9864 9865 9748 9879 9886
+ 9863 9797
refl 9888
law 9889
subst 9862 9863 9748 9887 9890
subst 9590 9798 9751 9860 9891
subst 9590 9751 9594 9795 9892
subst 9590 9594 9575 9747 9893
subst 9585 42 5 5800 9894
refl 9577
law 9896
subst 9580 9577 9575 9895 9897
* 885 707
+ 3436 9899
+ 9900 9323
s 9901
+ 9902 1
= 9903 3765
imp 9904 89
all 9905
imp 9906 89
+ 3770 9901
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
imp 9915 89
imp 3763 9916
imp 9917 89
imp 9918 89
imp 356 9919
imp 9920 89
imp 9921 89
imp 339 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
s 9355
s 9357
s 9360
= 9933 1
+ 51 9364
s 9366
= 1 9936
= 9936 1
+ 9364 51
+ 51 9371
+ 9940 51
= 9941 1
+ 51 9369
+ 51 9372
= 9944 246
refl 9943
law 9946
subst 9945 9369 9364 9424 9947
+ 9940 1
+ 51 9419
= 9949 9950
spec 3883 9363 3884
spec 9951 51 9952
subst 9942 9943 9935 9948 9953
s 9364
= 1 9941
+ 9364 0
s 9957
+ 9940 0
s 9959
= 9960 208
add0 9364
law 9962
refl 9958
law 9964
subst 9961 9957 9364 9963 9965
addS 9364 0
law 9967
subst 9942 9958 9955 9966 9968
refl 9939
law 9970
subst 9956 9939 9955 9969 9971
= 9936 208
refl 9932
law 9974
subst 9973 9357 9364 9491 9975
subst 9938 9955 9939 9972 9976
subst 9938 9939 9935 9954 9977
subst 9937 9932 9935 9978 9975
= 9933 208
refl 9931
law 9981
subst 9980 9355 9364 9523 9982
subst 9934 9955 9939 9972 9983
subst 9934 9939 9935 9954 9984
subst 9934 9935 9932 9979 9985
+ 2426 2189
s 9987
= 359 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 413
all 9993
all 9994
all 9995
s 9900
+ 9997 1
+ 2189 714
s 9999
s 10000
* 10001 5
s 10002
= 9998 10003
imp 10004 89
all 10005
imp 10006 89
* 1 10003
+ 10008 9900
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10007 10014
imp 10015 89
imp 10016 89
imp 9996 10017
imp 10018 89
imp 10019 89
imp 356 10020
imp 10021 89
imp 10022 89
imp 339 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
s 9988
= 359 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 413
all 10037
all 10038
all 10039
s 10001
* 10041 5
s 10042
= 860 10043
imp 10044 89
all 10045
imp 10046 89
* 1 10043
+ 10048 127
= 17 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10047 10054
imp 10055 89
imp 10056 89
imp 10040 10057
imp 10058 89
imp 10059 89
imp 356 10060
imp 10061 89
imp 10062 89
imp 339 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
s 10032
= 359 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 413
all 10077
all 10078
all 10079
+ 9900 127
s 10081
+ 10082 1
s 10041
* 10084 5
s 10085
= 10083 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 10081
= 17 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
imp 10099 89
imp 10080 10100
imp 10101 89
imp 10102 89
imp 356 10103
imp 10104 89
imp 10105 89
imp 339 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10071 10114
imp 10031 10115
+ 2547 1702
s 10117
= 359 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 413
all 10123
all 10124
all 10125
* 1751 5
s 10127
= 757 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 142
= 17 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
imp 10141 89
imp 10126 10142
imp 10143 89
imp 10144 89
imp 356 10145
imp 10146 89
imp 10147 89
imp 339 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
s 10118
= 359 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 413
all 10162
all 10163
all 10164
s 1751
* 10166 5
s 10167
= 860 10168
imp 10169 89
all 10170
imp 10171 89
* 1 10168
+ 10173 127
= 17 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10172 10179
imp 10180 89
imp 10181 89
imp 10165 10182
imp 10183 89
imp 10184 89
imp 356 10185
imp 10186 89
imp 10187 89
imp 339 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
s 10157
= 359 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 413
all 10202
all 10203
all 10204
s 10166
* 10206 5
s 10207
= 1566 10208
imp 10209 89
all 10210
imp 10211 89
* 1 10208
+ 10213 1564
= 17 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10212 10219
imp 10220 89
imp 10221 89
imp 10205 10222
imp 10223 89
imp 10224 89
imp 356 10225
imp 10226 89
imp 10227 89
imp 339 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10196 10236
imp 10156 10237
all 10238
spec 1597 9354 2411
spec 10239 9574 10240
spec 10116 9306 10241
mp 9213 2411 2411
intro 10243
intro 10244
mp 9260 2411 10245
intro 10246
dne 10247
mp 9213 10242 10248
mp 9258 10249 9530
subst 9930 9931 9932 9986 10250
subst 9573 9575 9577 9898 10251
mp 9163 9533 10252
intro 10253
intro 10254
+ 3436 3410
s 10256
+ 10257 1
= 10258 10003
imp 10259 89
all 10260
imp 10261 89
+ 10008 10256
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 89
imp 9996 10271
imp 10272 89
imp 10273 89
imp 356 10274
imp 10275 89
imp 10276 89
imp 339 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
* 885 1564
+ 4801 10286
s 10287
+ 10288 1
= 10289 10043
imp 10290 89
all 10291
imp 10292 89
+ 10048 10287
= 17 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10293 10299
imp 10300 89
imp 10301 89
imp 10040 10302
imp 10303 89
imp 10304 89
imp 356 10305
imp 10306 89
imp 10307 89
imp 339 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10285 10317
imp 10318 89
imp 4144 10319
imp 4106 10320
* 2189 142
+ 10322 4801
s 10323
+ 10324 1
= 10325 10128
imp 10326 89
all 10327
imp 10328 89
+ 10133 10323
= 17 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
imp 10337 89
imp 10126 10338
imp 10339 89
imp 10340 89
imp 356 10341
imp 10342 89
imp 10343 89
imp 339 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
* 918 1564
+ 4038 10353
s 10354
+ 10355 1
= 10356 10168
imp 10357 89
all 10358
imp 10359 89
+ 10173 10354
= 17 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10360 10366
imp 10367 89
imp 10368 89
imp 10165 10369
imp 10370 89
imp 10371 89
imp 356 10372
imp 10373 89
imp 10374 89
imp 339 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10352 10384
imp 10385 89
imp 5841 10386
imp 5082 10387
all 10388
spec 10389 1 2411
spec 10321 17 10390
mp 5412 10391 2411
mp 5531 10392 2411
mp 9261 10255 10393
mp 9166 2411 10394
intro 10395
gen 10396
mp 5414 5415 10397
intro 10398
dne 10399
intro 10400
intro 10401
gen 10402
gen 10403
intro 10404
gen 10405
mp 8503 9070 10406
intro 10407
intro 10408
gen 10409
gen 10410
gen 10411
mp 1808 8411 10412
intro 10413
s 9128
+ 10415 1
= 10416 1665
imp 10417 89
all 10418
imp 10419 89
+ 1670 9128
= 17 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10420 10426
imp 10427 89
imp 10428 89
imp 1662 10429
imp 10430 89
imp 10431 89
imp 356 10432
imp 10433 89
imp 10434 89
imp 339 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
= 757 5570
imp 10444 89
all 10445
imp 10446 89
+ 5575 142
= 17 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
imp 10455 89
imp 5567 10456
imp 10457 89
imp 10458 89
imp 356 10459
imp 10460 89
imp 10461 89
imp 339 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 5598 119
imp 10470 10471
= 757 5678
imp 10473 89
all 10474
imp 10475 89
+ 5683 142
= 17 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10476 10482
imp 10483 89
imp 10484 89
imp 5675 10485
imp 10486 89
imp 10487 89
imp 356 10488
imp 10489 89
imp 10490 89
imp 339 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 5706 119
imp 10499 10500
all 10501
spec 1489 358 2411
spec 10502 1 10503
spec 10472 18 10504
mp 1693 10505 2411
+ 9354 1
= 10507 5570
imp 10508 89
all 10509
imp 10510 89
+ 5575 9353
= 17 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 10519 89
imp 5567 10520
imp 10521 89
imp 10522 89
imp 356 10523
imp 10524 89
imp 10525 89
imp 339 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 4144 10534
imp 8940 10535
= 1566 5678
imp 10537 89
all 10538
imp 10539 89
+ 5683 1564
= 17 10541
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10540 10546
imp 10547 89
imp 10548 89
imp 5675 10549
imp 10550 89
imp 10551 89
imp 356 10552
imp 10553 89
imp 10554 89
imp 339 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 5841 10563
imp 5082 10564
all 10565
spec 1597 127 2411
spec 10566 17 10567
spec 10536 5 10568
mp 1626 10569 2411
mp 1653 10570 2411
mp 10443 10506 10571
intro 10572
intro 10573
intro 10574
gen 10575
gen 10576
gen 10577
gen 10578
mp 1701 10414 10579
intro 10580
= 1043 1665
imp 10582 89
all 10583
imp 10584 89
+ 1670 1041
= 17 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10585 10591
imp 10592 89
imp 10593 89
imp 1662 10594
imp 10595 89
imp 10596 89
imp 356 10597
imp 10598 89
imp 10599 89
imp 339 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 5412 10609
imp 10610 89
imp 10611 89
all 10612
= 860 2199
imp 10614 89
all 10615
imp 10616 89
+ 2204 127
= 17 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10617 10623
imp 10624 89
imp 10625 89
imp 2197 10626
imp 10627 89
imp 10628 89
imp 356 10629
imp 10630 89
imp 10631 89
imp 339 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
= 1043 5570
imp 10641 89
all 10642
imp 10643 89
+ 5575 1041
= 17 10645
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 10644 10650
imp 10651 89
imp 10652 89
imp 5567 10653
imp 10654 89
imp 10655 89
imp 356 10656
imp 10657 89
imp 10658 89
imp 339 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10640 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 1442 10673
spec 1083 17 2411
spec 10674 1 10675
mp 1554 10676 2411
s 9223
+ 10678 1
= 10679 5570
imp 10680 89
all 10681
imp 10682 89
+ 5575 9223
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
imp 10691 89
imp 5567 10692
imp 10693 89
imp 10694 89
imp 356 10695
imp 10696 89
imp 10697 89
imp 339 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10640 119
imp 4106 10707
= 860 2160
imp 10709 89
all 10710
imp 10711 89
+ 2165 127
= 17 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 10720 89
imp 2157 10721
imp 10722 89
imp 10723 89
imp 356 10724
imp 10725 89
imp 10726 89
imp 339 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 119
imp 5082 10736
all 10737
spec 1489 127 2411
spec 10738 1 10739
spec 10708 17 10740
mp 5412 2411 2411
intro 10742
intro 10743
mp 10610 2411 10744
intro 10745
dne 10746
mp 5412 10741 10747
mp 1626 10748 2411
mp 10608 2411 2411
intro 10750
intro 10751
mp 10610 2411 10752
intro 10753
dne 10754
subst 10706 1 17 10749 10755
mp 10443 2411 10756
intro 10757
gen 10758
mp 10613 10677 10759
intro 10760
dne 10761
intro 10762
intro 10763
gen 10764
gen 10765
gen 10766
mp 1598 10581 10767
intro 10768
spec 1561 1 2411
mp 1489 2411 2411
intro 10771
intro 10772
mp 1560 10770 10773
intro 10774
dne 10775
gen 10776
mp 1563 10769 10777
intro 10778
= 757 1047
imp 10780 89
all 10781
imp 10782 89
+ 1052 142
= 17 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10783 10789
imp 10790 89
imp 10791 89
imp 1040 10792
imp 10793 89
imp 10794 89
imp 356 10795
imp 10796 89
imp 10797 89
imp 339 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 5330 119
imp 10806 10807
all 10808
all 10809
imp 10810 89
imp 1558 10811
imp 10812 89
imp 1561 10813
all 10814
imp 1291 119
imp 5363 10816
all 10817
all 10818
= 757 343
imp 10820 89
all 10821
imp 10822 89
+ 348 142
= 17 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10823 10829
imp 10830 89
imp 10831 89
imp 445 10832
imp 10833 89
imp 10834 89
imp 356 10835
imp 10836 89
imp 10837 89
imp 339 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 1320 119
imp 10846 10847
all 10848
all 10849
imp 10850 89
imp 10819 10851
imp 10852 89
ind 1561
spec 1292 1 2411
mp 1291 10855 2411
subst 5369 1 0 10856 5373
subst 1925 0 1 10857 8651
intro 10858
intro 10859
gen 10860
gen 10861
mp 10819 2411 10862
spec 1322 5 2411
mp 10846 10864 2411
subst 1925 51 1 5374 10865
intro 10866
intro 10867
gen 10868
gen 10869
mp 10850 10863 10870
intro 10871
mp 10853 10854 10872
mp 1558 2411 2411
intro 10874
intro 10875
mp 1560 2411 10876
intro 10877
dne 10878
mp 1558 2411 10879
= 127 8
imp 10881 89
imp 4144 10882
imp 10883 89
imp 10884 89
imp 4106 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 5841 1444
imp 10893 89
imp 10894 89
imp 5082 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 1693 10903
spec 1457 17 2411
spec 10904 5 10905
mp 10806 10906 2411
= 127 17
= 142 8
imp 10909 89
imp 9026 10910
imp 10911 89
imp 10912 89
imp 2506 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
= 1599 5570
imp 10921 89
all 10922
imp 10923 89
+ 5575 288
= 17 10925
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 10924 10930
imp 10931 89
imp 10932 89
imp 5567 10933
imp 10934 89
imp 10935 89
imp 356 10936
imp 10937 89
imp 10938 89
imp 339 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
= 359 2807
imp 10948 89
all 10949
imp 10950 89
imp 10951 413
all 10952
all 10953
all 10954
* 5559 5
s 10956
= 860 10957
imp 10958 89
all 10959
imp 10960 89
* 1 10957
+ 10962 127
= 17 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10961 10968
imp 10969 89
imp 10970 89
imp 10955 10971
imp 10972 89
imp 10973 89
imp 356 10974
imp 10975 89
imp 10976 89
imp 339 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 1444
imp 10986 89
imp 10987 89
imp 5165 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 5706 10996
spec 1457 142 2411
spec 10997 17 10998
mp 10947 10999 2411
= 142 127
= 288 142
= 707 1
= 1564 1
subst 3530 142 8 2411 4674
= 3890 18
= 2158 2478
imp 11007 89
all 11008
imp 11009 89
+ 2483 707
= 17 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 11010 11016
imp 11017 89
imp 11018 89
imp 2476 11019
imp 11020 89
imp 11021 89
imp 356 11022
imp 11023 89
imp 11024 89
imp 339 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
= 2436 2518
imp 11034 89
all 11035
imp 11036 89
+ 2523 714
= 17 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11037 11043
imp 11044 89
imp 11045 89
imp 2514 11046
imp 11047 89
imp 11048 89
imp 356 11049
imp 11050 89
imp 11051 89
imp 339 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 5192 2347
imp 11060 11061
= 757 2559
imp 11063 89
all 11064
imp 11065 89
+ 2564 142
= 17 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11066 11072
imp 11073 89
imp 11074 89
imp 2555 11075
imp 11076 89
imp 11077 89
imp 356 11078
imp 11079 89
imp 11080 89
imp 339 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 3163 119
imp 11089 11090
all 11091
all 11092
= 757 3289
imp 11094 89
all 11095
imp 11096 89
+ 3294 142
= 17 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
imp 11105 89
imp 3286 11106
imp 11107 89
imp 11108 89
imp 356 11109
imp 11110 89
imp 11111 89
imp 339 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 3317 119
imp 11120 11121
all 11122
all 11123
imp 11124 89
imp 11093 11125
mp 11093 2411 2411
intro 11127
intro 11128
mp 11126 2411 11129
intro 11130
dne 11131
spec 11092 127 11132
spec 11062 5 11133
mp 11033 11134 2411
mp 2506 11135 2411
refl 127
law 11137
subst 7253 127 5 11136 11138
= 25 18
= 1599 5720
imp 11141 89
all 11142
imp 11143 89
+ 5725 288
= 17 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 11144 11150
imp 11151 89
imp 11152 89
imp 5718 11153
imp 11154 89
imp 11155 89
imp 356 11156
imp 11157 89
imp 11158 89
imp 339 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
= 2158 10957
imp 11168 89
all 11169
imp 11170 89
+ 10962 707
= 17 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11171 11177
imp 11178 89
imp 11179 89
imp 10955 11180
imp 11181 89
imp 11182 89
imp 356 11183
imp 11184 89
imp 11185 89
imp 339 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 10985 3164
imp 11194 11195
mp 11124 2411 2411
intro 11197
intro 11198
mp 11126 2411 11199
intro 11200
dne 11201
spec 11123 17 11202
spec 11196 1 11203
mp 11167 11204 2411
mp 9026 11205 2411
subst 1834 17 1 11206 5051
refl 8
law 11208
subst 11140 1 17 11207 11209
subst 11006 5 127 11139 11210
subst 11004 8 142 11005 11211
subst 11003 8752 142 11212 2411
intro 11213
mp 10909 2411 2411
intro 11215
intro 11216
mp 10911 2411 11217
intro 11218
dne 11219
mp 10909 11214 11220
intro 11221
mp 9026 2411 2411
intro 11223
intro 11224
mp 10911 2411 11225
intro 11226
dne 11227
mp 9026 11222 11228
intro 11229
mp 10912 2411 2411
intro 11231
intro 11232
mp 10914 2411 11233
intro 11234
dne 11235
mp 10912 11230 11236
intro 11237
mp 2506 2411 2411
intro 11239
intro 11240
mp 10914 2411 11241
intro 11242
dne 11243
mp 2506 11238 11244
intro 11245
mp 10915 11246 2411
mp 11002 2411 11247
intro 11248
gen 11249
mp 10917 2411 11250
intro 11251
dne 11252
mp 11001 2411 11253
intro 11254
gen 11255
mp 10920 11000 11256
intro 11257
dne 11258
intro 11259
mp 10881 2411 2411
intro 11261
intro 11262
mp 10883 2411 11263
intro 11264
dne 11265
mp 10881 11260 11266
intro 11267
mp 4144 2411 2411
intro 11269
intro 11270
mp 10883 2411 11271
intro 11272
dne 11273
mp 4144 11268 11274
intro 11275
mp 10884 2411 2411
intro 11277
intro 11278
mp 10886 2411 11279
intro 11280
dne 11281
mp 10884 11276 11282
intro 11283
mp 4106 2411 2411
intro 11285
intro 11286
mp 10886 2411 11287
intro 11288
dne 11289
mp 4106 11284 11290
intro 11291
mp 10887 11292 2411
mp 10908 2411 11293
intro 11294
gen 11295
mp 10889 2411 11296
intro 11297
dne 11298
mp 37 2411 11299
intro 11300
gen 11301
mp 10892 10907 11302
intro 11303
dne 11304
intro 11305
intro 11306
gen 11307
gen 11308
mp 10810 10880 11309
intro 11310
intro 11311
gen 11312
mp 10815 10873 11313
mp 1562 10779 11314
intro 11315
imp 10892 89
imp 5841 10910
imp 11318 89
imp 11319 89
imp 5082 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
* 758 17
s 11329
= 7 11330
imp 11331 89
all 11332
imp 11333 89
* 1 11330
+ 11335 5
= 127 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11334 11341
imp 11342 89
imp 11343 89
all 11344
= 288 495
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 484 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
all 11355
spec 512 5 2411
spec 11356 1 11357
spec 510 127 11358
= 288 8
imp 11360 89
imp 9026 11361
imp 11362 89
imp 11363 89
imp 2506 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
* 1412 127
s 11373
= 7 11374
imp 11375 89
all 11376
imp 11377 89
* 1 11374
+ 11379 5
= 142 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11378 11385
imp 11386 89
imp 11387 89
all 11388
imp 942 89
all 11390
imp 11391 89
= 707 495
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 484 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
all 11402
spec 512 17 2411
spec 11403 5 11404
spec 11392 756 11405
= 707 8
imp 11407 89
imp 10985 11408
imp 11409 89
imp 11410 89
imp 5165 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
= 288 25
imp 11420 89
imp 9026 11421
imp 11422 89
imp 11423 89
imp 5109 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
spec 11417 5 2411
spec 11427 1 2411
= 288 332
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 330 11436
imp 11437 89
= 288 349
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 347 11443
imp 11444 89
= 885 371
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 369 11450
imp 11451 89
= 885 386
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 384 11457
imp 11458 89
= 885 404
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 402 11464
imp 11465 89
imp 11459 11466
imp 11452 11467
imp 2193 11468
all 11469
all 11470
all 11471
= 288 10618
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 10617 11477
imp 11478 89
imp 11479 89
imp 11472 11480
imp 11481 89
imp 11482 89
imp 11445 11483
imp 11484 89
imp 11485 89
imp 11438 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
spec 5080 127 2411
* 51 127
s 11493
= 246 11494
imp 11495 89
all 11496
imp 11497 89
* 1 11494
+ 11499 0
= 142 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11498 11505
imp 11506 89
* 340 127
s 11508
= 341 11509
imp 11510 89
all 11511
imp 11512 89
* 1 11509
+ 11514 51
= 142 11515
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 11513 11520
imp 11521 89
* 357 707
s 11523
= 184 11524
imp 11525 89
all 11526
imp 11527 89
* 1 11524
+ 11529 17
= 714 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
* 358 707
s 11538
= 7 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 5
= 714 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
* 396 707
s 11553
= 395 11554
imp 11555 89
all 11556
imp 11557 89
* 1 11554
+ 11559 18
= 714 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11558 11565
imp 11566 89
imp 11552 11567
imp 11537 11568
imp 1367 11569
all 11570
all 11571
all 11572
* 1372 127
s 11574
= 184 11575
imp 11576 89
all 11577
imp 11578 89
* 1 11575
+ 11580 17
= 142 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11579 11586
imp 11587 89
imp 11588 89
imp 11573 11589
imp 11590 89
imp 11591 89
imp 11522 11592
imp 11593 89
imp 11594 89
imp 11507 11595
imp 11596 89
spec 11489 17 2411
mp 11507 2411 2411
mp 11522 2411 2411
+ 962 1
= 11601 5559
imp 11602 89
all 11603
imp 11604 89
* 756 714
s 11606
= 860 11607
imp 11608 89
all 11609
imp 11610 89
* 1 11607
+ 11612 127
= 885 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11611 11618
imp 11619 89
* 962 714
s 11621
= 7 11622
imp 11623 89
all 11624
imp 11625 89
* 1 11622
+ 11627 5
= 885 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11626 11633
imp 11634 89
s 150
+ 11636 1
* 1333 714
s 11638
= 11637 11639
imp 11640 89
all 11641
imp 11642 89
* 1 11639
+ 11644 150
= 885 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11643 11650
imp 11651 89
imp 11635 11652
imp 11620 11653
imp 11605 11654
+ 1044 1
= 11656 3287
imp 11657 89
all 11658
imp 11659 89
* 758 885
s 11661
= 184 11662
imp 11663 89
all 11664
imp 11665 89
* 1 11662
+ 11667 17
= 918 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11666 11673
imp 11674 89
* 1044 885
s 11676
= 7 11677
imp 11678 89
all 11679
imp 11680 89
* 1 11677
+ 11682 5
= 918 11683
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 11681 11688
imp 11689 89
* 1045 885
s 11691
= 395 11692
imp 11693 89
all 11694
imp 11695 89
* 1 11692
+ 11697 18
= 918 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11696 11703
imp 11704 89
imp 11690 11705
imp 11675 11706
imp 11660 11707
all 11708
* 357 918
s 11710
= 184 11711
imp 11712 89
all 11713
imp 11714 89
* 1 11711
+ 11716 17
= 2189 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 11715 11722
imp 11723 89
* 358 918
s 11725
= 7 11726
imp 11727 89
all 11728
imp 11729 89
* 1 11726
+ 11731 5
= 2189 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11730 11737
imp 11738 89
* 396 918
s 11740
= 395 11741
imp 11742 89
all 11743
imp 11744 89
* 1 11741
+ 11746 18
= 2189 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11745 11752
imp 11753 89
imp 11739 11754
imp 11724 11755
imp 5752 11756
all 11757
all 11758
spec 11759 17 2411
spec 11709 5 11760
spec 11655 1 11761
= 3829 1654
imp 11763 89
all 11764
imp 11765 89
= 11601 2189
imp 11767 89
all 11768
imp 11769 89
+ 2189 1
= 11771 5
imp 11772 89
all 11773
imp 11774 89
= 11601 5
imp 11776 89
all 11777
imp 11778 89
imp 11775 11779
imp 11770 11780
= 11656 17
imp 11782 89
all 11783
imp 11784 89
= 11656 5
imp 11786 89
all 11787
imp 11788 89
imp 123 11789
imp 11785 11790
all 11791
s 183
spec 140 11793 2411
spec 11792 885 11794
spec 11781 1032 11795
mp 1367 11796 2411
= 2556 1654
imp 11798 89
all 11799
imp 11800 89
= 3829 1403
imp 11802 89
all 11803
imp 11804 89
= 11771 2516
imp 11806 89
all 11807
imp 11808 89
= 2676 5
imp 11810 89
all 11811
imp 11812 89
imp 11813 11775
imp 11809 11814
+ 1702 1
= 11816 17
imp 11817 89
all 11818
imp 11819 89
= 11816 5
imp 11821 89
all 11822
imp 11823 89
imp 123 11824
imp 11820 11825
all 11826
spec 140 885 2411
spec 11827 1031 11828
spec 11815 1032 11829
spec 117 885 2411
mp 11805 11830 11831
= 2556 1403
imp 11833 89
all 11834
imp 11835 89
= 2676 2516
imp 11837 89
all 11838
imp 11839 89
imp 11813 11813
imp 11840 11841
= 2806 17
imp 11843 89
all 11844
imp 11845 89
= 2806 5
imp 11847 89
all 11848
imp 11849 89
imp 123 11850
imp 11846 11851
all 11852
spec 140 1031 2411
spec 11853 1031 11854
spec 11842 1032 11855
spec 107 1031 2411
mp 11836 11856 11857
spec 117 1031 2411
mp 11801 11858 11859
mp 11801 11832 11860
mp 11766 11797 11861
mp 1658 11762 11862
mp 11537 11863 2411
mp 11552 11864 2411
intro 11865
intro 11866
intro 11867
gen 11868
gen 11869
gen 11870
mp 11573 2411 11871
mp 11588 11872 2411
intro 11873
mp 11591 11600 11874
intro 11875
mp 11594 11599 11876
intro 11877
mp 11597 11598 11878
intro 11879
mp 11491 11492 11880
intro 11881
mp 5082 2411 11882
imp 4110 11468
all 11884
all 11885
all 11886
= 184 4116
imp 11888 89
all 11889
imp 11890 89
+ 4121 17
= 288 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11891 11897
imp 11898 89
imp 11899 89
imp 11887 11900
imp 11901 89
imp 11902 89
imp 11445 11903
imp 11904 89
imp 11905 89
imp 11438 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
spec 5839 127 2411
imp 1407 11569
all 11913
all 11914
all 11915
imp 11916 11388
imp 11917 89
imp 11918 89
imp 11522 11919
imp 11920 89
imp 11921 89
imp 11507 11922
imp 11923 89
spec 11909 17 2411
= 11601 2516
imp 11926 89
all 11927
imp 11928 89
imp 11813 11779
imp 11929 11930
spec 11792 1031 11794
spec 11931 1032 11932
mp 1407 11933 2411
mp 11801 11934 11859
mp 1658 11762 11935
mp 11537 11936 2411
mp 11552 11937 2411
intro 11938
intro 11939
intro 11940
gen 11941
gen 11942
gen 11943
mp 11916 2411 11944
mp 11387 11945 2411
intro 11946
mp 11918 11600 11947
intro 11948
mp 11921 11599 11949
intro 11950
mp 11924 11925 11951
intro 11952
mp 11911 11912 11953
intro 11954
mp 5841 2411 11955
* 1663 127
s 11957
= 395 11958
imp 11959 89
all 11960
imp 11961 89
* 1 11958
+ 11963 18
= 142 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11962 11969
imp 11970 89
= 1599 11958
imp 11972 89
all 11973
imp 11974 89
+ 11963 288
= 142 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
* 5568 142
s 11984
= 2158 11985
imp 11986 89
all 11987
imp 11988 89
* 1 11985
+ 11990 707
= 288 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11989 11996
imp 11997 89
= 7 11985
imp 11999 89
all 12000
imp 12001 89
+ 11990 5
= 288 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12002 12008
imp 12009 89
imp 12010 3675
imp 11998 12011
* 5676 288
s 12013
= 184 12014
imp 12015 89
all 12016
imp 12017 89
* 1 12014
+ 12019 17
= 707 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12018 12025
imp 12026 89
= 7 12014
imp 12028 89
all 12029
imp 12030 89
+ 12019 5
= 707 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 119
imp 12027 12040
all 12041
= 7 11524
imp 12043 89
all 12044
imp 12045 89
+ 11529 5
= 714 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12046 12052
imp 12053 89
imp 12054 119
imp 11537 12055
all 12056
all 12057
= 885 812
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 811 12063
imp 12064 89
imp 12065 119
imp 11452 12066
all 12067
all 12068
all 12069
spec 825 127 2411
spec 12070 17 12071
spec 12058 1044 12072
spec 12042 142 12073
spec 12012 8 12074
mp 11983 12075 2411
+ 1412 1
= 12077 1412
imp 12078 89
all 12079
imp 12080 89
+ 1324 1
= 12082 1324
imp 12083 89
all 12084
imp 12085 89
* 953 142
s 12087
= 860 12088
imp 12089 89
all 12090
imp 12091 89
* 1 12088
+ 12093 127
= 288 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12092 12099
imp 12100 89
* 1324 142
s 12102
= 7 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 5
= 288 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
= 11637 11985
imp 12117 89
all 12118
imp 12119 89
+ 11990 150
= 288 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12120 12126
imp 12127 89
imp 12116 12128
imp 12101 12129
imp 12086 12130
+ 1032 1
= 12132 1032
imp 12133 89
all 12134
imp 12135 89
* 1031 288
s 12137
= 184 12138
imp 12139 89
all 12140
imp 12141 89
* 1 12138
+ 12143 17
= 707 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
* 1032 288
s 12152
= 7 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 5
= 707 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
= 395 12014
imp 12167 89
all 12168
imp 12169 89
+ 12019 18
= 707 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12170 12176
imp 12177 89
imp 12166 12178
imp 12151 12179
imp 12136 12180
all 12181
imp 1658 11569
all 12183
all 12184
spec 12185 288 2411
spec 12182 5 12186
spec 12131 1 12187
spec 107 1044 2411
mp 12081 12188 12189
mp 11588 12190 2411
mp 11387 12191 2411
mp 11971 12076 12192
mp 10909 11956 12193
intro 12194
mp 11319 11883 12195
intro 12196
mp 11322 11431 12197
intro 12198
mp 11429 11430 12199
intro 12200
mp 11419 2411 12201
intro 12202
gen 12203
mp 11389 11406 12204
intro 12205
dne 12206
mp 11372 2411 12207
intro 12208
gen 12209
mp 11345 11359 12210
intro 12211
dne 12212
intro 12213
mp 1348 2411 2411
intro 12215
intro 12216
mp 1350 2411 12217
intro 12218
dne 12219
mp 1348 12214 12220
intro 12221
mp 1332 2411 2411
intro 12223
intro 12224
mp 1350 2411 12225
intro 12226
dne 12227
mp 1332 12222 12228
intro 12229
mp 1351 2411 2411
intro 12231
intro 12232
mp 1353 2411 12233
intro 12234
dne 12235
mp 1351 12230 12236
intro 12237
mp 356 2411 2411
intro 12239
intro 12240
mp 1353 2411 12241
intro 12242
dne 12243
mp 356 12238 12244
intro 12245
mp 1354 2411 2411
intro 12247
intro 12248
mp 1356 2411 12249
intro 12250
dne 12251
mp 1354 12246 12252
intro 12253
mp 339 2411 2411
intro 12255
intro 12256
mp 1356 2411 12257
intro 12258
dne 12259
mp 339 12254 12260
intro 12261
mp 1357 12262 2411
mp 11328 2411 12263
intro 12264
gen 12265
mp 1359 2411 12266
intro 12267
dne 12268
mp 11317 2411 12269
intro 12270
gen 12271
mp 1362 2411 12272
intro 12273
dne 12274
intro 12275
gen 12276
gen 12277
mp 1458 11316 12278
intro 12279
= 5 51
= 17 51
* 340 17
s 12283
= 757 12284
imp 12285 89
all 12286
imp 12287 89
* 1 12284
+ 12289 142
= 127 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12288 12295
imp 12296 89
= 7 12284
imp 12298 89
all 12299
imp 12300 89
+ 12289 5
= 127 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12301 12307
imp 12308 89
imp 12309 3164
imp 12297 12310
= 184 11509
imp 12312 89
all 12313
imp 12314 89
+ 11514 17
= 142 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12315 12321
imp 12322 89
= 7 11509
imp 12324 89
all 12325
imp 12326 89
+ 11514 5
= 142 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 119
imp 12323 12336
all 12337
= 707 371
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 369 12343
imp 12344 89
= 707 812
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 811 12350
imp 12351 89
imp 12352 119
imp 12345 12353
all 12354
all 12355
all 12356
spec 825 5 2411
spec 12357 1 12358
spec 823 51 12359
spec 12338 17 12360
spec 12311 51 12361
mp 1305 12362 2411
mp 356 12363 2411
intro 12364
mp 1305 2411 2411
intro 12366
intro 12367
mp 1307 2411 12368
intro 12369
dne 12370
mp 1305 12365 12371
intro 12372
mp 445 2411 2411
intro 12374
intro 12375
mp 1307 2411 12376
intro 12377
dne 12378
mp 445 12373 12379
intro 12380
mp 1308 2411 2411
intro 12382
intro 12383
mp 1310 2411 12384
intro 12385
dne 12386
mp 1308 12381 12387
intro 12388
mp 1310 2411 12241
intro 12390
dne 12391
mp 356 12389 12392
intro 12393
mp 1311 2411 2411
intro 12395
intro 12396
mp 1313 2411 12397
intro 12398
dne 12399
mp 1311 12394 12400
intro 12401
mp 1313 2411 12257
intro 12403
dne 12404
mp 339 12402 12405
intro 12406
mp 1314 12407 2411
mp 12282 2411 12408
intro 12409
gen 12410
mp 1316 2411 12411
intro 12412
dne 12413
mp 12281 2411 12414
intro 12415
gen 12416
mp 1319 2411 12417
intro 12418
dne 12419
intro 12420
gen 12421
mp 1323 12280 12422
intro 12423
* 51 17
s 12425
= 757 12426
imp 12427 89
all 12428
imp 12429 89
* 1 12426
+ 12431 142
= 127 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12430 12437
imp 12438 89
= 7 12426
imp 12440 89
all 12441
imp 12442 89
+ 12431 5
= 127 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
imp 12451 3164
imp 12439 12452
= 184 11494
imp 12454 89
all 12455
imp 12456 89
+ 11499 17
= 142 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 12457 12463
imp 12464 89
= 7 11494
imp 12466 89
all 12467
imp 12468 89
+ 11499 5
= 142 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12469 12475
imp 12476 89
imp 12477 119
imp 12465 12478
all 12479
spec 823 0 12359
spec 12480 17 12481
spec 12453 0 12482
mp 1276 12483 2411
mp 339 12484 2411
intro 12485
mp 1276 2411 2411
intro 12487
intro 12488
mp 1278 2411 12489
intro 12490
dne 12491
mp 1276 12486 12492
intro 12493
mp 417 2411 2411
intro 12495
intro 12496
mp 1278 2411 12497
intro 12498
dne 12499
mp 417 12494 12500
intro 12501
mp 1279 2411 2411
intro 12503
intro 12504
mp 1281 2411 12505
intro 12506
dne 12507
mp 1279 12502 12508
intro 12509
mp 1281 2411 12241
intro 12511
dne 12512
mp 356 12510 12513
intro 12514
mp 1282 2411 2411
intro 12516
intro 12517
mp 1284 2411 12518
intro 12519
dne 12520
mp 1282 12515 12521
intro 12522
mp 1284 2411 12257
intro 12524
dne 12525
mp 339 12523 12526
intro 12527
mp 1285 12528 2411
mp 1833 2411 12529
intro 12530
gen 12531
mp 1287 2411 12532
intro 12533
dne 12534
mp 1853 2411 12535
intro 12536
gen 12537
mp 1290 2411 12538
intro 12539
dne 12540
intro 12541
gen 12542
mp 1293 12424 12543
intro 12544
spec 1169 5 5877
+ 288 526
= 5903 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 5917 5910
imp 12554 12555
+ 288 1205
= 12557 1217
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
= 12557 1208
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 1215 12571
imp 12564 12572
all 12573
spec 1202 5 5938
spec 12574 17 12575
spec 12556 0 12576
= 1160 12547
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 5917 12584
spec 1226 17 5951
spec 12585 5 12586
imp 5995 5917
imp 3257 12588
spec 5983 17 5985
spec 12589 5 12590
mp 1247 2411 2411
intro 12592
intro 12593
mp 1249 2411 12594
intro 12595
dne 12596
mp 1246 12597 6062
intro 12598
dne 12599
mp 296 12591 12600
mp 1182 12601 2411
mp 5894 12587 12602
mp 5949 12577 12603
spec 1239 17 6023
mp 1249 2411 6083
intro 12606
dne 12607
mp 300 12605 12608
mp 5876 12604 12609
mp 5886 12546 12610
mp 275 2411 12611
mp 296 2411 12600
imp 2027 300
imp 292 12614
all 12615
imp 12616 89
imp 3257 12617
imp 12618 89
imp 12619 89
imp 283 12620
mp 12619 2411 2411
intro 12622
intro 12623
mp 12621 2411 12624
intro 12625
dne 12626
mp 12616 2411 2411
intro 12628
intro 12629
mp 12618 12627 12630
intro 12631
dne 12632
spec 12615 1 12633
+ 288 69
= 12635 5869
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
spec 1169 127 5877
= 12635 5942
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
+ 707 163
= 12651 12547
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
= 12651 5449
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 5917 12665
imp 12658 12666
+ 714 1205
= 12668 1217
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
= 12668 1208
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 1215 12682
imp 12675 12683
all 12684
spec 1202 127 5938
spec 12685 17 12686
spec 12667 0 12687
+ 288 70
= 5868 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
spec 12585 127 12586
= 7217 5973
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 5917
imp 6146 12705
= 526 714
imp 12707 89
all 12708
imp 12709 89
+ 127 3399
+ 17 3401
= 12711 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 1215
imp 12710 12720
all 12721
spec 1236 142 5984
spec 12722 17 12723
spec 12706 127 12724
mp 292 12725 2411
= 4923 5973
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
+ 707 3513
= 6006 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12733 12741
+ 17 3399
= 12743 4952
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12719 12750
all 12751
spec 1227 142 2411
spec 12752 127 12753
spec 12742 17 12754
mp 4911 12755 2411
mp 7214 12726 12756
mp 12696 12697 12757
mp 12650 12688 12758
mp 300 12605 2411
mp 5876 12759 12760
mp 12642 12643 12761
mp 296 12634 12762
mp 292 12763 2411
intro 12764
intro 12765
gen 12766
mp 1252 12613 12767
intro 12768
mp 1255 12612 12769
intro 12770
intro 12771
intro 12772
gen 12773
gen 12774
gen 12775
gen 12776
mp 1264 12545 12777
intro 12778
+ 0 1207
= 1206 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
= 5464 1161
imp 12788 89
all 12789
imp 12790 89
spec 12785 0 2411
= 5458 5869
spec 12789 1 2411
= 163 1
+ 0 163
= 1 12796
= 12796 1
+ 0 6284
spec 3 6284 2411
= 12796 2
refl 5869
law 12802
subst 12801 70 6284 6291 12803
subst 12798 12799 6284 12800 12804
subst 12797 5869 6284 12805 12803
subst 12795 6284 5869 12806 6291
subst 6287 70 5 2411 6293
subst 1925 70 5869 12807 12808
subst 5466 5 5869 12809 5476
mp 12793 12794 12810
intro 12811
mp 12791 12792 12812
intro 12813
mp 12787 2411 12814
intro 12815
gen 12816
mp 260 2411 12817
intro 12818
dne 12819
intro 12820
gen 12821
gen 12822
mp 1241 12779 12823
intro 12824
+ 127 4731
= 5962 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
+ 142 3513
= 7217 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
+ 707 3399
+ 288 3401
= 12842 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
* 714 571
+ 288 12851
= 12852 12834
imp 12853 89
all 12854
imp 12855 89
spec 12848 69 2411
* 707 69
+ 142 12858
* 707 70
+ 127 12860
= 12859 12861
spec 12854 70 2411
= 12852 1
* 6126 5
+ 142 12865
* 1760 17
+ 288 12867
= 12868 1
+ 288 6126
= 12870 1
= 5962 1
+ 127 6511
* 1760 5
+ 142 12874
= 12875 1
* 17 707
* 1 12877
+ 12878 127
* 714 163
+ 142 12880
= 1 12881
= 12881 1
+ 127 12878
spec 8769 12878 8770
= 12881 143
= 12880 1
* 707 6284
* 714 6385
= 12889 1
* 1 6126
* 5 1760
= 12892 59
spec 4709 17 4710
refl 12891
law 12895
subst 12893 6126 12877 12894 12896
* 4732 17
* 5 714
* 12899 1
* 5 3513
= 12900 12901
spec 85 707 6773
spec 12902 17 12903
* 4731 17
* 4922 127
= 12906 6288
spec 4709 1 4710
refl 12905
law 12909
subst 12907 4731 4732 12908 12910
= 1 12906
* 4922 1
* 714 59
= 12913 12914
* 3399 1
* 885 59
= 12916 12917
all 12918
spec 86 707 2411
spec 12919 1 12920
spec 12915 17 12921
subst 12912 12905 12888 12922 12910
subst 12890 12905 12898 12911 12923
subst 12890 12898 12891 12904 12924
subst 12890 12891 12878 12897 12925
= 12880 3513
refl 12860
law 12928
subst 12927 70 6284 6291 12929
subst 12887 12888 12878 12926 12930
refl 12861
law 12932
subst 12886 12860 12878 12931 12933
subst 12883 12884 12879 12885 12934
subst 12882 12861 12879 12935 12933
= 12875 143
= 12874 1
* 12877 1
* 127 714
* 12940 5
= 12941 1
* 17 4732
* 127 12899
= 12944 1
* 6284 707
spec 6802 707 6803
* 70 707
* 163 714
= 12949 4708
refl 12948
law 12951
subst 12950 70 6284 6291 12952
= 1 12949
spec 6669 707 6813
subst 12954 12948 12943 12955 12952
subst 12945 12948 12946 12953 12956
subst 12945 12946 12878 12947 12957
* 17 4731
* 127 4922
= 12960 526
refl 12959
law 12962
subst 12961 4731 4732 12908 12963
* 12940 1
* 127 3513
= 12965 12966
spec 6811 707 6812
spec 12967 1 12968
subst 12942 12959 12943 12964 12969
subst 12942 12943 12878 12958 12970
= 12874 64
refl 6511
law 12973
subst 12972 6126 12877 12894 12974
subst 12938 12939 12878 12971 12975
refl 12873
law 12977
subst 12937 6511 12878 12976 12978
subst 12876 12884 12879 12885 12979
subst 12876 12879 12861 12936 12980
+ 142 64
= 5962 12982
= 1 1760
refl 6126
law 12985
subst 12984 6126 288 2411 12986
refl 1175
law 12988
subst 12983 288 6126 12987 12989
subst 12872 12873 12861 12981 12990
subst 12871 1175 12861 12991 2411
+ 288 6284
= 12868 12993
refl 12866
law 12995
subst 12994 6126 288 2411 12996
subst 12869 1173 12861 12992 12997
* 5 12877
+ 12999 142
= 1 12868
+ 142 12999
spec 8686 12999 8687
= 12868 7854
= 12867 1
* 12877 5
* 12940 17
= 13007 1
* 17 4677
* 127 4688
= 13010 1
* 6596 707
= 6795 6818
spec 6670 17 6671
spec 13013 707 13014
* 69 707
* 571 714
= 13017 4708
spec 6289 5 6290
refl 13016
law 13020
subst 13018 69 6596 13019 13021
= 1 13017
= 2001 6750
spec 6811 5 6812
spec 13024 707 13025
subst 13023 13016 13009 13026 13021
subst 13011 13016 13012 13022 13027
subst 13011 13012 12999 13015 13028
* 17 3381
* 127 3386
= 13031 526
refl 13030
law 13033
subst 13032 3381 4677 4711 13034
spec 12967 5 12968
subst 13008 13030 13009 13035 13036
subst 13008 13009 12999 13029 13037
= 12867 6284
refl 12865
law 13040
subst 13039 6126 12877 12894 13041
subst 13005 13006 12999 13038 13042
subst 13004 12865 12999 13043 12996
subst 12869 13002 13000 13003 13044
subst 13001 12866 13000 13045 12996
= 12852 7854
= 12851 1
* 707 6596
* 714 2047
= 13050 1
* 5 6126
* 17 1760
= 13053 70
refl 13052
law 13055
subst 13054 6126 12877 12894 13056
* 4677 17
* 4688 1
* 17 3513
= 13059 13060
spec 6670 707 6671
spec 13061 17 13062
* 3381 17
* 3386 127
= 13065 6288
refl 13064
law 13067
subst 13066 3381 4677 4711 13068
= 1 13065
* 3386 1
* 714 70
= 13071 13072
spec 12919 5 12920
spec 13073 17 13074
subst 13070 13064 13049 13075 13068
subst 13051 13064 13058 13069 13076
subst 13051 13058 13052 13063 13077
subst 13051 13052 12999 13057 13078
= 12851 3513
refl 12858
law 13081
subst 13080 69 6596 13019 13082
subst 13048 13049 12999 13079 13083
refl 12859
law 13085
subst 13047 12858 12999 13084 13086
subst 12864 13002 13000 13003 13087
subst 12864 13000 12866 13046 13088
subst 12864 12866 12861 12998 13089
mp 12862 12863 13090
intro 13091
mp 12856 12857 13092
intro 13093
mp 12850 2411 13094
intro 13095
gen 13096
mp 1178 2411 13097
intro 13098
dne 13099
mp 12841 2411 13100
intro 13101
gen 13102
mp 1181 2411 13103
intro 13104
dne 13105
mp 12833 2411 13106
intro 13107
gen 13108
mp 1231 2411 13109
intro 13110
dne 13111
intro 13112
intro 13113
gen 13114
gen 13115
gen 13116
gen 13117
mp 1238 12825 13118
intro 13119
spec 7212 1 2411
= 1208 1206
spec 5956 5 2411
+ 142 6504
= 1 13124
refl 1206
law 13126
subst 13125 1206 1208 2411 13127
mp 13122 13123 13128
intro 13129
mp 5958 13121 13130
intro 13131
mp 7214 2411 13132
intro 13133
gen 13134
mp 1211 2411 13135
intro 13136
dne 13137
mp 5961 2411 13138
intro 13139
gen 13140
mp 1214 2411 13141
intro 13142
dne 13143
intro 13144
gen 13145
gen 13146
gen 13147
mp 1228 13120 13148
intro 13149
= 4903 12826
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
= 4923 12834
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
+ 714 3399
= 13165 12843
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
+ 885 3411
+ 707 3413
= 13173 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
* 885 148
+ 714 13182
= 13183 12843
imp 13184 89
all 13185
imp 13186 89
spec 13179 150 2411
* 714 150
+ 707 13189
* 714 25
+ 142 13191
= 13190 13192
spec 13185 25 2411
= 13183 1
+ 707 1760
+ 13196 4922
+ 714 9127
+ 13198 4796
= 13199 1
+ 288 3386
+ 13201 4922
+ 707 3410
+ 13203 4796
= 13204 1
+ 7217 3386
+ 707 4796
+ 13207 3410
= 13208 1
+ 12834 3386
+ 288 3399
+ 13211 3410
= 13212 1
+ 4688 142
+ 4708 13214
* 885 150
+ 288 13216
= 1 13217
= 13217 1
+ 4708 4688
+ 142 13220
* 5 885
+ 13222 3541
+ 288 13223
= 13224 1
+ 142 4688
+ 4708 13226
+ 288 3541
+ 13222 13228
+ 13222 1
= 13229 13230
spec 8686 4688 8687
refl 13227
law 13233
subst 13231 13226 13214 13232 13234
+ 288 13230
+ 13222 7854
= 13236 13237
+ 707 8
+ 5 7859
= 13239 13240
all 13241
spec 34 142 2411
spec 13242 4708 13243
spec 13238 4688 13244
subst 13225 13227 13215 13235 13245
= 13217 7854
= 13216 1
* 714 42
* 885 5462
= 13250 1
+ 3513 3386
+ 3399 3410
= 13253 1
+ 4708 3386
+ 13222 3410
= 13256 13230
* 1 885
= 3401 13258
spec 66 714 2411
spec 13259 17 13260
refl 13255
law 13262
subst 13257 3386 4688 13261 13263
+ 1 3410
= 13253 13265
spec 13259 1 13260
refl 13252
law 13268
subst 13266 3513 4708 13267 13269
subst 13254 13255 13220 13264 13270
* 885 8
+ 3399 3401
= 13272 13273
* 918 8
+ 3411 3413
= 13275 13276
all 13277
spec 74 714 2411
spec 13278 1 13279
spec 13274 17 13280
subst 13251 13252 13220 13271 13281
= 13216 3401
spec 3891 1 3892
refl 13191
law 13285
subst 13283 25 42 13284 13286
subst 13248 13249 13220 13282 13287
refl 13192
law 13289
subst 13247 13191 13220 13288 13290
subst 13219 13221 13215 13246 13291
subst 13218 13192 13215 13292 13290
+ 4708 142
+ 13294 4688
+ 13222 288
+ 13296 3541
= 13297 1
+ 13296 1
= 13299 13237
* 17 918
+ 13301 5
+ 13302 1
+ 13301 8
= 13303 13304
all 13305
spec 23 4708 2411
spec 13306 142 13307
spec 13300 4688 13308
subst 13298 13227 13215 13235 13309
+ 13294 3386
+ 13296 3410
= 13312 13299
refl 13311
law 13314
subst 13313 3386 4688 13261 13315
= 13212 13265
= 13211 1
+ 142 4708
spec 8686 4708 8687
= 13211 7854
refl 12834
law 13322
subst 13321 3513 4708 13267 13323
subst 13318 13319 13294 13320 13324
refl 13210
law 13326
subst 13317 12834 13294 13325 13327
subst 13213 13311 13295 13316 13328
subst 13213 13295 13215 13310 13329
subst 13213 13215 13192 13293 13330
= 13208 13265
refl 13206
law 13333
subst 13332 7217 12834 2411 13334
subst 13209 13210 13192 13331 13335
+ 4688 288
+ 12899 13337
= 1 13208
+ 12899 288
+ 13340 4688
* 17 885
+ 13342 707
+ 13343 3541
= 13344 1
+ 288 4688
+ 12899 13346
+ 707 3541
+ 13342 13348
+ 13342 1
= 13349 13350
= 7859 5227
spec 15 288 2411
spec 13352 4688 13353
refl 13347
law 13355
subst 13351 13346 13337 13354 13356
+ 13343 1
+ 13342 7859
= 13358 13359
* 127 918
+ 13361 5
+ 13362 1
+ 13361 8
= 13363 13364
all 13365
spec 23 12899 2411
spec 13366 288 13367
spec 13360 4688 13368
subst 13345 13347 13338 13357 13369
+ 13340 3386
+ 13343 3410
= 13372 13358
refl 13371
law 13374
subst 13373 3386 4688 13261 13375
= 13207 1
+ 288 12899
spec 13352 12899 13353
= 13207 7859
spec 13259 5 13260
refl 7217
law 13382
subst 13380 4922 12899 13381 13383
subst 13377 13378 13340 13379 13384
subst 13332 7217 13340 13385 13334
subst 13209 13371 13341 13376 13386
subst 13209 13341 13338 13370 13387
subst 13339 13206 13338 13388 13334
+ 13337 12899
+ 3541 707
+ 13391 13342
= 13392 1
+ 4688 13340
+ 3541 13350
+ 3541 1
+ 13342 13396
= 13395 13397
* 142 918
+ 13399 8
+ 13399 1
+ 5 13401
= 13400 13402
all 13403
spec 34 4688 2411
spec 13404 12899 13405
spec 13398 288 13406
+ 4688 13378
+ 707 13342
+ 3541 13409
= 13410 13396
refl 13408
law 13412
subst 13411 13378 13340 13379 13413
+ 13391 1
+ 3541 7859
= 13415 13416
+ 13399 5
+ 13418 1
= 13419 13400
all 13420
spec 23 4688 2411
spec 13421 288 13422
spec 13417 12899 13423
subst 13393 13408 13394 13414 13424
subst 13393 13394 13338 13407 13425
+ 13337 4922
+ 13391 4796
= 13428 13415
refl 13427
law 13430
subst 13429 4922 12899 13381 13431
+ 1 4796
= 13204 13433
= 13203 1
= 13203 7859
refl 13201
law 13437
subst 13436 3386 4688 13261 13438
subst 13435 13346 13337 13354 13439
refl 13202
law 13441
subst 13434 13201 13337 13440 13442
subst 13205 13427 13390 13432 13443
subst 13205 13390 13338 13426 13444
subst 13205 13338 13206 13389 13445
subst 13205 13206 13192 13336 13446
= 13199 13433
refl 13197
law 13449
subst 13448 13196 13201 2411 13450
subst 13200 13202 13192 13447 13451
+ 12940 707
+ 12899 13453
= 1 13199
+ 13453 12899
* 142 885
+ 13457 714
+ 13458 13342
= 13459 1
+ 12899 707
+ 12940 13461
+ 13457 13350
+ 13457 1
+ 13342 13464
= 13463 13465
* 288 918
+ 13467 8
+ 13467 1
+ 5 13469
= 13468 13470
all 13471
spec 34 12940 2411
spec 13472 12899 13473
spec 13466 707 13474
+ 707 12899
+ 12940 13476
+ 714 13342
+ 13457 13478
= 13479 13464
spec 9399 12899 9400
refl 13477
law 13482
subst 13480 13476 13461 13481 13483
+ 13458 1
+ 13457 9397
= 13485 13486
+ 13467 5
+ 13488 1
= 13489 13468
all 13490
spec 23 12940 2411
spec 13491 707 13492
spec 13487 12899 13493
subst 13460 13477 13462 13484 13494
subst 13460 13462 13454 13475 13495
+ 13453 4922
+ 13458 4796
= 13498 13485
refl 13497
law 13500
subst 13499 4922 12899 13381 13501
= 13198 1
+ 707 12940
spec 9399 12940 9400
= 13198 9397
spec 13259 127 13260
refl 13196
law 13508
subst 13506 1760 12940 13507 13509
subst 13503 13504 13453 13505 13510
subst 13448 13196 13453 13511 13450
subst 13200 13497 13456 13502 13512
subst 13200 13456 13454 13496 13513
subst 13455 13197 13454 13514 13450
+ 12899 12940
+ 707 13516
+ 13342 13457
+ 714 13518
= 13519 1
+ 12899 13504
+ 714 13457
+ 13342 13522
= 13523 13350
refl 13521
law 13525
subst 13524 13504 13453 13505 13526
+ 714 13350
+ 13342 9397
= 13528 13529
spec 9462 12899 9463
spec 13530 12940 13531
subst 13520 13521 13454 13527 13532
= 13183 9397
= 13182 1
* 714 5462
+ 17 142
* 885 13537
= 13538 1
+ 4922 1760
+ 4796 9127
= 13541 1
+ 12899 1760
+ 13342 9127
= 13544 13350
refl 13543
law 13546
subst 13545 1760 12940 13507 13547
+ 1 9127
= 13541 13549
refl 13540
law 13551
subst 13550 4922 12899 13381 13552
subst 13542 13543 13516 13548 13553
* 885 25
+ 4796 3401
= 13555 13556
spec 13278 5 13279
spec 13557 127 13558
subst 13539 13540 13516 13554 13559
= 13182 3401
spec 8769 5 8770
refl 13189
law 13563
subst 13561 150 5462 13562 13564
subst 13535 13536 13516 13560 13565
refl 13190
law 13567
subst 13534 13189 13516 13566 13568
subst 13195 13517 13454 13533 13569
subst 13195 13454 13197 13515 13570
subst 13195 13197 13192 13452 13571
mp 13193 13194 13572
intro 13573
mp 13187 13188 13574
intro 13575
mp 13181 2411 13576
intro 13577
gen 13578
mp 12837 2411 13579
intro 13580
dne 13581
mp 13172 2411 13582
intro 13583
gen 13584
mp 12840 2411 13585
intro 13586
dne 13587
mp 13164 2411 13588
intro 13589
gen 13590
mp 1178 2411 13591
intro 13592
dne 13593
mp 13157 2411 13594
intro 13595
gen 13596
mp 1181 2411 13597
intro 13598
dne 13599
intro 13600
intro 13601
gen 13602
gen 13603
gen 13604
gen 13605
mp 1204 13150 13606
intro 13607
+ 127 161
= 1207 13609
imp 13610 89
all 13611
imp 13612 89
= 1207 161
imp 13614 89
all 13615
imp 13616 89
= 1174 3839
imp 13618 89
all 13619
imp 13620 89
= 1174 142
imp 13622 89
all 13623
imp 13624 89
imp 13621 13625
imp 6183 13626
= 4731 5
imp 13628 89
all 13629
imp 13630 89
= 4731 18
imp 13632 89
all 13633
imp 13634 89
= 4731 17
imp 13636 89
all 13637
imp 13638 89
imp 13635 13639
imp 13631 13640
all 13641
spec 1158 127 2411
spec 13642 17 13643
spec 13627 163 13644
= 163 163
spec 13615 5 2411
refl 163
law 13648
mp 13646 13647 13649
intro 13650
mp 13617 13645 13651
= 526 1160
spec 13611 1 2411
= 1205 1
= 1 13609
refl 1160
law 13657
subst 13656 1160 1161 2411 13658
+ 0 1205
= 1 13660
= 13660 1
+ 0 6288
spec 3 6288 2411
= 13660 2
refl 1161
law 13666
subst 13665 526 6288 6779 13667
subst 13662 13663 6288 13664 13668
subst 13661 1161 6288 13669 13667
subst 13655 6288 1161 13670 6779
subst 13655 1161 1160 13659 13671
mp 13653 13654 13672
intro 13673
mp 13613 13652 13674
mp 1232 2411 13675
intro 13676
gen 13677
mp 1164 2411 13678
intro 13679
dne 13680
mp 530 2411 13681
intro 13682
gen 13683
mp 1167 2411 13684
intro 13685
dne 13686
intro 13687
gen 13688
gen 13689
mp 1171 13608 13690
intro 13691
+ 5 17
= 526 13693
imp 13694 89
all 13695
imp 13696 89
= 1207 18
imp 13698 89
all 13699
imp 13700 89
imp 13701 6441
imp 6854 13702
= 1174 18
imp 13704 89
all 13705
imp 13706 89
imp 13707 6183
imp 6447 13708
all 13709
spec 1153 17 2411
spec 13710 1 13711
spec 13703 5 13712
mp 1149 13713 2411
spec 7464 1 7465
subst 6441 8 13 13715 2411
mp 13697 13714 13716
intro 13717
intro 13718
gen 13719
gen 13720
gen 13721
mp 1159 13692 13722
intro 13723
= 1207 8752
imp 13725 89
all 13726
+ 1564 1
= 13728 142
imp 13729 89
all 13730
imp 13731 89
spec 102 142 2411
subst 13631 0 17 8192 13733
intro 13734
= 128 0
imp 13736 89
all 13737
imp 13738 89
spec 1140 17 2411
+ 1041 1
+ 0 142
= 13741 13742
imp 13743 89
all 13744
imp 13745 89
+ 0 5
= 3840 13747
imp 13748 89
all 13749
imp 13750 89
= 143 0
imp 13752 89
all 13753
imp 13754 89
imp 13751 13755
= 9408 18
imp 13757 89
all 13758
imp 13759 89
= 7854 17
imp 13761 89
all 13762
imp 13763 89
imp 13760 13764
all 13765
spec 181 17 2411
spec 13766 0 13767
spec 13756 127 13768
= 13728 13742
imp 13770 89
all 13771
imp 13772 89
= 13741 1564
imp 13774 89
all 13775
imp 13776 89
+ 5226 1
= 13778 9128
imp 13779 89
all 13780
imp 13781 89
+ 9128 1
= 13783 5
imp 13784 89
all 13785
imp 13786 89
= 13778 5
imp 13788 89
all 13789
imp 13790 89
imp 13787 13791
imp 13782 13792
+ 288 707
+ 13794 1
= 13795 17
imp 13796 89
all 13797
imp 13798 89
= 13795 5
imp 13800 89
all 13801
imp 13802 89
imp 123 13803
imp 13799 13804
all 13805
spec 140 8767 2411
spec 13806 8752 13807
spec 13793 5253 13808
= 8767 8752
= 1041 1
imp 13811 13791
spec 125 8767 2411
spec 13812 8752 13813
mp 13810 13814 8774
mp 13777 13809 13815
= 143 13742
imp 13817 89
all 13818
imp 13819 89
= 13783 288
imp 13821 89
all 13822
imp 13823 89
= 7854 5
imp 13825 89
all 13826
imp 13827 89
imp 13828 13787
imp 13824 13829
+ 707 288
+ 13831 1
= 13832 17
imp 13833 89
all 13834
imp 13835 89
= 13832 5
imp 13837 89
all 13838
imp 13839 89
imp 123 13840
imp 13836 13841
all 13842
spec 140 8752 2411
spec 13843 127 13844
spec 13830 5253 13845
mp 13732 13846 2411
= 127 5253
imp 2347 13828
spec 125 127 2411
spec 13849 5253 13850
= 1 13742
refl 5253
law 13853
subst 13852 5253 127 5254 13854
mp 13848 13851 13855
mp 13820 13847 13856
mp 13773 13816 13857
mp 13746 13769 13858
mp 13739 13740 13859
mp 1833 13735 13860
intro 13861
= 7610 142
imp 13863 89
all 13864
imp 13865 89
= 13728 1172
imp 13867 89
all 13868
imp 13869 89
= 13783 6126
imp 13871 89
all 13872
imp 13873 89
+ 6126 1
= 13875 5
imp 13876 89
all 13877
imp 13878 89
imp 13879 13787
imp 13874 13880
spec 13843 1207 13844
spec 13881 127 13882
= 8752 1207
imp 11004 13787
spec 125 8752 2411
spec 13885 1207 13886
= 1 1172
refl 1207
law 13889
subst 13888 1207 8752 2411 13890
mp 13884 13887 13891
mp 13870 13883 13892
= 7393 142
imp 13894 89
all 13895
imp 13896 89
= 7610 6504
imp 13898 89
all 13899
imp 13900 89
= 13875 1714
imp 13902 89
all 13903
imp 13904 89
+ 1714 1
= 13906 5
imp 13907 89
all 13908
imp 13909 89
imp 13910 13879
imp 13905 13911
+ 1760 1
= 13913 17
imp 13914 89
all 13915
imp 13916 89
= 13913 5
imp 13918 89
all 13919
imp 13920 89
imp 123 13921
imp 13917 13922
all 13923
spec 140 1207 2411
spec 13924 1205 13925
spec 13912 127 13926
= 7854 288
imp 13928 89
all 13929
imp 13930 89
= 7859 707
imp 13932 89
all 13933
imp 13934 89
= 13875 3381
imp 13936 89
all 13937
imp 13938 89
imp 123 13939
imp 13935 13940
= 9397 714
imp 13942 89
all 13943
imp 13944 89
+ 3386 1
= 13946 4922
imp 13947 89
all 13948
imp 13949 89
imp 123 13950
imp 13945 13951
all 13952
= 9459 127
imp 13954 89
all 13955
imp 13956 89
+ 4796 1
= 13958 163
imp 13959 89
all 13960
imp 13961 89
imp 123 13962
imp 13957 13963
all 13964
all 13965
spec 172 142 2411
spec 13966 142 13967
spec 13953 1 13968
spec 13941 5 13969
spec 107 142 2411
mp 13931 13970 13971
imp 549 545
spec 221 5 2411
spec 13973 1 13974
mp 215 13975 2411
mp 219 13972 13976
mp 13901 13927 13977
= 1205 127
= 6504 1
imp 13980 13910
spec 125 1205 2411
spec 13981 127 13982
mp 13979 13983 2411
mp 13897 13978 13984
mp 13866 13893 13985
mp 13732 13862 13986
mp 6858 2411 13987
intro 13988
= 4731 142
imp 13990 89
all 13991
imp 13992 89
spec 13991 1 2411
= 5954 1564
+ 1 3381
= 13996 7982
= 3381 142
imp 13997 13998
= 4729 13
= 3386 5
imp 14000 14001
all 14002
spec 46 1174 2411
spec 14003 127 14004
spec 13999 142 14005
= 4903 1
+ 6504 1174
+ 1714 3381
= 14009 1
* 288 25
* 707 150
= 14012 1
= 14012 4731
refl 14011
law 14015
subst 14014 25 5 2411 14016
subst 14013 1172 1564 2411 14017
= 1 14012
* 707 128
+ 1714 4731
= 14020 14021
spec 9883 17 9884
spec 14022 1 14023
subst 14019 14011 14008 14024 14016
subst 14010 14011 1564 14018 14025
= 4903 13996
= 1 1714
refl 6504
law 14029
subst 14028 6504 142 2411 14030
refl 5954
law 14032
subst 14027 142 6504 14031 14033
subst 14007 14008 1564 14026 14034
mp 13995 14006 14035
mp 6855 13994 14036
intro 14037
mp 13993 2411 14038
intro 14039
gen 14040
mp 122 2411 14041
intro 14042
dne 14043
mp 6858 2411 14044
intro 14045
mp 215 13989 14046
intro 14047
dne 14048
mp 6858 2411 14049
intro 14050
gen 14051
mp 13727 2411 14052
intro 14053
dne 14054
mp 6854 2411 14055
intro 14056
gen 14057
mp 529 2411 14058
intro 14059
dne 14060
intro 14061
intro 14062
gen 14063
gen 14064
gen 14065
mp 1154 13724 14066
intro 14067
spec 229 1 2411
spec 228 0 14069
mp 1139 14070 2411
mp 112 14071 8088
intro 14072
gen 14073
mp 1141 14068 14074
intro 14075
mp 1121 2411 2411
intro 14077
intro 14078
mp 1123 2411 14079
intro 14080
dne 14081
mp 275 2411 2411
intro 14083
intro 14084
mp 1120 14082 14085
intro 14086
dne 14087
mp 275 2411 14088
mp 1123 2411 6083
intro 14090
dne 14091
mp 300 2411 14092
mp 306 2411 2411
intro 14094
intro 14095
mp 308 2411 14096
intro 14097
dne 14098
mp 303 2411 2411
intro 14100
intro 14101
mp 305 14099 14102
intro 14103
dne 14104
spec 302 1 14105
mp 296 14106 2411
mp 300 14107 2411
intro 14108
intro 14109
gen 14110
mp 1126 14093 14111
intro 14112
mp 1129 14089 14113
intro 14114
intro 14115
gen 14116
gen 14117
gen 14118
mp 1136 14076 14119
intro 14120
imp 1114 1087
all 14122
imp 1291 89
all 14124
imp 14125 89
ind 1114
spec 14124 0 2411
mp 432 14128 2411
intro 14129
mp 14126 14127 14130
spec 1087 1 2411
intro 14132
gen 14133
mp 14123 14131 14134
mp 1115 14121 14135
intro 14136
imp 1363 89
all 14138
imp 14139 89
imp 1087 14140
all 14141
imp 1320 89
all 14143
imp 14144 89
ind 1087
spec 14143 51 2411
mp 460 14147 2411
intro 14148
mp 14145 14146 14149
imp 5330 89
all 14151
imp 14152 89
imp 10613 89
imp 1554 14154
spec 1083 5 2411
spec 14155 1 14156
mp 992 14157 2411
imp 1693 89
all 14159
imp 14160 89
spec 14159 13 2411
mp 1075 2411 2411
intro 14163
intro 14164
mp 1077 2411 14165
intro 14166
dne 14167
mp 1075 14162 14168
intro 14169
mp 14161 2411 14170
intro 14171
gen 14172
mp 1080 14158 14173
intro 14174
dne 14175
mp 14153 2411 14176
intro 14177
gen 14178
mp 1086 2411 14179
intro 14180
dne 14181
intro 14182
gen 14183
mp 14142 14150 14184
mp 1088 14137 14185
intro 14186
= 10679 1665
imp 14188 89
all 14189
imp 14190 89
+ 1670 9223
= 17 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
imp 14199 89
imp 1662 14200
imp 14201 89
imp 14202 89
imp 356 14203
imp 14204 89
imp 14205 89
imp 339 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 5412 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
+ 9495 1
= 14221 5570
imp 14222 89
all 14223
imp 14224 89
+ 5575 9362
= 17 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14225 14231
imp 14232 89
imp 14233 89
imp 5567 14234
imp 14235 89
imp 14236 89
imp 356 14237
imp 14238 89
imp 14239 89
imp 339 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 10640 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
+ 127 714
s 14255
+ 14256 1
= 14257 5678
imp 14258 89
all 14259
imp 14260 89
+ 5683 14255
= 17 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 14269 89
imp 5675 14270
imp 14271 89
imp 14272 89
imp 356 14273
imp 14274 89
imp 14275 89
imp 339 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 10735 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
spec 14288 1 2411
= 142 332
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 330 14296
imp 14297 89
= 142 349
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 347 14303
imp 14304 89
= 714 371
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 369 14310
imp 14311 89
= 714 386
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 384 14317
imp 14318 89
= 714 404
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 402 14324
imp 14325 89
imp 14319 14326
imp 14312 14327
imp 1367 14328
all 14329
all 14330
all 14331
= 184 1374
imp 14333 89
all 14334
imp 14335 89
+ 1379 17
= 142 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14336 14342
imp 14343 89
imp 14344 89
imp 14332 14345
imp 14346 89
imp 14347 89
imp 14305 14348
imp 14349 89
imp 14350 89
imp 14298 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
spec 10638 17 2411
= 246 12426
imp 14358 89
all 14359
imp 14360 89
+ 12431 0
= 127 14362
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 14361 14367
imp 14368 89
= 341 12284
imp 14370 89
all 14371
imp 14372 89
+ 12289 51
= 127 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14373 14379
imp 14380 89
= 184 602
imp 14382 89
all 14383
imp 14384 89
* 1 602
+ 14386 17
= 707 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
* 358 288
s 14395
= 7 14396
imp 14397 89
all 14398
imp 14399 89
* 1 14396
+ 14401 5
= 707 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 14400 14407
imp 14408 89
* 396 288
s 14410
= 395 14411
imp 14412 89
all 14413
imp 14414 89
* 1 14411
+ 14416 18
= 707 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14415 14422
imp 14423 89
imp 14409 14424
imp 14394 14425
imp 996 14426
all 14427
all 14428
all 14429
imp 14430 11344
imp 14431 89
imp 14432 89
imp 14381 14433
imp 14434 89
imp 14435 89
imp 14369 14436
imp 14437 89
spec 14354 5 2411
mp 14369 2411 2411
mp 14381 2411 2411
= 11601 1403
imp 14442 89
all 14443
imp 14444 89
* 756 707
s 14446
= 860 14447
imp 14448 89
all 14449
imp 14450 89
* 1 14447
+ 14452 127
= 714 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14451 14458
imp 14459 89
* 962 707
s 14461
= 7 14462
imp 14463 89
all 14464
imp 14465 89
* 1 14462
+ 14467 5
= 714 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14466 14473
imp 14474 89
* 1333 707
s 14476
= 11637 14477
imp 14478 89
all 14479
imp 14480 89
* 1 14477
+ 14482 150
= 714 14483
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 14481 14488
imp 14489 89
imp 14475 14490
imp 14460 14491
imp 14445 14492
= 11656 2516
imp 14494 89
all 14495
imp 14496 89
* 758 714
s 14498
= 184 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 17
= 885 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
* 1044 714
s 14513
= 7 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 5
= 885 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
* 1045 714
s 14528
= 395 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 18
= 885 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
imp 14527 14542
imp 14512 14543
imp 14497 14544
all 14545
* 357 885
s 14547
= 184 14548
imp 14549 89
all 14550
imp 14551 89
* 1 14548
+ 14553 17
= 918 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14552 14559
imp 14560 89
* 358 885
s 14562
= 7 14563
imp 14564 89
all 14565
imp 14566 89
* 1 14563
+ 14568 5
= 918 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14567 14574
imp 14575 89
* 396 885
s 14577
= 395 14578
imp 14579 89
all 14580
imp 14581 89
* 1 14578
+ 14583 18
= 918 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14582 14589
imp 14590 89
imp 14576 14591
imp 14561 14592
imp 5633 14593
all 14594
all 14595
spec 14596 17 2411
spec 14546 5 14597
spec 14493 1 14598
= 9459 1031
imp 14600 89
all 14601
imp 14602 89
= 11601 918
imp 14604 89
all 14605
imp 14606 89
= 3829 5
imp 14608 89
all 14609
imp 14610 89
imp 14611 11779
imp 14607 14612
spec 11792 714 11794
spec 14613 953 14614
mp 996 14615 2411
spec 117 714 2411
mp 14603 14616 14617
mp 1493 14599 14618
mp 14394 14619 2411
mp 14409 14620 2411
intro 14621
intro 14622
intro 14623
gen 14624
gen 14625
gen 14626
mp 14430 2411 14627
mp 11343 14628 2411
intro 14629
mp 14432 14441 14630
intro 14631
mp 14435 14440 14632
intro 14633
mp 14438 14439 14634
intro 14635
mp 14356 14357 14636
intro 14637
mp 10640 2411 14638
= 184 1654
imp 14640 89
all 14641
imp 14642 89
imp 723 502
imp 14643 14644
all 14645
all 14646
imp 14647 89
imp 14233 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
= 184 5559
imp 14656 89
all 14657
imp 14658 89
imp 14659 895
all 14660
all 14661
imp 14662 89
imp 5691 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 927 502
imp 878 14672
all 14673
all 14674
imp 14675 89
imp 874 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
all 14684
= 2189 887
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 884 14690
imp 14691 89
imp 14692 502
imp 878 14693
all 14694
all 14695
imp 14696 89
imp 874 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
all 14705
all 14706
spec 910 17 2411
spec 14707 5 14708
spec 14685 962 14709
spec 14671 3890 14710
s 9370
+ 14712 1
= 14713 5678
imp 14714 89
all 14715
imp 14716 89
+ 5683 9370
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14717 14723
imp 14724 89
imp 14725 89
imp 5675 14726
imp 14727 89
imp 14728 89
imp 356 14729
imp 14730 89
imp 14731 89
imp 339 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
+ 288 885
s 14741
+ 14742 1
= 14743 5759
imp 14744 89
all 14745
imp 14746 89
+ 5764 14741
= 17 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14747 14753
imp 14754 89
imp 14755 89
imp 5756 14756
imp 14757 89
imp 14758 89
imp 356 14759
imp 14760 89
imp 14761 89
imp 339 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
= 127 332
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 330 14775
imp 14776 89
= 127 349
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 347 14782
imp 14783 89
= 707 386
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 384 14789
imp 14790 89
= 707 404
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 402 14796
imp 14797 89
imp 14791 14798
imp 12345 14799
imp 5671 14800
all 14801
all 14802
all 14803
= 127 14718
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14717 14809
imp 14810 89
imp 14811 89
imp 14804 14812
imp 14813 89
imp 14814 89
imp 14784 14815
imp 14816 89
imp 14817 89
imp 14777 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
spec 14768 5 2411
spec 14821 1 2411
* 51 142
s 14826
= 246 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 0
= 288 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
= 246 1324
imp 14841 89
all 14842
imp 14843 89
= 246 1032
imp 14845 89
all 14846
imp 14847 89
* 51 288
s 14849
= 7 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 5
= 707 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
imp 14863 12451
imp 14848 14864
spec 14646 0 2411
spec 14865 0 14866
spec 436 1372 2411
mp 14844 14867 14868
mp 14840 14869 2411
mp 339 2411 14870
* 340 142
s 14872
= 341 14873
imp 14874 89
all 14875
imp 14876 89
* 1 14873
+ 14878 51
= 288 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14877 14884
imp 14885 89
= 341 1324
imp 14887 89
all 14888
imp 14889 89
= 341 1032
imp 14891 89
all 14892
imp 14893 89
* 340 288
s 14895
= 7 14896
imp 14897 89
all 14898
imp 14899 89
* 1 14896
+ 14901 5
= 707 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14900 14907
imp 14908 89
imp 14909 12309
imp 14894 14910
spec 14646 51 2411
spec 14911 51 14912
= 246 953
imp 14914 89
all 14915
imp 14916 89
= 341 6
imp 14918 89
all 14919
imp 14920 89
imp 250 14921
spec 190 51 2411
spec 14922 1372 14923
spec 436 707 2411
mp 14917 14924 14925
mp 14890 14913 14926
mp 14886 14927 2411
mp 356 2411 14928
= 17 918
imp 14930 89
* 396 714
s 14932
= 395 14933
imp 14934 89
all 14935
imp 14936 89
* 1 14933
+ 14938 18
= 885 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14937 14944
imp 14945 89
+ 396 1
= 14947 5559
imp 14948 89
all 14949
imp 14950 89
+ 1333 1
= 14952 3287
imp 14953 89
all 14954
imp 14955 89
* 1333 885
s 14957
= 7 14958
imp 14959 89
all 14960
imp 14961 89
* 1 14958
+ 14963 5
= 918 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14962 14969
imp 14970 89
* 1333 288
s 14972
= 7 14973
imp 14974 89
all 14975
imp 14976 89
* 1 14973
+ 14978 5
= 707 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 14977 14984
imp 14985 89
imp 14971 14986
imp 14956 14987
= 184 4334
imp 14989 89
all 14990
imp 14991 89
* 183 918
s 14993
= 7 14994
imp 14995 89
all 14996
imp 14997 89
* 1 14994
+ 14999 5
= 2189 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
imp 15007 723
imp 14992 15008
all 15009
spec 15010 11793 2411
spec 14988 8 15011
= 14952 6
imp 15013 89
all 15014
imp 15015 89
imp 11779 15016
spec 190 11793 2411
spec 15017 1403 15018
mp 4110 15019 2411
mp 14951 15012 15020
* 358 714
s 15022
= 7 15023
imp 15024 89
all 15025
imp 15026 89
* 1 15023
+ 15028 5
= 885 15029
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 15027 15034
imp 15035 89
* 357 714
s 15037
= 184 15038
imp 15039 89
all 15040
imp 15041 89
* 1 15038
+ 15043 17
= 885 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15042 15049
imp 15050 89
= 11601 2557
imp 15052 89
all 15053
imp 15054 89
* 756 885
s 15056
= 860 15057
imp 15058 89
all 15059
imp 15060 89
* 1 15057
+ 15062 127
= 918 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15061 15068
imp 15069 89
* 962 885
s 15071
= 7 15072
imp 15073 89
all 15074
imp 15075 89
* 1 15072
+ 15077 5
= 918 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 15076 15083
imp 15084 89
= 11637 14958
imp 15086 89
all 15087
imp 15088 89
+ 14963 150
= 918 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 15089 15095
imp 15096 89
imp 15085 15097
imp 15070 15098
imp 15055 15099
= 11656 2677
imp 15101 89
all 15102
imp 15103 89
* 758 918
s 15105
= 184 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 17
= 2189 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
* 1044 918
s 15120
= 7 15121
imp 15122 89
all 15123
imp 15124 89
* 1 15121
+ 15126 5
= 2189 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15125 15132
imp 15133 89
* 1045 918
s 15135
= 395 15136
imp 15137 89
all 15138
imp 15139 89
* 1 15136
+ 15141 18
= 2189 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 15140 15147
imp 15148 89
imp 15134 15149
imp 15119 15150
imp 15104 15151
all 15152
* 357 2189
s 15154
= 184 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 17
= 1702 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
* 358 2189
s 15169
= 7 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 5
= 1702 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
* 396 2189
s 15184
= 395 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 18
= 1702 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
imp 15183 15198
imp 15168 15199
imp 10951 15200
all 15201
all 15202
spec 15203 17 2411
spec 15153 5 15204
spec 15100 1 15205
mp 4110 15206 2411
= 860 5559
imp 15208 89
all 15209
imp 15210 89
all 15010
= 184 4502
imp 15213 89
all 15214
imp 15215 89
* 183 2189
s 15217
= 7 15218
imp 15219 89
all 15220
imp 15221 89
* 1 15218
+ 15223 5
= 1702 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 15222 15229
imp 15230 89
imp 15231 894
imp 15216 15232
all 15233
all 15234
= 757 3287
imp 15236 89
all 15237
imp 15238 89
* 756 288
s 15240
= 7 15241
imp 15242 89
all 15243
imp 15244 89
* 1 15241
+ 15246 5
= 707 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15245 15252
imp 15253 89
= 7 15057
imp 15255 89
all 15256
imp 15257 89
+ 15062 5
= 918 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15258 15264
imp 15265 89
imp 15254 15266
imp 15239 15267
imp 15235 15268
s 2928
= 184 15270
imp 15271 89
all 15272
imp 15273 89
* 183 1702
s 15275
= 7 15276
imp 15277 89
all 15278
imp 15279 89
* 1 15276
+ 15281 5
= 2425 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 15280 15287
imp 15288 89
imp 15289 927
imp 15274 15290
all 15291
all 15292
imp 723 15007
imp 14992 15294
imp 15293 15295
all 15296
* 183 2425
s 15298
= 7 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 5
= 2426 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
imp 15312 15007
imp 706 15313
all 15314
all 15315
imp 894 15231
imp 935 15317
imp 15316 15318
all 15319
all 15320
* 183 2426
s 15322
= 7 15323
imp 15324 89
all 15325
imp 15326 89
* 1 15323
+ 15328 5
= 2547 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 15327 15334
imp 15335 89
= 1702 716
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 713 15341
imp 15342 89
imp 15336 15343
imp 706 15344
all 15345
all 15346
= 918 838
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 836 15352
imp 15353 89
imp 15354 15289
imp 935 15355
imp 15347 15356
all 15357
all 15358
all 15359
* 183 2547
s 15361
= 7 15362
imp 15363 89
all 15364
imp 15365 89
* 1 15362
+ 15367 5
= 2667 15368
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 15366 15373
imp 15374 89
imp 15375 723
imp 706 15376
all 15377
all 15378
imp 942 15312
imp 935 15380
imp 15379 15381
all 15382
all 15383
all 15384
all 15385
= 2797 920
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 917 15391
imp 15392 89
imp 15393 723
imp 706 15394
all 15395
all 15396
= 2547 716
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 713 15402
imp 15403 89
imp 942 15404
imp 935 15405
imp 15397 15406
all 15407
all 15408
all 15409
all 15410
all 15411
spec 951 714 2411
spec 15412 707 15413
spec 15386 142 15414
spec 15360 127 15415
spec 15321 1654 15416
spec 15297 17 15417
spec 15269 5 15418
mp 15212 15419 2411
= 860 358
imp 15421 89
all 15422
imp 15423 89
= 757 962
imp 15425 89
all 15426
imp 15427 89
imp 11779 7809
imp 15428 15429
= 1599 17
imp 15431 89
all 15432
imp 15433 89
imp 123 8050
imp 15434 15435
all 15436
spec 140 183 2411
spec 15437 11793 15438
spec 15430 1654 15439
spec 117 183 2411
mp 15424 15440 15441
mp 5563 15442 2411
mp 15211 15420 15443
mp 378 15444 2411
mp 15051 15207 15445
= 11601 3287
imp 15447 89
all 15448
imp 15449 89
* 962 288
s 15451
= 7 15452
imp 15453 89
all 15454
imp 15455 89
* 1 15452
+ 15457 5
= 707 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15456 15463
imp 15464 89
imp 15465 15085
imp 15450 15466
imp 15235 15467
spec 15297 183 15417
spec 15468 1 15469
mp 15212 15470 2411
mp 5563 15471 2411
mp 393 15472 2411
mp 15036 15446 15473
mp 14946 15021 15474
intro 15475
= 860 2189
imp 15477 89
all 15478
imp 15479 89
= 11601 6
imp 15481 89
all 15482
imp 15483 89
imp 7809 15484
spec 190 183 2411
spec 15485 918 15486
= 128 2189
imp 15488 89
all 15489
imp 15490 89
imp 7640 7809
imp 830 15492
spec 225 17 2411
spec 15493 918 15494
= 860 2516
imp 15496 89
all 15497
imp 15498 89
imp 7837 830
spec 540 17 2411
spec 15500 918 15501
imp 15484 7809
spec 540 183 2411
spec 15503 1403 15504
mp 5563 15505 2411
mp 15499 15502 15506
mp 15491 15495 15507
mp 14931 15508 2411
mp 15480 15487 15509
mp 4110 15476 15510
mp 411 2411 15511
intro 15512
s 8752
+ 15514 1
s 6
s 15516
* 15517 288
s 15518
= 15515 15519
imp 15520 89
all 15521
imp 15522 89
* 1 15519
+ 15524 8752
= 707 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15523 15530
imp 15531 89
subst 1834 17 918 2411 5051
s 13693
+ 15534 1
s 3287
* 15536 288
s 15537
= 15535 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 13693
= 707 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
* 2516 142
s 15552
= 184 15553
imp 15554 89
all 15555
imp 15556 89
* 1 15553
+ 15558 17
= 288 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15557 15564
imp 15565 89
= 2158 15553
imp 15567 89
all 15568
imp 15569 89
+ 15558 707
= 288 15571
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
imp 15570 15576
imp 15577 89
* 2557 288
s 15579
= 2436 15580
imp 15581 89
all 15582
imp 15583 89
* 1 15580
+ 15585 714
= 707 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15584 15591
imp 15592 89
= 7 15580
imp 15594 89
all 15595
imp 15596 89
+ 15585 5
= 707 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 11003
imp 15593 15606
* 2677 707
s 15608
= 184 15609
imp 15610 89
all 15611
imp 15612 89
* 1 15609
+ 15614 17
= 714 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 15613 15620
imp 15621 89
= 7 15609
imp 15623 89
all 15624
imp 15625 89
+ 15614 5
= 714 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15626 15632
imp 15633 89
imp 15634 119
imp 15622 15635
all 15636
= 7 15038
imp 15638 89
all 15639
imp 15640 89
+ 15043 5
= 885 15642
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 15641 15647
imp 15648 89
imp 15649 119
imp 15051 15650
all 15651
all 15652
= 918 371
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 369 15658
imp 15659 89
= 918 812
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 811 15665
imp 15666 89
imp 15667 119
imp 15660 15668
all 15669
all 15670
all 15671
spec 825 142 2411
spec 15672 127 15673
spec 15653 918 15674
spec 15637 288 15675
spec 15607 5 15676
* 2516 714
s 15678
= 2158 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 707
= 885 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
= 2676 5559
imp 15693 89
all 15694
imp 15695 89
= 2806 3287
imp 15697 89
all 15698
imp 15699 89
* 2557 885
s 15701
= 7 15702
imp 15703 89
all 15704
imp 15705 89
* 1 15702
+ 15707 5
= 918 15708
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 15706 15713
imp 15714 89
imp 15715 15605
imp 15700 15716
spec 15010 918 2411
spec 15717 288 15718
= 2806 2557
imp 15720 89
all 15721
imp 15722 89
imp 11850 11850
imp 15723 15724
+ 2677 1
= 15726 17
imp 15727 89
all 15728
imp 15729 89
= 15726 5
imp 15731 89
all 15732
imp 15733 89
imp 123 15734
imp 15730 15735
all 15736
spec 140 1403 2411
spec 15737 1403 15738
spec 15725 1654 15739
spec 107 1403 2411
mp 11840 15740 15741
spec 117 1403 2411
mp 15696 15742 15743
mp 15696 15719 15744
mp 15692 15745 2411
mp 15578 15677 15746
s 7941
= 860 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 127
= 707 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
subst 15761 17 918 2411 2411
mp 15566 15747 15762
+ 714 5
s 15764
+ 15765 1
= 15766 15538
imp 15767 89
all 15768
imp 15769 89
+ 15543 15764
= 707 15771
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
imp 15770 15776
imp 15777 89
* 5559 142
s 15779
= 7 15780
imp 15781 89
all 15782
imp 15783 89
* 1 15780
+ 15785 5
= 288 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15784 15791
imp 15792 89
= 2556 15780
imp 15794 89
all 15795
imp 15796 89
+ 15785 918
= 288 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
* 3287 288
s 15806
= 2676 15807
imp 15808 89
all 15809
imp 15810 89
* 1 15807
+ 15812 2189
= 707 15813
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15811 15818
imp 15819 89
= 7 15807
imp 15821 89
all 15822
imp 15823 89
+ 15812 5
= 707 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15824 15830
imp 15831 89
= 918 1
imp 15832 15833
imp 15820 15834
* 4334 707
s 15836
= 184 15837
imp 15838 89
all 15839
imp 15840 89
* 1 15837
+ 15842 17
= 714 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15841 15848
imp 15849 89
= 7 15837
imp 15851 89
all 15852
imp 15853 89
+ 15842 5
= 714 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 15854 15860
imp 15861 89
imp 15862 119
imp 15850 15863
all 15864
spec 15653 1403 15674
spec 15865 885 15866
spec 15835 1 15867
* 5559 714
s 15869
= 2556 15870
imp 15871 89
all 15872
imp 15873 89
* 1 15870
+ 15875 918
= 885 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15874 15881
imp 15882 89
+ 5559 1
= 15884 5559
imp 15885 89
all 15886
imp 15887 89
+ 3287 1
= 15889 3287
imp 15890 89
all 15891
imp 15892 89
* 3287 885
s 15894
= 7 15895
imp 15896 89
all 15897
imp 15898 89
* 1 15895
+ 15900 5
= 918 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
imp 15908 15832
imp 15893 15909
spec 15010 1403 2411
spec 15910 885 15911
spec 107 1654 2411
mp 15888 15912 15913
mp 15883 15914 2411
mp 15805 15868 15915
* 15516 288
s 15917
= 184 15918
imp 15919 89
all 15920
imp 15921 89
* 1 15918
+ 15923 17
= 707 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15922 15929
imp 15930 89
subst 15931 17 918 2411 2411
mp 15793 15916 15932
subst 15778 885 1 15933 2411
subst 15551 288 5 15763 15934
subst 15532 918 17 15533 15935
mp 411 2411 15936
intro 15937
mp 14931 15513 15938
intro 15939
dne 15940
intro 15941
intro 15942
intro 15943
gen 15944
gen 15945
gen 15946
mp 5567 2411 15947
mp 14233 15948 2411
intro 15949
mp 14236 14929 15950
intro 15951
mp 14239 14871 15952
intro 15953
mp 14242 14825 15954
intro 15955
mp 14823 14824 15956
intro 15957
intro 15958
mp 14647 2411 2411
intro 15960
intro 15961
mp 14649 2411 15962
intro 15963
dne 15964
mp 14647 15959 15965
intro 15966
mp 14233 2411 2411
intro 15968
intro 15969
mp 14649 2411 15970
intro 15971
dne 15972
mp 14233 15967 15973
intro 15974
mp 14650 15975 2411
mp 14770 2411 15976
intro 15977
gen 15978
mp 14652 2411 15979
intro 15980
dne 15981
mp 14740 2411 15982
intro 15983
gen 15984
mp 14655 14711 15985
intro 15986
dne 15987
mp 14248 14639 15988
intro 15989
mp 14251 14291 15990
intro 15991
mp 14290 2411 15992
intro 15993
gen 15994
mp 11345 11359 15995
intro 15996
dne 15997
intro 15998
mp 977 2411 2411
intro 16000
intro 16001
mp 979 2411 16002
intro 16003
dne 16004
mp 977 15999 16005
intro 16006
mp 961 2411 2411
intro 16008
intro 16009
mp 979 2411 16010
intro 16011
dne 16012
mp 961 16007 16013
intro 16014
mp 980 2411 2411
intro 16016
intro 16017
mp 982 2411 16018
intro 16019
dne 16020
mp 980 16015 16021
intro 16022
mp 982 2411 12241
intro 16024
dne 16025
mp 356 16023 16026
intro 16027
mp 983 2411 2411
intro 16029
intro 16030
mp 985 2411 16031
intro 16032
dne 16033
mp 983 16028 16034
intro 16035
mp 985 2411 12257
intro 16037
dne 16038
mp 339 16036 16039
intro 16040
mp 986 16041 2411
mp 14254 2411 16042
intro 16043
gen 16044
mp 988 2411 16045
intro 16046
dne 16047
mp 14220 2411 16048
intro 16049
gen 16050
mp 991 2411 16051
intro 16052
dne 16053
intro 16054
gen 16055
gen 16056
mp 1084 14187 16057
intro 16058
imp 15649 89
all 16060
imp 927 89
all 16062
imp 16063 89
= 2189 495
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 484 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
all 16074
spec 512 707 2411
spec 16075 288 16076
spec 16064 5 16077
= 7 602
imp 16079 89
all 16080
imp 16081 89
+ 14386 5
= 707 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16082 16088
imp 16089 89
= 184 14447
imp 16091 89
all 16092
imp 16093 89
+ 14452 17
= 714 16095
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16094 16100
imp 16101 89
= 7 14447
imp 16103 89
all 16104
imp 16105 89
+ 14452 5
= 714 16107
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 16106 16112
imp 16113 89
imp 16114 119
imp 16102 16115
= 7 14499
imp 16117 89
all 16118
imp 16119 89
+ 14504 5
= 885 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 119
imp 14512 16129
all 16130
= 7 14548
imp 16132 89
all 16133
imp 16134 89
+ 14553 5
= 918 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 16135 16141
imp 16142 89
imp 16143 119
imp 14561 16144
all 16145
all 16146
= 2189 371
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 369 16152
imp 16153 89
= 2189 812
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 811 16159
imp 16160 89
imp 16161 119
imp 16154 16162
all 16163
all 16164
all 16165
spec 825 288 2411
spec 16166 142 16167
spec 16147 17 16168
spec 16131 1 16169
spec 16116 5 16170
= 860 142
imp 16172 89
all 16173
imp 16174 89
= 757 288
imp 16176 89
all 16177
imp 16178 89
imp 15266 16114
imp 16179 16180
imp 15007 894
imp 878 16182
all 16183
spec 16184 17 2411
spec 16181 1 16185
mp 16175 16186 2411
mp 15649 16187 2411
mp 16090 16171 16188
mp 14394 16189 2411
subst 15266 1 5 16190 2411
mp 15051 2411 16191
intro 16192
gen 16193
mp 16061 16078 16194
intro 16195
dne 16196
intro 16197
intro 16198
intro 16199
gen 16200
gen 16201
gen 16202
gen 16203
gen 16204
gen 16205
gen 16206
mp 952 16059 16207
intro 16208
imp 586 275
imp 250 16210
all 16211
+ 288 17
+ 16213 1
= 16214 5
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16212 16219
imp 16220 89
imp 16221 89
imp 250 16222
imp 16223 89
imp 16224 89
all 16225
+ 9353 1
= 16227 5
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 548 16232
imp 16233 89
imp 16234 89
imp 250 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
spec 558 128 2411
spec 16240 5 16241
imp 7131 14672
all 16243
all 16244
imp 16245 89
imp 1470 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 894 845
imp 878 16255
all 16256
all 16257
imp 16258 89
all 16259
= 8 288
imp 16261 89
all 16262
imp 16263 89
imp 16264 275
imp 250 16265
all 16266
imp 927 845
imp 7131 16268
all 16269
all 16270
imp 16271 89
all 16272
imp 16273 89
imp 7863 16274
imp 16267 16275
imp 250 16276
= 9397 5
imp 16278 89
all 16279
imp 16280 89
imp 15007 845
imp 706 16282
all 16283
all 16284
imp 16285 89
all 16286
imp 16287 89
imp 16281 16288
imp 548 16289
imp 250 16290
all 16291
= 9459 5
imp 16293 89
all 16294
imp 16295 89
imp 15343 845
imp 706 16297
all 16298
all 16299
imp 16300 89
all 16301
imp 16302 89
imp 16296 16303
imp 548 16304
imp 250 16305
all 16306
all 16307
spec 858 142 2411
spec 16308 127 16309
spec 16292 17 16310
spec 16277 1 16311
mp 250 16312 2411
mp 16212 16313 2411
= 7854 16213
imp 16315 89
all 16316
imp 16317 89
= 7859 9353
imp 16319 89
all 16320
imp 16321 89
imp 16231 7863
imp 16322 16323
= 9397 17
imp 16325 89
all 16326
imp 16327 89
imp 123 16281
imp 16328 16329
all 16330
spec 140 142 2411
spec 16331 3839 16332
spec 16324 1 16333
= 3839 3839
spec 16316 5 2411
refl 3839
law 16337
mp 16335 16336 16338
intro 16339
mp 16318 16334 16340
mp 16218 16341 2411
mp 13828 16314 16342
= 184 885
imp 16344 89
all 16345
imp 16346 89
imp 15007 502
imp 16347 16348
all 16349
all 16350
imp 16351 89
imp 1611 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
* 758 127
s 16361
= 757 16362
imp 16363 89
all 16364
imp 16365 89
* 1 16362
+ 16367 142
= 5 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16366 16373
imp 16374 89
= 7 599
imp 16376 89
all 16377
imp 16378 89
* 1 599
+ 16380 5
= 142 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16379 16386
imp 16387 89
= 127 16381
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16379 16393
imp 16394 89
imp 16388 16395
imp 7131 16396
all 16397
all 16398
imp 16399 89
imp 16375 16400
imp 16401 89
imp 16402 89
all 16403
imp 16264 300
imp 250 16405
all 16406
imp 7867 296
imp 250 16408
all 16409
* 1372 142
s 16411
= 184 16412
imp 16413 89
all 16414
imp 16415 89
* 1 16412
+ 16417 17
= 5 16418
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 16416 16423
imp 16424 89
= 288 716
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 713 16430
imp 16431 89
imp 16432 730
imp 16347 16433
all 16434
all 16435
imp 16436 89
imp 16425 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 545 16442
imp 16410 16443
imp 692 16444
imp 545 292
imp 250 16446
all 16447
= 5 14387
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 14385 16453
imp 16454 89
= 707 887
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 884 16460
imp 16461 89
= 127 887
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 884 16467
imp 16468 89
imp 16462 16469
imp 706 16470
all 16471
all 16472
imp 16473 89
imp 16455 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 586 16479
imp 16448 16480
imp 582 16481
all 16482
spec 746 1 2411
spec 745 5 16484
spec 16483 127 16485
spec 16445 17 16486
mp 517 16487 2411
mp 16407 16488 2411
= 16227 17
imp 16490 89
all 16491
imp 16492 89
= 128 9353
imp 16494 89
all 16495
imp 16496 89
= 143 9358
imp 16498 89
all 16499
imp 16500 89
+ 9358 1
= 16502 5
imp 16503 89
all 16504
imp 16505 89
imp 16506 830
imp 16501 16507
imp 123 13828
imp 13764 16509
all 16510
spec 140 17 2411
spec 16511 16213 16512
spec 16508 5 16513
+ 17 288
= 16515 16213
spec 16495 288 2411
spec 3891 288 3892
mp 16516 16517 16518
intro 16519
mp 16497 16514 16520
mp 16493 16521 2411
mp 132 16489 16522
= 184 918
imp 16524 89
all 16525
imp 16526 89
imp 15231 502
imp 16527 16528
all 16529
all 16530
imp 16531 89
imp 8925 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
spec 16538 1 2411
imp 927 16395
imp 7131 16542
all 16543
all 16544
imp 16545 89
imp 16375 16546
imp 16547 89
spec 16355 17 2411
mp 16375 2411 2411
= 288 12047
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 12046 16555
imp 16556 89
= 142 12047
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 12046 16562
imp 16563 89
imp 16557 16564
imp 7649 16565
= 288 887
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 884 16571
imp 16572 89
imp 16462 16573
imp 16527 16574
all 16575
spec 16576 5 2411
spec 16566 1 16577
mp 7131 16578 2411
= 7 11711
imp 16580 89
all 16581
imp 16582 89
+ 11716 5
= 2189 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16583 16589
imp 16590 89
imp 16591 16557
imp 7649 16592
imp 15231 16462
imp 16527 16594
all 16595
spec 16596 5 2411
spec 16593 1 16597
mp 7131 16598 2411
mp 927 16599 2411
mp 16388 16579 16600
intro 16601
intro 16602
gen 16603
gen 16604
mp 16545 16550 16605
intro 16606
mp 16548 16549 16607
intro 16608
mp 16357 16541 16609
intro 16610
intro 16611
mp 16399 2411 2411
intro 16613
intro 16614
mp 16401 2411 16615
intro 16616
dne 16617
mp 16399 16612 16618
intro 16619
intro 16550
intro 16621
mp 16401 2411 16622
intro 16623
dne 16624
mp 16375 16620 16625
intro 16626
mp 16402 16627 2411
mp 16540 2411 16628
intro 16629
gen 16630
mp 16404 16523 16631
intro 16632
dne 16633
mp 16360 2411 16634
intro 16635
gen 16636
mp 16260 16343 16637
intro 16638
dne 16639
intro 16640
mp 16218 2411 2411
intro 16642
intro 16643
mp 16220 2411 16644
intro 16645
dne 16646
mp 16218 16641 16647
intro 16648
mp 16212 2411 2411
intro 16650
intro 16651
mp 16220 2411 16652
intro 16653
dne 16654
mp 16212 16649 16655
intro 16656
mp 16221 2411 2411
intro 16658
intro 16659
mp 16223 2411 16660
intro 16661
dne 16662
mp 16221 16657 16663
intro 16664
mp 250 2411 2411
intro 16666
intro 16667
mp 16223 2411 16668
intro 16669
dne 16670
mp 250 16665 16671
intro 16672
mp 16224 16673 2411
mp 16254 2411 16674
intro 16675
gen 16676
mp 16226 16242 16677
intro 16678
dne 16679
gen 16680
gen 16681
gen 16682
gen 16683
mp 911 16209 16684
intro 16685
imp 894 16395
imp 1968 16687
all 16688
all 16689
imp 16690 89
all 16691
imp 16692 89
imp 545 16693
all 16694
spec 16694 5 2411
mp 6906 16696 6924
intro 16697
= 184 756
imp 16699 89
all 16700
imp 16701 89
imp 16702 16687
all 16703
all 16704
imp 16705 89
all 16706
imp 16707 89
imp 637 16708
imp 16694 16709
all 16710
= 2 17
imp 16712 89
all 16713
imp 16714 89
= 184 0
imp 16716 89
all 16717
imp 16718 89
imp 16719 846
all 16720
all 16721
imp 16722 89
all 16723
imp 16724 89
imp 16715 16725
ind 16694
= 707 16381
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16379 16732
imp 16733 89
= 0 495
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 484 16739
imp 16740 89
imp 16734 16741
imp 16719 16742
all 16743
all 16744
spec 16723 0 2411
= 184 17
imp 16747 89
all 16748
imp 16749 89
spec 196 5 2411
= 860 0
imp 16752 89
all 16753
imp 16754 89
imp 112 7033
imp 16755 16756
= 757 17
imp 16758 89
all 16759
imp 16760 89
imp 123 7809
imp 16761 16762
all 16763
spec 140 6 2411
spec 16764 0 16765
spec 16757 5 16766
mp 16719 16767 2411
spec 112 5 2411
mp 16715 16768 16769
mp 16750 16751 16770
intro 16771
dne 16772
intro 16773
intro 16774
gen 16775
gen 16776
mp 16745 16746 16777
intro 16778
intro 16779
mp 16726 16727 16780
mp 545 2411 2411
= 184 758
imp 16783 89
all 16784
imp 16785 89
imp 927 730
imp 16786 16787
all 16788
all 16789
imp 16790 89
all 16791
imp 16792 89
imp 12054 89
all 16794
imp 894 89
all 16796
imp 16797 89
= 918 495
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 484 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
all 16808
spec 512 288 2411
spec 16809 142 16810
spec 16798 5 16811
= 184 1372
imp 16813 89
all 16814
imp 16815 89
imp 15007 16469
imp 16816 16817
all 16818
all 16819
imp 16820 89
all 16821
imp 16822 89
= 184 15241
imp 16824 89
all 16825
imp 16826 89
+ 15246 17
= 5 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16827 16833
imp 16834 89
imp 16573 16469
imp 878 16836
all 16837
all 16838
imp 16839 89
imp 16835 16840
imp 16841 89
imp 16842 89
all 16843
imp 16264 2027
imp 250 16845
all 16846
* 758 707
s 16848
= 184 16849
imp 16850 89
all 16851
imp 16852 89
* 1 16849
+ 16854 17
= 5 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16853 16860
imp 16861 89
= 707 920
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 917 16867
imp 16868 89
= 127 920
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 917 16874
imp 16875 89
imp 16869 16876
imp 7131 16877
all 16878
all 16879
imp 16880 89
imp 16862 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16264 16886
imp 16847 16887
imp 7086 16888
imp 545 2290
imp 250 16890
all 16891
= 5 15044
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
imp 15042 16897
imp 16898 89
= 714 15000
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 14998 16904
imp 16905 89
= 127 15000
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 14998 16911
imp 16912 89
imp 16906 16913
imp 706 16914
all 16915
all 16916
imp 16917 89
imp 16899 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 7867 16923
imp 16892 16924
imp 7106 16925
all 16926
= 885 716
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 713 16932
imp 16933 89
imp 16934 730
imp 706 16935
all 16936
all 16937
imp 16938 89
imp 702 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 545 16944
imp 695 16945
imp 692 16946
all 16947
all 16948
spec 746 5 2411
spec 16949 127 16950
spec 16927 17 16951
spec 16889 1 16952
mp 582 16953 2411
= 8 714
imp 16955 89
all 16956
imp 16957 89
imp 16958 2027
imp 250 16959
spec 16960 1 2411
mp 250 16961 2411
= 143 707
imp 16963 89
all 16964
imp 16965 89
imp 13828 123
imp 7004 16967
spec 140 1 2411
spec 139 127 16969
spec 16968 288 16970
mp 586 16971 2411
mp 16966 16972 2411
mp 7867 16962 16973
intro 16974
intro 16975
gen 16976
mp 589 16954 16977
= 9397 142
imp 16979 89
all 16980
imp 16981 89
= 25 885
imp 16983 89
all 16984
imp 16985 89
imp 16296 123
imp 16986 16987
spec 139 707 16969
spec 16988 127 16989
= 7 11607
imp 16991 89
all 16992
imp 16993 89
+ 11612 5
= 885 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 16994 17000
imp 17001 89
= 8 885
imp 17003 89
all 17004
imp 17005 89
imp 17002 17006
= 8 918
imp 17008 89
all 17009
imp 17010 89
imp 927 17011
all 17012
= 8 2189
imp 17014 89
all 17015
imp 17016 89
imp 16071 17017
all 17018
all 17019
spec 751 707 2411
spec 17020 288 17021
spec 17013 17 17022
spec 17007 1 17023
mp 12054 17024 2411
mp 16958 16990 17025
mp 16982 17026 2411
mp 586 16978 17027
= 184 953
imp 17029 89
all 17030
imp 17031 89
imp 15231 16876
imp 17032 17033
all 17034
all 17035
imp 17036 89
all 17037
imp 17038 89
spec 17037 1 2411
= 5 288
imp 17041 89
= 860 714
imp 17043 89
all 17044
imp 17045 89
= 707 16136
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 16135 17051
imp 17052 89
= 142 16136
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 16135 17058
imp 17059 89
imp 17053 17060
imp 17046 17061
= 288 15000
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 14998 17067
imp 17068 89
imp 16906 17069
imp 16347 17070
all 17071
spec 17072 5 2411
spec 17062 1 17073
mp 878 17074 2411
= 7 15155
imp 17076 89
all 17077
imp 17078 89
+ 15160 5
= 1702 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
imp 17079 17085
imp 17086 89
imp 17087 17053
imp 17046 17088
imp 15289 16906
imp 16347 17090
all 17091
spec 17092 5 2411
spec 17089 1 17093
mp 878 17094 2411
mp 15007 17095 2411
mp 16573 17075 17096
intro 17097
imp 1926 7033
imp 136 17099
spec 225 5 2411
spec 17100 288 17101
= 860 6
imp 17103 89
all 17104
imp 17105 89
imp 17106 136
spec 540 5 2411
spec 17107 288 17108
mp 16816 17109 2411
mp 7009 17102 17110
mp 17042 17111 2411
mp 878 17098 17112
mp 16469 2411 17113
intro 17114
* 6 885
s 17116
= 184 17117
imp 17118 89
all 17119
imp 17120 89
* 1 17117
+ 17122 17
= 142 17123
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17121 17128
imp 17129 89
subst 1854 5 288 2411 5236
* 1372 918
s 17132
= 7 17133
imp 17134 89
all 17135
imp 17136 89
* 1 17133
+ 17138 5
= 2189 17139
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17137 17144
imp 17145 89
* 953 885
s 17147
= 7 17148
imp 17149 89
all 17150
imp 17151 89
* 1 17148
+ 17153 5
= 142 17154
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 17152 17159
imp 17160 89
= 757 17133
imp 17162 89
all 17163
imp 17164 89
+ 17138 142
= 2189 17166
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 17165 17171
imp 17172 89
* 953 2189
s 17174
= 1599 17175
imp 17176 89
all 17177
imp 17178 89
* 1 17175
+ 17180 288
= 1702 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 17179 17186
imp 17187 89
= 7 17175
imp 17189 89
all 17190
imp 17191 89
+ 17180 5
= 1702 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
imp 17192 17198
imp 17199 89
imp 17200 2347
imp 17188 17201
* 1031 1702
s 17203
= 184 17204
imp 17205 89
all 17206
imp 17207 89
* 1 17204
+ 17209 17
= 2425 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 17208 17215
imp 17216 89
= 7 17204
imp 17218 89
all 17219
imp 17220 89
+ 17209 5
= 2425 17222
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 17221 17227
imp 17228 89
imp 17229 119
imp 17217 17230
all 17231
* 357 2425
s 17233
= 184 17234
imp 17235 89
all 17236
imp 17237 89
* 1 17234
+ 17239 17
= 2426 17240
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 17238 17245
imp 17246 89
= 7 17234
imp 17248 89
all 17249
imp 17250 89
+ 17239 5
= 2426 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17251 17257
imp 17258 89
imp 17259 119
imp 17247 17260
all 17261
all 17262
= 2547 371
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 369 17268
imp 17269 89
= 2547 812
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
imp 811 17275
imp 17276 89
imp 17277 119
imp 17270 17278
all 17279
all 17280
all 17281
spec 825 918 2411
spec 17282 885 17283
spec 17263 288 17284
spec 17232 127 17285
spec 17202 1 17286
mp 17173 17287 2411
mp 17146 17288 2411
subst 17161 127 1 17289 2411
intro 17290
* 6 2189
s 17292
= 184 17293
imp 17294 89
all 17295
imp 17296 89
* 1 17293
+ 17298 17
= 1702 17299
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
imp 17297 17304
imp 17305 89
refl 288
law 17307
subst 7431 288 5 17131 17308
subst 17306 5 288 17309 2411
mp 17146 17291 17310
subst 17130 288 5 17131 17311
mp 16469 2411 17312
intro 17313
mp 17042 17115 17314
intro 17315
dne 17316
intro 17317
intro 17318
gen 17319
gen 17320
mp 16820 17040 17321
intro 17322
intro 17323
mp 16839 2411 2411
intro 17325
intro 17326
mp 16841 2411 17327
intro 17328
dne 17329
mp 16839 17324 17330
intro 17331
mp 16835 2411 2411
intro 17333
intro 17334
mp 16841 2411 17335
intro 17336
dne 17337
mp 16835 17332 17338
intro 17339
mp 16842 17340 2411
mp 17039 2411 17341
intro 17342
gen 17343
mp 16844 17028 17344
intro 17345
dne 17346
mp 16823 2411 17347
intro 17348
gen 17349
mp 16795 16812 17350
intro 17351
dne 17352
mp 16793 2411 17353
intro 17354
gen 17355
mp 16692 16782 17356
intro 17357
dne 17358
intro 17359
= 25 183
imp 17361 89
all 17362
imp 17363 89
imp 201 123
imp 17364 17365
spec 139 208 16969
spec 17366 17 17367
spec 117 1 2411
mp 117 17368 17369
mp 637 17370 2411
mp 545 17360 17371
intro 17372
intro 17373
gen 17374
mp 16711 16781 17375
mp 16695 16698 17376
intro 17377
intro 17378
intro 17379
gen 17380
gen 17381
gen 17382
gen 17383
mp 859 16686 17384
intro 17385
+ 669 5
= 17387 288
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 811 17392
imp 17393 89
+ 669 17
= 17395 288
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 369 17400
imp 17401 89
= 860 15241
imp 17403 89
all 17404
imp 17405 89
* 15241 1
+ 17407 127
= 17408 707
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17406 17413
imp 17414 89
+ 17407 5
= 17416 707
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 15245 17421
imp 17422 89
imp 17423 1925
imp 17415 17424
* 16849 1
+ 17426 17
= 17427 714
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 16853 17432
imp 17433 89
= 7 16849
imp 17435 89
all 17436
imp 17437 89
+ 17426 5
= 17439 714
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17438 17444
imp 17445 89
imp 17446 119
imp 17434 17447
all 17448
= 782 885
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 781 17454
imp 17455 89
= 466 885
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 464 17461
imp 17462 89
imp 17463 119
imp 17456 17464
all 17465
all 17466
spec 801 142 2411
spec 17467 479 17468
spec 17449 5 17469
spec 17425 1 17470
imp 15254 17423
* 709 1
+ 17473 5
= 17474 714
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 713 17479
imp 17480 89
imp 723 17481
all 17482
= 885 495
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 484 17488
imp 17489 89
= 486 885
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 484 17495
imp 17496 89
imp 17490 17497
all 17498
all 17499
spec 806 142 2411
spec 17500 127 17501
spec 17483 17 17502
spec 17472 5 17503
mp 378 17504 2411
mp 17402 17471 17505
spec 17472 1 17503
mp 819 17507 2411
mp 17394 17506 17508
intro 17509
intro 17510
gen 17511
gen 17512
gen 17513
gen 17514
gen 17515
mp 826 17386 17516
intro 17517
mp 484 2411 2411
intro 17519
intro 17520
mp 501 2411 17521
intro 17522
dne 17523
mp 484 2411 17524
mp 499 2411 2411
intro 17526
intro 17527
mp 501 2411 17528
intro 17529
dne 17530
spec 17397 1 2411
* 365 5
+ 17533 17
= 17534 1
subst 3530 142 495 2411 4674
= 17534 42
= 669 370
spec 66 480 2411
spec 17538 1 17539
refl 486
law 17541
subst 17537 485 494 17540 17542
subst 17535 495 142 17536 17543
mp 487 17532 17544
intro 17545
mp 17399 2411 17546
intro 17547
gen 17548
mp 498 17531 17549
intro 17550
dne 17551
mp 490 17525 17552
intro 17553
intro 17554
gen 17555
gen 17556
gen 17557
gen 17558
mp 807 17518 17559
intro 17560
imp 768 89
all 17562
+ 763 17
= 764 17564
= 7982 3890
imp 17566 11001
spec 7988 17 7989
spec 17567 763 17568
+ 11329 142
= 17570 1
* 758 1
+ 17572 127
+ 11329 127
= 17573 17574
imp 545 1925
imp 136 17576
spec 229 5 2411
spec 17577 1 17578
= 860 758
imp 17580 89
all 17581
imp 17582 89
= 757 1372
imp 17584 89
all 17585
imp 17586 89
+ 1001 127
= 17588 707
+ 17572 142
= 17590 707
imp 17591 219
imp 17589 17592
imp 17587 17593
= 1599 953
imp 17595 89
all 17596
imp 17597 89
+ 1373 142
= 17599 714
* 1372 1
+ 17601 288
= 17602 714
imp 17603 219
imp 17600 17604
imp 17598 17605
all 17606
= 2158 1031
imp 17608 89
all 17609
imp 17610 89
+ 2198 288
= 17612 885
* 953 1
+ 17614 17
= 17615 885
imp 17616 219
imp 17613 17617
imp 17611 17618
all 17619
all 17620
= 757 1403
imp 17622 89
all 17623
imp 17624 89
+ 2159 127
= 17626 918
* 1031 1
+ 17628 17
= 17629 918
imp 17630 219
imp 17627 17631
imp 17625 17632
all 17633
all 17634
all 17635
all 7917
spec 776 288 2411
spec 17637 142 17638
spec 17636 17 17639
spec 17621 127 17640
spec 17607 1 17641
spec 17594 5 17642
mp 17583 17643 2411
mp 768 17644 2411
mp 765 17645 2411
mp 123 17579 17646
= 1599 1372
imp 17648 89
all 17649
imp 17650 89
= 17570 707
= 17573 707
imp 17653 545
imp 17652 17654
imp 17651 17655
= 2158 953
imp 17657 89
all 17658
imp 17659 89
+ 1373 288
= 17661 714
+ 17601 142
= 17663 714
imp 17664 219
imp 17662 17665
imp 17660 17666
all 17667
= 2436 1031
imp 17669 89
all 17670
imp 17671 89
+ 2198 707
= 17673 885
imp 17674 17617
imp 17672 17675
all 17676
all 17677
spec 17636 127 17639
spec 17678 17 17679
spec 17668 5 17680
spec 17656 1 17681
mp 762 17682 2411
mp 765 17683 2411
mp 768 17684 2411
mp 219 17647 17685
subst 1854 5 1 17686 5236
subst 5369 1 5 17687 5373
refl 17564
law 17689
subst 17575 5 1 17688 17690
= 1 17588
refl 767
law 17693
subst 17692 767 288 2411 17694
subst 11003 767 17564 17691 17695
subst 17571 288 17564 17696 2411
mp 17565 17569 17697
mp 10908 2411 17698
intro 17699
gen 17700
mp 17563 2411 17701
intro 17702
dne 17703
mp 37 2411 17704
intro 17705
gen 17706
mp 785 2411 17707
intro 17708
dne 17709
intro 17710
mp 793 2411 2411
intro 17712
intro 17713
mp 795 2411 17714
intro 17715
dne 17716
mp 793 17711 17717
intro 17718
mp 464 2411 2411
intro 17720
intro 17721
mp 795 2411 17722
intro 17723
dne 17724
mp 464 17719 17725
intro 17726
mp 796 17727 2411
intro 17728
mp 786 2411 2411
intro 17730
intro 17731
mp 788 2411 17732
intro 17733
dne 17734
mp 786 17729 17735
intro 17736
intro 8350
intro 17738
mp 788 2411 17739
intro 17740
dne 17741
mp 781 17737 17742
intro 17743
mp 789 17744 2411
intro 17745
intro 17746
gen 17747
gen 17748
gen 17749
gen 17750
mp 802 17561 17751
intro 17752
s 17570
+ 17754 1
= 17755 17570
imp 17756 89
all 17757
imp 17758 89
spec 196 764 2411
+ 17588 1
= 17761 17570
imp 17762 89
all 17763
imp 17764 89
= 17755 17588
imp 17766 89
all 17767
imp 17768 89
+ 11574 288
s 17770
+ 17771 1
* 1372 17
+ 17773 142
= 17772 17774
imp 17775 89
all 17776
imp 17777 89
+ 17774 1
= 17779 5
imp 17780 89
all 17781
imp 17782 89
= 17772 5
imp 17784 89
all 17785
imp 17786 89
imp 17783 17787
imp 17778 17788
+ 12087 707
s 17790
+ 17791 1
= 17792 17
imp 17793 89
all 17794
imp 17795 89
= 17792 5
imp 17797 89
all 17798
imp 17799 89
imp 123 17800
imp 17796 17801
all 17802
s 764
spec 140 17804 2411
spec 17803 767 17805
spec 17789 764 17806
+ 11329 758
+ 17808 1
= 17809 17588
imp 17810 89
all 17811
imp 17812 89
= 17755 17808
imp 17814 89
all 17815
imp 17816 89
+ 11574 1372
= 17772 17818
imp 17819 89
all 17820
imp 17821 89
+ 17818 1
= 17823 5
imp 17824 89
all 17825
imp 17826 89
imp 17827 17787
imp 17822 17828
+ 763 756
spec 17803 17830 17805
spec 17829 767 17831
+ 11329 756
+ 17833 1
= 17834 17808
imp 17835 89
all 17836
imp 17837 89
= 17755 17833
imp 17839 89
all 17840
imp 17841 89
+ 11574 758
= 17772 17843
imp 17844 89
all 17845
imp 17846 89
+ 17843 1
= 17848 5
imp 17849 89
all 17850
imp 17851 89
imp 17852 17787
imp 17847 17853
+ 763 357
spec 17803 17855 17805
spec 17854 17830 17856
= 17804 17855
= 17754 1
imp 17859 17787
spec 125 17804 2411
spec 17860 17855 17861
= 1 17833
addS 763 127
law 17864
refl 17855
law 17866
subst 17863 17855 17804 17865 17867
mp 17858 17862 17868
mp 17842 17857 17869
+ 11329 1
= 17871 11329
imp 17872 89
all 17873
imp 17874 89
+ 11574 1
= 17876 11574
imp 17877 89
all 17878
imp 17879 89
+ 11574 5
= 17848 17881
imp 17882 89
all 17883
imp 17884 89
imp 8050 17885
imp 17880 17886
+ 12087 1
= 17888 12087
imp 17889 89
all 17890
imp 17891 89
+ 12087 17
+ 17893 1
+ 12087 5
= 17894 17895
imp 17896 89
all 17897
imp 17898 89
imp 123 17899
imp 17892 17900
all 17901
+ 12137 1
= 17903 127
imp 17904 89
all 17905
imp 17906 89
+ 12137 17
+ 17908 1
= 17909 150
imp 17910 89
all 17911
imp 17912 89
imp 123 17913
imp 17907 17914
all 17915
all 17916
spec 159 763 2411
spec 17917 763 17918
spec 17902 357 17919
spec 17887 756 17920
spec 107 763 2411
mp 17875 17921 17922
mp 762 17923 2411
mp 17838 17870 17924
mp 17817 17832 17925
+ 1001 1
= 17927 17588
imp 17928 89
all 17929
imp 17930 89
= 17809 1001
imp 17932 89
all 17933
imp 17934 89
= 17823 17773
imp 17936 89
all 17937
imp 17938 89
+ 17773 1
= 17940 5
imp 17941 89
all 17942
imp 17943 89
imp 17944 17827
imp 17939 17945
+ 12087 953
+ 17947 1
= 17948 17
imp 17949 89
all 17950
imp 17951 89
= 17948 5
imp 17953 89
all 17954
imp 17955 89
imp 123 17956
imp 17952 17957
all 17958
spec 140 17830 2411
spec 17959 766 17960
spec 17946 767 17961
* 758 183
+ 17963 1
= 17964 1001
imp 17965 89
all 17966
imp 17967 89
= 17809 17963
imp 17969 89
all 17970
imp 17971 89
* 1372 357
= 17823 17973
imp 17974 89
all 17975
imp 17976 89
+ 17973 1
= 17978 5
imp 17979 89
all 17980
imp 17981 89
imp 17982 17827
imp 17977 17983
* 756 6
spec 17959 17985 17960
spec 17984 766 17986
= 17830 17985
= 17808 1
imp 17989 17827
spec 125 17830 2411
spec 17990 17985 17991
= 1 17963
mulS 756 5
law 17994
refl 17985
law 17996
subst 17993 17985 17830 17995 17997
mp 17988 17992 17998
mp 17972 17987 17999
= 1599 758
imp 18001 89
all 18002
imp 18003 89
= 2158 1372
imp 18005 89
all 18006
imp 18007 89
= 17978 1373
imp 18009 89
all 18010
imp 18011 89
imp 7033 18012
imp 18008 18013
= 2436 953
imp 18015 89
all 18016
imp 18017 89
* 953 17
+ 18019 1
= 18020 2198
imp 18021 89
all 18022
imp 18023 89
imp 123 18024
imp 18018 18025
all 18026
= 2515 127
imp 18028 89
all 18029
imp 18030 89
* 1031 17
+ 18032 1
= 18033 163
imp 18034 89
all 18035
imp 18036 89
imp 123 18037
imp 18031 18038
all 18039
all 18040
spec 172 756 2411
spec 18041 756 18042
spec 18027 6 18043
spec 18014 1 18044
spec 107 756 2411
mp 18004 18045 18046
mp 201 18047 2411
mp 17968 18000 18048
mp 17935 17962 18049
= 767 767
spec 17929 17 2411
mp 18051 18052 17694
intro 18053
mp 17931 18050 18054
mp 17813 17926 18055
mp 17769 17807 18056
= 767 764
= 17588 1
imp 18059 17783
spec 125 767 2411
spec 18060 764 18061
= 1 17570
refl 764
law 18064
subst 18063 764 288 2411 18065
subst 18059 288 764 18066 2411
mp 18058 18062 18067
mp 17765 18057 18068
mp 17759 17760 18069
intro 18070
imp 219 89
spec 754 1 2411
spec 753 5 18073
mp 18072 18074 2411
mp 201 18071 18075
intro 18076
dne 18077
intro 18078
intro 18079
intro 18080
gen 18081
gen 18082
gen 18083
gen 18084
gen 18085
gen 18086
mp 777 17753 18087
intro 18088
imp 5369 89
spec 225 1 2411
spec 224 5 18091
mp 219 18092 13976
imp 1925 136
spec 125 5 2411
spec 18094 1 18095
subst 5369 1 5 2411 5373
mp 119 18096 18097
mp 123 2411 18098
intro 18099
mp 18090 18093 18100
intro 18101
gen 18102
gen 18103
mp 755 18089 18104
intro 18105
+ 5 494
= 18107 142
spec 7002 494 2411
* 5 365
+ 17 18110
= 18111 1
spec 7464 494 7465
subst 18112 495 142 17536 18113
mp 18108 18109 18114
intro 18115
mp 7004 2411 18116
intro 18117
gen 18118
mp 498 17531 18119
intro 18120
dne 18121
intro 18122
gen 18123
gen 18124
gen 18125
gen 18126
mp 752 18106 18127
intro 18128
* 15748 1
* 15241 17
s 18131
= 18130 18132
imp 18133 89
all 18134
imp 18135 89
imp 1877 18136
all 18137
imp 18138 89
all 18139
imp 219 292
imp 250 18141
all 18142
* 6 707
s 18144
* 18145 1
* 11524 17
s 18147
= 18146 18148
imp 18149 89
all 18150
imp 18151 89
imp 637 18152
all 18153
imp 18154 89
all 18155
imp 18156 89
imp 18143 18157
imp 582 18158
spec 654 17 2411
spec 18159 5 18160
mp 692 18161 2411
mp 695 18162 2411
+ 15246 127
= 5 18164
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
imp 17406 18169
imp 18170 89
imp 894 16469
imp 878 18172
all 18173
all 18174
imp 18175 89
imp 18171 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
s 17533
* 364 288
+ 18183 17
* 18182 18184
+ 288 18185
= 18186 371
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
imp 369 18191
imp 18192 89
* 16849 127
s 18194
* 16848 714
+ 18196 142
* 18195 18197
+ 714 18198
= 18199 716
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 713 18204
imp 18205 89
imp 723 18206
imp 706 18207
all 18208
all 18209
imp 18210 89
imp 18193 18211
imp 18212 89
s 485
* 479 142
+ 18215 5
* 18214 18216
+ 142 18217
spec 18179 18218 2411
= 25 364
imp 18220 89
all 18221
imp 18222 89
imp 136 17106
spec 190 5 2411
spec 18224 479 18225
= 143 364
imp 18227 89
all 18228
imp 18229 89
imp 13828 136
imp 7853 18231
= 143 17
imp 18233 89
all 18234
imp 18235 89
imp 123 830
imp 18236 18237
all 18238
spec 140 5 2411
spec 18239 127 18240
spec 18232 479 18241
mp 6918 18242 2411
+ 14826 1
= 18244 364
imp 18245 89
all 18246
imp 18247 89
= 143 14826
imp 18249 89
all 18250
imp 18251 89
= 7854 14849
imp 18253 89
all 18254
imp 18255 89
+ 14849 1
= 18257 5
imp 18258 89
all 18259
imp 18260 89
imp 18261 13828
imp 18256 18262
= 7859 17
imp 18264 89
all 18265
imp 18266 89
imp 123 7863
imp 18267 18268
all 18269
spec 140 127 2411
spec 18270 11493 18271
spec 18263 479 18272
= 127 11493
spec 13849 11493 13850
= 1 14826
spec 56 127 2411
refl 11493
law 18278
subst 18276 11493 127 18277 18279
mp 18274 18275 18280
mp 18252 18273 18281
= 143 142
imp 18283 89
all 18284
imp 18285 89
= 18257 763
imp 18287 89
all 18288
imp 18289 89
imp 13828 18290
imp 7805 18291
= 246 758
imp 18293 89
all 18294
imp 18295 89
+ 12425 1
= 18297 1001
imp 18298 89
all 18299
imp 18300 89
imp 123 18301
imp 18296 18302
all 18303
= 18297 163
imp 18305 89
all 18306
imp 18307 89
imp 123 18308
imp 692 18309
all 18310
all 18311
spec 172 51 2411
spec 18312 183 18313
spec 18304 127 18314
spec 18292 127 18315
spec 436 17 2411
mp 7801 18316 18317
spec 107 127 2411
mp 18286 18318 18319
mp 18248 18282 18320
mp 18230 18243 18321
mp 18223 18226 18322
mp 369 2411 18323
* 1 18216
+ 18325 142
* 18326 480
+ 18327 5
= 18218 18328
spec 18188 18326 2411
s 669
* 18331 18184
+ 288 18332
* 1 18184
+ 18334 288
* 18335 365
+ 18336 17
= 18333 18337
s 17407
* 15240 707
+ 18340 5
* 18339 18341
+ 707 18342
* 1 18341
+ 18344 707
* 18345 15241
+ 18346 5
= 18343 18347
all 18348
s 17426
* 16848 17
+ 18351 5
* 18350 18352
+ 17 18353
* 1 18352
+ 18355 17
* 18356 16849
+ 18357 5
= 18354 18358
all 18359
all 18360
spec 667 479 2411
spec 18361 142 18362
spec 18349 5 18363
spec 18338 1 18364
mp 18329 18330 18365
intro 18366
mp 18190 18324 18367
intro 18368
mp 18193 2411 18369
= 17473 18198
imp 18371 89
all 18372
imp 18373 89
* 15038 1
= 18375 5
imp 18376 89
all 18377
imp 18378 89
+ 885 5
= 18380 15044
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 15042 18385
imp 18386 89
imp 18379 18387
imp 15051 18388
+ 18340 127
* 18132 18390
= 184 15057
imp 18392 89
all 18393
imp 18394 89
+ 15062 17
= 918 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18395 18401
imp 18402 89
* 15057 1
= 18404 5
imp 18405 89
all 18406
imp 18407 89
+ 918 5
= 18409 18396
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18395 18414
imp 18415 89
imp 18408 18416
imp 18403 18417
all 18418
* 11711 1
= 18420 5
imp 18421 89
all 18422
imp 18423 89
+ 2189 5
= 18425 11717
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 11715 18430
imp 18431 89
imp 18424 18432
imp 11724 18433
all 18434
all 18435
= 1702 371
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 369 18441
imp 18442 89
+ 1702 5
= 18444 371
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 369 18449
imp 18450 89
imp 673 18451
imp 18443 18452
all 18453
all 18454
all 18455
spec 687 707 2411
spec 18456 288 18457
spec 18436 5 18458
spec 18419 1 18459
spec 18389 18391 18460
mp 723 18461 2411
= 17473 18195
imp 18463 89
all 18464
imp 18465 89
* 1372 714
s 18467
* 18468 142
s 18469
= 18375 18470
imp 18471 89
all 18472
imp 18473 89
* 18470 5
= 18375 18475
imp 18476 89
all 18477
imp 18478 89
imp 18474 18479
= 18404 17
imp 18481 89
all 18482
imp 18483 89
= 18404 69
imp 18485 89
all 18486
imp 18487 89
imp 18484 18488
all 18489
spec 537 15748 2411
spec 18490 18132 18491
spec 18480 18390 18492
* 6 714
s 18494
* 18495 1
= 18496 18470
imp 18497 89
all 18498
imp 18499 89
imp 7392 18500
spec 18501 5 2411
mp 706 18502 2411
mp 18466 18493 18503
mp 18374 18462 18504
intro 18505
intro 18506
gen 18507
gen 18508
mp 18210 18370 18509
intro 18510
mp 18213 18219 18511
intro 18512
mp 18181 2411 18513
intro 18514
gen 18515
mp 18140 18163 18516
intro 18517
dne 18518
intro 18519
intro 18520
intro 18521
gen 18522
gen 18523
gen 18524
gen 18525
mp 747 18129 18526
intro 18527
mp 369 2411 2411
intro 18529
intro 18530
mp 377 2411 18531
intro 18532
dne 18533
mp 369 2411 18534
mp 375 2411 2411
intro 18536
intro 18537
mp 377 2411 18538
intro 18539
dne 18540
+ 707 17
= 18542 18164
imp 18543 89
all 18544
imp 18545 89
= 17407 17
imp 18547 89
all 18548
+ 16854 142
= 8968 18550
imp 18551 89
all 18552
imp 18553 89
* 8 15241
+ 18555 127
= 18542 18556
spec 18552 8 2411
* 18 16849
+ 18559 142
= 3890 18560
* 5 15241
+ 18562 127
= 1 714
refl 707
law 18565
subst 18564 707 18563 2411 18566
* 17 16849
+ 18568 142
+ 18569 1
= 18570 18560
* 16849 5
= 1 18572
refl 17407
law 18574
subst 18573 17407 17 2411 18575
subst 1834 17 17407 18576 5051
+ 18569 18572
= 18578 1
* 1 6429
* 5 6429
+ 9601 127
+ 18581 18582
+ 5 18583
+ 3528 18584
+ 18580 18585
+ 1 18586
= 1 18560
= 18560 1
+ 18581 9601
+ 5 18590
+ 3528 18591
+ 18580 18592
+ 1 18593
+ 18594 127
* 5 6499
* 17 6499
+ 18597 12877
+ 17 18598
+ 4677 18599
+ 18596 18600
+ 5 18601
+ 18602 142
= 18603 1
+ 18593 127
+ 1 18605
+ 18601 142
+ 5 18607
= 18608 8
= 18607 1
+ 18592 127
+ 18580 18611
+ 18600 142
+ 18596 18613
+ 18596 1
= 18614 18615
= 18613 1
+ 18591 127
+ 3528 18618
+ 18599 142
+ 4677 18620
= 18621 4724
= 18620 1
+ 18590 127
+ 5 18624
+ 18598 142
+ 17 18626
= 18627 25
+ 18598 1
+ 12877 1
+ 18597 18630
= 18629 18631
* 707 714
* 127 18633
+ 18634 5
+ 18635 1
+ 18634 8
= 18636 18637
all 18638
spec 23 18581 2411
spec 18639 9601 18640
spec 18632 127 18641
refl 18625
law 18643
subst 18628 18624 18583 18642 18644
+ 18599 1
+ 17 18629
= 18646 18647
= 174 9849
all 18649
spec 23 5 2411
spec 18650 18590 18651
spec 18648 127 18652
subst 18623 18625 18584 18645 18653
refl 18619
law 18655
subst 18622 18618 18584 18654 18656
+ 18600 1
+ 4677 18646
= 18658 18659
spec 9645 18591 9646
spec 18660 127 18661
subst 18617 18619 18585 18657 18662
refl 18612
law 18664
subst 18616 18611 18585 18663 18665
+ 18601 1
+ 18596 18658
= 18667 18668
* 17 18633
+ 18670 5
+ 18671 1
+ 18670 8
= 18672 18673
all 18674
spec 23 18580 2411
spec 18675 18592 18676
spec 18669 127 18677
subst 18610 18612 18586 18666 18678
refl 18606
law 18680
subst 18609 18605 18586 18679 18681
+ 18602 1
+ 5 18667
= 18683 18684
spec 23 1 2411
spec 22 18593 18686
spec 18685 127 18687
subst 18604 18606 18587 18682 18688
= 18560 7982
= 18559 1
+ 6429 288
+ 51 18692
* 13 18693
+ 6499 707
+ 51 18695
* 13693 18696
= 18697 1
+ 18580 3528
+ 1 18699
+ 18700 18591
+ 18596 4677
+ 5 18702
+ 18703 18599
= 18704 1
+ 18699 18591
+ 1 18706
+ 18702 18599
+ 5 18708
= 18709 8
+ 18702 1
+ 18596 4724
= 18711 18712
spec 18675 3528 18676
spec 18713 18591 18714
refl 18707
law 18716
subst 18710 18706 18593 18715 18717
+ 18703 1
+ 5 18711
= 18719 18720
spec 22 18699 18686
spec 18721 18591 18722
subst 18705 18707 18594 18718 18723
* 1 18693
* 5 18693
+ 18725 18726
* 5 18696
* 17 18696
+ 18728 18729
= 18730 1
+ 18700 18726
+ 18703 18729
= 18733 18719
= 18729 1
* 5 51
* 5 18692
+ 18736 18737
* 17 18695
+ 5455 18739
= 18740 1
+ 5 18737
+ 17 18739
= 18743 25
+ 6499 1
* 17 18745
+ 18597 70
= 18746 18747
* 127 8
+ 163 526
= 18749 18750
all 18751
spec 74 5 2411
spec 18752 6429 18753
spec 18748 288 18754
refl 18742
law 18756
subst 18744 18737 18590 18755 18757
+ 1 18739
= 18740 18759
spec 53 5 2411
refl 18738
law 18762
subst 18760 18736 5 18761 18763
subst 18741 18742 18591 18758 18764
* 17 246
+ 5455 70
= 18766 18767
spec 18752 51 18753
spec 18768 18692 18769
subst 18735 18738 18591 18765 18770
refl 18732
law 18772
subst 18734 18726 18591 18771 18773
+ 1 18729
= 18730 18775
= 18728 1
* 1 18692
+ 52 18778
* 5 18695
+ 18736 18780
= 18781 1
+ 1 18778
+ 5 18780
= 18784 8
* 5 18745
+ 18596 59
= 18786 18787
spec 74 1 2411
spec 73 6429 18789
spec 18788 288 18790
refl 18783
law 18792
subst 18785 18778 18699 18791 18793
+ 1 18780
= 18781 18795
spec 53 1 2411
refl 18779
law 18798
subst 18796 52 1 18797 18799
subst 18782 18783 18700 18794 18800
* 5 246
+ 18736 59
= 18802 18803
spec 73 51 18789
spec 18804 18692 18805
subst 18777 18779 18700 18801 18806
refl 18727
law 18808
subst 18776 18725 18700 18807 18809
subst 18731 18732 18701 18774 18810
* 13693 1
+ 59 70
= 18812 18813
spec 80 1 2411
spec 79 5 18815
spec 18814 18693 18816
subst 18698 18727 18701 18811 18817
subst 18698 18701 18594 18724 18818
* 13 15241
* 13693 16849
= 18821 18812
= 16849 1
+ 18692 51
+ 18695 51
= 18825 1
+ 6429 8840
+ 6499 246
+ 51 18745
= 18828 18829
+ 18633 8
+ 18633 1
+ 5 18832
= 18831 18833
all 18834
spec 34 6429 2411
spec 18835 51 18836
spec 18830 288 18837
+ 6429 8689
+ 6499 9392
= 18840 18745
spec 13352 51 13353
refl 18839
law 18843
subst 18841 8689 8840 18842 18844
+ 18695 1
+ 6499 7859
= 18846 18847
+ 18633 5
+ 18849 1
= 18850 18831
all 18851
spec 23 6429 2411
spec 18852 288 18853
spec 18848 51 18854
subst 18826 18839 18827 18845 18855
subst 18826 18827 18693 18838 18856
s 18692
= 1 18825
+ 18692 0
s 18860
+ 18695 0
s 18862
= 18863 208
add0 18692
law 18865
refl 18861
law 18867
subst 18864 18860 18692 18866 18868
addS 18692 0
law 18870
subst 18826 18861 18858 18869 18871
refl 18824
law 18873
subst 18859 18824 18858 18872 18874
= 16849 208
= 16848 1
* 8680 288
* 8840 707
= 18879 1
+ 288 6429
spec 13352 6429 13353
+ 14849 6429
* 51 707
+ 18884 6499
+ 1 6499
= 18885 18886
spec 56 288 2411
refl 18883
law 18889
subst 18887 14849 288 18888 18890
* 8840 1
+ 55 1174
= 18892 18893
* 3879 1
+ 55 59
= 18895 18896
all 18897
spec 80 51 2411
spec 18898 142 18899
spec 18894 288 18900
subst 18880 18883 18881 18891 18901
subst 18880 18881 18692 18882 18902
= 16848 4732
refl 15240
law 18905
subst 18904 756 8680 8707 18906
subst 18877 18878 18692 18903 18907
refl 15241
law 18909
subst 18876 15240 18692 18908 18910
subst 18823 18858 18824 18875 18911
subst 18823 18824 18693 18857 18912
refl 18820
law 18914
subst 18822 15241 18693 18913 18915
= 18559 16854
refl 18555
law 18918
subst 18917 8 13 13715 18919
subst 18691 18820 18694 18916 18920
subst 18691 18694 18594 18819 18921
refl 18556
law 18923
subst 18690 18555 18594 18922 18924
subst 18589 18595 18587 18689 18925
subst 18588 18556 18587 18926 18924
+ 18584 18700
+ 12877 142
+ 18597 18929
+ 17 18930
+ 18931 18703
= 18932 1
+ 3528 18583
+ 18580 18934
+ 1 18935
+ 5 18936
+ 4677 18930
+ 18596 18938
+ 5 18939
+ 17 18940
= 18941 1
+ 5 18935
+ 1 18943
+ 17 18939
+ 5 18945
= 18946 8
= 18945 1
+ 5 18934
+ 18580 18949
+ 17 18938
+ 18596 18951
= 18952 18615
+ 17 4724
+ 4677 25
= 18954 18955
all 9851
spec 34 5 2411
spec 18957 3528 18958
spec 18956 18583 18959
refl 18950
law 18961
subst 18953 18949 18585 18960 18962
+ 17 18615
+ 18596 25
= 18964 18965
spec 18957 18580 18958
spec 18966 18934 18967
subst 18948 18950 18586 18963 18968
refl 18944
law 18970
subst 18947 18943 18586 18969 18971
spec 18957 1 18958
spec 32 18935 18973
subst 18942 18944 18587 18972 18974
+ 18583 18700
+ 5 18976
+ 18930 18703
+ 17 18978
= 18979 25
= 18978 1
+ 3528 18582
+ 18580 18982
+ 1 18983
+ 18581 18984
+ 4677 18929
+ 18596 18986
+ 5 18987
+ 18597 18988
= 18989 1
+ 18581 18983
+ 1 18991
+ 18597 18987
+ 5 18993
= 18994 8
= 18993 1
+ 18581 18982
+ 18580 18997
+ 18597 18986
+ 18596 18999
= 19000 18615
+ 18597 4724
+ 18597 1
+ 4677 19003
= 19002 19004
+ 18634 1
+ 5 19006
= 18637 19007
all 19008
spec 34 18581 2411
spec 19009 3528 19010
spec 19005 18582 19011
refl 18998
law 19013
subst 19001 18997 18934 19012 19014
+ 18597 18615
+ 18596 19003
= 19016 19017
spec 19009 18580 19010
spec 19018 18982 19019
subst 18996 18998 18935 19015 19020
refl 18992
law 19022
subst 18995 18991 18935 19021 19023
+ 18597 8
+ 5 19003
= 19025 19026
spec 19009 1 19010
spec 19027 18983 19028
subst 18990 18992 18936 19024 19029
+ 18582 18700
+ 18581 19031
+ 18929 18703
+ 18597 19033
= 19034 19003
= 19033 1
+ 3528 127
+ 18580 19037
+ 1 19038
+ 9601 19039
+ 4677 142
+ 18596 19041
+ 5 19042
+ 12877 19043
= 19044 1
+ 9601 19038
+ 1 19046
+ 12877 19042
+ 5 19048
= 19049 8
= 19048 1
+ 9601 19037
+ 18580 19052
+ 12877 19041
+ 18596 19054
= 19055 18615
+ 12877 4724
+ 4677 18630
= 19057 19058
+ 12940 8
+ 12940 1
+ 5 19061
= 19060 19062
all 19063
spec 34 9601 2411
spec 19064 3528 19065
spec 19059 127 19066
refl 19053
law 19068
subst 19056 19052 18982 19067 19069
+ 12877 18615
+ 18596 18630
= 19071 19072
spec 19064 18580 19065
spec 19073 19037 19074
subst 19051 19053 18983 19070 19075
refl 19047
law 19077
subst 19050 19046 18983 19076 19078
+ 12877 8
+ 5 18630
= 19080 19081
spec 19064 1 19065
spec 19082 19038 19083
subst 19045 19047 18984 19079 19084
+ 127 18700
+ 9601 19086
+ 142 18703
+ 12877 19088
= 19089 18630
= 19088 1
+ 127 18699
+ 1 19092
+ 142 18702
+ 5 19094
= 19095 8
= 19094 1
+ 127 3528
+ 18580 19098
+ 142 4677
+ 18596 19100
= 19101 18615
spec 8769 3528 8770
refl 19099
law 19104
subst 19102 19098 19037 19103 19105
+ 142 18615
+ 18596 143
= 19107 19108
spec 9388 18580 9389
spec 19109 3528 19110
subst 19097 19099 19038 19106 19111
refl 19093
law 19113
subst 19096 19092 19038 19112 19114
spec 9388 1 9389
spec 3819 18699 19116
subst 19091 19093 19039 19115 19117
refl 19087
law 19119
subst 19090 19086 19039 19118 19120
+ 18929 1
+ 12877 143
= 19122 19123
+ 12940 5
+ 19125 1
= 19126 19060
all 19127
spec 23 9601 2411
spec 19128 127 19129
spec 19124 18700 19130
subst 19036 19087 19040 19121 19131
subst 19036 19040 18984 19085 19132
refl 19032
law 19134
subst 19035 19031 18984 19133 19135
+ 18930 1
+ 18597 19122
= 19137 19138
spec 18639 18582 18640
spec 19139 18700 19140
subst 18981 19032 18985 19136 19141
subst 18981 18985 18936 19030 19142
refl 18977
law 19144
subst 18980 18976 18936 19143 19145
+ 18931 1
+ 17 19137
= 19147 19148
spec 18650 18583 18651
spec 19149 18700 19150
subst 18933 18977 18937 19146 19151
subst 18933 18937 18587 18975 19152
+ 18584 17407
+ 18931 18572
= 19155 19147
= 18572 1
* 18693 1
* 18696 5
= 19159 1
* 18692 1
+ 55 19161
* 18695 5
+ 325 19163
= 19164 1
+ 1 19161
+ 5 19163
= 19167 8
= 19163 1
+ 6703 1174
* 6499 5
+ 19171 3381
= 19172 1
+ 18580 1174
+ 18596 3381
= 19175 18615
refl 19174
law 19177
subst 19176 1174 3528 4735 19178
= 19172 13996
= 19171 1
* 142 3528
* 288 4677
= 19183 1
* 6676 288
* 9601 1
* 5 1174
= 19186 19187
spec 85 142 6773
spec 19188 288 19189
* 1207 288
* 1172 707
= 19192 4732
refl 19191
law 19194
subst 19193 1207 6676 9700 19195
= 1 19192
spec 6876 1 6877
spec 6688 288 19198
subst 19197 19191 19182 19199 19195
subst 19184 19191 19185 19196 19200
subst 19184 19185 18580 19190 19201
* 288 3381
= 19203 1174
refl 6704
law 19205
subst 19204 1174 3528 4735 19206
* 6499 1
* 288 4731
= 19208 19209
spec 6876 288 6877
spec 19210 1 19211
subst 19181 6704 19182 19207 19212
subst 19181 19182 18580 19202 19213
refl 19170
law 19215
subst 19180 6703 18580 19214 19216
subst 19173 19174 18699 19179 19217
* 18695 1
+ 19208 4731
= 19219 19220
* 18849 1
* 18633 1
+ 19223 59
= 19222 19224
all 19225
spec 80 6429 2411
spec 19226 288 19227
spec 19221 1 19228
subst 19169 19170 18699 19218 19229
refl 19166
law 19231
subst 19168 19161 18699 19230 19232
+ 1 19163
= 19164 19234
spec 56 1 2411
refl 19162
law 19237
subst 19235 55 1 19236 19238
subst 19165 19166 18700 19233 19239
* 18696 1
+ 55 19219
= 19241 19242
spec 18898 18692 18899
spec 19243 1 19244
subst 19160 19162 18700 19240 19245
= 18572 64
subst 19247 15241 18693 18913 18575
subst 19157 19158 18700 19246 19248
refl 19154
law 19250
subst 19156 17407 18700 19249 19251
+ 1 18572
= 18578 19253
= 18569 1
= 18569 7982
= 18568 1
= 18568 70
refl 18562
law 19259
subst 19258 15241 18693 18913 19260
subst 19257 18726 18591 18771 19261
refl 18563
law 19263
subst 19256 18562 18591 19262 19264
subst 19255 18618 18584 18654 19265
+ 18563 17407
refl 19267
law 19268
subst 19254 18563 18584 19266 19269
subst 18579 19154 18928 19252 19270
subst 18579 18928 18587 19153 19271
subst 18579 18587 18556 18927 19272
subst 18571 17407 17 18577 19273
subst 18561 18563 707 18567 19274
mp 18557 18558 19275
intro 19276
mp 18554 2411 19277
intro 19278
gen 19279
mp 18549 2411 19280
intro 19281
dne 19282
mp 18546 2411 19283
intro 19284
gen 19285
mp 374 18541 19286
intro 19287
dne 19288
mp 678 18535 19289
intro 19290
intro 19291
intro 19292
gen 19293
gen 19294
gen 19295
gen 19296
gen 19297
mp 688 18528 19298
intro 19299
* 861 1910
+ 127 19301
= 19302 1
* 1 6385
* 127 127
* 17 19305
* 1 19306
+ 17 2047
+ 5 19308
+ 19307 19309
+ 6756 19310
+ 19304 19311
+ 64 19312
* 5 1910
+ 19314 127
* 19315 756
+ 19316 17
= 1 19317
= 19317 1
+ 19307 19308
+ 6756 19320
+ 19304 19321
+ 64 19322
+ 19323 5
* 5 2042
* 142 142
* 127 19326
* 5 19327
+ 127 6389
+ 19328 19329
+ 6655 19330
+ 19325 19331
+ 6596 19332
+ 19333 17
= 19334 1
+ 19322 5
+ 64 19336
+ 19332 17
+ 6596 19338
+ 6596 1
= 19339 19340
= 19338 1
+ 19321 5
+ 19304 19343
+ 19331 17
+ 19325 19345
+ 19325 1
= 19346 19347
= 19345 1
+ 19320 5
+ 6756 19350
+ 19330 17
+ 6655 19352
+ 6655 1
= 19353 19354
= 19352 1
+ 19308 5
+ 19307 19357
+ 19329 17
+ 19328 19359
+ 19328 1
= 19360 19361
= 19359 1
+ 5 2047
+ 17 19364
+ 127 25
+ 17 128
= 19366 19367
spec 3820 5 3821
spec 19368 2047 19369
+ 2047 5
+ 17 19371
+ 6389 17
+ 127 19373
= 19374 128
+ 6389 1
+ 1 6389
= 19376 19377
spec 15 2047 2411
spec 19378 5 19379
refl 19372
law 19381
subst 19375 19371 19364 19380 19382
+ 19329 1
+ 127 19376
= 19384 19385
spec 3842 2047 3843
spec 19386 5 19387
subst 19363 19372 19365 19383 19388
subst 19363 19365 19309 19370 19389
refl 19358
law 19391
subst 19362 19357 19309 19390 19392
+ 19330 1
+ 19328 19384
= 19394 19395
* 288 288
* 142 19397
* 17 19398
+ 19399 5
+ 19400 1
+ 19399 8
= 19401 19402
all 19403
spec 23 19307 2411
spec 19404 19308 19405
spec 19396 5 19406
subst 19356 19358 19310 19393 19407
refl 19351
law 19409
subst 19355 19350 19310 19408 19410
+ 19331 1
+ 6655 19394
= 19412 19413
* 17 6429
+ 19415 5
+ 19416 1
+ 19415 8
= 19417 19418
all 19419
spec 23 6756 2411
spec 19420 19320 19421
spec 19414 5 19422
subst 19349 19351 19311 19411 19423
refl 19344
law 19425
subst 19348 19343 19311 19424 19426
+ 19332 1
+ 19325 19412
= 19428 19429
* 17 6343
+ 19431 5
+ 19432 1
+ 19431 8
= 19433 19434
all 19435
spec 23 19304 2411
spec 19436 19321 19437
spec 19430 5 19438
subst 19342 19344 19312 19427 19439
refl 19337
law 19441
subst 19341 19336 19312 19440 19442
+ 19333 1
+ 6596 19428
= 19444 19445
+ 19371 1
+ 2047 8
= 19447 19448
all 19449
spec 23 64 2411
spec 19450 19322 19451
spec 19446 5 19452
subst 19335 19337 19313 19443 19453
= 19317 42
= 19316 1
+ 6756 17
+ 64 19457
* 19458 3876
+ 6655 127
+ 6596 19460
* 19461 8680
= 19462 1
+ 64 19304
+ 19464 19321
+ 6596 19325
+ 19466 1
+ 6596 19347
= 19467 19468
spec 19450 19304 19451
spec 19469 19321 19470
* 64 3876
* 19457 3876
+ 19472 19473
* 6596 8680
* 19460 8680
+ 19475 19476
= 19477 1
+ 19464 19473
+ 19466 19476
= 19480 19467
= 19476 1
+ 6756 19307
+ 19483 19308
+ 6655 19328
+ 19485 1
+ 6655 19361
= 19486 19487
spec 19420 19307 19421
spec 19488 19308 19489
* 6756 3876
* 17 3876
+ 19491 19492
* 6655 8680
* 127 8680
+ 19494 19495
= 19496 1
+ 19483 19492
+ 19485 19495
= 19499 19486
= 19495 1
+ 5455 2047
+ 4983 6389
= 19503 19377
refl 19502
law 19505
subst 19504 5455 17 5803 19506
* 127 246
+ 4983 526
= 19508 19509
* 142 8
+ 1205 1207
= 19511 19512
all 19513
spec 74 17 2411
spec 19514 51 19515
spec 19510 127 19516
subst 19501 19502 19308 19507 19517
refl 19498
law 19519
subst 19500 19492 19308 19518 19520
+ 1 19495
= 19496 19522
= 19494 1
* 6756 51
* 6756 127
+ 19525 19526
* 6655 51
* 6655 142
+ 19528 19529
= 19530 1
+ 6756 19526
+ 6655 19529
= 19533 19354
= 19529 1
* 2047 127
* 1 19536
* 6389 142
* 5 19538
= 19539 59
spec 6825 127 6826
refl 19537
law 19542
subst 19540 19536 19306 19541 19543
* 6655 1
* 5 6823
= 19545 19546
spec 85 2047 6773
spec 19547 127 19548
subst 19535 19537 19307 19544 19549
refl 19532
law 19551
subst 19534 19526 19307 19550 19552
+ 1 19529
= 19530 19554
spec 53 6756 2411
refl 19527
law 19557
subst 19555 19525 6756 19556 19558
subst 19531 19532 19483 19553 19559
* 6655 246
+ 19528 19545
= 19561 19562
* 19415 8
* 19415 5
* 19415 1
+ 19565 19566
= 19564 19567
all 19568
spec 74 6756 2411
spec 19569 51 19570
spec 19563 127 19571
subst 19524 19527 19483 19560 19572
refl 19493
law 19574
subst 19523 19491 19483 19573 19575
subst 19497 19498 19484 19521 19576
* 19460 1
+ 19545 526
= 19578 19579
* 19416 1
+ 19566 59
= 19581 19582
all 19583
spec 80 6756 2411
spec 19584 17 19585
spec 19580 3876 19586
subst 19482 19493 19484 19577 19587
subst 19482 19484 19321 19490 19588
refl 19479
law 19590
subst 19481 19473 19321 19589 19591
+ 1 19476
= 19477 19593
= 19475 1
* 64 51
* 64 127
+ 19596 19597
* 6596 51
* 6596 142
+ 19599 19600
= 19601 1
+ 64 19597
+ 6596 19600
= 19604 19340
* 6596 1
* 5 70
= 19606 19607
spec 85 5 6773
spec 19608 127 19609
refl 19603
law 19611
subst 19605 19597 19304 19610 19612
+ 1 19600
= 19601 19614
spec 53 64 2411
refl 19598
law 19617
subst 19615 19596 64 19616 19618
subst 19602 19603 19464 19613 19619
* 6596 246
+ 19599 19606
= 19621 19622
* 2047 8
* 2047 5
+ 19625 6795
= 19624 19626
all 19627
spec 74 64 2411
spec 19628 51 19629
spec 19623 127 19630
subst 19595 19598 19464 19620 19631
refl 19474
law 19633
subst 19594 19472 19464 19632 19634
subst 19478 19479 19465 19592 19635
* 19461 1
+ 19606 19578
= 19637 19638
* 19371 1
+ 6795 59
= 19640 19641
all 19642
spec 80 64 2411
spec 19643 19457 19644
spec 19639 3876 19645
subst 19463 19474 19465 19636 19646
subst 19463 19465 19323 19471 19647
* 19458 357
* 19461 756
= 19650 19637
refl 19649
law 19652
subst 19651 357 3876 9482 19653
* 1 756
= 19316 19655
= 19315 1
+ 64 6756
+ 19658 17
+ 6596 6655
+ 19660 1
+ 6596 19354
= 19661 19662
spec 19450 6756 19451
spec 19663 17 19664
= 19315 3890
= 19314 1
* 1 19364
* 5 25
+ 6596 59
= 19669 19670
spec 73 5 18789
spec 19671 2047 19672
= 19314 59
= 1910 1
= 1910 42
refl 657
law 19677
subst 19676 571 2047 6765 19678
subst 19675 19371 19364 19380 19679
refl 660
law 19681
subst 19674 657 19364 19680 19682
subst 19667 19668 19658 19673 19683
refl 661
law 19685
subst 19666 660 19658 19684 19686
subst 19657 19659 19458 19665 19687
refl 662
law 19689
subst 19656 661 19458 19688 19690
subst 19456 19649 19459 19654 19691
subst 19456 19459 19323 19648 19692
refl 663
law 19694
subst 19455 662 19323 19693 19695
subst 19319 19324 19313 19454 19696
subst 19318 663 19313 19697 19695
+ 19307 19364
+ 6756 19699
+ 19304 19700
+ 64 19701
+ 17 19702
+ 17 6389
+ 19328 19704
+ 6655 19705
+ 19325 19706
+ 6596 19707
+ 127 19708
= 19709 1
+ 17 19701
+ 64 19711
+ 127 19707
+ 6596 19713
= 19714 19340
= 19713 1
+ 17 19700
+ 19304 19717
+ 127 19706
+ 19325 19719
= 19720 19347
= 19719 1
+ 17 19699
+ 6756 19723
+ 127 19705
+ 6655 19725
= 19726 19354
= 19725 1
+ 19307 19365
+ 127 19704
+ 19328 19730
= 19731 19361
refl 19729
law 19733
subst 19732 19365 19309 19370 19734
+ 127 19361
+ 19328 128
= 19736 19737
spec 3820 19307 3821
spec 19738 19364 19739
subst 19728 19729 19310 19735 19740
refl 19724
law 19742
subst 19727 19723 19310 19741 19743
+ 127 19354
+ 6655 128
= 19745 19746
spec 3820 6756 3821
spec 19747 19699 19748
subst 19722 19724 19311 19744 19749
refl 19718
law 19751
subst 19721 19717 19311 19750 19752
+ 127 19347
+ 19325 128
= 19754 19755
spec 3820 19304 3821
spec 19756 19700 19757
subst 19716 19718 19312 19753 19758
refl 19712
law 19760
subst 19715 19711 19312 19759 19761
+ 127 19340
+ 6596 128
= 19763 19764
spec 3820 64 3821
spec 19765 19701 19766
subst 19710 19712 19313 19762 19767
= 19302 128
= 19301 1
+ 1 6288
+ 51 19771
* 19772 19364
+ 5 6386
+ 51 19774
* 19775 19704
= 19776 1
+ 19304 19483
+ 64 19778
+ 19364 19779
+ 19325 19485
+ 6596 19781
+ 19704 19782
= 19783 1
+ 19307 2047
+ 6756 19785
+ 19304 19786
+ 64 19787
+ 5 19788
+ 19328 6389
+ 6655 19790
+ 19325 19791
+ 6596 19792
+ 17 19793
= 19794 1
+ 5 19787
+ 64 19796
+ 17 19792
+ 6596 19798
= 19799 19340
= 19798 1
+ 5 19786
+ 19304 19802
+ 17 19791
+ 19325 19804
= 19805 19347
= 19804 1
+ 5 19785
+ 6756 19808
+ 17 19790
+ 6655 19810
= 19811 19354
+ 17 19361
+ 19328 25
= 19813 19814
spec 18957 19307 18958
spec 19815 2047 19816
refl 19809
law 19818
subst 19812 19808 19699 19817 19819
+ 17 19354
+ 6655 25
= 19821 19822
spec 18957 6756 18958
spec 19823 19785 19824
subst 19807 19809 19700 19820 19825
refl 19803
law 19827
subst 19806 19802 19700 19826 19828
+ 17 19347
+ 19325 25
= 19830 19831
spec 18957 19304 18958
spec 19832 19786 19833
subst 19801 19803 19701 19829 19834
refl 19797
law 19836
subst 19800 19796 19701 19835 19837
+ 17 19340
+ 6596 25
= 19839 19840
spec 18957 64 18958
spec 19841 19787 19842
subst 19795 19797 19702 19838 19843
+ 2047 19779
+ 5 19845
+ 6389 19782
+ 17 19847
= 19848 25
= 19847 1
+ 2047 19778
+ 64 19851
+ 6389 19781
+ 6596 19853
= 19854 19340
= 19853 1
+ 2047 19483
+ 19304 19857
+ 6389 19485
+ 19325 19859
= 19860 19347
= 19859 1
+ 2047 19307
+ 6756 19863
+ 6389 19328
+ 6655 19865
= 19866 19354
spec 19378 19307 19379
refl 19864
law 19869
subst 19867 19863 19785 19868 19870
+ 6389 19354
+ 6655 19376
= 19872 19873
+ 6429 8
+ 6429 1
+ 5 19876
= 19875 19877
all 19878
spec 34 2047 2411
spec 19879 6756 19880
spec 19874 19307 19881
subst 19862 19864 19786 19871 19882
refl 19858
law 19884
subst 19861 19857 19786 19883 19885
+ 6389 19347
+ 19325 19376
= 19887 19888
spec 19879 19304 19880
spec 19889 19483 19890
subst 19856 19858 19787 19886 19891
refl 19852
law 19893
subst 19855 19851 19787 19892 19894
+ 6389 19340
+ 6596 19376
= 19896 19897
spec 19879 64 19880
spec 19898 19778 19899
subst 19850 19852 19788 19895 19900
refl 19846
law 19902
subst 19849 19845 19788 19901 19903
+ 19704 1
+ 17 19376
= 19905 19906
spec 18650 2047 18651
spec 19907 19779 19908
subst 19784 19846 19789 19904 19909
subst 19784 19789 19702 19844 19910
* 51 19364
* 19771 19364
+ 19912 19913
* 51 19704
* 19774 19704
+ 19915 19916
= 19917 1
+ 19364 19913
+ 19704 19916
= 19920 19905
= 19916 1
+ 19304 19307
+ 19658 19923
+ 19325 19328
+ 19660 19925
= 19926 1
+ 6756 19923
+ 64 19928
+ 6655 19925
+ 6596 19930
= 19931 19340
+ 6655 19347
+ 19325 19354
= 19933 19934
+ 19415 1
+ 5 19936
= 19418 19937
all 19938
spec 34 6756 2411
spec 19939 19304 19940
spec 19935 19307 19941
refl 19929
law 19943
subst 19932 19928 19778 19942 19944
spec 19663 19923 19664
subst 19927 19929 19779 19945 19946
* 6288 19364
+ 19668 19948
* 5 19704
* 6386 19704
+ 19950 19951
= 19952 1
+ 19658 19948
+ 19660 19951
= 19955 19661
= 19951 1
* 6288 5
* 6288 2047
+ 19958 19959
* 6386 17
* 6386 6389
+ 19961 19962
= 19963 1
+ 19304 19959
+ 19325 19962
= 19966 19347
= 19962 1
* 127 2047
* 1 19969
* 142 6389
* 5 19971
= 19972 59
= 19971 1
* 571 127
* 1909 142
= 19976 6676
refl 19975
law 19978
subst 19977 571 2047 6765 19979
= 1 19976
* 142 526
= 6743 19982
spec 6689 17 6690
spec 19983 127 19984
subst 19981 19975 19969 19985 19979
subst 19974 19975 19536 19980 19986
subst 19974 19536 19306 19541 19987
refl 19970
law 19989
subst 19973 19969 19306 19988 19990
spec 6772 2047 6774
subst 19968 19970 19307 19991 19992
refl 19965
law 19994
subst 19967 19959 19307 19993 19995
+ 1 19962
= 19963 19997
= 19961 1
* 1 163
* 5 161
= 20001 59
refl 20000
law 20003
subst 20002 163 6385 6679 20004
spec 6772 5 6774
subst 19999 20000 19304 20005 20006
refl 19960
law 20008
subst 19998 19958 19304 20007 20009
subst 19964 19965 19923 19996 20010
* 6386 25
+ 19961 6770
= 20012 20013
* 2037 8
* 2037 5
* 2037 1
+ 20016 20017
= 20015 20018
all 20019
spec 74 6288 2411
spec 20020 5 20021
spec 20014 2047 20022
subst 19957 19960 19923 20011 20023
refl 19954
law 20025
subst 19956 19948 19923 20024 20026
+ 1 19951
= 19952 20028
refl 19949
law 20030
subst 20029 19668 19658 19673 20031
subst 19953 19954 19924 20027 20032
* 19774 1
+ 59 6770
= 20034 20035
spec 79 6288 18815
spec 20036 19364 20037
subst 19922 19949 19924 20033 20038
subst 19922 19924 19779 19947 20039
refl 19919
law 20041
subst 19921 19913 19779 20040 20042
+ 1 19916
= 19917 20044
= 19915 1
* 51 2047
+ 325 20047
* 51 6389
+ 12425 20049
= 20050 1
+ 5 20047
+ 17 20049
= 20053 25
spec 56 2047 2411
refl 20052
law 20056
subst 20054 20047 2047 20055 20057
+ 1 20049
= 20050 20059
spec 56 5 2411
refl 20048
law 20062
subst 20060 325 5 20061 20063
subst 20051 20052 19364 20058 20064
* 51 25
+ 12425 55
= 20066 20067
* 51 8
+ 325 55
= 20069 20070
all 20071
spec 74 51 2411
spec 20072 5 20073
spec 20068 2047 20074
subst 20046 20048 19364 20065 20075
refl 19914
law 20077
subst 20045 19912 19364 20076 20078
subst 19918 19919 19780 20043 20079
* 19775 1
+ 55 20034
= 20081 20082
spec 18898 19771 18899
spec 20083 19364 20084
subst 19777 19914 19780 20080 20085
subst 19777 19780 19702 19911 20086
* 19772 657
* 19775 1910
= 20089 20081
refl 20088
law 20091
subst 20090 657 19364 19680 20092
* 1 1910
= 19301 20094
= 861 1
+ 19771 51
+ 19774 51
= 20098 1
+ 51 6288
+ 1 20100
+ 5 246
= 20102 3881
spec 34 1 2411
spec 33 51 20104
spec 20103 6288 20105
+ 6288 51
+ 1 20107
+ 6386 51
+ 5 20109
= 20110 8
+ 6386 1
+ 1 6386
= 20112 20113
spec 15 6288 2411
spec 20114 51 20115
refl 20108
law 20117
subst 20111 20107 20100 20116 20118
+ 19774 1
+ 5 20112
= 20120 20121
spec 22 6288 18686
spec 20122 51 20123
subst 20099 20108 20101 20119 20124
subst 20099 20101 19772 20106 20125
s 19771
= 1 20098
+ 19771 0
s 20129
+ 19774 0
s 20131
= 20132 208
add0 19771
law 20134
refl 20130
law 20136
subst 20133 20129 19771 20135 20137
addS 19771 0
law 20139
subst 20099 20130 20127 20138 20140
refl 20097
law 20142
subst 20128 20097 20127 20141 20143
= 861 208
= 763 1
* 3876 1
* 8680 5
= 20148 1
+ 55 526
+ 325 1205
= 20151 1
+ 1 526
+ 5 1205
= 20154 8
refl 20153
law 20156
subst 20155 526 6288 6779 20157
+ 1 1205
= 20151 20159
refl 20150
law 20161
subst 20160 55 1 19236 20162
subst 20152 20153 19771 20158 20163
* 8680 1
+ 55 1207
= 20165 20166
spec 18898 127 18899
spec 20167 1 20168
subst 20149 20150 19771 20164 20169
= 763 64
refl 465
law 20172
subst 20171 357 3876 9482 20173
subst 20146 20147 19771 20170 20174
refl 656
law 20176
subst 20145 465 19771 20175 20177
subst 20096 20127 20097 20144 20178
subst 20096 20097 19772 20126 20179
refl 658
law 20181
subst 20095 656 19772 20180 20182
subst 19770 20088 19773 20093 20183
subst 19770 19773 19702 20087 20184
refl 659
law 20186
subst 19769 658 19702 20185 20187
subst 19303 19703 19313 19768 20188
subst 19303 19313 663 19698 20189
gen 20190
gen 20191
gen 20192
gen 20193
mp 668 19300 20194
intro 20195
imp 637 18136
all 20197
imp 20198 89
all 20199
imp 20200 89
imp 219 20201
all 20202
spec 20202 1 2411
spec 107 1 2411
mp 107 20204 20205
intro 20206
imp 464 18136
all 20208
imp 20209 89
all 20210
imp 20211 89
imp 597 20212
imp 20202 20213
all 20214
= 7 0
imp 20216 89
all 20217
imp 20218 89
imp 20219 646
all 20220
imp 20221 89
all 20222
imp 20223 89
imp 112 20224
ind 20202
s 7876
* 20227 1
* 480 0
s 20229
= 20228 20230
imp 20231 89
all 20232
imp 20233 89
imp 20219 20234
all 20235
spec 20222 0 2411
spec 196 1 2411
imp 112 201
imp 16719 20239
spec 7036 0 7037
spec 20240 1 20241
mp 20219 20242 2411
mp 112 20243 8088
mp 195 20238 20244
intro 20245
dne 20246
intro 20247
gen 20248
mp 20236 20237 20249
intro 20250
intro 20251
mp 20225 20226 20252
spec 17366 5 17367
mp 117 20254 17369
mp 597 20255 2411
mp 219 2411 20256
* 16849 17
s 20258
= 18146 20259
imp 20260 89
all 20261
imp 20262 89
imp 7017 20263
all 20264
imp 20265 89
all 20266
imp 20267 89
* 602 5
= 20269 18339
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
* 709 5
= 20276 18350
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 1877 20283
imp 18286 20284
imp 16847 20285
imp 7086 20286
imp 7867 2290
imp 250 20288
all 20289
* 880 5
s 18375
= 20291 20292
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
all 20297
imp 20298 89
imp 597 20299
imp 7004 20300
imp 20290 20301
imp 7106 20302
all 20303
imp 586 2328
imp 250 20305
all 20306
* 913 5
* 14548 1
s 20309
= 20308 20310
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 597 20317
imp 593 20318
imp 20307 20319
imp 7127 20320
all 20321
all 20322
spec 618 127 2411
spec 20323 17 20324
spec 20304 17 20325
spec 20287 5 20326
mp 582 20327 2411
mp 589 20328 2411
spec 107 17 2411
mp 6910 20329 20330
mp 935 20331 2411
* 18468 17
s 20333
= 18496 20334
imp 20335 89
all 20336
imp 20337 89
imp 8334 20338
all 20339
imp 20340 89
all 20341
imp 20342 89
= 7 1372
imp 20344 89
all 20345
imp 20346 89
* 17117 1
* 17148 17
s 20349
= 20348 20350
imp 20351 89
all 20352
imp 20353 89
imp 20347 20354
all 20355
imp 20356 89
all 20357
imp 20358 89
* 142 20334
+ 20360 17
* 18468 20361
s 20362
= 18496 20363
imp 20364 89
all 20365
imp 20366 89
imp 8334 20367
all 20368
* 17 18339
+ 20370 1
spec 20357 20371 2411
* 913 1
= 20373 5
imp 20374 89
all 20375
imp 20376 89
s 18572
* 18195 20378
* 127 20378
+ 20380 5
* 16849 20381
s 20382
= 1 20363
* 18468 1
s 20385
* 142 20386
+ 20387 1
* 18468 20388
s 20389
* 18470 20386
= 20390 20391
* 17148 1
s 20393
* 5 20394
+ 20395 1
* 17148 20396
s 20397
* 17148 5
s 20399
* 20400 20394
= 20398 20401
all 20402
spec 629 16849 2411
spec 20403 127 20404
spec 20392 5 20405
refl 20383
law 20407
subst 20384 20383 20379 20406 20408
imp 7253 89
* 18470 20334
= 18496 20411
imp 20412 89
all 20413
imp 20414 89
* 17148 288
s 20416
= 20373 20417
imp 20418 89
all 20419
imp 20420 89
* 20417 5
= 20373 20422
imp 20423 89
all 20424
imp 20425 89
imp 20421 20426
= 18420 17
imp 20428 89
all 20429
imp 20430 89
= 18420 69
imp 20432 89
all 20433
imp 20434 89
imp 20431 20435
all 20436
* 208 707
s 20438
spec 537 20439 2411
spec 20437 18195 20440
spec 20427 20378 20441
= 20348 20417
imp 20443 89
all 20444
imp 20445 89
imp 7392 20446
spec 20447 1 2411
spec 224 142 18091
spec 539 142 7018
mp 8334 20450 2411
mp 16264 20449 20451
mp 20410 20452 2411
mp 1918 20448 20453
mp 18500 20442 20454
mp 20415 2411 20455
intro 20456
* 17148 127
s 20458
* 20417 20459
= 20348 20460
imp 20461 89
all 20462
imp 20463 89
subst 5369 1 142 2411 5373
* 1372 885
s 20466
* 20467 1
= 20468 5
imp 20469 89
all 20470
imp 20471 89
* 20378 18195
= 1 20411
* 18470 1
* 1 18470
= 20475 20476
spec 66 18195 2411
spec 20477 20378 20478
refl 20379
law 20480
subst 20474 20379 20473 20479 20481
* 14499 1
= 20483 20334
imp 20484 89
all 20485
imp 20486 89
= 20468 20459
imp 20488 89
all 20489
imp 20490 89
* 20459 5
= 20468 20492
imp 20493 89
all 20494
imp 20495 89
imp 20491 20496
* 953 918
s 20498
* 20499 1
= 20500 17
imp 20501 89
all 20502
imp 20503 89
= 20500 69
imp 20505 89
all 20506
imp 20507 89
imp 20504 20508
all 20509
spec 537 14447 2411
spec 20510 20378 20511
spec 20497 18195 20512
* 14447 17
= 20514 20378
spec 20485 17 2411
mp 20515 20516 2411
intro 20517
mp 20487 20513 20518
subst 20472 20473 20379 20482 20519
subst 20464 142 1 20465 20520
mp 20415 2411 20521
intro 20522
mp 20410 20457 20523
intro 20524
dne 20525
subst 20377 20379 20383 20409 20526
intro 20527
gen 20528
mp 20369 20372 20529
intro 20530
mp 20359 2411 20531
intro 20532
gen 20533
mp 20272 2411 20534
intro 20535
dne 20536
mp 20343 2411 20537
intro 20538
gen 20539
mp 20275 20332 20540
intro 20541
dne 20542
mp 20268 2411 20543
intro 20544
gen 20545
mp 20200 20257 20546
intro 20547
dne 20548
intro 20549
intro 20550
gen 20551
mp 20215 20253 20552
mp 20203 20207 20553
intro 20554
intro 20555
gen 20556
gen 20557
mp 655 20196 20558
intro 20559
s 163
* 17 20561
+ 20562 5
* 127 20563
s 20564
= 20565 1
* 17 17
* 5 20567
* 1 20568
+ 6284 6596
+ 20569 20570
+ 51 20571
s 571
* 20573 20561
= 1 20574
= 20574 1
+ 51 6596
+ 51 6284
* 20577 20578
+ 51 2047
+ 51 6385
* 20580 20581
= 20582 1
+ 20569 6596
+ 20578 20584
* 5 19306
+ 20586 2047
+ 20581 20587
= 20588 1
+ 6284 20584
+ 51 20590
+ 6385 20587
+ 51 20592
= 20593 246
+ 20586 1
+ 6385 20595
+ 6385 1
+ 20586 20597
= 20596 20598
+ 2042 8
+ 2042 1
+ 5 20601
= 20600 20602
all 20603
spec 34 6284 2411
spec 20604 20569 20605
spec 20599 6596 20606
refl 20591
law 20608
subst 20594 20590 20571 20607 20609
+ 20581 1
+ 51 20597
= 20611 20612
spec 3883 6284 3884
spec 20613 20584 20614
subst 20589 20591 20572 20610 20615
* 51 20578
* 6596 20578
+ 20617 20618
* 51 20581
* 2047 20581
+ 20620 20621
= 20622 1
+ 20578 20618
+ 20581 20621
= 20625 20611
= 20621 1
+ 6596 20569
+ 2047 1
+ 1 2047
= 20629 20630
spec 15 6596 2411
spec 20631 20569 20632
* 6596 6284
+ 19599 20634
* 2047 51
* 2047 6385
+ 20636 20637
= 20638 1
+ 6596 20634
+ 2047 20637
= 20641 20629
= 20637 1
* 1 20567
* 5 20644
* 5 19305
* 17 20646
= 20647 1
* 64 20567
spec 19608 20567 19609
* 59 20567
* 69 19305
* 1 19305
= 20652 20653
= 70 6284
spec 66 5 2411
spec 20655 1 20656
refl 20651
law 20658
subst 20654 59 64 20657 20659
= 1 20652
spec 6670 1 6671
spec 84 20567 20662
subst 20661 20651 20645 20663 20659
subst 20648 20651 20649 20660 20664
subst 20648 20649 20569 20650 20665
* 17 6284
* 5 20667
* 127 6385
* 17 20669
= 20670 70
= 20669 1
* 6284 17
spec 6802 17 6803
* 70 17
* 163 127
= 20676 6288
refl 20675
law 20678
subst 20677 70 6284 6291 20679
= 1 20676
spec 6669 17 6813
subst 20681 20675 20667 20682 20679
subst 20672 20675 20673 20680 20683
subst 20672 20673 20644 20674 20684
refl 20668
law 20686
subst 20671 20667 20644 20685 20687
spec 13013 6284 13014
subst 20643 20668 20645 20688 20689
subst 20643 20645 20569 20666 20690
refl 20640
law 20692
subst 20642 20634 20569 20691 20693
+ 1 20637
= 20638 20695
spec 53 6596 2411
refl 20635
law 20698
subst 20696 19599 6596 20697 20699
subst 20639 20640 20628 20694 20700
* 2047 246
+ 20636 6795
= 20702 20703
* 6389 8
+ 6657 6823
= 20705 20706
all 20707
spec 74 6596 2411
spec 20708 51 20709
spec 20704 6284 20710
subst 20627 20635 20628 20701 20711
subst 20627 20628 20584 20633 20712
refl 20624
law 20714
subst 20626 20618 20584 20713 20715
+ 1 20621
= 20622 20717
= 20620 1
* 51 51
* 51 6284
+ 20720 20721
* 51 6385
+ 20720 20723
= 20724 1
+ 51 20721
+ 51 20723
= 20727 246
spec 56 6284 2411
refl 20726
law 20730
subst 20728 20721 6284 20729 20731
+ 1 20723
= 20724 20733
spec 56 51 2411
refl 20722
law 20736
subst 20734 20720 51 20735 20737
subst 20725 20726 20578 20732 20738
* 51 246
+ 20720 55
= 20740 20741
spec 20072 51 20073
spec 20742 6284 20743
subst 20719 20722 20578 20739 20744
refl 20619
law 20746
subst 20718 20617 20578 20745 20747
subst 20623 20624 20585 20716 20748
* 20580 1
+ 55 6795
= 20750 20751
spec 18898 6596 18899
spec 20752 20578 20753
subst 20583 20619 20585 20749 20754
subst 20583 20585 20572 20616 20755
* 20577 620
* 20580 20561
= 20758 20750
= 20561 1
+ 6284 51
+ 1 6385
= 20597 20762
spec 15 6284 2411
spec 20763 51 20764
s 6284
+ 6385 51
= 1 20767
= 20767 1
+ 6284 0
s 20770
+ 6385 0
s 20772
= 20773 208
add0 6284
law 20775
refl 20771
law 20777
subst 20774 20770 6284 20776 20778
addS 6284 0
law 20780
subst 20769 20771 20766 20779 20781
refl 20761
law 20783
subst 20768 20761 20766 20782 20784
= 20561 208
refl 620
law 20787
subst 20786 70 6284 6291 20788
subst 20760 20766 20761 20785 20789
subst 20760 20761 20578 20765 20790
refl 20757
law 20792
subst 20759 620 20578 20791 20793
* 1 20561
= 20574 20795
= 20573 1
+ 6596 51
spec 20631 51 20632
s 6596
+ 2047 51
= 1 20801
= 20801 1
+ 6596 0
s 20804
+ 2047 0
s 20806
= 20807 208
add0 6596
law 20809
refl 20805
law 20811
subst 20808 20804 6596 20810 20812
addS 6596 0
law 20814
subst 20803 20805 20800 20813 20815
refl 20798
law 20817
subst 20802 20798 20800 20816 20818
= 20573 208
refl 625
law 20821
subst 20820 69 6596 13019 20822
subst 20797 20800 20798 20819 20823
subst 20797 20798 20577 20799 20824
refl 626
law 20826
subst 20796 625 20577 20825 20827
subst 20576 20757 20579 20794 20828
subst 20576 20579 20572 20756 20829
subst 20575 626 20572 20830 20827
+ 20571 51
+ 6385 2047
+ 20586 20833
+ 20834 51
= 20835 1
+ 51 20570
+ 20569 20837
+ 20586 246
+ 51 20595
= 20839 20840
* 17 19327
+ 20842 8
+ 20842 1
+ 5 20844
= 20843 20845
all 20846
spec 34 20569 2411
spec 20847 51 20848
spec 20841 20570 20849
+ 20570 51
+ 20569 20851
+ 20833 51
+ 20586 20853
= 20854 20595
= 20853 1
+ 6284 20577
+ 6385 246
= 20858 20612
spec 20604 51 20605
spec 20859 6596 20860
+ 6284 20798
+ 6385 20801
= 20863 20597
refl 20862
law 20865
subst 20864 20798 20577 20799 20866
+ 20833 1
+ 6385 20629
= 20868 20869
+ 2042 5
+ 20871 1
= 20872 20600
all 20873
spec 23 6284 2411
spec 20874 6596 20875
spec 20870 51 20876
subst 20856 20862 20857 20867 20877
subst 20856 20857 20837 20861 20878
refl 20852
law 20880
subst 20855 20851 20837 20879 20881
+ 20834 1
+ 20586 20868
= 20883 20884
+ 20842 5
+ 20886 1
= 20887 20843
all 20888
spec 23 20569 2411
spec 20889 20570 20890
spec 20885 51 20891
subst 20836 20852 20838 20882 20892
subst 20836 20838 20572 20850 20893
s 20571
= 1 20835
+ 20571 0
s 20897
+ 20834 0
s 20899
= 20900 208
add0 20571
law 20902
refl 20898
law 20904
subst 20901 20897 20571 20903 20905
addS 20571 0
law 20907
subst 20836 20898 20895 20906 20908
refl 20832
law 20910
subst 20896 20832 20895 20909 20911
= 20565 208
= 20564 1
* 1 6596
+ 20915 5
+ 1 20916
* 17 20917
* 5 2047
+ 20919 17
+ 5 20920
* 127 20921
= 20922 1
* 17 20916
+ 70 20924
* 127 20920
+ 163 20926
= 20927 1
+ 6284 20924
+ 6385 20926
= 20930 20597
= 20926 1
* 17 20915
+ 20933 69
* 127 20919
+ 20935 571
= 20936 1
+ 20569 69
+ 20586 571
= 20939 20595
refl 20938
law 20941
subst 20940 69 6596 13019 20942
+ 1 571
= 20936 20944
= 20935 1
* 17 6596
* 1 20947
* 5 19969
= 20949 59
= 19969 1
* 6596 17
spec 13013 17 13014
* 69 17
= 19975 6288
refl 20954
law 20956
subst 20955 69 6596 13019 20957
= 1 19975
spec 13024 17 13025
subst 20959 20954 20947 20960 20957
subst 20951 20954 20952 20958 20961
subst 20951 20952 20568 20953 20962
refl 20948
law 20964
subst 20950 20947 20568 20963 20965
* 6284 6596
spec 6802 6596 6803
* 70 6596
* 163 2047
= 20970 6756
refl 20969
law 20972
subst 20971 70 6284 6291 20973
= 1 20970
spec 6669 6596 6813
subst 20975 20969 20933 20976 20973
subst 20946 20969 20967 20974 20977
subst 20946 20967 20948 20968 20978
subst 20946 20948 20569 20966 20979
refl 20934
law 20981
subst 20945 20933 20569 20980 20982
subst 20937 20938 20584 20943 20983
+ 20919 1
* 127 20985
+ 20935 526
= 20986 20987
spec 19514 20915 19515
spec 20988 5 20989
subst 20932 20934 20584 20984 20990
refl 20929
law 20992
subst 20931 20924 20584 20991 20993
+ 1 20926
= 20927 20995
refl 20925
law 20997
subst 20996 70 6284 6291 20998
subst 20928 20929 20590 20994 20999
spec 19514 1 19515
spec 18751 20916 21001
subst 20923 20925 20590 21000 21002
subst 20923 20590 20571 20607 21003
= 20564 526
= 20563 1
+ 20916 1
+ 20920 5
= 21008 1
+ 20915 13
+ 20919 8
+ 5 20985
= 21011 21012
* 17 6389
+ 21014 8
+ 21014 1
+ 5 21016
= 21015 21017
all 21018
spec 34 20915 2411
spec 21019 1 21020
spec 21013 5 21021
+ 20915 8
+ 20919 18
= 21024 20985
refl 21023
law 21026
subst 21025 8 13 13715 21027
+ 20920 1
+ 20919 25
= 21029 21030
+ 21014 5
+ 21032 1
= 21033 21015
all 21034
spec 23 20915 2411
spec 21035 5 21036
spec 21031 1 21037
subst 21009 21023 21010 21028 21038
subst 21009 21010 20917 21022 21039
= 20563 13
= 20562 1
* 5 20578
* 17 20581
= 21044 1
+ 5 20915
spec 7464 20915 7465
* 5 6284
+ 18736 21048
* 17 6385
+ 5455 21050
= 21051 1
+ 5 21048
+ 17 21050
= 21054 25
= 21050 1
* 64 17
spec 19608 17 19609
* 59 17
* 69 127
= 21060 6288
refl 21059
law 21062
subst 21061 59 64 20657 21063
= 1 21060
spec 84 17 20662
subst 21065 21059 21048 21066 21063
subst 21056 21059 21057 21064 21067
subst 21056 21057 20915 21058 21068
refl 21053
law 21070
subst 21055 21048 20915 21069 21071
+ 1 21050
= 21051 21073
refl 21049
law 21075
subst 21074 18736 5 18761 21076
subst 21052 21053 21046 21072 21077
spec 18768 6284 18769
subst 21045 21049 21046 21078 21079
subst 21045 21046 20916 21047 21080
= 20562 70
refl 621
law 21083
subst 21082 620 20578 20791 21084
subst 21042 21043 20916 21081 21085
refl 622
law 21087
subst 21041 621 20916 21086 21088
subst 21006 21007 20917 21040 21089
refl 623
law 21091
subst 21005 622 20917 21090 21092
subst 20914 20918 20571 21004 21093
refl 624
law 21095
subst 20913 623 20571 21094 21096
subst 20566 20895 20832 20912 21097
subst 20566 20832 20572 20894 21098
subst 20566 20572 626 20831 21099
gen 21100
gen 21101
gen 21102
mp 630 20560 21103
intro 21104
* 11524 5
* 14447 1
s 21107
= 21106 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
= 58 288
imp 21116 89
all 21117
spec 16846 208 2411
spec 436 1 2411
mp 436 21119 21120
= 128 142
imp 21122 89
all 21123
imp 21124 89
spec 7025 127 7038
+ 208 5
= 21127 17
spec 635 5 2411
+ 6 17
= 21130 1
+ 51 13
+ 183 5
= 1 21133
= 21133 1
+ 3874 5
= 21136 1
+ 51 18
= 21138 246
refl 3881
law 21140
subst 21139 8 13 13715 21141
+ 3874 1
+ 51 25
= 21143 21144
spec 3883 5 3884
spec 21145 1 21146
subst 21137 3881 21132 21142 21147
= 21133 13
= 183 1
+ 5 51
spec 7464 51 7465
= 1 3889
= 3889 1
s 5467
= 3898 208
refl 21155
law 21157
subst 21156 5467 5 5469 21158
addS 5 0
law 21160
subst 21154 21155 6 21159 21161
refl 21151
law 21163
subst 21153 21151 6 21162 21164
subst 21150 21151 3879 21152 21165
refl 7
law 21167
subst 21149 6 3879 21166 21168
subst 21135 3880 21132 21148 21169
subst 21134 7 21132 21170 21168
+ 246 5
spec 3883 1 3884
spec 3882 5 21173
= 21130 42
= 6 1
+ 1 51
spec 15 1 2411
spec 14 51 21178
= 1 21151
= 21151 1
+ 1 0
s 21182
= 21155 208
add0 1
law 21185
refl 21183
law 21187
subst 21184 21182 1 21186 21188
addS 1 0
law 21190
subst 21181 21183 208 21189 21191
refl 21177
law 21193
subst 21180 21177 208 21192 21194
subst 21176 21177 246 21179 21195
refl 21127
law 21197
subst 21175 208 246 21196 21198
subst 21131 21172 21132 21174 21199
subst 21131 21132 7 21171 21200
subst 21131 7 17 2411 21201
mp 21128 21129 21202
intro 21203
mp 637 21126 21204
mp 21125 21205 2411
mp 1877 21121 21206
* 11607 5
s 20483
= 21208 21209
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
* 11524 1
* 11523 11523
* 11523 21218
s 21219
= 21217 21220
imp 21221 89
all 21222
= 246 11523
imp 21224 89
all 21225
imp 21226 89
spec 569 598 2411
= 246 763
imp 21229 89
all 21230
imp 21231 89
imp 250 21232
imp 7805 21233
spec 524 183 2411
spec 21234 288 21235
mp 7801 21236 18317
mp 7106 21237 2411
mp 21227 21228 21238
* 11662 5
s 20468
= 21240 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
* 756 17
* 756 11606
* 21249 21250
+ 21251 5
* 11607 21252
= 21253 21209
imp 21254 89
all 21255
imp 21256 89
* 357 11523
* 3764 21258
+ 21259 1
spec 21246 21260 2411
* 11524 21260
* 14447 21259
s 21263
= 21262 21264
spec 21255 21259 2411
= 21253 1
* 11524 21259
+ 21268 21217
* 11607 21251
+ 21270 21208
= 21271 1
+ 21268 21220
* 11606 11606
* 11606 21274
s 21275
+ 21270 21276
= 21277 1
* 708 21259
s 21279
+ 21268 21280
* 15037 21251
s 21282
+ 21270 21283
= 21284 1
+ 11524 708
* 21286 21259
s 21287
+ 11607 15037
* 21289 21251
s 21290
* 1 21251
s 21292
= 21291 21293
= 1 14499
= 14499 1
+ 357 183
* 21297 707
s 21298
+ 756 357
* 21300 714
s 21301
= 21302 1
+ 11523 708
s 21304
= 1 21289
+ 11607 1
+ 11606 1
s 21308
= 21307 21309
spec 11 11523 2411
spec 21310 708 21311
refl 21286
law 21313
subst 21306 21286 21305 21312 21314
= 21302 208
* 21300 1
+ 766 465
= 21317 21318
+ 758 5
* 21320 1
+ 17572 59
= 21321 21322
all 21323
spec 80 357 2411
spec 21324 183 21325
spec 21319 707 21326
refl 21299
law 21328
subst 21316 21298 21304 21327 21329
subst 21303 21305 21286 21315 21330
s 4708
= 14499 21332
+ 357 17
s 21334
= 1 21300
addS 357 17
law 21337
refl 21297
law 21339
subst 21336 21297 21335 21338 21340
= 758 208
+ 756 127
= 1 21343
refl 21334
law 21345
subst 21344 21334 142 2411 21346
refl 756
law 21348
subst 21342 142 21334 21347 21349
subst 8679 21335 21297 21341 21350
refl 14447
law 21352
subst 21333 756 21297 21351 21353
subst 21296 21299 21286 21331 21354
subst 21295 14447 21286 21355 21353
refl 21288
law 21357
subst 21294 21286 14447 21356 21358
+ 21268 21279
s 21360
+ 21270 21282
s 21362
= 21363 208
= 1 21290
* 21289 1
* 11607 1
* 15037 1
+ 21367 21368
= 21366 21369
+ 11662 5
* 21371 1
* 11662 1
+ 21373 59
= 21372 21374
all 21375
spec 80 11524 2411
spec 21376 708 21377
spec 21370 21259 21378
refl 21287
law 21380
subst 21365 21287 21360 21379 21381
refl 21361
law 21383
subst 21364 21360 21287 21382 21384
addS 21268 21279
law 21386
subst 21285 21361 21288 21385 21387
subst 21285 21288 21264 21359 21388
+ 21270 208
= 21277 21390
= 1 21282
= 21282 1
* 183 3764
* 707 21258
* 21394 21395
* 714 21250
* 1 21397
= 21398 21275
* 357 21249
= 1 21400
= 21400 1
* 357 7888
* 357 17
* 756 21404
= 21405 766
refl 21403
law 21407
subst 21406 7888 707 2411 21408
+ 20919 6385
+ 6596 21410
+ 5 21411
= 1 21405
= 21405 1
+ 5 6596
* 3876 21415
* 8680 19308
= 21417 1
+ 21415 21410
+ 19308 1
+ 17 20629
= 21420 21421
spec 18650 6596 18651
spec 21422 21410 21423
* 51 21415
* 127 21415
+ 21425 21426
* 51 19308
* 142 19308
+ 21428 21429
= 21430 1
+ 21415 21426
+ 19308 21429
= 21433 21420
= 21429 1
+ 6385 20919
+ 1 2042
= 20601 21437
spec 15 6385 2411
spec 21438 20919 21439
* 127 6596
+ 163 21441
* 142 2047
+ 161 21443
= 21444 1
+ 6385 21441
+ 2042 21443
= 21447 20601
= 21443 1
* 5 571
* 17 1909
= 21451 70
refl 21450
law 21453
subst 21452 571 2047 6765 21454
* 6385 17
spec 6666 17 6672
* 163 17
* 161 127
= 21459 6288
refl 21458
law 21461
subst 21460 163 6385 6679 21462
= 1 21459
spec 6685 17 6691
subst 21464 21458 21441 21465 21462
subst 21449 21458 21456 21463 21466
subst 21449 21456 21450 21457 21467
subst 21449 21450 20919 21455 21468
refl 21446
law 21470
subst 21448 21441 20919 21469 21471
+ 1 21443
= 21444 21473
refl 21442
law 21475
subst 21474 163 6385 6679 21476
subst 21445 21446 21436 21472 21477
* 142 25
+ 161 1207
= 21479 21480
all 9707
spec 74 127 2411
spec 21482 5 21483
spec 21481 6596 21484
subst 21435 21442 21436 21478 21485
subst 21435 21436 21410 21440 21486
refl 21432
law 21488
subst 21434 21426 21410 21487 21489
+ 1 21429
= 21430 21491
= 21428 1
* 51 6596
+ 325 21494
+ 12425 20047
= 21496 1
+ 5 21494
+ 17 20047
= 21499 25
spec 56 6596 2411
refl 21498
law 21502
subst 21500 21494 6596 21501 21503
+ 1 20047
= 21496 21505
refl 21495
law 21507
subst 21506 325 5 20061 21508
subst 21497 21498 21415 21504 21509
spec 20068 6596 20074
subst 21493 21495 21415 21510 21511
refl 21427
law 21513
subst 21492 21425 21415 21512 21514
subst 21431 21432 21419 21490 21515
spec 20167 21415 20168
subst 21418 21427 21419 21516 21517
subst 21418 21419 21412 21424 21518
* 3876 7888
* 8680 21404
= 21521 20165
= 21404 1
* 3874 5
* 3876 17
= 21525 1
+ 325 69
+ 12425 571
= 21528 1
+ 5 69
+ 17 571
= 21531 25
refl 21530
law 21533
subst 21532 69 6596 13019 21534
= 21528 20944
refl 21527
law 21537
subst 21536 325 5 20061 21538
subst 21529 21530 21415 21535 21539
= 20147 20150
spec 18898 17 18899
spec 21541 5 21542
subst 21526 21527 21415 21540 21543
= 21404 6284
refl 7888
law 21546
subst 21545 183 3874 3913 21547
subst 21523 21524 21415 21544 21548
refl 21520
law 21550
subst 21522 7888 21415 21549 21551
* 1 21404
= 21405 21553
subst 21554 357 3876 9482 21408
subst 21414 21520 21416 21552 21555
subst 21414 21416 21412 21519 21556
subst 21413 21403 21412 21557 21408
+ 5 6385
* 3874 21559
+ 17 2042
* 3876 21561
= 21562 1
+ 6596 20919
+ 21559 21564
+ 2047 21014
+ 21561 21566
= 21567 1
+ 6385 21564
+ 5 21569
+ 2042 21566
+ 17 21571
= 21572 25
= 21571 1
+ 6596 21436
+ 2042 21014
+ 2047 21576
= 21577 20629
refl 21575
law 21579
subst 21578 21436 21410 21440 21580
+ 2042 20629
+ 2047 20601
= 21582 21583
+ 6343 8
+ 5 9625
= 21585 21586
all 21587
spec 34 6385 2411
spec 21588 6596 21589
spec 21584 20919 21590
subst 21574 21575 21411 21581 21591
refl 21570
law 21593
subst 21573 21569 21411 21592 21594
+ 21561 1
+ 17 20601
= 21596 21597
spec 18650 6385 18651
spec 21598 21564 21599
subst 21568 21570 21412 21595 21600
* 51 21559
* 17 21559
+ 21602 21603
* 51 21561
* 127 21561
+ 21605 21606
= 21607 1
+ 21559 21603
+ 21561 21606
= 21610 21596
= 21606 1
+ 69 21050
* 127 2042
+ 571 21614
= 21615 1
+ 6596 21050
+ 2047 21614
= 21618 20629
= 21614 1
* 6596 127
spec 13013 127 13014
* 571 142
= 21623 6676
refl 21060
law 21625
subst 21624 69 6596 13019 21626
= 1 21623
spec 13024 127 13025
subst 21628 21060 21050 21629 21626
subst 21620 21060 21621 21627 21630
subst 21620 21621 20919 21622 21631
refl 21617
law 21633
subst 21619 21050 20919 21632 21634
+ 1 21614
= 21615 21636
refl 21613
law 21638
subst 21637 69 6596 13019 21639
subst 21616 21617 21564 21635 21640
* 127 25
+ 571 526
= 21642 21643
spec 19514 5 19515
spec 21644 6385 21645
subst 21612 21613 21564 21641 21646
refl 21609
law 21648
subst 21611 21603 21564 21647 21649
+ 1 21606
= 21607 21651
= 21605 1
+ 325 20723
* 51 2042
+ 12425 21655
= 21656 1
+ 5 20723
+ 17 21655
= 21659 25
spec 56 6385 2411
refl 21658
law 21662
subst 21660 20723 6385 21661 21663
+ 1 21655
= 21656 21665
refl 21654
law 21667
subst 21666 325 5 20061 21668
subst 21657 21658 21559 21664 21669
spec 20068 6385 20074
subst 21653 21654 21559 21670 21671
refl 21604
law 21673
subst 21652 21602 21559 21672 21674
subst 21608 21609 21565 21650 21675
spec 21541 21559 21542
subst 21563 21604 21565 21676 21677
subst 21563 21565 21412 21601 21678
* 3874 3764
* 3876 21249
= 21681 20147
= 21249 1
* 3876 5
* 8680 17
= 21685 1
+ 325 163
+ 12425 161
= 21688 1
+ 5 163
+ 17 161
= 21691 25
refl 21690
law 21693
subst 21692 163 6385 6679 21694
+ 1 161
= 21688 21696
refl 21687
law 21698
subst 21697 325 5 20061 21699
subst 21689 21690 21559 21695 21700
spec 20167 5 20168
subst 21686 21687 21559 21701 21702
= 21249 6284
refl 3764
law 21705
subst 21704 357 3876 9482 21706
subst 21683 21684 21559 21703 21707
refl 21680
law 21709
subst 21682 3764 21559 21708 21710
* 1 21249
= 21400 21712
refl 21394
law 21714
subst 21713 183 3874 3913 21715
subst 21402 21680 21560 21711 21716
subst 21402 21560 21412 21679 21717
subst 21402 21412 21403 21558 21718
subst 21402 21403 11523 21409 21719
subst 21401 21394 11523 21720 21715
* 11606 1
= 21722 21275
= 1 21397
= 21397 1
* 707 357
* 21726 11523
* 714 756
* 21728 11606
* 1 11606
= 21729 21730
spec 4709 357 4710
refl 21727
law 21733
subst 21731 21726 11523 21732 21734
= 1 21729
* 21728 1
* 714 766
= 21737 21738
spec 12919 357 12920
spec 21739 11523 21740
subst 21736 21727 21395 21741 21734
subst 21725 21727 21218 21735 21742
refl 21395
law 21744
subst 21724 21395 21218 21743 21745
refl 21219
law 21747
subst 21723 21218 21395 21746 21748
subst 21399 11523 21394 21721 21749
* 21249 1
* 15037 21751
* 21400 3513
= 21752 21753
* 15056 59
* 763 3401
= 21755 21756
all 21757
* 11329 59
* 1001 70
= 21759 21760
all 21761
all 21762
spec 577 183 2411
spec 21763 707 21764
spec 21758 3764 21765
spec 21754 21258 21766
subst 21393 21396 21219 21750 21767
refl 21279
law 21769
subst 21392 21279 21219 21768 21770
refl 21273
law 21772
subst 21391 21219 21279 21771 21773
subst 21278 21281 21264 21389 21774
+ 21270 1
= 21271 21776
refl 21269
law 21778
subst 21777 21217 21220 2411 21779
subst 21272 21273 21264 21775 21780
+ 21251 1
* 11607 21782
+ 21270 21367
= 21783 21784
* 11662 8
+ 21240 21373
= 21786 21787
all 21788
spec 74 11524 2411
spec 21789 21259 21790
spec 21785 1 21791
subst 21267 21269 21264 21781 21792
mp 21265 21266 21793
intro 21794
mp 21257 21261 21795
intro 21796
mp 21248 2411 21797
intro 21798
gen 21799
mp 21223 21239 21800
intro 21801
dne 21802
mp 21216 2411 21803
intro 21804
gen 21805
mp 21118 21207 21806
intro 21807
dne 21808
mp 21115 2411 21809
intro 21810
gen 21811
mp 596 2411 21812
intro 21813
dne 21814
intro 21815
intro 21816
intro 21817
intro 21818
gen 21819
gen 21820
gen 21821
gen 21822
mp 619 21105 21823
intro 21824
* 1909 69
= 21826 1
* 127 83
* 127 69
* 142 21829
= 21830 1
* 127 19607
* 161 163
= 1 21833
spec 6685 70 6691
refl 573
law 21836
subst 21834 573 21832 21835 21837
= 21830 1207
= 21829 1
* 17 163
= 1 21841
= 21841 1
= 21841 70
refl 19607
law 21845
subst 21844 70 6284 6291 21846
subst 21843 21048 20915 21069 21847
subst 21842 19607 20915 21848 21846
* 17 64
= 21441 1
* 1 69
= 21450 59
refl 21852
law 21854
subst 21853 69 6596 13019 21855
* 6284 5
spec 6802 5 6803
* 70 5
= 21458 6284
refl 21859
law 21861
subst 21860 70 6284 6291 21862
= 1 21458
spec 6669 5 6813
subst 21864 21859 21850 21865 21862
subst 21851 21859 21857 21863 21866
subst 21851 21857 21852 21858 21867
subst 21851 21852 20915 21856 21868
= 21829 526
refl 83
law 21871
subst 21870 59 64 20657 21872
subst 21840 21850 20915 21869 21873
subst 21840 20915 19607 21849 21874
refl 21828
law 21876
subst 21839 83 19607 21875 21877
subst 21831 21832 573 21838 21878
spec 19983 59 19984
subst 21827 21828 573 21879 21880
gen 21881
gen 21882
gen 21883
gen 21884
mp 578 21825 21885
intro 21886
* 17 20567
s 21888
= 7891 21889
imp 21890 89
all 21891
imp 21892 89
s 59
* 6 21894
= 21895 564
spec 21891 21894 2411
s 64
* 208 21898
* 1 1
* 1 21900
s 21901
= 21899 21902
* 6 5
s 21904
* 15516 21905
= 21906 1
+ 21900 21901
+ 21900 21908
+ 21900 21909
+ 1 21910
+ 1 21911
+ 1 21912
+ 51 21913
+ 51 21914
* 208 208
* 208 21916
s 21917
* 6 6
* 6 21919
s 21920
= 1 21921
= 21921 1
+ 21914 51
+ 562 563
+ 562 21925
+ 562 21926
+ 5 21927
+ 5 21928
+ 5 21929
+ 51 21930
+ 21931 51
= 21932 1
+ 21913 51
+ 51 21934
+ 21930 51
+ 51 21936
= 21937 246
= 21936 1
+ 51 21912
+ 1 21940
spec 20103 21912 20105
+ 21912 51
+ 1 21943
+ 21929 51
+ 5 21945
= 21946 8
= 21945 1
+ 51 21911
+ 1 21949
spec 20103 21911 20105
+ 21911 51
+ 1 21952
+ 21928 51
+ 5 21954
= 21955 8
= 21954 1
+ 51 21910
+ 1 21958
spec 20103 21910 20105
+ 21910 51
+ 1 21961
+ 21927 51
+ 5 21963
= 21964 8
= 21963 1
+ 51 21909
+ 21900 21967
+ 562 246
+ 562 1
+ 51 21970
= 21969 21971
+ 20567 8
+ 20567 1
+ 5 21974
= 21973 21975
all 21976
spec 34 21900 2411
spec 21977 51 21978
spec 21972 21909 21979
+ 21909 51
+ 21900 21981
+ 21926 51
+ 562 21983
= 21984 21970
= 21983 1
+ 51 21908
+ 21900 21987
spec 21972 21908 21979
+ 21908 51
+ 21900 21990
+ 21925 51
+ 562 21992
= 21993 21970
= 21992 1
+ 51 21901
+ 21900 21996
spec 21972 21901 21979
+ 21901 51
+ 21900 21999
+ 563 51
+ 562 22001
= 22002 21970
+ 563 1
+ 1 563
= 22004 22005
spec 15 21901 2411
spec 22006 51 22007
refl 22000
law 22009
subst 22003 21999 21996 22008 22010
+ 21925 1
+ 562 22004
= 22012 22013
+ 20567 5
+ 22015 1
= 22016 21973
all 22017
spec 23 21900 2411
spec 22018 21901 22019
spec 22014 51 22020
subst 21995 22000 21997 22011 22021
subst 21995 21997 21987 21998 22022
refl 21991
law 22024
subst 21994 21990 21987 22023 22025
+ 21926 1
+ 562 22012
= 22027 22028
spec 22018 21908 22019
spec 22029 51 22030
subst 21986 21991 21988 22026 22031
subst 21986 21988 21967 21989 22032
refl 21982
law 22034
subst 21985 21981 21967 22033 22035
+ 21927 1
+ 562 22027
= 22037 22038
spec 22018 21909 22019
spec 22039 51 22040
subst 21966 21982 21968 22036 22041
subst 21966 21968 21958 21980 22042
refl 21962
law 22044
subst 21965 21961 21958 22043 22045
+ 21928 1
+ 5 22037
= 22047 22048
spec 22 21910 18686
spec 22049 51 22050
subst 21957 21962 21959 22046 22051
subst 21957 21959 21949 21960 22052
refl 21953
law 22054
subst 21956 21952 21949 22053 22055
+ 21929 1
+ 5 22047
= 22057 22058
spec 22 21911 18686
spec 22059 51 22060
subst 21948 21953 21950 22056 22061
subst 21948 21950 21940 21951 22062
refl 21944
law 22064
subst 21947 21943 21940 22063 22065
+ 21930 1
+ 5 22057
= 22067 22068
spec 22 21912 18686
spec 22069 51 22070
subst 21939 21944 21941 22066 22071
subst 21939 21941 21914 21942 22072
refl 21935
law 22074
subst 21938 21934 21914 22073 22075
+ 21931 1
+ 51 22067
= 22077 22078
spec 3883 21913 3884
spec 22079 51 22080
subst 21933 21935 21915 22076 22081
s 21914
= 1 21932
+ 21914 0
s 22085
+ 21931 0
s 22087
= 22088 208
add0 21914
law 22090
refl 22086
law 22092
subst 22089 22085 21914 22091 22093
addS 21914 0
law 22095
subst 21933 22086 22083 22094 22096
refl 21924
law 22098
subst 22084 21924 22083 22097 22099
= 21921 208
= 21920 1
+ 1 21900
+ 1 22103
+ 51 22104
* 246 22105
+ 5 562
+ 5 22107
+ 51 22108
* 3879 22109
= 22110 1
+ 1 21909
+ 22105 22112
+ 5 21926
+ 22109 22114
= 22115 1
+ 22104 22112
+ 51 22117
+ 22108 22114
+ 51 22119
= 22120 246
= 22119 1
+ 22103 22112
+ 1 22123
+ 22107 22114
+ 5 22125
= 22126 8
= 22125 1
+ 21900 22112
+ 1 22129
+ 562 22114
+ 5 22131
= 22132 8
+ 562 8
+ 5 21970
= 22134 22135
spec 21977 1 21978
spec 22136 21909 22137
refl 22130
law 22139
subst 22133 22129 21911 22138 22140
+ 22107 1
= 22142 22135
spec 22 21900 18686
spec 22143 22112 22144
subst 22128 22130 21912 22141 22145
refl 22124
law 22147
subst 22127 22123 21912 22146 22148
+ 22108 1
+ 5 22142
= 22150 22151
spec 22 22103 18686
spec 22152 22112 22153
subst 22122 22124 21913 22149 22154
refl 22118
law 22156
subst 22121 22117 21913 22155 22157
+ 22109 1
+ 51 22150
= 22159 22160
spec 3883 22104 3884
spec 22161 22112 22162
subst 22116 22118 21914 22158 22163
* 51 22105
* 1 22105
+ 22165 22166
* 51 22109
* 5 22109
+ 22168 22169
= 22170 1
+ 22105 22166
+ 22109 22169
= 22173 22159
= 22169 1
* 1 22104
+ 52 22176
* 5 22108
+ 18736 22178
= 22179 1
+ 1 22176
+ 5 22178
= 22182 8
= 22178 1
* 1 22103
+ 21900 22185
* 5 22107
+ 562 22187
= 22188 21970
* 5 8
+ 562 59
= 22190 22191
spec 73 1 18789
spec 22192 21900 22193
refl 22186
law 22195
subst 22189 22185 21908 22194 22196
spec 22192 22103 22193
subst 22184 22186 21909 22197 22198
refl 22181
law 22200
subst 22183 22176 21909 22199 22201
+ 1 22178
= 22179 22203
refl 22177
law 22205
subst 22204 52 1 18797 22206
subst 22180 22181 22112 22202 22207
spec 18804 22104 18805
subst 22175 22177 22112 22208 22209
refl 22172
law 22211
subst 22174 22166 22112 22210 22212
+ 1 22169
= 22170 22214
= 22168 1
* 51 22104
+ 20720 22217
* 51 22108
+ 20720 22219
= 22220 1
+ 51 22217
+ 51 22219
= 22223 246
= 22219 1
* 51 22103
+ 55 22226
* 51 22107
+ 325 22228
= 22229 1
+ 1 22226
+ 5 22228
= 22232 8
= 22228 1
* 51 21900
+ 55 22235
* 51 562
+ 325 22237
= 22238 1
+ 1 22235
+ 5 22237
= 22241 8
spec 56 21900 2411
refl 22240
law 22244
subst 22242 22235 21900 22243 22245
+ 1 22237
= 22238 22247
refl 22236
law 22249
subst 22248 55 1 19236 22250
subst 22239 22240 22103 22246 22251
spec 20072 1 20073
spec 20071 21900 22253
subst 22234 22236 22103 22252 22254
refl 22231
law 22256
subst 22233 22226 22103 22255 22257
+ 1 22228
= 22229 22259
refl 22227
law 22261
subst 22260 55 1 19236 22262
subst 22230 22231 22104 22258 22263
spec 20071 22103 22253
subst 22225 22227 22104 22264 22265
refl 22222
law 22267
subst 22224 22217 22104 22266 22268
+ 1 22219
= 22220 22270
refl 22218
law 22272
subst 22271 20720 51 20735 22273
subst 22221 22222 22105 22269 22274
spec 20742 22104 20743
subst 22216 22218 22105 22275 22276
refl 22167
law 22278
subst 22215 22165 22105 22277 22279
subst 22171 22172 22113 22213 22280
spec 18898 1 18899
spec 18897 22105 22282
subst 22111 22167 22113 22281 22283
subst 22111 22113 21914 22164 22284
* 246 21916
* 3879 21919
= 22287 18895
= 21919 1
* 246 246
* 3879 3879
= 22291 1
+ 246 22103
spec 3882 22103 21173
* 1 246
+ 20740 22295
* 51 3879
* 5 3879
+ 22297 22298
= 22299 1
+ 246 22295
+ 3879 22298
= 22302 3880
= 22298 1
+ 52 21900
+ 18736 562
+ 1 562
= 22306 22307
refl 22305
law 22309
subst 22308 52 1 18797 22310
spec 18804 1 18805
subst 22304 22305 22103 22311 22312
refl 22301
law 22314
subst 22303 22295 22103 22313 22315
+ 1 22298
= 22299 22317
= 22297 1
+ 20720 325
= 22320 1
+ 51 55
+ 51 325
= 22323 246
refl 22322
law 22325
subst 22324 55 1 19236 22326
+ 1 325
= 22320 22328
refl 20741
law 22330
subst 22329 20720 51 20735 22331
subst 22321 22322 246 22327 22332
spec 20742 1 20743
subst 22319 20741 246 22333 22334
refl 22296
law 22336
subst 22318 20740 246 22335 22337
subst 22300 22301 22293 22316 22338
spec 18897 246 22282
subst 22292 22296 22293 22339 22340
subst 22292 22293 22105 22294 22341
* 246 208
* 3879 6
= 22344 18895
refl 22343
law 22346
subst 22345 208 246 21196 22347
* 1 6
= 21919 22349
refl 21916
law 22351
subst 22350 208 246 21196 22352
subst 22289 22343 22290 22348 22353
subst 22289 22290 22105 22342 22354
refl 22286
law 22356
subst 22288 21916 22105 22355 22357
* 1 21919
= 21920 22359
refl 21917
law 22361
subst 22360 208 246 21196 22362
subst 22102 22286 22106 22358 22363
subst 22102 22106 21914 22285 22364
refl 21918
law 22366
subst 22101 21917 21914 22365 22367
subst 21923 22083 21924 22100 22368
subst 21923 21924 21915 22082 22369
subst 21922 21918 21915 22370 22367
+ 51 246
+ 51 22103
* 22372 22373
+ 51 3879
+ 51 22107
* 22375 22376
= 22377 1
+ 1 22112
+ 51 22379
+ 22373 22380
+ 5 22114
+ 51 22382
+ 22376 22383
= 22384 1
+ 22103 22380
+ 51 22386
+ 22107 22383
+ 51 22388
= 22389 246
= 22388 1
+ 21900 22380
+ 1 22392
+ 562 22383
+ 5 22394
= 22395 8
= 22394 1
+ 21900 22379
+ 51 22398
+ 562 22382
+ 51 22400
= 22401 246
= 22400 1
spec 22136 22112 22137
subst 22403 22130 21912 22141 22404
refl 22399
law 22406
subst 22402 22398 21912 22405 22407
spec 21972 22379 21979
subst 22397 22399 21940 22408 22409
refl 22393
law 22411
subst 22396 22392 21940 22410 22412
spec 22143 22380 22144
subst 22391 22393 21941 22413 22414
subst 22391 21941 21914 21942 22415
refl 22387
law 22417
subst 22390 22386 21914 22416 22418
+ 22376 1
+ 51 22142
= 22420 22421
spec 3883 22103 3884
spec 22422 22380 22423
subst 22385 22387 21915 22419 22424
* 51 22373
* 246 22373
+ 22426 22427
* 51 22376
* 3879 22376
+ 22429 22430
= 22431 1
+ 22373 22427
+ 22376 22430
= 22434 22420
= 22430 1
+ 1 21908
+ 22373 22437
+ 5 21925
+ 22376 22439
= 22440 1
+ 22103 22437
+ 51 22442
+ 22107 22439
+ 51 22444
= 22445 246
= 22444 1
+ 21900 22437
+ 1 22448
+ 562 22439
+ 5 22450
= 22451 8
spec 22136 21908 22137
refl 22449
law 22454
subst 22452 22448 22112 22453 22455
spec 22143 22437 22144
subst 22447 22449 22379 22456 22457
refl 22443
law 22459
subst 22446 22442 22379 22458 22460
spec 22422 22437 22423
subst 22441 22443 22380 22461 22462
* 1 22373
+ 22426 22464
* 5 22376
+ 22429 22466
= 22467 1
+ 22373 22464
+ 22376 22466
= 22470 22420
= 22466 1
+ 52 22185
+ 18736 22187
= 22474 1
+ 1 22185
+ 5 22187
= 22477 8
refl 22476
law 22479
subst 22478 22185 21908 22194 22480
+ 1 22187
= 22474 22482
refl 22473
law 22484
subst 22483 52 1 18797 22485
subst 22475 22476 22437 22481 22486
spec 18804 22103 18805
subst 22472 22473 22437 22487 22488
refl 22469
law 22490
subst 22471 22464 22437 22489 22491
+ 1 22466
= 22467 22493
= 22429 1
+ 20720 22226
+ 20720 22228
= 22497 1
+ 51 22226
+ 51 22228
= 22500 246
refl 22499
law 22502
subst 22501 22226 22103 22255 22503
= 22497 22259
refl 22496
law 22506
subst 22505 20720 51 20735 22507
subst 22498 22499 22373 22504 22508
spec 20742 22103 20743
subst 22495 22496 22373 22509 22510
refl 22465
law 22512
subst 22494 22426 22373 22511 22513
subst 22468 22469 22438 22492 22514
spec 18897 22373 22282
subst 22436 22465 22438 22515 22516
subst 22436 22438 22380 22463 22517
refl 22433
law 22519
subst 22435 22427 22380 22518 22520
+ 1 22430
= 22431 22522
refl 22428
law 22524
subst 22523 22426 22373 22511 22525
subst 22432 22433 22381 22521 22526
* 22375 1
+ 55 18895
= 22528 22529
spec 18898 246 18899
spec 22530 22373 22531
subst 22378 22428 22381 22527 22532
subst 22378 22381 21915 22425 22533
* 208 1
s 22535
* 22372 22536
* 22375 21905
= 22538 22528
= 21905 1
+ 22103 51
+ 22107 51
= 22542 1
+ 51 21900
+ 1 22544
spec 20103 21900 20105
+ 21900 51
+ 1 22547
+ 562 51
+ 5 22549
= 22550 8
= 21970 22307
spec 15 21900 2411
spec 22552 51 22553
refl 22548
law 22555
subst 22551 22547 22544 22554 22556
spec 22143 51 22144
subst 22543 22548 22545 22557 22558
subst 22543 22545 22373 22546 22559
s 22103
= 1 22542
+ 22103 0
s 22563
+ 22107 0
s 22565
= 22566 208
add0 22103
law 22568
refl 22564
law 22570
subst 22567 22563 22103 22569 22571
addS 22103 0
law 22573
subst 22543 22564 22561 22572 22574
refl 22541
law 22576
subst 22562 22541 22561 22575 22577
= 21905 208
= 21904 1
* 246 1
* 3879 5
= 22582 1
+ 55 21900
+ 325 562
= 22585 22307
refl 22584
law 22587
subst 22586 55 1 19236 22588
spec 18897 1 22282
subst 22583 22584 22103 22589 22590
= 21904 64
refl 22535
law 22593
subst 22592 208 246 21196 22594
subst 22580 22581 22103 22591 22595
refl 22536
law 22597
subst 22579 22535 22103 22596 22598
subst 22540 22561 22541 22578 22599
subst 22540 22541 22373 22560 22600
refl 22537
law 22602
subst 22539 22536 22373 22601 22603
* 1 21905
= 21906 22605
s 208
= 15516 1
+ 246 51
+ 3879 51
= 22610 1
+ 51 21177
+ 51 21151
= 22613 246
refl 22612
law 22615
subst 22614 21177 246 21179 22616
spec 3882 51 21173
subst 22611 22612 22372 22617 22618
s 246
= 1 22610
+ 246 0
s 22622
+ 3879 0
s 22624
= 22625 208
add0 246
law 22627
refl 22623
law 22629
subst 22626 22622 246 22628 22630
addS 246 0
law 22632
subst 22611 22623 22620 22631 22633
refl 22609
law 22635
subst 22621 22609 22620 22634 22636
= 15516 208
refl 22607
law 22639
subst 22638 208 246 21196 22640
subst 22608 22620 22609 22637 22641
subst 22608 22609 22372 22619 22642
* 22607 22536
refl 22644
law 22645
subst 22606 22607 22372 22643 22646
subst 21907 22537 22374 22604 22647
subst 21907 22374 21915 22534 22648
subst 21907 21915 21918 22371 22649
subst 21903 208 5 8303 22650
mp 21896 21897 22651
intro 22652
mp 21893 2411 22653
intro 22654
gen 22655
mp 211 8296 22656
intro 22657
dne 22658
intro 22659
gen 22660
mp 570 21887 22661
intro 22662
spec 213 1 2411
mp 207 22664 8159
intro 22665
gen 22666
mp 561 22663 22667
intro 22668
= 8 357
imp 22670 89
all 22671
imp 22672 89
imp 22673 275
imp 250 22674
all 22675
imp 22676 549
imp 22677 89
imp 22678 89
imp 250 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 557 22684
all 22685
imp 1139 275
imp 250 22687
all 22688
imp 22689 215
imp 22690 89
imp 22691 89
imp 250 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
ind 557
= 59 183
imp 22699 89
all 22700
imp 22701 89
imp 1139 22702
imp 250 22703
all 22704
imp 117 89
imp 22705 22706
imp 22707 89
imp 22708 89
imp 436 22709
imp 22710 89
spec 22695 208 2411
mp 436 2411 21120
= 246 0
imp 22714 89
all 22715
imp 22716 89
spec 196 0 2411
spec 7814 1 7815
spec 7813 0 22719
mp 250 22720 2411
mp 1139 22721 2411
mp 22717 22718 22722
intro 22723
dne 22724
intro 22725
intro 22726
gen 22727
mp 22705 2411 22728
mp 117 22729 17369
intro 22730
mp 22708 22713 22731
intro 22732
mp 22711 22712 22733
intro 22734
mp 22697 22698 22735
= 8 756
imp 22737 89
all 22738
imp 22739 89
imp 22740 275
imp 250 22741
all 22742
imp 830 89
imp 22743 22744
imp 22745 89
imp 22746 89
imp 250 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
* 5 183
= 246 22753
imp 22754 89
all 22755
imp 22756 89
* 17 357
= 59 22758
imp 22759 89
all 22760
imp 22761 89
imp 22673 22762
imp 250 22763
all 22764
= 128 22753
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
imp 22765 22770
imp 22771 89
imp 22772 89
imp 22757 22773
imp 22774 89
spec 22750 22349 2411
spec 524 1 2411
spec 523 6 22777
mp 250 22778 2411
spec 436 5 2411
mp 8179 22779 22780
mp 22757 2411 22781
= 1 183
imp 22783 89
= 70 163
imp 22785 89
all 22786
imp 22787 89
imp 287 22788
spec 536 5 6072
spec 22789 183 22790
imp 586 300
imp 250 22792
spec 22793 1 2411
mp 250 22794 2411
spec 539 17 7018
spec 224 183 18091
mp 22673 22797 2411
mp 22784 22798 2411
mp 464 22796 22799
mp 545 22795 22800
mp 275 22791 22801
mp 22762 2411 22802
intro 22803
= 64 22753
spec 22760 5 2411
= 6284 22758
subst 5369 1 183 2411 5373
* 1 357
= 465 22809
spec 66 183 2411
spec 22810 5 22811
subst 22807 183 1 22808 22812
mp 22805 22806 22813
intro 22814
mp 22762 2411 22815
intro 22816
mp 22784 22804 22817
intro 22818
dne 22819
intro 22820
intro 22821
gen 22822
mp 22765 2411 22823
= 8 22753
imp 22825 89
all 22826
imp 22827 89
spec 16511 1 16512
spec 18238 22349 22829
mp 136 22830 2411
spec 256 1 2411
spec 255 6 22832
mp 8179 22833 22780
mp 22828 22831 22834
mp 22769 22824 22835
intro 22836
mp 22772 22782 22837
intro 22838
mp 22775 22776 22839
intro 22840
intro 22841
mp 136 2411 2411
intro 22843
intro 22844
mp 550 2411 22845
intro 22846
dne 22847
mp 136 22842 22848
intro 22849
mp 548 2411 2411
intro 22851
intro 22852
mp 550 2411 22853
intro 22854
dne 22855
mp 548 22850 22856
intro 22857
mp 551 2411 2411
intro 22859
intro 22860
mp 553 2411 22861
intro 22862
dne 22863
mp 551 22858 22864
intro 22865
mp 553 2411 16668
intro 22867
dne 22868
mp 250 22866 22869
intro 22870
mp 554 22871 2411
mp 22752 2411 22872
intro 22873
gen 22874
mp 556 2411 22875
intro 22876
dne 22877
intro 22878
gen 22879
mp 22686 22736 22880
gen 22881
mp 559 22669 22882
intro 22883
+ 3889 1
= 22885 21151
imp 22886 89
all 22887
imp 22888 89
= 3840 18
imp 22890 89
all 22891
imp 22892 89
imp 22893 18236
all 22894
spec 181 5 2411
spec 22895 1 22896
spec 179 51 22897
= 184 21151
imp 22899 89
all 22900
imp 22901 89
= 22885 183
imp 22903 89
all 22904
imp 22905 89
+ 3894 1
= 22907 357
imp 22908 89
all 22909
imp 22910 89
= 22907 5
imp 22912 89
all 22913
imp 22914 89
imp 7033 22915
imp 22911 22916
+ 8685 1
= 22918 17
imp 22919 89
all 22920
imp 22921 89
= 22918 5
imp 22923 89
all 22924
imp 22925 89
imp 123 22926
imp 22922 22927
all 22928
spec 140 21151 2411
spec 22929 6 22930
spec 22917 21177 22931
= 21151 6
imp 21154 22915
spec 125 21151 2411
spec 22934 6 22935
refl 6
law 22937
subst 22783 6 3879 21166 22938
subst 21154 3879 6 22939 21152
mp 22933 22936 22940
mp 22906 22932 22941
= 7 21151
imp 22943 89
all 22944
imp 22945 89
imp 201 7033
imp 7875 22947
spec 16764 208 16765
spec 22948 21177 22949
mp 188 22950 2411
= 208 21177
imp 21176 201
spec 125 208 2411
spec 22953 21177 22954
subst 21180 21177 246 21179 21194
subst 21176 246 21177 22956 21196
mp 22952 22955 22957
mp 22946 22951 22958
mp 22902 22942 22959
mp 22889 22898 22960
intro 22961
gen 22962
gen 22963
mp 541 22884 22964
intro 22965
= 1207 571
imp 22967 89
all 22968
imp 22969 89
* 127 64
= 22971 69
spec 22968 64 2411
* 142 6596
= 22974 1
* 526 5
* 1205 17
= 22977 6284
refl 22976
law 22979
subst 22978 526 17 2411 22980
= 1 22977
spec 6785 5 6786
subst 22982 22976 22971 22983 22980
subst 22975 22976 69 22981 22984
mp 22972 22973 22985
intro 22986
mp 22970 2411 22987
intro 22988
gen 22989
mp 529 2411 22990
intro 22991
dne 22992
intro 22993
gen 22994
gen 22995
gen 22996
mp 538 22966 22997
intro 22998
+ 20720 1
= 23000 69
imp 23001 89
all 23002
imp 23003 89
= 246 20720
imp 23005 89
all 23006
imp 23007 89
= 23000 5
imp 23009 89
all 23010
imp 23011 89
imp 23012 250
imp 23008 23013
spec 7814 20720 7815
spec 23014 59 23015
= 51 20720
= 51 1
imp 23018 250
spec 125 51 2411
spec 23019 20720 23020
= 1 20720
refl 20720
law 23023
subst 23022 20720 51 20735 23024
mp 23017 23021 23025
mp 23008 23016 23026
= 23000 163
imp 23028 89
all 23029
imp 23030 89
imp 250 23031
imp 692 23032
= 18297 1205
imp 23034 89
all 23035
imp 23036 89
imp 123 23037
imp 582 23038
all 23039
spec 18312 5 18313
spec 23040 51 23041
spec 23033 1 23042
mp 517 23043 2411
mp 250 23044 2411
mp 23004 23027 23045
intro 23046
intro 23047
gen 23048
gen 23049
mp 525 22999 23050
intro 23051
imp 493 89
all 23053
= 17387 17
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 811 23059
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
* 208 5
spec 477 23065 2411
spec 23064 17 23066
imp 819 89
all 23068
imp 23069 89
spec 23068 1 2411
imp 17394 819
* 599 1
+ 23073 5
= 23074 707
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
imp 16379 23079
imp 23080 89
imp 23081 16734
all 23082
= 486 714
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 484 23088
imp 23089 89
= 714 495
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 484 23095
imp 23096 89
imp 23090 23097
all 23098
all 23099
spec 506 127 2411
spec 23100 17 23101
spec 23083 5 23102
spec 23072 1 23103
mp 493 23104 2411
mp 502 23071 23105
intro 23106
mp 23070 2411 23107
intro 23108
gen 23109
mp 23054 23067 23110
intro 23111
dne 23112
gen 23113
gen 23114
gen 23115
mp 513 23052 23116
intro 23117
mp 492 2411 17521
intro 23119
dne 23120
mp 484 2411 23121
mp 490 2411 2411
intro 23123
intro 23124
mp 492 2411 23125
intro 23126
dne 23127
spec 373 1 2411
= 1 17534
subst 23130 486 142 2411 17542
subst 3675 486 495 17543 23131
mp 496 23129 23132
intro 23133
mp 375 2411 23134
intro 23135
gen 23136
mp 489 23128 23137
intro 23138
dne 23139
mp 499 23122 23140
intro 23141
intro 23142
gen 23143
gen 23144
gen 23145
gen 23146
mp 507 23118 23147
intro 23148
= 466 183
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
imp 464 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 476 23159
all 23160
= 8308 0
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
imp 8307 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
ind 476
+ 58 0
= 23173 0
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
imp 436 23178
imp 23179 89
spec 23169 0 2411
* 208 0
+ 23182 0
= 23183 0
spec 23175 0 2411
* 6 0
+ 23186 0
= 23187 1
mul0 208
law 23189
add0 23182
law 23191
subst 23188 23182 0 23190 23192
mp 23184 23185 23193
intro 23194
mp 23177 22713 23195
intro 23196
mp 23180 23181 23197
intro 23198
mp 23171 23172 23199
+ 766 5
= 23201 357
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
imp 7017 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
mp 470 2411 2411
intro 23212
intro 23213
mp 472 2411 23214
intro 23215
dne 23216
+ 17572 5
= 23218 756
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
imp 8334 23223
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
= 6 357
imp 23229 89
+ 11793 1
= 23231 756
imp 23232 89
all 23233
imp 23234 89
+ 766 183
= 23236 357
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
imp 23235 23241
imp 23242 89
spec 23226 6 2411
imp 21150 89
= 359 5
imp 23246 89
all 23247
imp 23248 89
imp 23245 23249
imp 7033 23250
spec 225 6 2411
spec 23251 357 23252
mp 16702 23253 2411
mp 23230 23254 2411
mp 23235 2411 23255
+ 465 6
= 23257 183
spec 23238 1 2411
+ 763 183
= 23260 1
s 466
s 17564
= 23263 208
refl 23262
law 23265
subst 23264 466 17 2411 23266
addS 465 5
law 23268
subst 23261 23262 183 23267 23269
mp 23258 23259 23270
intro 23271
mp 23240 23256 23272
intro 23273
mp 23243 23244 23274
intro 23275
mp 23228 2411 23276
intro 23277
+ 766 0
= 23279 357
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
imp 7805 23284
imp 23285 89
spec 23226 0 2411
spec 436 127 2411
mp 7805 2411 23288
* 357 208
+ 23290 0
= 23291 183
spec 23281 208 2411
+ 17985 0
= 23294 1
+ 465 357
= 17830 1
+ 64 1
+ 64 183
= 23298 23299
= 1 756
subst 22783 6 357 2411 22938
refl 357
law 23303
subst 23301 357 6 23302 23304
+ 58 6
refl 23306
law 23307
subst 23300 6 357 23305 23308
subst 23297 23257 183 23270 23309
mulS 357 1
law 23311
add0 23290
law 23313
subst 23295 23290 23296 23312 23314
subst 23295 23296 183 23310 23315
mp 23292 23293 23316
intro 23317
mp 23283 23289 23318
intro 23319
mp 23286 23287 23320
intro 23321
mp 23228 2411 23322
intro 23323
mp 23230 23278 23324
intro 23325
dne 23326
mp 23228 2411 23327
intro 23328
gen 23329
mp 469 23217 23330
intro 23331
dne 23332
intro 23333
mp 472 2411 17722
intro 23335
dne 23336
mp 464 23334 23337
mp 23211 2411 23338
intro 23339
gen 23340
mp 475 2411 23341
intro 23342
dne 23343
intro 23344
gen 23345
mp 23161 23200 23346
gen 23347
mp 478 23149 23348
intro 23349
s 340
s 23351
= 23352 332
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
imp 330 23357
imp 23358 89
= 23352 349
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 347 23364
imp 23365 89
= 23352 371
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
imp 369 23371
imp 23372 89
= 23352 386
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
imp 384 23378
imp 23379 89
= 23352 404
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
imp 402 23385
imp 23386 89
imp 23380 23387
imp 23373 23388
imp 441 23389
all 23390
all 23391
all 23392
imp 23366 89
imp 23393 23394
imp 23395 89
imp 23396 89
imp 23366 23397
imp 23398 89
imp 23399 89
imp 23359 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
spec 458 23352 2411
s 20720
= 246 23407
imp 23408 89
all 23409
imp 23410 89
* 1 23407
+ 23412 0
= 23352 23413
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23411 23418
imp 23419 89
* 340 51
s 23421
= 341 23422
imp 23423 89
all 23424
imp 23425 89
* 1 23422
+ 23427 51
= 23352 23428
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
imp 23426 23433
imp 23434 89
* 357 51
s 23436
= 184 23437
imp 23438 89
all 23439
imp 23440 89
* 1 23437
+ 23442 17
= 23352 23443
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 23441 23448
imp 23449 89
* 358 51
s 23451
= 7 23452
imp 23453 89
all 23454
imp 23455 89
* 1 23452
+ 23457 5
= 23352 23458
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
imp 23456 23463
imp 23464 89
* 396 51
s 23466
= 395 23467
imp 23468 89
all 23469
imp 23470 89
* 1 23467
+ 23472 18
= 23352 23473
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 23471 23478
imp 23479 89
imp 23465 23480
imp 23450 23481
imp 441 23482
all 23483
all 23484
all 23485
imp 23435 89
imp 23486 23487
imp 23488 89
imp 23489 89
imp 23435 23490
imp 23491 89
imp 23492 89
imp 23420 23493
imp 23494 89
spec 23403 51 2411
+ 51 51
= 23497 23407
spec 23409 51 2411
= 1 23407
= 23407 1
= 1 23497
= 23497 1
+ 51 0
s 23504
= 23505 208
add0 51
law 23507
refl 23505
law 23509
subst 23506 23504 51 23508 23510
addS 51 0
law 23512
subst 23503 23505 340 23511 23513
refl 23497
law 23515
subst 23502 23497 340 23514 23516
= 23407 208
refl 23407
law 23519
subst 23518 20720 51 20735 23520
subst 23501 340 23497 23517 23521
subst 23500 23407 23497 23522 23520
mp 23498 23499 23523
intro 23524
mp 23411 2411 23525
* 340 23407
+ 23527 0
= 23352 23528
spec 23415 340 2411
= 23352 1
+ 51 23497
+ 51 23532
= 1 23528
= 23528 1
+ 23533 0
add0 23533
law 23537
= 23528 21182
= 23527 1
* 23497 23497
= 23541 1
+ 23497 23497
+ 23497 1
= 23544 22372
spec 3883 51 3884
spec 23545 23497 23546
* 51 23497
+ 23548 23548
= 23549 1
+ 23497 23548
= 23551 23544
= 23548 1
+ 20720 20720
= 23554 1
+ 51 20720
= 23556 246
refl 23556
law 23558
subst 23557 20720 51 20735 23559
+ 1 20720
= 23554 23561
refl 23554
law 23563
subst 23562 20720 51 20735 23564
subst 23555 23556 23497 23560 23565
spec 20742 51 20743
subst 23553 23554 23497 23566 23567
refl 23551
law 23569
subst 23552 23548 23497 23568 23570
+ 1 23548
= 23549 23572
refl 23549
law 23574
subst 23573 23548 23497 23568 23575
subst 23550 23551 23543 23571 23576
* 23497 1
+ 55 55
= 23578 23579
spec 18898 51 18899
spec 23580 23497 23581
subst 23542 23549 23543 23577 23582
subst 23542 23543 23533 23547 23583
* 23497 23407
= 23585 23578
refl 23585
law 23587
subst 23586 23407 23497 23522 23588
= 23527 23412
refl 23527
law 23591
subst 23590 340 23497 23517 23592
subst 23540 23585 23541 23589 23593
subst 23540 23541 23533 23584 23594
refl 23528
law 23596
subst 23539 23527 23533 23595 23597
subst 23535 23536 23533 23538 23598
subst 23534 23528 23533 23599 23597
+ 23532 51
= 23601 1
+ 23497 51
+ 51 23603
= 23604 246
spec 23545 51 23546
refl 23604
law 23607
subst 23605 23603 23532 23606 23608
+ 23532 1
+ 51 23544
= 23610 23611
spec 3883 23497 3884
spec 23612 51 23613
subst 23602 23604 23533 23609 23614
s 23532
= 1 23601
+ 23532 0
s 23618
= 23619 208
add0 23532
law 23621
refl 23619
law 23623
subst 23620 23618 23532 23622 23624
addS 23532 0
law 23626
subst 23602 23619 23616 23625 23627
refl 23601
law 23629
subst 23617 23601 23616 23628 23630
= 23352 208
= 23351 1
s 23497
= 1 23603
= 23603 1
+ 23497 0
s 23637
= 23638 208
add0 23497
law 23640
refl 23638
law 23642
subst 23639 23637 23497 23641 23643
addS 23497 0
law 23645
subst 23636 23638 23634 23644 23646
refl 23603
law 23648
subst 23635 23603 23634 23647 23649
= 23351 208
refl 23351
law 23652
subst 23651 340 23497 23517 23653
subst 23633 23634 23603 23650 23654
subst 23633 23603 23532 23606 23655
refl 23352
law 23657
subst 23632 23351 23532 23656 23658
subst 23531 23616 23601 23631 23659
subst 23531 23601 23533 23615 23660
subst 23531 23533 23528 23600 23661
mp 23529 23530 23662
intro 23663
mp 23417 23526 23664
intro 23665
mp 23420 2411 23666
+ 340 51
= 23668 23422
spec 23424 51 2411
= 23668 1
= 1 23422
= 23422 1
= 23422 208
= 23421 1
* 23497 51
= 23676 1
spec 23580 51 23581
subst 23677 23554 23497 23566 23678
= 23421 52
refl 23421
law 23681
subst 23680 340 23497 23517 23682
subst 23675 23676 23497 23679 23683
refl 23422
law 23685
subst 23674 23421 23497 23684 23686
subst 23673 23634 23603 23650 23687
subst 23673 23603 23532 23606 23688
subst 23672 23422 23532 23689 23686
= 23668 21177
refl 23668
law 23692
subst 23691 340 23497 23517 23693
subst 23671 23603 23532 23606 23694
subst 23671 23532 23422 23690 23695
mp 23669 23670 23696
intro 23697
mp 23426 2411 23698
* 51 23422
+ 23700 51
= 23352 23701
spec 23430 51 2411
= 1 23701
= 23701 1
= 23701 21177
= 23700 1
* 51 23532
= 23708 1
+ 20720 23548
= 23710 1
+ 51 23548
= 23712 246
refl 23712
law 23714
subst 23713 23548 23497 23568 23715
= 23710 23572
refl 23710
law 23718
subst 23717 20720 51 20735 23719
subst 23711 23712 23532 23716 23720
spec 20742 23497 20743
subst 23709 23710 23532 23721 23722
= 23700 55
refl 23700
law 23725
subst 23724 23422 23532 23689 23726
subst 23707 23708 23532 23723 23727
refl 23701
law 23729
subst 23706 23700 23532 23728 23730
subst 23705 23601 23533 23615 23731
subst 23704 23701 23533 23732 23730
subst 23531 23533 23701 23733 23661
mp 23702 23703 23734
intro 23735
mp 23432 23699 23736
intro 23737
mp 23435 2411 23738
= 359 357
imp 23740 89
all 23741
imp 23742 89
spec 196 183 2411
= 11601 51
imp 23745 89
all 23746
imp 23747 89
imp 250 11779
imp 23748 23749
spec 11792 51 11794
spec 23750 183 23751
mp 441 23752 2411
mp 7801 23753 18317
mp 23743 23744 23754
intro 23755
dne 23756
intro 23757
intro 23758
intro 23759
gen 23760
gen 23761
gen 23762
mp 23486 2411 23763
mp 23435 23764 23738
intro 23765
mp 23489 23739 23766
intro 23767
mp 23492 23667 23768
intro 23769
mp 23495 23496 23770
intro 23771
mp 23405 23406 23772
intro 23773
mp 460 23350 23774
intro 23775
gen 8185
mp 437 23776 23777
intro 23778
imp 363 23389
all 23780
all 23781
all 23782
imp 23359 89
imp 23783 23784
imp 23785 89
imp 23786 89
imp 23366 23787
imp 23788 89
imp 23789 89
imp 23359 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
spec 430 23352 2411
imp 363 23482
all 23797
all 23798
all 23799
imp 23420 89
imp 23800 23801
imp 23802 89
imp 23803 89
imp 23435 23804
imp 23805 89
imp 23806 89
imp 23420 23807
imp 23808 89
spec 23793 51 2411
= 2 357
imp 23811 89
all 23812
imp 23813 89
= 11601 0
imp 23815 89
all 23816
imp 23817 89
imp 112 11779
imp 23818 23819
spec 11792 0 11794
spec 23820 183 23821
mp 363 23822 2411
spec 112 183 2411
mp 23814 23823 23824
mp 23743 23744 23825
intro 23826
dne 23827
intro 23828
intro 23829
intro 23830
gen 23831
gen 23832
gen 23833
mp 23800 2411 23834
mp 23420 23835 23666
intro 23836
mp 23803 23739 23837
intro 23838
mp 23806 23667 23839
intro 23840
mp 23809 23810 23841
intro 23842
mp 23795 23796 23843
intro 23844
mp 432 23779 23845
intro 23846
imp 300 1925
imp 1149 23848
spec 278 5 2411
spec 23849 1 23850
mp 312 2411 2411
intro 23852
intro 23853
mp 314 6080 23854
intro 23855
dne 23856
spec 311 5 23857
mp 283 2411 2411
intro 23859
intro 23860
mp 308 2411 23861
intro 23862
dne 23863
mp 283 23858 23864
mp 287 2411 2411
intro 23866
intro 23867
mp 305 14099 23868
intro 23869
dne 23870
mp 287 23865 23871
mp 261 23851 23872
mp 296 14106 6065
mp 300 23874 6086
mp 275 23873 23875
intro 23876
intro 23877
gen 23878
gen 23879
gen 23880
gen 23881
mp 324 23847 23882
intro 23883
imp 207 136
imp 1149 23885
spec 264 5 2411
spec 23886 1 23887
mp 261 23888 2411
mp 207 23889 2411
mp 123 17579 23890
spec 264 1 2411
spec 263 5 23892
mp 275 23893 2411
mp 6337 23894 2411
mp 219 23891 23895
mp 119 2411 23896
intro 23897
subst 119 0 5 6599 2411
intro 23899
= 48 17
imp 23901 89
all 23902
imp 23903 89
spec 270 5 2411
subst 300 1 0 2411 2411
mp 23904 23905 23906
mp 1853 23900 23907
subst 5369 1 5 23908 5373
mp 119 2411 23909
intro 23910
mp 207 23898 23911
intro 23912
dne 23913
mp 119 2411 23914
intro 23915
subst 1925 0 1 8157 2411
intro 23917
spec 270 1 2411
subst 275 5 0 2411 2411
mp 269 23919 23920
mp 206 23918 23921
mp 119 2411 23922
intro 23923
mp 6337 23916 23924
intro 23925
dne 23926
intro 23927
intro 23928
gen 23929
gen 23930
mp 279 23884 23931
intro 23932
spec 49 1 2411
= 1 7544
refl 48
law 23936
subst 23935 48 5 2411 23937
subst 1925 48 0 23934 23938
mp 1853 2411 23939
intro 23940
gen 23941
mp 268 2411 23942
intro 23943
dne 23944
intro 23945
gen 23946
mp 271 23933 23947
intro 23948
= 7292 17
imp 23950 89
all 23951
imp 23952 89
= 128 163
imp 23954 89
all 23955
imp 23956 89
= 143 161
imp 23958 89
all 23959
imp 23960 89
= 162 5
imp 23962 89
all 23963
imp 23964 89
imp 23965 830
imp 23961 23966
spec 16511 70 16512
spec 23967 5 23968
= 143 1205
imp 23970 89
all 23971
imp 23972 89
imp 250 23973
spec 256 17 2411
spec 23974 1 23975
mp 250 23976 8093
mp 23957 23969 23977
imp 12795 23965
spec 125 70 2411
spec 23979 5 23980
mp 258 23981 2411
mp 23953 23978 23982
intro 23983
= 163 526
subst 23985 1 0 2411 6293
subst 12795 5457 0 5472 23986
subst 1925 70 0 23987 12808
mp 1853 2411 23988
intro 23989
mp 207 23984 23990
mp 132 2411 23991
intro 23992
gen 23993
mp 260 2411 23994
intro 23995
dne 23996
intro 23997
intro 23998
gen 23999
gen 24000
mp 265 23949 24001
intro 24002
+ 5455 1
= 24004 69
imp 24005 89
all 24006
imp 24007 89
= 25 5455
imp 24009 89
all 24010
imp 24011 89
= 128 4983
imp 24013 89
all 24014
imp 24015 89
+ 4983 1
= 24017 5
imp 24018 89
all 24019
imp 24020 89
imp 24021 136
imp 24016 24022
spec 18239 18736 18240
spec 24023 59 24024
= 5 18736
spec 18094 18736 18095
= 1 5455
refl 18736
law 24029
subst 24028 18736 5 18761 24030
mp 24026 24027 24031
mp 24012 24025 24032
= 24017 163
imp 24034 89
all 24035
imp 24036 89
imp 250 24037
imp 6910 24038
= 162 1205
imp 24040 89
all 24041
imp 24042 89
imp 123 24043
imp 18286 24044
all 24045
= 7393 163
imp 24047 89
all 24048
imp 24049 89
imp 123 24050
imp 7858 24051
all 24052
all 24053
spec 172 5 2411
spec 24054 5 24055
spec 24046 51 24056
spec 24039 1 24057
mp 6906 24058 6924
mp 250 24059 2411
mp 24008 24033 24060
intro 24061
gen 24062
gen 24063
mp 257 24003 24064
intro 24065
imp 132 89
= 236 235
= 235 6632
imp 24069 7081
imp 21125 24070
= 6632 236
imp 24072 1924
imp 18236 24073
all 24074
spec 241 5 2411
spec 24075 17 24076
spec 24071 1 24077
imp 22744 586
spec 221 17 2411
spec 24079 5 24080
mp 24067 24081 2411
mp 593 24078 24082
* 127 6
= 1 24084
refl 235
law 24086
subst 24085 235 236 2411 24087
mp 24068 24083 24088
subst 1854 5 17 24089 5236
mp 37 2411 24090
intro 24091
= 6632 235
imp 24093 10908
imp 147 24094
* 142 208
= 24096 236
imp 24097 7615
imp 13764 24098
all 24099
spec 241 17 2411
spec 24100 5 24101
spec 24095 1 24102
mp 132 24103 2411
mp 237 24104 2411
mp 37 2411 24105
intro 24106
mp 24067 24092 24107
intro 24108
dne 24109
intro 24110
gen 24111
gen 24112
gen 24113
mp 245 24066 24114
intro 24115
= 22349 0
= 142 143
= 1 8677
refl 3899
law 24120
subst 24119 3899 127 5244 24121
subst 24118 0 1 8157 24122
subst 2347 128 17 2411 24123
intro 24124
= 23298 0
= 19340 0
imp 24127 206
spec 233 64 2411
spec 24128 1 24129
+ 6596 5
= 24131 1
= 1 22753
mulS 1 5
law 24134
refl 22349
law 24136
subst 24133 22349 23298 24135 24137
subst 24132 22349 0 2411 24138
mp 24126 24130 24139
mp 206 24125 24140
intro 24141
+ 24084 22349
+ 24084 0
= 24143 24144
+ 1 22753
= 24146 21182
= 22753 0
imp 24147 24148
+ 1 22758
= 24150 13
= 22758 5
imp 24151 24152
all 24153
spec 46 22349 2411
spec 24154 0 24155
spec 24149 24084 24156
* 142 183
+ 24158 22753
= 24159 1
* 128 6
* 3839 183
= 24162 1
* 17 6
* 127 183
= 24165 1
+ 24158 0
= 1 24167
add0 24084
law 24169
refl 24144
law 24171
subst 24168 24144 24084 24170 24172
= 1 24158
refl 24084
law 24175
subst 24174 24084 24164 2411 24176
subst 24166 24084 24144 24173 24177
* 1 183
= 24162 24179
refl 24161
law 24181
subst 24180 128 17 2411 24182
subst 24163 24164 24144 24178 24183
+ 6385 127
+ 64 24185
+ 1 24186
= 1 24162
* 3890 3879
+ 5 142
* 24190 3874
= 24191 1
+ 1 64
+ 24193 24185
+ 21415 1
+ 5 19340
= 24195 24196
spec 22 64 18686
spec 24197 24185 24198
* 1 3879
* 127 3879
+ 24200 24201
* 5 3874
* 142 3874
+ 24203 24204
= 24205 1
+ 24193 24201
+ 21415 24204
= 24208 24195
= 24204 1
+ 127 6385
spec 8769 6385 8770
+ 4983 163
+ 4976 161
= 24214 1
+ 127 163
+ 142 161
= 24217 143
refl 24216
law 24219
subst 24218 163 6385 6679 24220
= 24214 21696
refl 24213
law 24223
subst 24222 4983 127 5256 24224
subst 24215 24216 24211 24221 24225
* 142 246
+ 4976 1207
= 24227 24228
spec 21482 51 21483
spec 24229 5 24230
subst 24210 24213 24211 24226 24231
subst 24210 24211 24185 24212 24232
refl 24207
law 24234
subst 24209 24201 24185 24233 24235
+ 1 24204
= 24205 24237
= 24203 1
+ 52 64
+ 18736 6596
+ 1 6596
= 24241 24242
refl 24240
law 24244
subst 24243 52 1 18797 24245
spec 18804 5 18805
subst 24239 24240 24193 24246 24247
refl 24202
law 24249
subst 24238 24200 24193 24248 24250
subst 24206 24207 24194 24236 24251
* 24190 1
+ 59 1207
= 24253 24254
spec 79 127 18815
spec 24255 3879 24256
subst 24192 24202 24194 24252 24257
subst 24192 24194 24187 24199 24258
* 3890 6
* 24190 183
= 24261 24253
refl 24260
law 24263
subst 24262 6 3879 21166 24264
spec 8769 1 8770
subst 24180 128 3890 24266 24182
subst 24163 24260 24189 24265 24267
subst 24163 24189 24187 24259 24268
subst 24188 24161 24187 24269 24182
+ 24185 24193
+ 2042 142
+ 24272 21415
= 24273 1
+ 64 127
+ 1 24275
+ 6385 24276
+ 6596 142
+ 5 24278
+ 2042 24279
= 24280 1
+ 6385 24275
+ 1 24282
+ 2042 24278
+ 5 24284
= 24285 8
+ 2042 19340
+ 6596 20601
= 24287 24288
spec 21588 64 21589
spec 24289 127 24290
refl 24283
law 24292
subst 24286 24282 24186 24291 24293
spec 21588 1 21589
spec 20603 24275 24295
subst 24281 24283 24187 24294 24296
+ 127 24193
+ 6385 24298
+ 142 21415
+ 2042 24300
= 24301 20601
= 24300 1
+ 127 64
+ 1 24304
+ 142 6596
+ 5 24306
= 24307 8
spec 8769 64 8770
refl 24305
law 24310
subst 24308 24304 24275 24309 24311
spec 3819 64 19116
subst 24303 24305 24276 24312 24313
refl 24299
law 24315
subst 24302 24298 24276 24314 24316
+ 24272 1
+ 2042 143
= 24318 24319
+ 6343 5
+ 24321 1
= 24322 21585
all 24323
spec 23 6385 2411
spec 24324 127 24325
spec 24320 24193 24326
subst 24274 24299 24277 24317 24327
subst 24274 24277 24187 24297 24328
+ 24185 22349
+ 24272 22753
= 24331 24318
= 22753 1
= 22753 59
subst 24334 6 3879 21166 24137
subst 24333 24200 24193 24248 24335
refl 24330
law 24337
subst 24332 22349 24193 24336 24338
= 24159 24146
= 24158 1
= 24158 1207
subst 24342 6 3879 21166 24176
subst 24341 24201 24185 24233 24343
refl 24143
law 24345
subst 24340 24084 24185 24344 24346
subst 24160 24330 24271 24339 24347
subst 24160 24271 24187 24329 24348
subst 24160 24187 24161 24270 24349
subst 24160 24161 24144 24184 24350
mp 24145 24157 24351
mp 24117 24142 24352
mp 10908 2411 24353
intro 24354
gen 24355
mp 131 2411 24356
intro 24357
dne 24358
intro 24359
intro 24360
gen 24361
gen 24362
gen 24363
mp 242 24116 24364
intro 24365
+ 5 208
= 24367 0
= 208 0
imp 24368 24369
imp 232 24370
all 24371
= 21182 0
imp 24373 8135
ind 232
mp 24374 24375 8151
= 9 0
nz 8
law 24378
= 394 1
+ 17 6
= 1 24381
addS 5 1
law 24383
refl 24367
law 24385
subst 24382 24367 9 24384 24386
subst 24380 24367 0 2411 24387
mp 24377 24379 24388
intro 24389
dne 24390
intro 24391
intro 24392
gen 24393
mp 24372 24376 24394
gen 24395
mp 234 24366 24396
intro 24397
spec 16764 1 16765
spec 7035 5 24399
spec 17100 1 17101
mp 123 24401 2411
mp 202 24402 2411
mp 201 24400 24403
mp 219 24404 2411
mp 16750 16751 24405
intro 24406
dne 24407
intro 24408
intro 24409
gen 24410
gen 24411
mp 230 24398 24412
intro 24413
mp 207 22664 2411
= 757 127
imp 24416 89
all 24417
imp 24418 89
spec 24417 1 2411
+ 756 5
= 24421 1
= 1 148
refl 150
law 24424
subst 24423 150 17 2411 24425
subst 1834 17 150 24426 5051
= 24421 143
+ 51 3890
+ 127 208
+ 142 6
= 1 24431
= 24431 1
+ 142 3879
= 24434 1
+ 51 3839
= 24436 246
refl 3815
law 24438
subst 24437 128 3890 24266 24439
spec 9384 1 9390
subst 24435 3815 24429 24440 24441
= 24431 143
refl 24430
law 24444
subst 24443 208 246 21196 24445
subst 24433 3814 24429 24442 24446
subst 24432 24430 24429 24447 24445
+ 8680 5
= 24449 1
+ 8680 1
= 24451 9383
spec 3883 127 3884
spec 24452 1 24453
subst 24450 3815 24429 24440 24454
= 24421 13
refl 860
law 24457
subst 24456 357 3876 9482 24458
subst 24422 3877 24429 24455 24459
subst 24422 24429 24430 24448 24460
subst 24428 208 5 8303 24461
subst 24422 150 17 24427 24462
mp 7026 24420 24463
intro 24464
mp 24419 2411 24465
intro 24466
gen 24467
mp 211 24415 24468
intro 24469
dne 24470
mp 7029 2411 24471
intro 24472
= 127 128
= 1 3899
refl 3897
law 24476
subst 24475 3897 17 3903 24477
subst 24474 0 1 8157 24478
subst 3164 25 5 2411 24479
mp 37 2411 24480
intro 24481
dne 24482
mp 7029 2411 24483
intro 24484
mp 207 24473 24485
intro 24486
dne 24487
mp 7029 2411 24488
intro 24489
gen 24490
mp 122 2411 24491
intro 24492
dne 24493
intro 24494
intro 24495
gen 24496
gen 24497
mp 226 24414 24498
intro 24499
imp 201 89
= 8 183
imp 24502 89
all 24503
imp 24504 89
imp 24501 24505
all 24506
imp 221 24507
all 24508
imp 112 89
imp 24510 1139
all 24511
ind 221
mp 112 2411 8088
intro 24514
dne 24515
intro 24516
gen 24517
mp 24512 24513 24518
spec 190 1 2411
spec 189 17 24520
spec 24079 1 2411
imp 830 7837
spec 190 17 2411
spec 24523 1 24524
mp 136 24525 2411
subst 7809 208 5 8303 24526
mp 7029 2411 24527
intro 24528
mp 549 24522 24529
mp 545 24521 24530
subst 22740 208 5 8303 24531
mp 6933 2411 24532
intro 24533
gen 24534
mp 211 24415 24535
intro 24536
dne 24537
mp 24505 2411 24538
intro 24539
spec 112 6 2411
subst 22673 0 1 8157 24541
mp 24505 2411 24542
intro 24543
mp 207 24540 24544
intro 24545
dne 24546
intro 24547
gen 24548
intro 24549
gen 24550
mp 24509 24519 24551
mp 222 24500 24552
intro 24553
imp 24369 89
= 6 208
imp 24556 89
all 24557
imp 24558 89
imp 24555 24559
imp 213 24560
all 24561
imp 8135 89
= 0 208
imp 24564 89
all 24565
imp 24566 89
imp 24563 24567
ind 213
mp 8135 2411 7061
intro 24570
dne 24571
intro 24572
mp 24568 24569 24573
= 208 208
spec 24557 1 2411
refl 208
law 24577
mp 24575 24576 24578
intro 24579
intro 24580
intro 24581
gen 24582
mp 24562 24574 24583
mp 214 24554 24584
intro 24585
mp 201 24400 2411
spec 125 1 2411
spec 124 5 24588
subst 1854 5 1 2411 5236
mp 5369 24589 24590
mp 219 24587 24591
mp 16750 16751 24592
intro 24593
intro 24594
gen 24595
gen 24596
mp 205 24586 24597
intro 24598
nz 1
law 24600
= 24367 5467
+ 1 6
= 24603 21182
= 6 0
imp 24604 24605
+ 1 183
= 24607 13
= 183 5
imp 24608 24609
all 24610
spec 46 208 2411
spec 24611 0 24612
spec 24606 5 24613
= 24381 1
= 1 3897
refl 5467
law 24617
subst 24616 5467 5 5469 24618
subst 21135 5 5467 24619 2411
+ 17 3879
= 24621 1
+ 17 246
= 24623 21144
spec 18957 51 18958
spec 24624 1 24625
subst 24622 3881 21132 21142 24626
= 24381 25
subst 24628 208 246 21196 24386
subst 24615 20102 21132 24627 24629
subst 24615 21132 7 21171 24630
subst 24615 7 5467 24620 24631
mp 24602 24614 24632
mp 24369 24601 24633
mp 89 2411 24634
intro 24635
gen 24636
mp 194 2411 24637
intro 24638
dne 24639
intro 24640
gen 24641
mp 197 24599 24642
intro 24643
spec 7873 1 2411
+ 357 5
= 24646 208
= 1 150
refl 25
law 24649
subst 24648 25 5 2411 24650
subst 1854 5 25 24651 5236
= 24646 1
+ 51 42
s 25
= 1 11636
= 11636 1
+ 42 51
+ 5462 51
= 24659 1
+ 1 3874
spec 20103 17 20105
+ 1 3889
+ 5 3894
= 24664 8
refl 24663
law 24666
subst 24665 3889 3874 3893 24667
+ 5462 1
= 24669 9850
spec 22 17 18686
spec 24670 51 24671
subst 24660 24663 24661 24668 24672
subst 24660 24661 24654 24662 24673
s 42
= 1 24659
+ 42 0
s 24677
+ 5462 0
s 24679
= 24680 208
add0 42
law 24682
refl 24678
law 24684
subst 24681 24677 42 24683 24685
addS 42 0
law 24687
subst 24660 24678 24675 24686 24688
refl 24658
law 24690
subst 24676 24658 24675 24689 24691
= 11636 208
refl 24655
law 24694
subst 24693 25 42 13284 24695
subst 24657 24675 24658 24692 24696
subst 24657 24658 24654 24674 24697
subst 24656 24655 24654 24698 24695
+ 3876 5
= 24700 1
+ 51 150
= 24702 246
refl 21144
law 24704
subst 24703 25 42 13284 24705
spec 3878 1 3885
subst 24701 21144 24654 24706 24707
= 24646 13
refl 184
law 24710
subst 24709 183 3874 3913 24711
subst 24653 21143 24654 24708 24712
subst 24653 24654 24655 24699 24713
subst 24647 25 5 24652 24714
mp 185 24645 24715
intro 24716
mp 7875 2411 24717
intro 24718
gen 24719
mp 122 2411 24720
intro 24721
dne 24722
intro 24723
gen 24724
gen 24725
mp 191 24644 24726
intro 24727
spec 145 1 2411
+ 128 5
= 24730 18
= 3840 128
= 3839 127
imp 24732 24733
= 16214 8
= 16213 5
imp 24735 24736
all 24737
spec 40 128 2411
spec 24738 17 24739
spec 24734 5 24740
+ 3839 17
= 24742 1
+ 1 5462
+ 148 5
= 1 24745
= 24745 1
+ 13537 5
= 24748 1
+ 5 3890
spec 32 127 18973
+ 17 3839
= 24752 25
refl 9850
law 24754
subst 24753 128 3890 24266 24755
+ 13537 1
+ 17 143
= 24757 24758
spec 18650 127 18651
spec 24759 1 24760
subst 24749 9850 24750 24756 24761
subst 24749 24750 24744 24751 24762
= 24745 13
refl 174
law 24765
subst 24764 150 5462 13562 24766
subst 24747 24669 24744 24763 24767
subst 24746 174 24744 24768 24766
+ 3890 5
+ 24190 17
= 24771 1
+ 1 150
+ 5 148
= 24774 8
refl 24773
law 24776
subst 24775 150 5462 13562 24777
+ 24190 1
= 24779 3818
spec 22 127 18686
spec 24780 5 24781
subst 24772 24773 24744 24778 24782
= 24742 42
refl 24730
law 24785
subst 24784 128 3890 24266 24786
subst 24743 24770 24744 24783 24787
subst 24743 24744 174 24769 24788
subst 24743 174 18 2411 24789
mp 24731 24741 24790
mp 129 24729 24791
intro 24792
mp 147 2411 24793
intro 24794
gen 24795
mp 177 2411 24796
intro 24797
dne 24798
intro 24799
gen 24800
gen 24801
gen 24802
mp 182 24728 24803
intro 24804
+ 4146 1
= 24806 161
imp 24807 89
all 24808
imp 24809 89
+ 8514 1
= 24811 4146
imp 24812 89
all 24813
imp 24814 89
+ 6385 1207
+ 4146 24816
= 24817 161
spec 24813 24816 2411
+ 2042 64
+ 8514 24820
= 24821 6288
= 1 18542
refl 674
law 24824
subst 24823 674 142 2411 24825
subst 3530 142 674 24826 4674
* 18542 5
+ 2042 24828
+ 8514 24829
* 18542 1
= 24830 24831
= 1 3839
refl 128
law 24834
subst 24833 128 17 2411 24835
subst 1834 17 128 24836 5051
= 24830 1
+ 6385 6343
+ 3528 24839
+ 64 24840
* 674 128
* 18542 3839
= 1 24843
= 24843 1
+ 5 288
* 24846 3890
+ 17 707
* 24848 24190
= 24849 1
+ 64 6385
+ 3528 6343
+ 24851 24852
+ 6596 2042
+ 4677 6353
+ 24854 24855
= 24856 1
+ 6385 24852
+ 64 24858
+ 2042 24855
+ 6596 24860
= 24861 19340
+ 2042 4724
+ 4677 20601
= 24863 24864
spec 21588 3528 21589
spec 24865 6343 24866
refl 24859
law 24868
subst 24862 24858 24840 24867 24869
+ 24854 1
= 24871 24288
spec 19450 6385 19451
spec 24872 24852 24873
subst 24857 24859 24841 24870 24874
* 5 3890
* 288 3890
+ 24876 24877
* 17 24190
* 707 24190
+ 24879 24880
= 24881 1
+ 24851 24877
+ 24854 24880
= 24884 24871
= 24880 1
+ 1174 4146
+ 3381 8514
= 24888 1
+ 3528 4146
+ 4677 8514
= 24891 4724
spec 4733 127 4734
refl 24890
law 24894
subst 24892 4146 6343 24893 24895
+ 1 8514
= 24888 24897
refl 24887
law 24899
subst 24898 1174 3528 4735 24900
subst 24889 24890 24852 24896 24901
spec 9710 127 9885
subst 24886 24887 24852 24902 24903
refl 24883
law 24905
subst 24885 24877 24852 24904 24906
+ 1 24880
= 24881 24908
= 24879 1
+ 59 6385
+ 69 2042
= 24912 21437
refl 24911
law 24914
subst 24913 59 64 20657 24915
spec 18752 1 18753
spec 72 127 24917
subst 24910 24911 24851 24916 24918
refl 24878
law 24920
subst 24909 24876 24851 24919 24921
subst 24882 24883 24853 24907 24922
* 24848 1
+ 70 4731
= 24924 24925
* 150 1
+ 526 59
= 24927 24928
all 24929
spec 80 5 2411
spec 24930 288 24931
spec 24926 3890 24932
subst 24850 24878 24853 24923 24933
subst 24850 24853 24841 24875 24934
* 24846 128
* 24848 3839
= 24937 24924
refl 24936
law 24939
subst 24938 128 3890 24266 24940
* 1 3839
= 24843 24942
spec 13352 5 13353
refl 24842
law 24945
subst 24943 674 24846 24944 24946
subst 24845 24936 24847 24941 24947
subst 24845 24847 24841 24935 24948
subst 24844 24842 24841 24949 24946
+ 3528 6385
+ 64 24951
+ 6343 24952
+ 4677 2042
+ 6596 24954
+ 6353 24955
= 24956 1
+ 6343 24951
+ 64 24958
+ 6353 24954
+ 6596 24960
= 24961 19340
= 24960 1
+ 6343 6385
+ 3528 24964
+ 6353 2042
+ 4677 24966
= 24967 4724
+ 1 6353
= 9629 24969
spec 15 6343 2411
spec 24970 6385 24971
refl 24965
law 24973
subst 24968 24964 24839 24972 24974
+ 6353 4724
+ 4677 9629
= 24976 24977
+ 6462 8
+ 6462 1
+ 5 24980
= 24979 24981
all 24982
spec 34 6343 2411
spec 24983 3528 24984
spec 24978 6385 24985
subst 24963 24965 24840 24975 24986
refl 24959
law 24988
subst 24962 24958 24840 24987 24989
+ 6353 19340
+ 6596 9629
= 24991 24992
spec 24983 64 24984
spec 24993 24951 24994
subst 24957 24959 24841 24990 24995
* 674 1
+ 6385 24997
+ 6343 24998
+ 6353 24829
= 25000 9629
= 24829 1
+ 64 3528
+ 6385 25003
+ 6596 4677
+ 2042 25005
= 25006 1
+ 6385 3528
+ 64 25008
+ 2042 4677
+ 6596 25010
= 25011 19340
spec 21438 3528 21439
refl 25009
law 25014
subst 25012 25008 24951 25013 25015
spec 24289 3528 24290
subst 25007 25009 24952 25016 25017
= 24829 20601
= 24828 1
* 24846 1
* 24848 5
= 25022 1
+ 59 1174
+ 69 3381
= 25025 1
+ 64 1174
+ 6596 3381
= 25028 19340
refl 25027
law 25030
subst 25029 1174 3528 4735 25031
= 25025 13996
refl 25024
law 25034
subst 25033 59 64 20657 25035
subst 25026 25027 25003 25032 25036
spec 24926 1 24932
subst 25023 25024 25003 25037 25038
= 24828 64
refl 24997
law 25041
subst 25040 674 24846 24944 25042
subst 25020 25021 25003 25039 25043
refl 24998
law 25045
subst 25019 24997 25003 25044 25046
subst 25002 25004 24952 25018 25047
refl 24999
law 25049
subst 25001 24998 24952 25048 25050
+ 1 24829
= 24830 25052
+ 4146 24998
refl 25054
law 25055
subst 25053 4146 6343 24893 25056
subst 24838 24999 24953 25051 25057
subst 24838 24953 24841 24996 25058
subst 24838 24841 24842 24950 25059
subst 24832 128 17 24837 25060
subst 24822 674 142 24827 25061
mp 24818 24819 25062
intro 25063
mp 24815 2411 25064
intro 25065
gen 25066
mp 131 2411 25067
intro 25068
dne 25069
mp 24810 2411 25070
intro 25071
gen 25072
mp 146 2411 25073
intro 25074
dne 25075
intro 25076
intro 25077
gen 25078
gen 25079
gen 25080
gen 25081
mp 173 24805 25082
intro 25083
+ 4039 1
= 25085 148
imp 25086 89
all 25087
imp 25088 89
+ 707 142
+ 25090 1
= 25091 4039
imp 25092 89
all 25093
imp 25094 89
+ 4039 8
= 25096 148
spec 25093 8 2411
+ 25090 18
= 25099 3890
+ 18542 1
= 25099 25101
= 25099 1
+ 5 9223
+ 1 25104
+ 674 128
+ 18542 3839
= 1 25107
= 25107 1
+ 24846 3890
+ 24848 24190
= 25111 1
+ 1 9223
+ 5 25113
spec 32 9223 18973
+ 288 3890
+ 5 25116
+ 707 24190
+ 17 25118
= 25119 25
= 25118 1
+ 1 4039
+ 5 25090
= 25123 8
spec 13352 127 13353
refl 25122
law 25126
subst 25124 4039 9223 25125 25127
+ 714 8
+ 5 9397
= 25129 25130
all 25131
spec 34 288 2411
spec 25132 1 25133
spec 13241 127 25134
subst 25121 25122 25113 25128 25135
refl 25117
law 25137
subst 25120 25116 25113 25136 25138
+ 24848 1
+ 17 7859
= 25140 25141
spec 18650 288 18651
spec 25142 3890 25143
subst 25112 25117 25114 25139 25144
subst 25112 25114 25105 25115 25145
+ 24846 128
+ 24848 3839
= 25148 25140
refl 25147
law 25150
subst 25149 128 3890 24266 25151
+ 1 3839
= 25107 25153
refl 25106
law 25155
subst 25154 674 24846 24944 25156
subst 25109 25147 25110 25152 25157
subst 25109 25110 25105 25146 25158
subst 25108 25106 25105 25159 25156
+ 9223 13
+ 9321 13693
= 25162 1
+ 1 24846
+ 127 25164
+ 5 24848
+ 142 25166
= 25167 1
+ 127 24846
+ 1 25169
+ 142 24848
+ 5 25171
= 25172 8
+ 142 25
= 25174 24758
spec 9388 5 9389
spec 25175 288 25176
refl 25170
law 25178
subst 25173 25169 25104 25177 25179
spec 3819 24846 19116
subst 25168 25170 25105 25180 25181
+ 288 13
+ 127 25183
+ 707 13693
+ 142 25185
= 25186 143
= 25185 1
+ 1 674
+ 5 18542
= 25190 8
refl 25189
law 25192
subst 25191 674 24846 24944 25193
spec 13241 5 25134
subst 25188 25189 25164 25194 25195
refl 25184
law 25197
subst 25187 25183 25164 25196 25198
+ 9321 1
+ 142 7859
= 25200 25201
spec 9410 288 9411
spec 25202 13 25203
subst 25163 25184 25165 25199 25204
subst 25163 25165 25105 25182 25205
+ 9223 8
+ 9321 18
= 25208 25200
refl 25207
law 25210
subst 25209 8 13 13715 25211
+ 1 18
= 25099 25213
refl 25096
law 25215
subst 25214 4039 9223 25125 25216
subst 25103 25207 25161 25212 25217
subst 25103 25161 25105 25206 25218
subst 25103 25105 25106 25160 25219
subst 25102 128 17 24837 25220
subst 25100 674 142 24827 25221
mp 25097 25098 25222
intro 25223
mp 25095 2411 25224
intro 25225
gen 25226
mp 131 2411 25227
intro 25228
dne 25229
mp 25089 2411 25230
intro 25231
gen 25232
mp 146 2411 25233
intro 25234
dne 25235
intro 25236
intro 25237
gen 25238
gen 25239
gen 25240
gen 25241
mp 160 25084 25242
intro 25243
= 3817 17
spec 7856 8 2411
+ 288 18
= 25247 1
= 25247 13
= 1 16213
subst 25250 3839 127 2411 16338
subst 7253 127 3839 25251 11138
+ 1 24190
+ 16213 5
= 1 25254
= 25254 1
+ 16515 5
= 25257 1
+ 5 7982
spec 32 142 18973
+ 17 674
= 25261 25
spec 8686 1 8687
refl 3818
law 25264
subst 25262 143 7982 25263 25265
+ 16515 1
+ 17 7854
= 25267 25268
spec 18650 142 18651
spec 25269 1 25270
subst 25258 3818 25259 25266 25271
subst 25258 25259 25253 25260 25272
= 25254 13
spec 8686 5 8687
refl 3840
law 25276
subst 25274 3839 24190 25275 25277
subst 25256 24779 25253 25273 25278
subst 25255 3840 25253 25279 25277
+ 142 13
+ 288 13693
= 25282 1
+ 5 16213
= 25284 8
refl 25153
law 25286
subst 25285 3839 24190 25275 25287
spec 13242 1 13243
spec 9387 5 25289
subst 25283 25153 25253 25288 25290
= 25247 7854
refl 3817
law 25293
subst 25292 8 13 13715 25294
subst 25248 25281 25253 25291 25295
subst 25248 25253 3840 25280 25296
subst 25249 3839 127 25252 25297
subst 25248 128 17 24837 25298
mp 25245 25246 25299
intro 25300
mp 7858 2411 25301
intro 25302
gen 25303
mp 131 2411 25304
intro 25305
dne 25306
mp 18236 2411 25307
intro 25308
gen 25309
mp 131 2411 25310
intro 25311
dne 25312
intro 25313
intro 25314
gen 25315
gen 25316
gen 25317
mp 141 25244 25318
intro 25319
= 5467 1
spec 121 0 2411
= 3897 1
subst 25323 5 1 2411 5469
mp 25321 25322 25324
intro 25325
intro 25326
gen 25327
gen 25328
mp 126 25320 25329
intro 25330
= 21177 208
spec 115 51 2411
= 1 6
subst 25334 208 246 21196 24578
subst 21181 246 208 25335 21179
mp 25332 25333 25336
intro 25337
gen 25338
mp 118 25331 25339
intro 25340
spec 110 1 2411
mp 3 25342 7541
intro 25343
gen 25344
mp 113 25341 25345
intro 25346
= 21182 1
spec 105 0 2411
mp 25348 25349 21186
intro 25350
gen 25351
mp 108 25347 25352
intro 25353
* 1 0
= 25355 0
spec 100 0 2411
mul0 1
law 25358
mp 25356 25357 25359
intro 25360
gen 25361
mp 103 25354 25362
intro 25363
spec 95 1 2411
mp 56 25365 19236
intro 25366
gen 25367
mp 98 25364 25368
intro 25369
spec 90 51 2411
mp 53 25371 18797
intro 25372
gen 25373
mp 93 25370 25374
intro 25375
* 69 208
* 17 236
= 25377 25378
imp 84 25379
all 25380
* 59 0
* 5 25355
= 25382 25383
ind 84
* 69 0
= 25386 1
= 5457 70
= 1 8137
refl 25355
law 25390
subst 25389 25355 0 25359 25391
refl 8137
law 25393
subst 25388 0 25355 25392 25394
= 1 5457
mul0 5
law 25397
subst 25396 8137 0 25398 25394
subst 7052 8137 25383 25395 25399
mul0 59
law 25401
subst 25387 0 25383 25400 25402
mp 25384 25385 25403
* 571 6
= 25405 1
+ 82 69
* 571 5
+ 25408 571
= 25409 1
+ 83 69
+ 21829 571
= 25412 1
+ 59 5
* 17 25414
+ 69 17
* 127 25416
= 25417 526
= 1 24164
mulS 5 1
law 25420
refl 236
law 25422
subst 25419 236 25414 25421 25423
refl 25415
law 25425
subst 25418 25414 236 25424 25426
= 1 25417
* 127 1819
+ 21829 526
= 25429 25430
spec 19514 59 19515
spec 25431 5 25432
subst 25428 25415 25411 25433 25426
subst 25413 25415 25378 25427 25434
= 25409 20944
refl 25407
law 25437
subst 25436 82 83 2411 25438
subst 25410 25411 25378 25435 25439
mulS 69 1
law 25441
subst 25406 25407 25378 25440 25442
intro 25443
gen 25444
mp 25381 25404 25445
gen 25446
gen 25447
mp 87 25376 25448
intro 25449
* 8752 5
= 25451 1
* 1 18
* 5 8752
= 25454 1
+ 6284 64
+ 6385 6596
= 25457 1
+ 70 64
+ 163 6596
= 25460 7292
spec 66 1 2411
spec 65 5 25462
refl 25459
law 25464
subst 25461 64 59 25463 25465
= 25457 24242
spec 65 17 25462
refl 25456
law 25469
subst 25467 6284 70 25468 25470
subst 25458 25459 77 25466 25471
* 5 128
+ 6385 59
= 25473 25474
spec 73 17 18789
spec 25475 5 25476
subst 25455 25456 77 25472 25477
* 8752 1
* 1 8752
= 25479 25480
spec 66 18 2411
spec 25481 1 25482
subst 25452 25453 77 25478 25483
gen 25484
gen 25485
gen 25486
mp 81 25450 25487
intro 25488
* 17 24367
+ 69 235
= 25490 25491
imp 72 25492
all 25493
* 5 21182
+ 59 8137
= 25495 25496
ind 72
* 17 5467
= 25499 1
= 69 1
+ 59 0
+ 69 0
= 25503 1819
refl 25502
law 25505
subst 25504 0 8137 25399 25506
= 1 25503
add0 59
law 25509
subst 25508 25502 59 25510 25506
subst 25501 25502 25496 25507 25511
= 25499 70
refl 25495
law 25514
subst 25513 21182 1 21186 25515
subst 25500 59 25496 25512 25516
mp 25497 25498 25517
* 127 24381
= 25519 1
* 17 9
* 127 394
= 25522 1
+ 68 17
+ 8754 127
= 25525 1
+ 71 17
+ 571 163
+ 25528 127
= 25529 1
+ 70 17
+ 69 25531
+ 163 127
+ 571 25533
= 25534 1878
mulS 17 1
law 25536
subst 24085 235 25531 25537 24087
refl 25532
law 25539
subst 25535 25531 235 25538 25540
+ 25528 1
+ 571 7292
= 25542 25543
+ 7596 1
+ 1909 8
= 25545 25546
all 25547
spec 23 69 2411
spec 25548 70 25549
spec 25544 17 25550
subst 25530 25532 25491 25541 25551
= 25525 3890
refl 25524
law 25554
subst 25553 68 71 2411 25555
subst 25526 25527 25491 25552 25556
mulS 17 8
law 25558
subst 25523 25524 25491 25557 25559
= 25519 526
refl 25490
law 25562
subst 25561 24367 9 24384 25563
subst 25520 25521 25491 25560 25564
intro 25565
gen 25566
mp 25494 25518 25567
gen 25568
gen 25569
mp 75 25489 25570
intro 25571
= 236 23065
imp 65 25573
all 25574
= 25355 48
ind 65
= 8137 1
subst 23935 48 0 23934 23937
subst 25578 0 48 25579 25359
mp 25576 25577 25580
= 24164 1
= 25416 1
+ 64 5
* 6 17
= 1 25585
spec 62 1 2411
spec 61 5 25587
refl 23065
law 25589
subst 25586 23065 25584 25588 25590
= 25416 42
refl 25414
law 25593
subst 25592 59 64 2411 25594
subst 25583 25584 23065 25591 25595
subst 25582 25414 23065 25596 25421
intro 25597
gen 25598
mp 25575 25581 25599
gen 25600
mp 67 25572 25601
intro 25602
* 6 208
+ 236 208
= 25604 25605
imp 61 25606
all 25607
+ 25355 0
= 23182 25609
ind 61
= 23186 1
+ 8137 0
= 1 25613
add0 25355
law 25615
refl 25609
law 25617
subst 25614 25609 25355 25616 25618
subst 7052 25355 25609 25619 25392
subst 25612 0 25609 25620 23190
mp 25610 25611 25621
* 183 6
= 25623 1
+ 7888 183
= 25625 1
+ 60 6
+ 69 5
+ 25628 183
= 25629 1
+ 60 5
s 25631
+ 25628 17
s 25633
= 25634 1
+ 25414 1
s 25636
+ 25416 5
s 25638
= 25639 1
+ 25414 208
+ 25416 6
= 25642 24603
refl 25641
law 25644
subst 25643 25414 236 25424 25645
= 1 25642
addS 25414 1
law 25648
subst 25647 25641 25637 25649 25645
subst 25640 25641 25605 25646 25650
= 25634 208
+ 25628 1
+ 1819 5
= 25653 25654
+ 657 1
+ 1878 5
= 25656 25657
all 25658
spec 29 59 2411
spec 25659 1 25660
spec 25655 5 25661
refl 25632
law 25663
subst 25652 25631 25636 25662 25664
subst 25635 25637 25605 25651 25665
addS 60 5
law 25667
subst 25630 25632 25605 25666 25668
= 25625 24607
subst 25670 58 60 2411 23308
subst 25626 25627 25605 25669 25671
mulS 6 1
law 25673
subst 25624 23306 25605 25672 25674
intro 25675
gen 25676
mp 25608 25622 25677
gen 25678
mp 63 25603 25679
intro 25680
* 51 208
= 25682 208
imp 56 25683
all 25684
* 51 0
= 25686 0
ind 56
mul0 51
law 25689
mp 25687 25688 25690
* 51 6
= 25692 1
+ 55 51
+ 325 51
= 25695 1
+ 55 0
s 25697
+ 325 0
s 25699
= 25700 1
s 55
= 326 208
refl 25702
law 25704
subst 25703 55 1 2411 25705
= 25700 208
add0 55
law 25708
refl 25698
law 25710
subst 25707 25697 55 25709 25711
subst 25701 25702 208 25706 25712
addS 55 0
law 25714
subst 25696 25698 208 25713 25715
mulS 51 1
law 25717
subst 25693 25694 208 25716 25718
intro 25719
gen 25720
mp 25685 25691 25721
mp 57 25681 25722
intro 25723
= 18736 1
+ 25355 1
+ 8137 5
= 25727 1
= 25727 13
refl 25726
law 25730
subst 25729 25355 0 25359 25731
subst 25728 2 1 7541 25732
mulS 1 0
law 25734
subst 25725 25726 1 25733 25735
gen 25736
mp 54 25724 25737
intro 25738
* 0 208
= 25740 0
imp 49 25741
all 25742
* 0 0
= 25744 0
ind 49
mul0 0
law 25747
mp 25745 25746 25748
* 0 6
= 25750 1
+ 48 0
+ 7544 0
= 25753 1
add0 48
law 25755
subst 25754 48 0 2411 25756
mulS 0 1
law 25758
subst 25751 25752 0 25757 25759
intro 25760
gen 25761
mp 25743 25749 25762
mp 50 25739 25763
intro 25764
= 128 25
imp 25766 10908
= 143 8
imp 25768 7615
all 25769
spec 40 17 2411
spec 25770 5 25771
spec 25767 1 25772
= 150 1
spec 14 5 21178
subst 5463 13 8 25775 2411
subst 25774 42 8 25776 13284
mp 36 25773 25777
intro 25778
gen 25779
gen 25780
gen 25781
mp 47 25765 25782
intro 25783
+ 17 208
= 25785 24367
imp 25786 37
imp 38 25787
all 25788
= 5467 21182
imp 25790 119
ind 38
subst 25323 21182 1 21186 2411
subst 1925 5467 1 25793 24619
intro 25794
mp 25791 25792 25795
= 24655 9
inj 25 8
law 25798
+ 127 6
= 25800 1
subst 25801 24367 9 24384 2411
= 1 25800
addS 17 1
law 25804
refl 25785
law 25806
subst 25803 25785 24655 25805 25807
subst 24657 25785 9 25802 25808
mp 25797 25799 25809
mp 36 2411 25810
intro 25811
intro 25812
gen 25813
mp 25789 25796 25814
gen 25815
gen 25816
mp 41 25784 25817
intro 25818
+ 127 18
= 25820 1
+ 8752 5
= 25822 1
+ 13693 1
+ 8767 1
= 25825 19367
spec 18650 17 18651
spec 25826 1 25827
= 25822 13
spec 3891 5 3892
refl 19
law 25831
subst 25829 18 13693 25830 25832
subst 25823 25824 31 25828 25833
= 1 25822
+ 8752 1
= 25836 19366
spec 3842 5 3843
spec 25837 1 25838
subst 25835 19 20 25839 25832
subst 25821 19 31 25834 25840
gen 25841
gen 25842
gen 25843
mp 35 25819 25844
intro 25845
+ 17 13
+ 150 17
= 1 25848
spec 3842 1 3843
spec 18649 5 25850
refl 26
law 25852
subst 25849 26 25847 25851 25853
= 25820 128
refl 20
law 25856
subst 25855 8 13 13715 25857
subst 25821 25847 26 25854 25858
subst 25823 20 26 25859 25839
gen 25860
gen 25861
gen 25862
mp 30 25846 25863
intro 25864
+ 18 208
+ 17 24367
= 25866 25867
imp 21 25868
all 25869
+ 8 0
+ 5 21182
= 25871 25872
ind 21
+ 18 0
= 25875 1
= 18 25
= 1 5467
refl 21182
law 25879
subst 25878 21182 1 21186 25880
subst 25877 1 21182 25881 11209
add0 8
law 25883
subst 25876 8 25872 25882 25884
mp 25873 25874 25885
+ 8752 6
= 25887 1
s 19
s 25822
= 25890 1
s 20
s 25820
= 25893 1
+ 17 9
+ 127 394
= 25896 128
refl 25895
law 25898
subst 25897 9 24367 24387 25899
= 1 25896
addS 17 8
law 25902
subst 25901 25895 25892 25903 25899
subst 25894 25895 25867 25900 25904
= 25890 208
refl 25889
law 25907
subst 25906 19 20 2411 25908
subst 25891 25892 25867 25905 25909
addS 18 1
law 25911
subst 25888 25889 25867 25910 25912
intro 25913
gen 25914
mp 25870 25886 25915
gen 25916
gen 25917
mp 24 25865 25918
intro 25919
= 24367 21127
imp 14 25921
all 25922
= 21182 2
ind 14
= 1 13747
refl 2
law 25927
subst 25926 2 1 7541 25928
subst 25321 1 2 25929 21186
mp 25924 25925 25930
s 13
= 1 21130
spec 11 1 2411
spec 10 5 25934
subst 25933 21127 25932 25935 21198
= 394 208
refl 9
law 25938
subst 25937 8 13 2411 25939
subst 24380 25932 21127 25936 25940
subst 24615 9 21127 25941 24384
intro 25942
gen 25943
mp 25923 25931 25944
gen 25945
mp 16 25920 25946
intro 25947
+ 6 208
s 24367
= 25949 25950
imp 10 25951
all 25952
+ 208 0
= 25954 21183
ind 10
+ 6 0
= 25957 1
subst 24556 1 21182 25881 24578
add0 208
law 25960
subst 25958 208 21183 25959 25961
mp 25955 25956 25962
+ 183 6
= 25964 1
s 7
s 21133
= 25967 1
s 9
s 394
= 25970 208
refl 25969
law 25972
subst 25971 9 24367 24387 25973
= 25967 208
refl 25966
law 25976
subst 25975 7 9 2411 25977
subst 25968 25969 25950 25974 25978
addS 6 1
law 25980
subst 25965 25966 25950 25979 25981
intro 25982
gen 25983
mp 25953 25963 25984
gen 25985
mp 12 25948 25986
intro 25987
+ 0 208
= 25989 208
imp 3 25990
all 25991
+ 0 0
= 25993 0
ind 3
add0 0
law 25996
mp 25994 25995 25997
+ 0 6
= 25999 1
s 2
s 13747
= 26002 208
refl 26001
law 26004
subst 26003 2 1 2411 26005
addS 0 1
law 26007
subst 26000 26001 208 26006 26008
intro 26009
gen 26010
mp 25992 25998 26011
mp 4 25988 26012"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 14
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 14 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = (n1 + n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ (n1 + n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n0)) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n4 * n8) = n2) → False)) → False) → (((((∀ n8 : Nat, (((n4 * n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n5) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = n7))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = (n1 + n0))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ (n1 + n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n0)) * n9))) + n3))))))))) → (((∃ n8 : Nat, ((n4 * n8) = n2)) ∧ ((∃ n8 : Nat, ((n4 * n8) = n3)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → ((∃ n9 : Nat, ((n8 * n9) = n3)) → (∃ n9 : Nat, ((n8 * n9) = n4))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6))))))))) → (((∃ n8 : Nat, ((n7 * n8) = n5)) ∧ ((∃ n8 : Nat, ((n7 * n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n5)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (∃ n9 : Nat, ((n8 * n9) = n7))))))) → (n4 = n7))))))))))))))) :=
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
