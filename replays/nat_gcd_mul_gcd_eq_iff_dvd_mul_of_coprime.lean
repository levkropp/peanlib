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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
* 9 1
v n5
= 20 21
imp 22 5
all 23
imp 24 5
v n4
= 20 26
imp 27 5
all 28
imp 29 5
v n6
= 2 31
imp 32 5
all 33
imp 34 5
= 2 21
imp 36 5
all 37
imp 38 5
imp 39 8
imp 35 40
all 41
imp 42 5
imp 30 43
imp 44 5
imp 45 5
imp 25 46
imp 47 5
= 2 26
imp 49 5
all 50
imp 51 5
imp 52 13
imp 35 53
all 54
imp 55 5
imp 8 56
imp 57 5
imp 58 5
imp 39 59
imp 60 5
imp 61 49
imp 48 62
all 63
all 64
* 3 1
* 9 0
= 66 67
imp 68 5
all 69
imp 70 5
imp 65 71
imp 71 65
imp 73 5
imp 72 74
imp 75 5
imp 19 76
all 77
all 78
all 79"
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
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
= 25 69
imp 711 89
all 712
imp 713 89
imp 264 714
all 715
all 716
imp 202 118
imp 429 718
all 719
all 720
= 48 5
imp 722 89
all 723
imp 724 89
imp 725 201
all 726
imp 249 114
imp 429 728
all 729
all 730
imp 309 201
+ 158 1
= 733 137
imp 734 89
imp 535 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 315 740
imp 741 89
imp 732 742
imp 743 89
imp 744 114
imp 548 745
all 746
all 747
all 748
all 749
= 733 17
imp 751 89
imp 535 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 315 757
imp 758 89
imp 732 759
imp 760 89
imp 761 426
imp 398 762
all 763
all 764
all 765
= 316 69
imp 767 89
all 768
imp 769 89
imp 398 770
all 771
all 772
all 773
imp 309 89
imp 706 429
imp 775 776
all 777
all 778
all 779
= 316 433
imp 781 89
all 782
imp 783 89
= 316 137
imp 785 89
all 786
imp 787 89
v n6
= 59 789
imp 790 89
all 791
imp 792 89
imp 507 372
imp 793 794
all 795
imp 796 89
imp 788 797
imp 798 89
imp 799 89
imp 784 800
imp 801 89
* 17 433
= 59 803
imp 804 89
all 805
imp 806 89
* 17 137
= 59 808
imp 809 89
all 810
imp 811 89
* 17 122
= 59 813
imp 814 89
all 815
imp 816 89
imp 812 817
imp 807 818
imp 802 819
all 820
all 821
all 822
all 823
all 824
= 0 0
imp 826 201
= 260 0
imp 828 89
all 829
imp 830 89
= 7 0
imp 832 89
all 833
imp 834 89
* 0 5
+ 836 1
= 837 17
imp 838 89
imp 835 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 831 844
imp 845 89
imp 827 846
imp 847 89
imp 848 201
all 849
all 850
= 70 137
imp 852 89
all 853
imp 854 89
= 70 122
imp 856 89
all 857
imp 858 89
imp 372 368
imp 507 860
all 861
imp 862 89
imp 859 863
imp 864 89
imp 865 89
imp 855 866
imp 867 89
= 295 594
imp 869 89
imp 294 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 340 875
imp 876 89
imp 554 877
imp 878 89
= 469 5
imp 880 89
all 881
imp 882 89
= 436 5
imp 884 89
all 885
imp 886 89
imp 883 429
imp 887 888
all 889
imp 890 89
imp 406 891
imp 892 89
imp 893 89
imp 883 894
imp 895 89
imp 879 896
imp 868 897
all 898
all 899
all 900
all 901
imp 114 429
all 903
all 904
= 1 51
imp 249 906
imp 368 907
all 908
= 55 17
imp 910 89
all 911
imp 912 89
= 59 51
imp 914 89
all 915
imp 916 89
imp 249 917
imp 368 918
all 919
imp 920 89
imp 97 921
imp 922 89
imp 923 89
imp 913 924
imp 925 89
imp 909 926
all 927
all 928
= 70 69
imp 930 89
all 931
imp 932 89
= 59 69
imp 934 89
all 935
imp 936 89
= 702 5
imp 938 89
all 939
imp 940 89
imp 429 941
imp 406 942
all 943
imp 944 89
imp 937 945
imp 946 89
imp 947 89
imp 933 948
imp 949 89
imp 909 950
all 951
all 952
imp 372 907
all 954
imp 368 906
imp 507 956
all 957
imp 955 958
imp 429 959
imp 494 960
all 961
all 962
all 963
all 964
= 70 433
imp 966 89
all 967
imp 968 89
imp 507 368
imp 793 970
all 971
imp 972 89
imp 855 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
imp 793 382
all 979
imp 980 89
imp 368 981
imp 982 89
imp 983 89
imp 507 984
imp 985 89
imp 986 369
imp 978 987
all 988
all 989
imp 770 990
imp 990 770
hyp
imp 677 89
all 994
imp 793 373
all 996
imp 997 89
imp 249 998
imp 999 89
imp 1000 89
imp 507 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
spec 695 17 993
spec 1006 5 1007
= 469 536
imp 1009 89
all 1010
imp 1011 89
imp 986 89
all 1013
v n7
= 59 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 373
all 1020
imp 1021 89
imp 249 1022
imp 1023 89
imp 1024 89
imp 793 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
spec 695 122 993
spec 1030 5 1031
= 436 594
imp 1033 89
all 1034
imp 1035 89
* 433 137
= 59 1037
imp 1038 89
all 1039
imp 1040 89
= 316 789
imp 1042 89
all 1043
imp 1044 89
imp 793 372
imp 1019 1046
all 1047
imp 1048 89
imp 784 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
imp 1019 508
all 1055
imp 1056 89
imp 372 1057
imp 1058 89
imp 1059 89
imp 793 1060
imp 1061 89
imp 1062 966
imp 1054 1063
= 70 1015
imp 1065 89
all 1066
imp 1067 89
= 70 789
imp 1069 89
all 1070
imp 1071 89
v n8
= 59 1073
imp 1074 89
all 1075
imp 1076 89
imp 1019 368
imp 1077 1078
all 1079
imp 1080 89
imp 1072 1081
imp 1082 89
imp 1083 89
imp 1068 1084
imp 1085 89
imp 793 249
imp 1077 1087
all 1088
imp 1089 89
imp 507 1090
imp 1091 89
imp 1092 89
imp 1019 1093
imp 1094 89
imp 1095 790
imp 1086 1096
all 1097
spec 1098 5 993
spec 1064 1 1099
mp 978 1100 993
mp 986 1101 993
* 813 1
= 1103 594
imp 1104 89
all 1105
imp 1106 89
= 82 813
imp 1108 89
all 1109
imp 1110 89
* 122 137
= 702 1112
imp 1113 89
all 1114
imp 1115 89
* 1112 1
= 1117 5
imp 1118 89
all 1119
imp 1120 89
imp 1121 941
imp 1116 1122
* 594 1
= 1124 17
imp 1125 89
all 1126
imp 1127 89
= 1124 5
imp 1129 89
all 1130
imp 1131 89
imp 429 1132
imp 1128 1133
all 1134
* 5 17
spec 700 59 993
spec 1135 1136 1137
spec 1123 536 1138
* 156 1
= 1140 467
imp 1141 89
all 1142
imp 1143 89
imp 429 1144
all 1145
spec 709 5 993
spec 1146 1 1147
spec 707 17 1148
mp 983 993 993
intro 1150
intro 1151
mp 985 993 1152
intro 1153
dne 1154
mp 368 993 993
intro 1156
intro 1157
mp 982 1155 1158
intro 1159
dne 1160
mp 368 1149 1161
mp 1111 1139 1162
mp 975 993 993
intro 1164
intro 1165
mp 977 993 1166
intro 1167
dne 1168
mp 855 993 993
intro 1170
intro 1171
mp 974 1169 1172
intro 1173
dne 1174
= 1117 1037
imp 1176 89
all 1177
imp 1178 89
spec 1177 1 993
* 1112 5
= 1181 1
* 70 122
* 158 137
* 1 137
= 1184 1185
refl 1183
law 1187
subst 1186 70 137 993 1188
* 1 813
= 1 1184
= 1184 1
* 1 17
* 1193 122
* 5 122
* 1195 1
* 5 316
= 1196 1197
spec 86 1 993
spec 85 17 1199
spec 1198 122 1200
* 1 122
= 316 1202
spec 66 17 993
spec 1203 1 1204
subst 1186 70 1193 1205 1188
subst 1192 1194 1190 1201 1206
subst 1191 1183 1190 1207 1188
* 17 1202
* 5 137
* 122 1210
= 1211 1
* 158 1
* 122 59
= 1213 1214
* 467 1
* 137 59
= 1216 1217
all 1218
spec 86 17 993
spec 1219 1 1220
spec 1215 122 1221
subst 1191 1183 1209 1222 1188
subst 1212 1183 1194 1206 1223
subst 1212 1194 1190 1201 1224
* 17 316
* 122 467
= 1227 316
= 469 1185
spec 66 122 993
spec 1229 1 1230
refl 1226
law 1232
subst 1228 316 1202 1231 1233
* 122 469
= 1117 1235
spec 1219 122 1220
spec 1236 1 1237
subst 1182 1226 1209 1234 1238
subst 1182 1209 1190 1225 1239
subst 1182 1190 1183 1208 1240
subst 1182 1183 594 1189 1241
mp 1104 1180 1242
intro 1243
mp 1179 993 1244
intro 1245
gen 1246
mp 854 1175 1247
intro 1248
dne 1249
mp 1107 1163 1250
subst 1041 59 137 1102 1251
mp 1036 993 1252
intro 1253
gen 1254
mp 1014 1032 1255
intro 1256
dne 1257
mp 1012 993 1258
intro 1259
gen 1260
mp 995 1008 1261
intro 1262
dne 1263
intro 1264
mp 992 993 1265
= 436 69
imp 1267 89
all 1268
imp 1269 89
= 82 433
imp 1271 89
all 1272
imp 1273 89
= 59 536
imp 1275 89
all 1276
imp 1277 89
= 69 1
imp 1278 1279
imp 941 1280
spec 730 59 993
spec 1281 137 1282
= 316 158
imp 1284 89
all 1285
imp 1286 89
= 59 158
imp 1288 89
all 1289
imp 1290 89
= 1140 5
imp 1292 89
all 1293
imp 1294 89
imp 429 1295
imp 883 1296
all 1297
imp 1298 89
imp 1291 1299
imp 1300 89
imp 1301 89
imp 1287 1302
imp 1303 89
imp 955 1304
spec 952 5 993
spec 1305 1 1306
imp 372 906
imp 507 1308
all 1309
imp 793 907
all 1311
imp 372 956
all 1313
imp 1312 1314
imp 429 1315
imp 784 1316
= 469 789
imp 1318 89
all 1319
imp 1320 89
imp 1019 907
all 1322
imp 1323 958
imp 429 1324
imp 1321 1325
all 1326
= 436 122
imp 1328 89
all 1329
imp 1330 89
imp 793 956
all 1332
imp 955 1333
imp 429 1334
imp 1331 1335
all 1336
all 1337
spec 964 5 993
spec 1338 122 1339
spec 1327 1 1340
spec 1317 17 1341
mp 855 1342 1175
mp 368 1343 1161
mp 1310 1344 993
mp 909 1307 1345
mp 947 993 993
intro 1347
intro 1348
mp 949 1346 1349
intro 1350
dne 1351
mp 944 993 993
intro 1353
intro 1354
mp 946 1352 1355
intro 1356
dne 1357
spec 943 137 1358
mp 969 993 993
intro 1360
intro 1361
mp 977 993 1362
intro 1363
dne 1364
mp 969 1359 1365
mp 507 993 993
intro 1367
intro 1368
mp 985 993 1369
intro 1370
dne 1371
mp 507 1366 1372
mp 1274 1283 1373
= 436 813
imp 1375 89
all 1376
imp 1377 89
= 436 803
imp 1379 89
all 1380
imp 1381 89
imp 1019 970
all 1383
imp 1384 89
imp 855 1385
imp 1386 89
imp 1387 89
imp 1072 1388
imp 1389 89
* 122 789
= 59 1391
imp 1392 89
all 1393
imp 1394 89
= 59 1112
imp 1396 89
all 1397
imp 1398 89
imp 1399 1278
imp 1395 1400
imp 1390 1401
= 316 1015
imp 1403 89
all 1404
imp 1405 89
imp 1077 1046
all 1407
imp 1408 89
imp 784 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
* 17 1015
= 59 1415
imp 1416 89
all 1417
imp 1418 89
imp 807 817
imp 1419 1420
imp 1414 1421
all 1422
= 316 1073
imp 1424 89
all 1425
imp 1426 89
v n9
= 59 1428
imp 1429 89
all 1430
imp 1431 89
imp 1019 372
imp 1432 1433
all 1434
imp 1435 89
imp 1045 1436
imp 1437 89
imp 1438 89
imp 1427 1439
imp 1440 89
* 17 1073
= 59 1442
imp 1443 89
all 1444
imp 1445 89
* 17 789
= 59 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 817
imp 1446 1452
imp 1441 1453
all 1454
all 1455
= 316 1428
imp 1457 89
all 1458
imp 1459 89
v n10
= 59 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 794
all 1466
imp 1467 89
imp 788 1468
imp 1469 89
imp 1470 89
imp 1460 1471
imp 1472 89
* 17 1428
= 59 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 818
imp 1473 1479
all 1480
all 1481
all 1482
spec 824 137 993
spec 1483 17 1484
spec 1456 1 1485
spec 1423 5 1486
spec 1402 137 1487
mp 986 1488 993
= 467 1210
spec 1380 5 993
* 1 433
= 436 1492
spec 66 137 993
spec 1493 5 1494
mp 1490 1491 1495
intro 1496
mp 1382 1489 1497
* 789 1
= 1499 5
imp 1500 89
all 1501
imp 1502 89
spec 1203 5 1204
= 436 1112
imp 1505 89
all 1506
imp 1507 89
* 122 433
= 436 1509
imp 1510 89
all 1511
imp 1512 89
* 137 789
= 59 1514
imp 1515 89
all 1516
imp 1517 89
* 137 433
= 59 1519
imp 1520 89
all 1521
imp 1522 89
= 59 594
imp 1524 89
all 1525
imp 1526 89
imp 1523 1527
imp 1518 1528
imp 1054 1529
= 469 1015
imp 1531 89
all 1532
imp 1533 89
imp 1019 507
imp 1077 1535
all 1536
imp 1537 89
imp 1321 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1451 812
imp 1419 1544
imp 1543 1545
all 1546
imp 1077 372
imp 1432 1548
all 1549
imp 1550 89
imp 1406 1551
imp 1552 89
imp 1553 89
imp 1427 1554
imp 1555 89
imp 1419 817
imp 1446 1557
imp 1556 1558
all 1559
all 1560
spec 1483 122 1484
spec 1561 5 1562
spec 1547 17 1563
spec 1530 137 1564
mp 978 1565 993
= 156 808
spec 1511 17 993
spec 1493 17 1494
mp 1567 1568 1569
intro 1570
mp 1513 1566 1571
spec 1229 17 1230
subst 1503 536 813 1573 993
mp 1508 1572 1574
subst 1503 69 1136 1504 1575
mp 1378 1498 1576
mp 1270 1374 1577
intro 1578
intro 1579
gen 1580
gen 1581
intro 1582
mp 991 1266 1583
intro 1584
intro 1585
gen 1586
gen 1587
gen 1588
intro 1589
spec 957 1 993
= 436 137
imp 1592 89
all 1593
imp 1594 89
imp 1503 429
imp 1072 1596
spec 700 1 993
spec 699 137 1598
spec 1597 122 1599
mp 507 1600 993
mp 1595 1601 993
mp 372 1591 1602
imp 855 888
spec 699 17 1598
spec 1604 5 1605
mp 368 1606 993
mp 398 1607 993
mp 249 1603 1608
intro 1609
intro 1610
gen 1611
intro 1612
intro 1613
intro 1614
gen 1615
gen 1616
gen 1617
gen 1618
mp 965 1590 1619
intro 1620
= 51 0
imp 1622 99
= 260 51
imp 1624 89
all 1625
imp 1626 89
= 7 51
imp 1628 89
all 1629
imp 1630 89
* 51 69
+ 1632 1
= 1633 69
imp 1634 89
imp 1631 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1627 1640
imp 1641 89
imp 1623 1642
imp 1643 89
= 55 122
imp 1645 89
all 1646
imp 1647 89
imp 368 917
imp 372 1649
all 1650
imp 1651 89
imp 913 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1622 201
* 51 5
+ 1659 1
= 1660 536
imp 1661 89
imp 1631 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1627 1667
imp 1668 89
imp 1658 1669
imp 1670 89
imp 406 429
imp 883 1672
all 1673
imp 1674 89
imp 429 1675
imp 1676 89
imp 1677 89
imp 406 1678
imp 1679 89
imp 1671 1680
imp 1657 1681
imp 793 860
all 1683
imp 1684 89
imp 859 1685
imp 1686 89
imp 1687 89
imp 969 1688
imp 1689 89
* 433 122
= 295 1691
imp 1692 89
imp 294 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 340 1698
imp 1699 89
imp 554 1700
imp 1701 89
imp 1503 888
all 1703
imp 1704 89
imp 406 1705
imp 1706 89
imp 1707 89
imp 887 1708
imp 1709 89
imp 1702 1710
imp 1690 1711
all 1712
all 1713
spec 901 5 993
spec 1714 1 1715
spec 899 51 1716
spec 1682 59 1717
imp 372 918
all 1719
imp 1720 89
imp 97 1721
imp 1722 89
imp 1723 89
imp 1648 1724
imp 1725 89
imp 955 1726
spec 928 5 993
spec 1727 1 1728
mp 909 1729 993
mp 926 1718 1730
* 51 59
+ 1732 0
= 1733 59
imp 1734 89
imp 1627 1735
imp 1736 89
= 69 0
imp 1622 1738
* 51 536
+ 1740 1
= 1741 536
imp 1742 89
imp 1631 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1627 1748
imp 1749 89
imp 1739 1750
imp 1751 89
imp 1637 1752
imp 1622 334
* 51 17
+ 1755 1
= 1756 594
imp 1757 89
imp 1631 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1627 1763
imp 1764 89
imp 1754 1765
imp 1766 89
imp 1664 1767
all 1768
= 537 1037
imp 1770 89
imp 535 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 315 1776
imp 1777 89
imp 531 1778
imp 1779 89
imp 872 1780
all 1781
all 1782
spec 552 59 993
spec 1783 51 1784
spec 1769 59 1785
spec 1753 0 1786
spec 270 0 993
mp 1627 993 1788
+ 1632 0
= 1790 1
= 1 69
= 70 1193
spec 66 5 993
spec 1793 1 1794
refl 59
law 1796
subst 1792 59 64 1795 1797
+ 64 0
add0 64
law 1800
+ 1 0
= 1790 1802
= 1632 1
* 51 64
spec 56 64 993
= 1632 55
refl 1732
law 1808
subst 1807 59 64 1795 1809
subst 1804 1805 64 1806 1810
refl 1733
law 1812
subst 1803 1732 64 1811 1813
subst 1791 1799 64 1801 1814
subst 1791 64 59 1798 1815
mp 1734 1789 1816
intro 1817
mp 1737 1787 1818
mp 1644 1731 1819
intro 1820
gen 1821
gen 1822
mp 953 1621 1823
intro 1824
spec 97 5 993
mp 913 993 1826
spec 97 1 993
mp 97 993 1828
spec 904 1 993
spec 903 51 1830
spec 1313 1 993
mp 368 1832 993
mp 249 1833 993
mp 906 1831 1834
intro 1835
intro 1836
gen 1837
mp 920 1829 1838
intro 1839
mp 923 1827 1840
intro 1841
intro 1842
gen 1843
gen 1844
mp 929 1825 1845
intro 1846
spec 92 5 993
subst 406 5 1 993 1848
intro 1849
gen 1850
gen 1851
mp 905 1847 1852
intro 1853
imp 334 89
mp 865 993 993
intro 1856
intro 1857
mp 867 993 1858
intro 1859
dne 1860
mp 859 993 993
intro 1862
intro 1863
mp 864 1861 1864
intro 1865
dne 1866
= 436 17
imp 1868 89
all 1869
imp 1870 89
spec 1869 1 993
= 122 203
imp 1873 89
all 1874
spec 208 17 993
mp 775 1876 993
= 434 17
* 434 203
= 1879 230
* 789 17
* 1881 203
* 122 203
= 1882 1883
= 1881 122
imp 1884 1885
* 1015 122
* 1887 203
= 1888 231
= 1887 5
imp 1889 1890
all 1891
spec 239 434 993
spec 1892 17 1893
spec 1886 1 1894
* 1881 1
= 1896 316
* 1881 137
= 1898 1
* 433 158
* 789 156
= 1901 1
* 789 433
= 1903 1
= 1 594
imp 647 309
+ 594 1
= 1907 1903
imp 1908 89
imp 603 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 653 1914
imp 1915 89
imp 1906 1916
imp 1917 89
= 469 1903
imp 1919 89
all 1920
imp 1921 89
* 1015 789
= 436 1923
imp 1924 89
all 1925
imp 1926 89
= 137 0
imp 1928 201
= 260 433
imp 1930 89
all 1931
imp 1932 89
= 7 789
imp 1934 89
all 1935
imp 1936 89
+ 434 1
= 1938 1923
imp 1939 89
imp 1937 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1933 1945
imp 1946 89
imp 1929 1947
imp 1948 89
imp 1949 1919
imp 1927 1950
= 1499 17
imp 1952 89
all 1953
imp 1954 89
= 433 0
imp 1956 201
= 260 789
imp 1958 89
all 1959
imp 1960 89
= 7 1015
imp 1962 89
all 1963
imp 1964 89
* 789 5
+ 1966 1
= 1967 17
imp 1968 89
imp 1965 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1961 1974
imp 1975 89
imp 1957 1976
imp 1977 89
imp 1978 884
imp 1955 1979
all 1980
spec 765 122 993
spec 1981 1037 1982
spec 1951 17 1983
= 436 1015
imp 1985 89
all 1986
imp 1987 89
* 1015 5
= 436 1989
imp 1990 89
all 1991
imp 1992 89
imp 1988 1993
= 1499 69
imp 1995 89
all 1996
imp 1997 89
imp 1955 1998
all 1999
spec 773 122 993
spec 2000 433 2001
spec 1994 137 2002
= 469 433
imp 2004 89
all 2005
imp 2006 89
imp 793 507
imp 1019 2008
all 2009
imp 2010 89
imp 2007 2011
imp 2012 89
imp 2013 89
imp 1321 2014
mp 1321 993 993
intro 2016
intro 2017
mp 2015 993 2018
intro 2019
dne 2020
mp 1321 2003 2021
mp 1922 1984 2022
mp 1918 2023 993
refl 536
law 2025
subst 1905 536 1037 2024 2026
subst 1904 536 813 1573 2027
= 1901 1499
refl 1900
law 2030
subst 2029 158 137 993 2031
subst 1902 1037 813 2028 2032
* 5 1509
= 1 1901
* 433 1195
* 789 808
= 2037 1
* 5 1691
* 789 137
* 17 2040
= 2041 70
* 1 789
= 1499 2043
spec 66 433 993
spec 2044 122 2045
refl 2039
law 2047
subst 2042 1691 1509 2046 2048
* 5 433
* 2050 122
* 1447 1
* 17 1499
= 2052 2053
all 1215
spec 86 5 993
spec 2055 433 2056
spec 2054 122 2057
* 434 122
= 1898 1185
spec 2044 5 2045
refl 2059
law 2062
subst 2060 434 2050 2061 2063
= 1 1898
* 789 70
= 1896 2066
* 1989 1
* 1015 59
= 2068 2069
all 2070
spec 86 433 993
spec 2071 5 2072
spec 2067 122 2073
subst 2065 2059 2036 2074 2063
subst 2038 2059 2051 2064 2075
subst 2038 2051 2039 2058 2076
subst 2038 2039 2034 2049 2077
spec 1229 5 1230
subst 2029 158 1195 2079 2031
subst 1902 2036 2034 2078 2080
subst 2035 1900 2034 2081 2031
* 1447 137
= 2083 1
subst 2084 2039 2034 2049 2058
subst 1899 2051 2034 2085 2064
subst 1899 2034 1900 2082 2086
subst 1899 1900 813 2033 2087
subst 1897 122 203 993 2088
mp 1880 1895 2089
mp 1878 993 2090
intro 2091
gen 2092
mp 1875 1877 2093
intro 2094
dne 2095
mp 880 1872 2096
intro 2097
mp 1871 993 2098
intro 2099
gen 2100
mp 858 1867 2101
intro 2102
dne 2103
mp 883 993 2104
mp 867 993 1172
intro 2106
dne 2107
= 469 17
imp 2109 89
all 2110
imp 2111 89
spec 2110 1 993
= 467 17
* 467 203
= 2115 230
* 433 17
* 2117 203
= 2118 1883
= 2117 122
imp 2119 2120
* 789 122
* 2122 203
= 2123 231
= 2122 5
imp 2124 2125
all 2126
spec 239 467 993
spec 2127 17 2128
spec 2121 1 2129
* 2117 1
= 2131 316
* 2117 137
= 2133 1
* 156 433
= 2135 1
= 2135 1492
refl 1184
law 2138
subst 2137 158 433 993 2139
subst 2136 1037 813 2028 2140
* 5 1112
= 1 2135
* 1195 137
* 808 1
* 17 469
= 2145 2146
spec 2055 122 2056
spec 2147 137 2148
subst 2137 158 1195 2079 2139
subst 2136 2144 2142 2149 2150
subst 2143 1184 2142 2151 2139
* 1210 122
* 803 137
= 2154 1
* 5 594
* 17 1037
= 2157 70
spec 1493 122 1494
refl 2156
law 2160
subst 2158 594 1112 2159 2161
* 803 1
* 17 436
= 2163 2164
spec 2055 137 2056
spec 2165 122 2166
subst 2155 2156 2142 2162 2167
= 2133 1185
* 467 122
refl 2170
law 2171
subst 2169 467 1210 1495 2172
subst 2134 2153 2142 2168 2173
subst 2134 2142 1184 2152 2174
subst 2134 1184 813 2141 2175
subst 2132 122 203 993 2176
mp 2116 2130 2177
mp 2114 993 2178
intro 2179
gen 2180
mp 1875 1877 2181
intro 2182
dne 2183
mp 403 2113 2184
intro 2185
mp 2112 993 2186
intro 2187
gen 2188
mp 854 2108 2189
intro 2190
dne 2191
mp 406 993 2192
= 436 1210
imp 2194 89
all 2195
= 436 2050
imp 2197 89
all 2198
imp 2199 89
* 5 789
= 436 2201
imp 2202 89
all 2203
imp 2204 89
imp 2015 89
= 436 789
imp 2207 89
all 2208
imp 2209 89
imp 1019 793
imp 1077 2211
all 2212
imp 2213 89
imp 2210 2214
imp 2215 89
imp 2216 89
imp 1988 2217
imp 2218 89
imp 1451 807
imp 1419 2220
imp 2219 2221
= 1499 1073
imp 2223 89
all 2224
imp 2225 89
= 1499 1015
imp 2227 89
all 2228
imp 2229 89
imp 1077 1019
imp 1432 2231
all 2232
imp 2233 89
imp 2230 2234
imp 2235 89
imp 2236 89
imp 2226 2237
imp 2238 89
imp 1419 1451
imp 1446 2240
imp 2239 2241
all 2242
imp 1432 372
imp 1465 2244
all 2245
imp 2246 89
imp 1427 2247
imp 2248 89
imp 2249 89
imp 1460 2250
imp 2251 89
imp 1446 817
imp 1478 2253
imp 2252 2254
all 2255
all 2256
= 316 1461
imp 2258 89
all 2259
imp 2260 89
v n11
= 59 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 794
all 2267
imp 2268 89
imp 788 2269
imp 2270 89
imp 2271 89
imp 2261 2272
imp 2273 89
* 17 1461
= 59 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 818
imp 2274 2280
all 2281
all 2282
all 2283
spec 824 433 993
spec 2284 137 2285
spec 2257 122 2286
spec 2243 1 2287
spec 2222 137 2288
mp 2206 2289 993
spec 2044 1 2045
= 1 1966
refl 436
law 2293
subst 2292 436 5 993 2294
subst 610 436 1492 2291 2295
subst 1503 5 1492 2296 993
mp 2205 2290 2297
spec 2198 1 993
spec 1493 1 1494
mp 1229 2299 2300
intro 2301
mp 2200 2298 2302
spec 492 1 993
= 433 203
imp 2305 89
all 2306
imp 1928 89
spec 208 137 993
mp 2308 2309 993
= 467 122
= 2115 1883
* 137 203
= 2118 2313
= 2117 137
imp 2314 2315
spec 2127 122 2128
spec 2316 1 2317
= 2131 469
* 2117 789
= 2320 1
* 1037 5
* 1903 17
= 2323 1
* 1923 5
* 1073 1015
* 2326 17
= 2327 1
* 1015 1966
* 1015 17
* 1073 2330
= 2331 1
* 1015 803
* 1073 1391
= 2334 1
* 2330 433
* 1073 122
* 2337 789
= 2338 2043
refl 2336
law 2340
subst 2339 2330 122 993 2341
* 433 1015
* 17 2343
= 1 2338
= 2338 1
* 1415 433
* 122 1073
* 2348 789
= 2349 1
* 1015 433
* 17 2351
* 1073 789
* 122 2353
= 2354 316
* 1073 1
* 1 1073
= 2356 2357
spec 66 1015 993
spec 2358 433 2359
refl 2352
law 2361
subst 2355 2351 2343 2360 2362
* 2348 1
* 122 2356
= 2364 2365
spec 1219 1015 1220
spec 2366 433 2367
subst 2350 2352 2344 2363 2368
spec 2358 17 2359
subst 2339 2330 1415 2370 2341
subst 2346 2347 2344 2369 2371
subst 2345 2336 2344 2372 2341
* 2337 1
* 1073 316
= 2374 2375
* 1428 5
* 2377 1
* 1428 59
= 2378 2379
all 2380
spec 86 1015 993
spec 2381 17 2382
spec 2376 433 2383
subst 2345 2336 2333 2384 2341
subst 2335 2336 2347 2371 2385
subst 2335 2347 2352 2368 2386
subst 2335 2352 2344 2363 2387
subst 2335 2344 2336 2373 2388
subst 2335 2336 1509 2342 2389
= 2331 2356
refl 2329
law 2392
subst 2391 1966 803 993 2393
subst 2332 2333 1509 2390 2394
* 789 1015
* 5 2396
= 1 2331
* 1015 2201
* 1073 1415
= 2400 1
* 5 1923
* 17 2326
= 2403 70
spec 2358 789 2359
refl 2402
law 2406
subst 2404 1923 2396 2405 2407
* 5 1015
* 2409 789
* 1442 1
* 17 2356
= 2411 2412
spec 2055 1015 2056
spec 2413 789 2414
* 1989 789
* 1073 17
* 2417 1015
* 1 1015
= 2418 2419
spec 2358 5 2359
refl 2416
law 2422
subst 2420 1989 2409 2421 2423
= 1 2418
* 2417 1
* 1073 70
= 2426 2427
spec 2381 5 2382
spec 2428 789 2429
subst 2425 2416 2399 2430 2423
subst 2401 2416 2410 2424 2431
subst 2401 2410 2402 2415 2432
subst 2401 2402 2397 2408 2433
* 1015 1
= 2435 2419
spec 66 789 993
spec 2436 5 2437
subst 2391 1966 2201 2438 2393
subst 2332 2399 2397 2434 2439
subst 2398 2329 2397 2440 2393
* 2396 5
* 1015 1073
* 2443 17
= 2444 1
* 789 2409
* 1015 1442
= 2447 1
* 2201 1015
* 1415 1
* 17 2435
= 2450 2451
spec 2055 789 2056
spec 2452 1015 2453
* 1966 1015
* 2330 1073
= 2456 2357
refl 2455
law 2458
subst 2457 1966 2201 2438 2459
= 1 2456
* 2330 1
* 1015 70
= 2462 2463
* 1073 5
* 2465 1
* 1073 59
= 2466 2467
all 2468
spec 86 789 993
spec 2469 5 2470
spec 2464 1015 2471
subst 2461 2455 2446 2472 2459
subst 2448 2455 2449 2460 2473
subst 2448 2449 2397 2454 2474
* 789 1989
* 1015 2417
= 2477 2435
refl 2476
law 2479
subst 2478 1989 2409 2421 2480
* 2443 1
* 1015 2356
= 2482 2483
spec 2469 1015 2470
spec 2484 5 2485
subst 2445 2476 2446 2481 2486
subst 2445 2446 2397 2475 2487
= 2327 1193
refl 2325
law 2490
subst 2489 1923 2396 2405 2491
subst 2328 2442 2397 2488 2492
subst 2328 2397 2329 2441 2493
subst 2328 2329 1509 2395 2494
= 2323 1193
imp 1956 1928
+ 1903 1
= 2498 2326
imp 2499 89
imp 1965 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 1961 2505
imp 2506 89
imp 2497 2507
imp 2508 89
= 1499 2326
imp 2510 89
all 2511
imp 2512 89
* 1428 1073
= 2435 2514
imp 2515 89
all 2516
imp 2517 89
= 789 0
imp 2519 201
= 260 1015
imp 2521 89
all 2522
imp 2523 89
= 7 1073
imp 2525 89
all 2526
imp 2527 89
+ 1989 1
= 2529 2514
imp 2530 89
imp 2528 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2524 2536
imp 2537 89
imp 2520 2538
imp 2539 89
imp 2540 2510
imp 2518 2541
= 2356 17
imp 2543 89
all 2544
imp 2545 89
= 1015 0
imp 2547 201
= 260 1073
imp 2549 89
all 2550
imp 2551 89
= 7 1428
imp 2553 89
all 2554
imp 2555 89
+ 2465 1
= 2557 17
imp 2558 89
imp 2556 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2552 2564
imp 2565 89
imp 2548 2566
imp 2567 89
= 2435 5
imp 2568 2569
imp 2546 2570
all 2571
spec 765 433 993
spec 2572 1923 2573
spec 2542 137 2574
= 2435 1428
imp 2576 89
all 2577
imp 2578 89
= 2435 2377
imp 2580 89
all 2581
imp 2582 89
imp 2579 2583
= 2356 69
imp 2585 89
all 2586
imp 2587 89
imp 2546 2588
all 2589
spec 773 433 993
spec 2590 1015 2591
spec 2584 789 2592
mp 2226 993 993
intro 2594
intro 2595
mp 2238 993 2596
intro 2597
dne 2598
mp 2226 2593 2599
mp 2513 2575 2600
mp 2509 2601 993
refl 2322
law 2603
subst 2496 1037 1923 2602 2604
subst 2324 2325 1509 2495 2605
* 5 1519
= 1 2323
* 1519 5
* 433 789
* 2610 17
= 2611 1
* 137 2050
* 433 1447
= 2614 1
* 1210 433
spec 2165 433 2166
* 467 433
= 2320 2043
refl 2618
law 2620
subst 2619 467 1210 1495 2621
= 1 2320
* 433 70
= 2131 2624
* 1966 1
* 789 59
= 2626 2627
all 2628
spec 86 137 993
spec 2629 5 2630
spec 2625 433 2631
subst 2623 2618 2613 2632 2621
subst 2615 2618 2616 2622 2633
subst 2615 2616 2607 2617 2634
* 137 434
* 433 1881
= 2637 436
refl 2636
law 2639
subst 2638 434 2050 2061 2640
* 2610 1
* 433 1499
= 2642 2643
spec 2629 433 2630
spec 2644 5 2645
subst 2612 2636 2613 2641 2646
subst 2612 2613 2607 2635 2647
spec 2044 137 2045
subst 2496 1037 1519 2649 2604
subst 2324 2609 2607 2648 2650
subst 2608 2322 2607 2651 2604
subst 2321 2616 2607 2617 2622
subst 2321 2607 2322 2652 2653
subst 2321 2322 1509 2606 2654
subst 2319 433 203 993 2655
mp 2312 2318 2656
mp 2311 993 2657
intro 2658
gen 2659
mp 2307 2310 2660
intro 2661
dne 2662
mp 395 2304 2663
intro 2664
mp 494 993 2665
intro 2666
gen 2667
mp 2196 2303 2668
intro 2669
dne 2670
mp 398 993 2671
intro 2672
gen 2673
mp 886 993 2674
intro 2675
dne 2676
intro 2677
intro 2678
gen 2679
mp 890 2193 2680
intro 2681
mp 893 2105 2682
intro 2683
mp 896 993 2684
intro 2685
imp 887 429
imp 1503 2687
all 2688
imp 2689 89
imp 883 2690
imp 2691 89
imp 2692 89
imp 887 2693
imp 2694 89
= 1 5
= 837 594
imp 2697 89
imp 835 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 831 2703
imp 2704 89
imp 827 2705
imp 2706 89
= 837 1037
imp 2708 89
imp 835 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 831 2714
imp 2715 89
imp 827 2716
imp 2717 89
imp 2718 201
spec 850 536 993
spec 2719 1 2720
imp 201 334
+ 1136 1
= 2723 1037
imp 2724 89
imp 344 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 264 2730
imp 2731 89
imp 2722 2732
imp 2733 89
subst 2734 5 0 993 993
mp 2707 2721 2735
refl 1
law 2737
subst 2696 1 0 2736 2738
= 316 0
imp 2740 89
all 2741
imp 2742 89
imp 883 725
imp 887 2744
all 2745
imp 2746 89
imp 2743 2747
imp 2748 89
= 469 0
imp 2750 89
all 2751
imp 2752 89
spec 102 122 993
mp 2753 993 2754
spec 102 17 993
mp 2743 993 2756
imp 1503 883
imp 1321 2758
imp 429 887
imp 1871 2760
all 2761
spec 700 17 993
spec 2762 137 2763
spec 2759 1 2764
mp 784 993 993
intro 2766
intro 2767
mp 801 993 2768
intro 2769
dne 2770
mp 784 2765 2771
mp 887 2772 993
subst 249 17 0 993 2773
intro 2774
intro 2775
gen 2776
mp 2746 2757 2777
intro 2778
mp 2749 2755 2779
intro 2780
subst 2695 0 1 2739 2781
mp 896 993 2782
intro 2783
mp 1855 2686 2784
intro 2785
dne 2786
intro 2787
intro 2788
gen 2789
gen 2790
gen 2791
gen 2792
mp 902 1854 2793
intro 2794
mp 827 993 993
intro 2796
intro 2797
mp 847 993 2798
intro 2799
dne 2800
refl 0
law 2802
mp 826 2801 2803
intro 2804
gen 2805
gen 2806
mp 851 2795 2807
intro 2808
= 59 1509
imp 2810 89
all 2811
imp 2812 89
* 137 1015
= 59 2814
imp 2815 89
all 2816
imp 2817 89
imp 1518 249
imp 2818 2819
all 2820
imp 2821 89
imp 2813 2822
imp 2823 89
imp 2824 89
imp 1395 2825
imp 2826 89
imp 2827 89
all 2828
* 433 1073
= 59 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 373
all 2835
imp 2836 89
imp 249 2837
imp 2838 89
imp 2839 89
imp 2818 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
spec 695 1210 993
spec 2845 1195 2846
= 70 1112
imp 2848 89
all 2849
imp 2850 89
= 316 1509
imp 2852 89
all 2853
imp 2854 89
= 316 1391
imp 2856 89
all 2857
imp 2858 89
mp 2824 993 993
intro 2860
intro 2861
mp 2826 993 2862
intro 2863
dne 2864
mp 2821 993 993
intro 2866
intro 2867
mp 2823 2865 2868
intro 2869
dne 2870
spec 2820 17 2871
= 803 803
spec 2857 433 993
refl 803
law 2875
mp 2873 2874 2876
intro 2877
mp 2859 2872 2878
= 808 808
spec 2853 137 993
refl 808
law 2882
mp 2880 2881 2883
intro 2884
mp 2855 2879 2885
= 316 1519
imp 2887 89
all 2888
imp 2889 89
= 70 1519
imp 2891 89
all 2892
imp 2893 89
imp 406 883
imp 494 2895
spec 2762 5 2763
spec 2896 1112 2897
= 316 1514
imp 2899 89
all 2900
imp 2901 89
= 316 2814
imp 2903 89
all 2904
imp 2905 89
= 59 2343
imp 2907 89
all 2908
imp 2909 89
imp 2910 368
imp 2834 2911
= 70 1514
imp 2913 89
all 2914
imp 2915 89
all 2912
imp 2917 89
imp 2916 2918
= 70 2814
imp 2920 89
all 2921
imp 2922 89
imp 2919 89
imp 2924 89
imp 2923 2925
mp 2924 993 993
intro 2927
intro 2928
mp 2926 993 2929
intro 2930
dne 2931
mp 2917 993 993
intro 2933
intro 2934
mp 2919 2932 2935
intro 2936
dne 2937
spec 2912 17 2938
mp 2906 2939 993
mp 2902 2940 993
mp 398 2898 2941
= 59 2610
imp 2943 89
all 2944
imp 2945 89
= 2131 434
imp 2947 89
all 2948
imp 2949 89
imp 429 2950
= 1896 1966
imp 2952 89
all 2953
imp 2954 89
imp 429 2955
all 2956
spec 709 122 993
spec 2957 1 2958
spec 2951 137 2959
mp 2216 993 993
intro 2961
intro 2962
mp 2218 993 2963
intro 2964
dne 2965
mp 2213 993 993
intro 2967
intro 2968
mp 2215 2966 2969
intro 2970
dne 2971
spec 2212 1 2972
= 1216 2814
imp 2974 89
all 2975
imp 2976 89
imp 647 89
imp 2950 429
imp 2308 2979
imp 1956 89
imp 2955 429
imp 2981 2982
all 2983
spec 779 122 993
spec 2984 1 2985
spec 2980 789 2986
mp 2978 2987 993
= 1 467
refl 316
law 2990
subst 2989 316 5 993 2991
mp 2923 993 993
intro 2993
intro 2994
mp 2926 993 2995
intro 2996
dne 2997
subst 2834 5 316 2992 2998
mp 2977 2988 2999
mp 1019 2973 3000
= 1216 1514
imp 3002 89
all 3003
imp 3004 89
spec 2980 433 2986
mp 2978 3006 993
mp 2916 993 993
intro 3008
intro 3009
mp 2919 2932 3010
intro 3011
dne 3012
subst 2910 5 316 2992 3013
mp 3005 3007 3014
mp 793 3001 3015
mp 507 2960 3016
subst 2946 316 5 993 3017
mp 2894 2942 3018
mp 2890 993 3019
intro 3020
gen 3021
mp 405 2886 3022
intro 3023
dne 3024
mp 2851 993 3025
intro 3026
gen 3027
mp 2829 2847 3028
intro 3029
dne 3030
mp 817 993 3031
intro 3032
= 1 813
= 1202 0
refl 5
law 3036
subst 335 5 0 993 3037
spec 49 17 993
subst 3035 0 5 3038 3039
refl 1136
law 3041
subst 3034 1136 0 3040 3042
spec 102 1 993
subst 429 0 1136 3043 3044
mp 817 993 3045
intro 3046
mp 1855 3033 3047
intro 3048
dne 3049
intro 3050
intro 3051
intro 3052
gen 3053
gen 3054
gen 3055
gen 3056
gen 3057
mp 825 2809 3058
intro 3059
spec 396 1 993
= 137 203
imp 3062 89
all 3063
spec 208 122 993
mp 2978 3065 993
= 158 17
* 158 203
= 3068 230
* 156 203
= 3070 1883
= 156 122
imp 3071 3072
* 1691 203
= 3074 231
= 1691 5
imp 3075 3076
all 3077
spec 239 158 993
spec 3078 17 3079
spec 3073 1 3080
= 1140 316
* 594 5
* 1037 17
= 3084 1
subst 3085 156 808 1569 993
= 1 3084
* 1519 17
= 3088 1
* 137 803
= 3090 1
* 137 70
= 1140 3092
* 434 1
* 433 59
= 3094 3095
all 3096
spec 86 122 993
spec 3097 5 3098
spec 3093 137 3099
subst 2143 1184 1211 3100 2139
subst 3091 1184 2144 2150 3101
subst 3091 2144 2142 2149 3102
* 137 2117
= 3104 469
refl 1227
law 3106
subst 3105 467 1210 1495 3107
* 1519 1
* 137 436
= 3109 3110
spec 3097 137 3098
spec 3111 5 3112
subst 3089 1227 1211 3108 3113
subst 3089 1211 2142 3103 3114
= 3084 1193
refl 3083
law 3117
subst 3116 594 1112 2159 3118
subst 3085 1181 2142 3115 3119
subst 3087 3083 2142 3120 3118
subst 2136 2142 3083 3121 2151
subst 2136 3083 808 3086 3122
subst 3082 137 203 993 3123
mp 3069 3081 3124
mp 3067 993 3125
intro 3126
gen 3127
mp 3064 3066 3128
intro 3129
dne 3130
mp 426 3061 3131
intro 3132
mp 398 993 3133
intro 3134
gen 3135
mp 705 993 3136
intro 3137
dne 3138
intro 3139
intro 3140
gen 3141
gen 3142
gen 3143
mp 780 3060 3144
intro 3145
* 122 64
= 3147 69
spec 1010 64 993
* 137 1136
= 3150 1
* 316 5
* 467 17
= 3153 1193
refl 3152
law 3155
subst 3154 316 17 993 3156
= 1 3153
spec 3097 1 3098
spec 1218 5 3159
subst 3158 3152 3147 3160 3156
subst 3151 3152 69 3157 3161
mp 3148 3149 3162
intro 3163
mp 1012 993 3164
intro 3165
gen 3166
mp 397 993 3167
intro 3168
dne 3169
intro 3170
gen 3171
gen 3172
gen 3173
mp 774 3146 3174
intro 3175
= 156 1
= 156 469
imp 647 201
= 604 122
imp 3180 89
imp 603 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 653 3186
imp 3187 89
imp 3179 3188
imp 3189 89
imp 647 334
= 157 122
imp 3192 89
imp 603 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 653 3198
imp 3199 89
imp 3191 3200
imp 3201 89
imp 1928 309
+ 1691 1
= 3204 137
imp 3205 89
imp 1937 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 1933 3211
imp 3212 89
imp 3203 3213
imp 3214 89
= 1938 137
imp 3216 89
imp 1937 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 1933 3222
imp 3223 89
imp 1929 3224
imp 3225 89
imp 3226 610
imp 3215 3227
imp 1956 334
+ 1881 1
= 3230 433
imp 3231 89
imp 1965 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 1961 3237
imp 3238 89
imp 3229 3239
imp 3240 89
= 1967 433
imp 3242 89
imp 1965 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 1961 3248
imp 3249 89
imp 1957 3250
imp 3251 89
imp 3252 114
imp 3241 3253
all 3254
= 537 789
imp 3256 89
imp 535 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 315 3262
imp 3263 89
imp 531 3264
imp 3265 89
= 733 789
imp 3267 89
imp 535 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 315 3273
imp 3274 89
imp 732 3275
imp 3276 89
imp 3277 114
imp 3266 3278
all 3279
all 3280
spec 749 17 993
spec 3281 122 3282
spec 3255 5 3283
spec 3228 1 3284
mp 3202 3285 993
+ 316 0
= 3287 17
imp 3288 89
imp 653 3289
imp 3290 89
imp 1928 334
+ 2117 1
= 3293 137
imp 3294 89
imp 1937 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 1933 3300
imp 3301 89
imp 3292 3302
imp 3303 89
imp 3183 3304
imp 3219 3241
all 3306
= 295 433
imp 3308 89
imp 294 3309
imp 3310 89
imp 3311 3266
all 3312
all 3313
spec 552 17 993
spec 3314 122 3315
spec 3307 1 3316
spec 3305 0 3317
= 0 122
imp 3319 89
= 2 137
imp 3321 89
all 3322
imp 3323 89
= 0 1
imp 3325 89
imp 3326 264
imp 112 3327
spec 220 0 993
spec 3328 122 3329
spec 112 122 993
mp 3324 3330 3331
subst 201 0 122 993 2803
mp 647 993 3333
intro 3334
mp 3320 3332 3335
mp 653 993 3336
+ 467 0
= 3338 1
subst 2989 316 1202 1231 2991
+ 1202 0
add0 1202
law 3342
= 3338 1802
refl 3287
law 3345
subst 3344 316 1202 1231 3346
subst 3339 3341 1202 3343 3347
subst 3339 1202 316 3340 3348
subst 3339 316 17 993 3349
mp 3288 3337 3350
intro 3351
mp 3291 3318 3352
mp 3190 3286 3353
refl 158
law 3355
subst 3178 5 1 3354 3356
subst 3177 316 17 993 3357
mp 3067 993 3358
intro 3359
* 0 17
= 3361 1
= 836 1
= 836 64
= 1 137
refl 122
law 3366
subst 3365 122 0 993 3367
refl 48
law 3369
subst 3364 0 122 3368 3370
subst 3363 316 17 993 3371
= 1 836
spec 49 1 993
subst 3373 48 0 3374 3370
spec 49 5 993
subst 3362 0 48 3375 3376
subst 3362 48 17 3372 3377
= 156 1193
subst 3379 122 0 993 3356
subst 3177 836 17 3378 3380
mp 3067 993 3381
intro 3382
mp 2978 3360 3383
intro 3384
dne 3385
mp 3067 993 3386
intro 3387
gen 3388
mp 397 993 3389
intro 3390
dne 3391
intro 3392
intro 3393
gen 3394
gen 3395
gen 3396
mp 766 3176 3397
intro 3398
mp 545 993 993
intro 3400
intro 3401
mp 547 993 3402
intro 3403
dne 3404
= 0 17
imp 3406 89
= 2 122
imp 3408 89
all 3409
imp 3410 89
spec 3328 17 3329
spec 112 17 993
mp 3411 3412 3413
subst 201 0 17 993 2803
mp 309 993 3415
intro 3416
mp 3407 3414 3417
mp 315 3405 3418
= 157 433
imp 3420 89
imp 603 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 653 3426
imp 3427 89
imp 3191 3428
mp 3427 993 993
intro 3430
intro 3431
mp 3429 993 3432
intro 3433
dne 3434
mp 653 3435 3336
= 122 17
imp 3437 197
= 179 433
imp 3439 89
all 3440
imp 3441 89
+ 594 5
= 3443 433
imp 3444 89
imp 3442 3445
imp 3446 89
= 589 789
imp 3448 89
all 3449
imp 3450 89
+ 1037 17
= 3452 789
imp 3453 89
imp 3451 3454
imp 3455 89
= 3204 789
imp 3457 89
imp 1937 3458
imp 3459 89
= 137 122
imp 3461 611
imp 3462 89
imp 3460 3463
imp 3456 3464
= 568 1015
imp 3466 89
all 3467
imp 3468 89
+ 1903 122
= 3470 1015
imp 3471 89
imp 3469 3472
imp 3473 89
= 1967 1015
imp 3475 89
imp 1965 3476
imp 3477 89
= 433 5
= 122 1
imp 3480 89
imp 3479 3481
imp 3482 89
imp 3478 3483
imp 3474 3484
all 3485
= 589 1073
imp 3487 89
all 3488
imp 3489 89
+ 1923 17
= 3491 1073
imp 3492 89
imp 3490 3493
imp 3494 89
= 2529 1073
imp 3496 89
imp 2528 3497
imp 3498 89
= 789 5
imp 3500 611
imp 3501 89
imp 3499 3502
imp 3495 3503
all 3504
all 3505
= 589 1428
imp 3507 89
all 3508
imp 3509 89
+ 2337 17
= 3511 1428
imp 3512 89
imp 3510 3513
imp 3514 89
= 2557 1428
imp 3516 89
imp 2556 3517
imp 3518 89
imp 3519 613
imp 3515 3520
all 3521
all 3522
all 3523
= 595 1461
imp 3525 89
imp 593 3526
imp 3527 89
= 604 1461
imp 3529 89
imp 603 3530
imp 3531 89
imp 3532 613
imp 3528 3533
all 3534
all 3535
all 3536
all 3537
spec 620 433 993
spec 3538 137 3539
spec 3524 122 3540
spec 3506 5 3541
spec 3486 17 3542
spec 3465 1 3543
mp 3447 3544 993
mp 3423 3545 993
mp 3437 993 993
intro 3547
intro 3548
mp 3438 3546 3549
intro 3550
dne 3551
intro 3552
mp 3420 993 993
intro 3554
intro 3555
mp 3422 993 3556
intro 3557
dne 3558
mp 3420 3553 3559
intro 3560
mp 603 993 993
intro 3562
intro 3563
mp 3422 993 3564
intro 3565
dne 3566
mp 603 3561 3567
intro 3568
mp 3423 3569 993
mp 3437 993 3570
intro 3571
gen 3572
mp 3425 3436 3573
intro 3574
dne 3575
intro 3576
mp 538 993 993
intro 3578
intro 3579
mp 540 993 3580
intro 3581
dne 3582
mp 538 3577 3583
intro 3584
mp 535 993 993
intro 3586
intro 3587
mp 540 993 3588
intro 3589
dne 3590
mp 535 3585 3591
intro 3592
mp 541 3593 993
mp 37 993 3594
intro 3595
gen 3596
mp 543 3419 3597
intro 3598
dne 3599
mp 114 993 3600
intro 3601
mp 732 993 993
intro 3603
intro 3604
mp 743 993 3605
intro 3606
dne 3607
mp 309 3608 993
subst 2696 1 0 3609 2738
mp 531 993 993
intro 3611
intro 3612
mp 547 993 3613
intro 3614
dne 3615
mp 309 3616 993
subst 610 0 1 3610 3617
mp 114 993 3618
intro 3619
mp 775 3602 3620
intro 3621
dne 3622
intro 3623
intro 3624
gen 3625
gen 3626
gen 3627
gen 3628
mp 750 3399 3629
intro 3630
= 8 122
imp 3632 89
all 3633
imp 3634 89
imp 3635 610
imp 131 3636
spec 224 5 993
spec 3637 1 3638
imp 202 131
imp 406 3640
spec 720 5 993
spec 3641 1 3642
mp 429 3643 993
mp 202 3644 993
mp 118 3639 3645
spec 720 1 993
spec 719 5 3647
mp 249 3648 993
mp 1855 3649 993
mp 214 3646 3650
mp 114 993 3651
intro 3652
subst 114 0 5 3038 993
intro 3654
= 48 17
imp 3656 89
all 3657
imp 3658 89
spec 726 5 993
subst 368 1 0 993 993
mp 3659 3660 3661
mp 334 3655 3662
subst 2696 1 5 3663 2738
mp 114 993 3664
intro 3665
mp 202 3653 3666
intro 3667
dne 3668
mp 114 993 3669
intro 3670
subst 2696 1 0 993 2738
subst 610 0 1 3672 993
intro 3673
spec 726 1 993
subst 249 5 0 993 993
mp 725 3675 3676
mp 201 3674 3677
mp 114 993 3678
intro 3679
mp 1855 3671 3680
intro 3681
dne 3682
intro 3683
intro 3684
gen 3685
gen 3686
mp 731 3631 3687
intro 3688
subst 3373 48 5 993 3370
subst 610 48 0 3374 3690
mp 334 993 3691
intro 3692
gen 3693
mp 724 993 3694
intro 3695
dne 3696
intro 3697
gen 3698
mp 727 3689 3699
intro 3700
all 752
imp 3702 89
= 123 158
imp 3704 89
all 3705
imp 3706 89
= 138 156
imp 3708 89
all 3709
imp 3710 89
= 157 5
imp 3712 89
all 3713
imp 3714 89
= 138 5
imp 3716 89
all 3717
imp 3718 89
imp 3715 3719
imp 3711 3720
+ 433 1
= 3722 17
imp 3723 89
all 3724
imp 3725 89
= 3722 5
imp 3727 89
all 3728
imp 3729 89
imp 118 3730
imp 3726 3731
all 3732
spec 135 17 993
spec 3733 70 3734
spec 3721 5 3735
= 138 467
imp 3737 89
all 3738
imp 3739 89
imp 264 3740
spec 716 17 993
spec 3741 1 3742
spec 3328 1 3329
spec 112 1 993
mp 112 3744 3745
subst 201 0 1 993 2803
mp 201 993 3747
intro 3748
mp 3326 3746 3749
mp 264 3743 3750
mp 3707 3736 3751
= 158 1
imp 3753 3715
spec 120 70 993
spec 3754 5 3755
mp 426 3756 993
mp 3703 3752 3757
intro 3758
* 17 0
mul0 17
law 3761
= 158 316
refl 70
law 3764
subst 3763 1 0 993 3765
subst 3753 3760 0 3762 3766
= 1 158
subst 3768 70 5 993 3765
subst 610 70 0 3767 3769
mp 334 993 3770
intro 3771
mp 202 3759 3772
mp 127 993 3773
intro 3774
gen 3775
mp 428 993 3776
intro 3777
dne 3778
intro 3779
intro 3780
gen 3781
gen 3782
mp 721 3701 3783
intro 3784
* 17 51
+ 3786 1
= 3787 69
imp 3788 89
all 3789
imp 3790 89
= 25 3786
imp 3792 89
all 3793
imp 3794 89
* 122 51
= 123 3796
imp 3797 89
all 3798
imp 3799 89
+ 3796 1
= 3801 5
imp 3802 89
all 3803
imp 3804 89
imp 3805 131
imp 3800 3806
= 138 17
imp 3808 89
all 3809
imp 3810 89
imp 118 3719
imp 3811 3812
all 3813
* 5 51
spec 135 5 993
spec 3814 3815 3816
spec 3807 59 3817
= 5 3815
imp 610 131
spec 120 5 993
spec 3820 3815 3821
= 1 3786
spec 53 5 993
refl 3815
law 3825
subst 3823 3815 5 3824 3826
mp 3819 3822 3827
mp 3795 3818 3828
= 25 17
imp 3830 89
all 3831
imp 3832 89
= 123 122
imp 3834 89
all 3835
imp 3836 89
= 3801 158
imp 3838 89
all 3839
imp 3840 89
imp 264 3841
imp 3837 3842
= 138 137
imp 3844 89
all 3845
imp 3846 89
= 157 467
imp 3848 89
all 3849
imp 3850 89
imp 118 3851
imp 3847 3852
all 3853
= 3722 122
imp 3855 89
all 3856
imp 3857 89
= 3293 158
imp 3859 89
all 3860
imp 3861 89
imp 118 3862
imp 3858 3863
all 3864
all 3865
spec 167 5 993
spec 3866 5 3867
spec 3854 51 3868
spec 3843 1 3869
spec 107 5 993
mp 3833 3870 3871
mp 264 3872 993
mp 3791 3829 3873
intro 3874
gen 3875
gen 3876
mp 717 3785 3877
intro 3878
= 1124 156
imp 3880 89
all 3881
imp 3882 89
spec 3881 1 993
= 3083 1
* 122 70
* 137 158
= 3887 469
refl 3886
law 3889
subst 3888 70 5 993 3890
= 1 3887
= 3887 1
* 122 1193
* 137 1195
= 3895 1
* 1 536
= 2156 59
refl 3897
law 3899
subst 3898 536 813 1573 3900
* 1202 17
* 1210 1
* 5 469
= 3903 3904
spec 85 122 1199
spec 3905 17 3906
* 316 17
= 2170 1202
refl 3908
law 3910
subst 3909 316 1202 1231 3911
= 1 2170
spec 1218 17 3159
subst 3913 3908 3894 3914 3911
subst 3896 3908 3902 3912 3915
subst 3896 3902 3897 3907 3916
subst 3896 3897 1190 3901 3917
subst 3888 70 1193 1205 3890
subst 3893 3894 1190 3918 3919
subst 3892 3886 1190 3920 3890
= 3083 64
refl 702
law 3923
subst 3922 536 813 1573 3924
subst 3885 1103 1190 1240 3925
subst 3885 1190 3886 3921 3926
subst 3885 3886 158 3891 3927
mp 703 3884 3928
intro 3929
mp 3883 993 3930
intro 3931
gen 3932
mp 428 993 3933
intro 3934
dne 3935
intro 3936
gen 3937
gen 3938
gen 3939
mp 710 3879 3940
intro 3941
= 1217 17
spec 1329 59 993
* 433 69
= 3945 1
* 2117 5
= 3947 1
= 3947 64
refl 1216
law 3950
subst 3949 467 122 993 3951
subst 3948 316 17 993 3952
= 1 3947
spec 2625 1 2631
subst 3954 1216 1217 3955 3951
subst 3946 1216 17 3953 3956
mp 3943 3944 3957
intro 3958
mp 1331 993 3959
intro 3960
gen 3961
mp 397 993 3962
intro 3963
dne 3964
mp 2112 993 3965
intro 3966
gen 3967
mp 397 993 3968
intro 3969
dne 3970
intro 3971
intro 3972
gen 3973
gen 3974
gen 3975
mp 701 3942 3976
intro 3977
imp 507 373
all 3979
imp 3980 89
imp 249 3981
imp 3982 89
imp 3983 89
imp 372 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3837 3989
= 25 137
imp 3991 89
all 3992
imp 3993 89
imp 3994 690
all 3995
spec 693 5 993
spec 3996 5 3997
spec 3990 1 3998
mp 3833 3999 3871
gen 4000
gen 4001
mp 696 3978 4002
intro 4003
= 25 272
imp 4005 89
all 4006
imp 4007 89
imp 4008 690
all 4009
all 4010
imp 693 4011
all 4012
= 25 0
imp 4014 89
all 4015
imp 4016 89
imp 4017 690
all 4018
all 4019
ind 693
imp 368 250
all 4022
imp 4023 89
imp 92 4024
imp 4025 89
imp 4026 89
imp 249 4027
imp 4028 89
spec 688 1 993
= 70 17
imp 4031 89
all 4032
imp 4033 89
imp 368 368
imp 249 4035
all 4036
imp 4037 89
imp 4034 4038
imp 4039 89
imp 4040 89
imp 429 4041
imp 4042 89
spec 244 5 993
mp 4017 4044 993
subst 335 5 0 4045 3037
spec 258 1 993
subst 4043 0 5 4046 4047
mp 4029 4030 4048
intro 4049
intro 4050
gen 4051
gen 4052
mp 4020 4021 4053
imp 309 2696
= 317 17
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 294 4060
imp 4061 89
imp 315 4062
imp 4063 89
imp 4055 4064
imp 4065 89
imp 4066 89
all 4067
spec 360 1 993
spec 359 5 4069
imp 995 89
imp 524 89
all 4072
= 8 137
imp 4074 89
all 4075
imp 4076 89
= 25 433
imp 4078 89
all 4079
imp 4080 89
imp 4081 690
= 25 789
imp 4083 89
all 4084
imp 4085 89
imp 4086 690
all 4087
spec 4088 1 993
spec 4082 17 4089
= 7 567
imp 4091 89
all 4092
imp 4093 89
spec 363 1 993
spec 362 122 4095
= 123 567
imp 4097 89
all 4098
imp 4099 89
imp 3719 196
imp 657 4101
= 589 17
imp 4103 89
all 4104
imp 4105 89
= 589 5
imp 4107 89
all 4108
imp 4109 89
imp 118 4110
imp 4106 4111
all 4112
spec 135 203 993
spec 4113 17 4114
spec 4102 272 4115
mp 4063 993 993
intro 4117
intro 4118
mp 4065 993 4119
intro 4120
dne 4121
mp 315 4122 3418
mp 294 993 993
intro 4124
intro 4125
mp 4061 4123 4126
intro 4127
dne 4128
mp 294 4116 4129
mp 4100 4130 993
mp 4094 4096 4131
mp 4077 4090 4132
imp 793 508
all 4134
imp 4135 89
imp 372 4136
imp 4137 89
imp 4138 89
imp 507 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
spec 4142 1 993
= 17 122
imp 1928 4146
+ 436 122
= 4148 137
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 593 4153
imp 4154 89
imp 1933 4155
imp 4156 89
imp 4147 4157
imp 4158 89
imp 372 1087
all 4160
imp 4161 89
imp 507 4162
imp 4163 89
imp 4164 89
imp 368 4165
imp 4166 89
imp 4167 4141
imp 4159 4168
= 5 137
imp 1956 4170
= 179 789
imp 4172 89
all 4173
imp 4174 89
+ 1499 17
= 4176 433
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 1961 4183
imp 4184 89
imp 4171 4185
imp 4186 89
imp 1019 249
imp 368 4188
all 4189
imp 4190 89
imp 793 4191
imp 4192 89
imp 4193 89
imp 249 4194
imp 4195 89
imp 1019 1087
all 4197
imp 4198 89
imp 507 4199
imp 4200 89
imp 4201 89
imp 793 4202
imp 4203 89
imp 4196 4204
imp 4187 4205
all 4206
imp 2519 648
= 179 1015
imp 4209 89
all 4210
imp 4211 89
+ 2435 17
= 4213 122
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 2524 4220
imp 4221 89
imp 4208 4222
imp 4223 89
imp 1077 249
imp 368 4225
all 4226
imp 4227 89
imp 1019 4228
imp 4229 89
imp 4230 89
imp 249 4231
imp 4232 89
imp 1077 382
all 4234
imp 4235 89
imp 368 4236
imp 4237 89
imp 4238 89
imp 1019 4239
imp 4240 89
imp 4233 4241
imp 4224 4242
all 4243
all 4244
spec 682 122 993
spec 4245 17 4246
spec 4207 5 4247
spec 4169 1 4248
mp 669 4249 993
mp 524 4250 993
mp 677 4145 4251
intro 4252
mp 4144 993 4253
intro 4254
gen 4255
mp 4073 4133 4256
intro 4257
dne 4258
mp 4071 993 4259
intro 4260
gen 4261
mp 4068 4070 4262
intro 4263
dne 4264
mp 690 993 4265
intro 4266
subst 4043 0 5 3038 4047
mp 4029 4030 4268
intro 4269
mp 690 993 4270
intro 4271
mp 1855 4267 4272
intro 4273
dne 4274
intro 4275
gen 4276
gen 4277
intro 4278
gen 4279
mp 4013 4054 4280
mp 694 4004 4281
intro 4282
imp 507 1087
all 4284
imp 4285 89
imp 507 4286
imp 4287 89
imp 4288 89
imp 372 4289
imp 4290 89
imp 4291 4141
imp 368 1087
all 4293
imp 4294 89
imp 507 4295
imp 4296 89
imp 4297 89
imp 249 4298
imp 4299 89
imp 1003 4300
all 4301
spec 393 17 993
spec 4302 122 4303
spec 4292 1 4304
+ 137 436
= 445 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
+ 137 1966
+ 433 1499
= 4314 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4167 4291
imp 4322 4323
+ 433 1989
+ 122 2435
= 4325 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 507 4188
all 4334
imp 4335 89
imp 793 4336
imp 4337 89
imp 4338 89
imp 372 4339
imp 4340 89
imp 4341 4196
imp 4333 4342
all 4343
+ 137 2465
+ 122 2356
= 4345 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 372 4225
all 4354
imp 4355 89
imp 1019 4356
imp 4357 89
imp 4358 89
imp 368 4359
imp 4360 89
imp 4361 4233
imp 4353 4362
all 4363
all 4364
spec 529 122 993
spec 4365 5 4366
spec 4344 17 4367
spec 4324 1 4368
imp 1928 310
+ 436 5
= 4371 137
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 603 4376
imp 4377 89
imp 1933 4378
imp 4379 89
imp 4370 4380
imp 4381 89
+ 17 1966
= 4383 4315
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4382 4390
imp 334 3365
= 345 433
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 344 4397
imp 4398 89
imp 340 4399
imp 4400 89
imp 4392 4401
imp 4402 89
+ 789 316
= 417 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4403 4411
all 4412
spec 645 17 993
spec 4413 122 4414
spec 4391 5 4415
mp 669 4416 993
mp 4313 4369 4417
mp 524 4418 993
mp 516 4305 4419
intro 4420
intro 4421
gen 4422
gen 4423
gen 4424
gen 4425
mp 683 4283 4426
intro 4427
imp 744 89
all 4429
imp 3311 89
all 4431
imp 4432 89
imp 340 4433
imp 4434 89
imp 554 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
spec 562 17 993
spec 4440 5 4441
+ 433 469
= 468 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
spec 4448 1 993
+ 5 70
+ 122 3760
= 4452 4453
spec 637 0 993
= 417 1
+ 158 17
= 4457 1
* 122 0
+ 137 4459
= 1 4460
= 4460 1
+ 122 0
add0 122
law 4464
= 4460 138
refl 4453
law 4467
subst 4466 3760 0 3762 4468
subst 4462 4463 122 4465 4469
subst 4461 4453 122 4470 4468
= 5 122
imp 309 4472
= 179 122
imp 4474 89
all 4475
imp 4476 89
+ 316 17
= 4478 137
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
imp 315 4485
imp 4486 89
imp 4473 4487
imp 4488 89
imp 3429 89
imp 647 3365
+ 469 5
= 4492 433
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 535 4497
imp 4498 89
imp 653 4499
imp 4500 89
imp 4491 4501
imp 4502 89
imp 4503 734
imp 4490 4504
= 3293 789
imp 4506 89
imp 1937 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 1933 4512
imp 4513 89
imp 3292 4514
imp 4515 89
= 1 433
imp 1928 4517
= 4371 789
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 603 4523
imp 4524 89
imp 1933 4525
imp 4526 89
imp 4518 4527
imp 4528 89
imp 4529 605
imp 4516 4530
all 4531
= 537 1015
imp 4533 89
imp 535 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 315 4539
imp 4540 89
imp 531 4541
imp 4542 89
= 1 789
imp 309 4544
= 317 1015
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 294 4550
imp 4551 89
imp 315 4552
imp 4553 89
imp 4545 4554
imp 4555 89
= 295 789
imp 4556 4557
imp 4543 4558
all 4559
all 4560
spec 633 122 993
spec 4561 17 4562
spec 4532 1 4563
spec 4505 5 4564
mp 744 4565 993
mp 4489 4566 993
subst 4458 122 4453 4471 4567
+ 1193 5
= 1 4457
= 4457 42
refl 345
law 4572
subst 4571 70 1193 1205 4573
subst 4570 345 4569 4574 4573
+ 5 1193
= 25 42
spec 15 5 993
spec 4577 1193 4578
= 417 25
refl 4452
law 4581
subst 4580 70 1193 1205 4582
subst 4456 4576 4569 4579 4583
subst 4456 4569 345 4575 4584
subst 4456 345 4453 4568 4585
mp 4454 4455 4586
intro 4587
mp 639 4451 4588
intro 4589
mp 4450 993 4590
intro 4591
gen 4592
mp 4430 4442 4593
intro 4594
dne 4595
intro 4596
gen 4597
gen 4598
gen 4599
mp 646 4428 4600
intro 4601
= 1907 433
imp 4603 89
imp 603 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 653 4609
imp 4610 89
imp 1906 4611
imp 4612 89
imp 4503 541
imp 4613 4614
imp 653 4615
imp 4529 608
imp 4516 4617
imp 1933 4618
all 4619
imp 4557 89
imp 294 4621
imp 4622 89
imp 4556 4623
imp 4543 4624
imp 315 4625
all 4626
all 4627
spec 627 122 993
spec 4628 17 4629
spec 4620 5 4630
spec 4616 1 4631
mp 315 4632 3418
mp 548 4633 993
mp 328 4634 993
mp 296 993 993
intro 4636
intro 4637
mp 298 4635 4638
intro 4639
dne 4640
mp 296 993 4641
intro 4642
+ 536 5
= 4644 1
mp 311 993 993
intro 4646
intro 4647
mp 327 993 4648
intro 4649
dne 4650
mp 309 4651 993
spec 3 1 993
= 4644 13
= 536 1
= 536 1193
refl 69
law 4657
subst 4656 17 0 993 4658
subst 4655 836 0 3376 4659
refl 295
law 4661
subst 4654 69 0 4660 4662
subst 4645 2 1 4653 4663
subst 4645 1 122 4652 4664
mp 296 993 4665
intro 4666
mp 775 4643 4667
intro 4668
dne 4669
intro 4670
intro 4671
gen 4672
gen 4673
gen 4674
gen 4675
mp 634 4602 4676
intro 4677
mp 315 3405 993
= 4644 137
imp 4680 89
imp 657 4681
imp 4682 89
= 658 433
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 657 4688
imp 4689 89
imp 593 4685
imp 4691 89
+ 1037 1
= 4693 789
imp 4694 89
imp 1937 4695
imp 4696 89
imp 648 89
imp 3480 4698
= 1938 789
imp 4700 89
imp 1937 4701
imp 4702 89
= 137 5
imp 4704 611
imp 4705 89
imp 4703 4706
imp 3456 4707
spec 3486 1 3542
spec 4708 17 4709
mp 3447 4710 993
mp 4692 4711 993
mp 648 993 993
intro 4713
intro 4714
mp 4699 4712 4715
intro 4716
dne 4717
subst 4697 5 17 4718 993
intro 4719
mp 593 993 993
mp 4684 4721 993
intro 4722
mp 4692 4720 4723
mp 599 993 4724
intro 4725
gen 4726
mp 4686 993 4727
intro 4728
dne 4729
intro 4730
mp 4687 993 993
intro 4732
intro 4733
mp 4689 993 4734
intro 4735
dne 4736
mp 4687 4731 4737
intro 4738
mp 657 993 993
intro 4740
intro 4741
mp 4689 993 4742
intro 4743
dne 4744
mp 657 4739 4745
intro 4746
imp 647 4170
imp 653 4690
imp 4749 89
imp 4748 4750
mp 4749 993 993
intro 4752
intro 4753
mp 4751 993 4754
intro 4755
dne 4756
mp 653 4757 993
mp 4690 4747 4758
intro 4759
mp 538 4760 3583
intro 4761
mp 535 4762 3591
intro 4763
mp 541 4764 993
mp 4683 993 4765
intro 4766
gen 4767
mp 543 4679 4768
intro 4769
dne 4770
intro 4771
intro 4772
intro 4773
gen 4774
gen 4775
gen 4776
gen 4777
mp 628 4678 4778
intro 4779
spec 265 137 993
= 260 272
imp 4782 89
all 4783
imp 4784 89
= 260 567
imp 4786 89
all 4787
imp 4788 89
= 568 5
imp 4790 89
all 4791
imp 4792 89
imp 4793 264
imp 4789 4794
imp 118 264
imp 340 4796
all 4797
spec 135 51 993
spec 4798 178 4799
spec 4795 137 4800
imp 112 270
spec 185 0 993
spec 4802 17 4803
mp 3411 4804 3413
mp 4785 4801 4805
intro 4721
intro 4807
mp 598 993 4808
intro 4809
dne 4810
mp 593 4806 4811
mp 1933 4781 4812
= 137 17
imp 609 89
imp 4814 4815
imp 4816 89
= 568 6
imp 4818 89
all 4819
imp 4820 89
* 203 137
+ 4822 122
= 4823 789
imp 4824 89
imp 4821 4825
imp 4826 89
* 203 17
+ 4828 5
= 4829 789
imp 4830 89
imp 183 4831
imp 4832 89
= 123 433
imp 4834 89
all 4835
imp 4836 89
+ 789 1
= 4838 5
imp 4839 89
all 4840
imp 4841 89
= 8 789
imp 4843 89
all 4844
imp 4845 89
= 433 1
imp 4846 4847
imp 4842 4848
spec 224 137 993
spec 4849 17 4850
= 589 178
imp 4852 89
all 4853
imp 4854 89
* 6 122
+ 4856 17
= 4857 1015
+ 58 137
= 4859 1015
imp 4860 4077
imp 4858 4861
imp 4855 4862
= 568 272
imp 4864 89
all 4865
imp 4866 89
* 178 5
+ 4868 122
= 4869 1073
* 178 1
+ 4871 433
= 4872 1073
imp 4873 214
imp 4870 4874
imp 4867 4875
all 4876
+ 569 1
= 4878 567
imp 4879 89
all 4880
imp 4881 89
* 272 5
+ 4883 137
= 4884 1428
+ 277 17
= 4886 1428
imp 4887 214
imp 4885 4888
imp 4882 4889
all 4890
all 4891
= 575 1461
= 578 1461
imp 4894 214
imp 4893 4895
imp 573 4896
all 4897
all 4898
all 4899
= 575 2262
= 578 2262
imp 4902 214
imp 4901 4903
imp 573 4904
all 4905
all 4906
all 4907
all 4908
spec 587 789 993
spec 4909 1 4910
spec 4900 5 4911
spec 4892 122 4912
spec 4877 17 4913
spec 4863 137 4914
mp 183 4915 993
mp 4830 4916 993
mp 4824 4917 993
mp 3858 4851 4918
= 4878 178
imp 4920 89
all 4921
imp 4922 89
* 6 433
+ 4924 137
= 4925 1015
+ 58 17
= 4927 1015
imp 4928 4846
imp 4926 4929
imp 4923 4930
s 789
+ 4932 1
= 4933 272
imp 4934 89
all 4935
imp 4936 89
+ 4868 433
= 4938 1073
+ 4871 122
= 4940 1073
imp 4941 214
imp 4939 4942
imp 4937 4943
all 4944
s 1015
+ 4946 1
= 4947 567
imp 4948 89
all 4949
imp 4950 89
+ 4883 789
= 4952 1428
imp 4953 4888
imp 4951 4954
all 4955
all 4956
spec 4900 122 4911
spec 4957 5 4958
spec 4945 137 4959
spec 4931 17 4960
mp 4821 4961 993
mp 4824 4962 993
mp 4830 4963 993
mp 4837 4919 4964
mp 4814 993 4965
+ 4822 5
= 4823 4967
+ 1 137
= 4969 42
imp 4970 4814
+ 1 433
= 4972 13
imp 4973 3479
all 4974
spec 46 122 993
spec 4975 5 4976
spec 4971 4822 4977
= 4925 1
= 1015 1
= 4857 4927
refl 137
law 4982
subst 4517 137 17 4965 4983
refl 4829
law 4985
subst 4981 17 137 4984 4986
= 1 4857
subst 4988 4829 789 993 4986
subst 4980 4829 4967 4987 4989
subst 4979 789 4967 4990 993
mp 4968 4978 4991
mp 609 4966 4992
intro 4993
intro 4994
mp 4830 993 993
intro 4996
intro 4997
mp 4832 993 4998
intro 4999
dne 5000
mp 4830 4995 5001
intro 5002
mp 183 993 993
intro 5004
intro 5005
mp 4832 993 5006
intro 5007
dne 5008
mp 183 5003 5009
intro 5010
+ 1202 17
= 5012 1015
imp 5013 89
imp 4110 5014
imp 5015 89
subst 5016 433 203 993 993
mp 4833 5011 5017
intro 5018
mp 4824 993 993
intro 5020
intro 5021
mp 4826 993 5022
intro 5023
dne 5024
mp 4824 5019 5025
intro 5026
mp 4821 993 993
intro 5028
intro 5029
mp 4826 993 5030
intro 5031
dne 5032
mp 4821 5027 5033
intro 5034
= 4878 5
imp 5036 89
all 5037
imp 5038 89
+ 1492 137
= 5040 1015
imp 5041 89
imp 5039 5042
imp 5043 89
subst 5044 433 203 993 993
mp 4827 5035 5045
mp 4817 993 5046
intro 5047
gen 5048
mp 2307 4813 5049
intro 5050
dne 5051
intro 5052
intro 5053
gen 5054
gen 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 621 4780 5060
intro 5061
* 569 17
+ 5063 137
s 5064
+ 5065 1
= 5066 5064
imp 5067 89
all 5068
imp 5069 89
spec 191 575 993
* 569 5
+ 5072 122
+ 5073 1
= 5074 5064
imp 5075 89
all 5076
imp 5077 89
= 5066 5073
imp 5079 89
all 5080
imp 5081 89
* 4932 122
+ 5083 433
s 5084
+ 5085 1
* 4932 17
+ 5087 137
= 5086 5088
imp 5089 89
all 5090
imp 5091 89
+ 5088 1
= 5093 5
imp 5094 89
all 5095
imp 5096 89
= 5086 5
imp 5098 89
all 5099
imp 5100 89
imp 5097 5101
imp 5092 5102
* 4946 137
+ 5104 789
s 5105
+ 5106 1
= 5107 17
imp 5108 89
all 5109
imp 5110 89
= 5107 5
imp 5112 89
all 5113
imp 5114 89
imp 118 5115
imp 5111 5116
all 5117
s 575
spec 135 5119 993
spec 5118 578 5120
spec 5103 575 5121
+ 5063 569
+ 5123 1
= 5124 5073
imp 5125 89
all 5126
imp 5127 89
= 5066 5123
imp 5129 89
all 5130
imp 5131 89
+ 5083 4932
= 5086 5133
imp 5134 89
all 5135
imp 5136 89
+ 5133 1
= 5138 5
imp 5139 89
all 5140
imp 5141 89
imp 5142 5101
imp 5137 5143
+ 574 567
spec 5118 5145 5120
spec 5144 578 5146
+ 5063 567
+ 5148 1
= 5149 5123
imp 5150 89
all 5151
imp 5152 89
= 5066 5148
imp 5154 89
all 5155
imp 5156 89
+ 5083 569
= 5086 5158
imp 5159 89
all 5160
imp 5161 89
+ 5158 1
= 5163 5
imp 5164 89
all 5165
imp 5166 89
imp 5167 5101
imp 5162 5168
+ 574 272
spec 5118 5170 5120
spec 5169 5145 5171
= 5119 5170
= 5065 1
imp 5174 5101
spec 120 5119 993
spec 5175 5170 5176
= 1 5148
addS 574 122
law 5179
refl 5170
law 5181
subst 5178 5170 5119 5180 5182
mp 5173 5177 5183
mp 5157 5172 5184
+ 5063 1
= 5186 5063
imp 5187 89
all 5188
imp 5189 89
+ 5083 1
= 5191 5083
imp 5192 89
all 5193
imp 5194 89
+ 5083 5
= 5163 5196
imp 5197 89
all 5198
imp 5199 89
imp 5039 5200
imp 5195 5201
+ 5104 1
= 5203 5104
imp 5204 89
all 5205
imp 5206 89
+ 5104 17
+ 5208 1
+ 5104 5
= 5209 5210
imp 5211 89
all 5212
imp 5213 89
imp 118 5214
imp 5207 5215
all 5216
s 1073
* 5218 433
+ 5219 1
= 5220 122
imp 5221 89
all 5222
imp 5223 89
+ 5219 17
+ 5225 1
= 5226 145
imp 5227 89
all 5228
imp 5229 89
imp 118 5230
imp 5224 5231
all 5232
all 5233
spec 154 574 993
spec 5234 574 5235
spec 5217 272 5236
spec 5202 567 5237
spec 107 574 993
mp 5190 5238 5239
mp 573 5240 993
mp 5153 5185 5241
mp 5132 5147 5242
+ 5072 1
= 5244 5073
imp 5245 89
all 5246
imp 5247 89
= 5124 5072
imp 5249 89
all 5250
imp 5251 89
= 5138 5087
imp 5253 89
all 5254
imp 5255 89
+ 5087 1
= 5257 5
imp 5258 89
all 5259
imp 5260 89
imp 5261 5142
imp 5256 5262
+ 5104 4946
+ 5264 1
= 5265 17
imp 5266 89
all 5267
imp 5268 89
= 5265 5
imp 5270 89
all 5271
imp 5272 89
imp 118 5273
imp 5269 5274
all 5275
spec 135 5145 993
spec 5276 577 5277
spec 5263 578 5278
* 569 178
+ 5280 1
= 5281 5072
imp 5282 89
all 5283
imp 5284 89
= 5124 5280
imp 5286 89
all 5287
imp 5288 89
* 4932 272
= 5138 5290
imp 5291 89
all 5292
imp 5293 89
+ 5290 1
= 5295 5
imp 5296 89
all 5297
imp 5298 89
imp 5299 5142
imp 5294 5300
* 567 6
spec 5276 5302 5277
spec 5301 577 5303
= 5145 5302
= 5123 1
imp 5306 5142
spec 120 5145 993
spec 5307 5302 5308
= 1 5280
mulS 567 5
law 5311
refl 5302
law 5313
subst 5310 5302 5145 5312 5314
mp 5305 5309 5315
mp 5289 5304 5316
= 4878 569
imp 5318 89
all 5319
imp 5320 89
= 4933 4932
imp 5322 89
all 5323
imp 5324 89
* 4932 5
= 5295 5326
imp 5327 89
all 5328
imp 5329 89
imp 4110 5330
imp 5325 5331
= 4947 4946
imp 5333 89
all 5334
imp 5335 89
* 4946 17
+ 5337 1
* 4946 5
= 5338 5339
imp 5340 89
all 5341
imp 5342 89
imp 118 5343
imp 5336 5344
all 5345
+ 5218 1
= 5347 122
imp 5348 89
all 5349
imp 5350 89
* 5218 17
+ 5352 1
= 5353 158
imp 5354 89
all 5355
imp 5356 89
imp 118 5357
imp 5351 5358
all 5359
all 5360
spec 167 567 993
spec 5361 567 5362
spec 5346 6 5363
spec 5332 1 5364
spec 107 567 993
mp 5321 5365 5366
mp 196 5367 993
mp 5285 5317 5368
mp 5252 5279 5369
= 578 578
spec 5246 17 993
refl 578
law 5373
mp 5371 5372 5374
intro 5375
mp 5248 5370 5376
mp 5128 5243 5377
mp 5082 5122 5378
= 578 575
= 5073 1
imp 5381 5097
spec 120 578 993
spec 5382 575 5383
= 1 5064
refl 575
law 5386
subst 5385 575 433 993 5387
subst 5381 433 575 5388 993
mp 5380 5384 5389
mp 5078 5379 5390
mp 5070 5071 5391
intro 5392
imp 214 89
spec 565 1 993
spec 564 5 5395
mp 5394 5396 993
mp 196 5393 5397
intro 5398
dne 5399
intro 5400
intro 5401
intro 5402
gen 5403
gen 5404
gen 5405
gen 5406
gen 5407
gen 5408
mp 588 5062 5409
intro 5410
imp 2696 89
spec 220 1 993
spec 219 5 5413
imp 131 89
imp 5415 3635
spec 216 5 993
spec 5416 1 5417
mp 210 5418 993
mp 214 5414 5419
spec 3820 1 3821
subst 2696 1 5 993 2738
mp 114 5421 5422
mp 118 993 5423
intro 5424
mp 5412 5420 5425
intro 5426
gen 5427
gen 5428
mp 566 5411 5429
intro 5430
= 295 137
imp 5432 89
imp 294 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 264 5441
spec 307 5 993
spec 5442 1 5443
mp 264 5444 3750
imp 4430 89
imp 608 89
all 5447
imp 5448 89
imp 653 5449
imp 5450 89
imp 3179 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
spec 5454 5 993
imp 541 4613
imp 608 4516
all 5459
imp 4623 4543
all 5461
all 5462
spec 552 122 993
spec 5463 17 5464
spec 5460 5 5465
spec 5458 1 5466
mp 299 5467 993
mp 548 5457 5468
intro 5469
mp 5456 993 5470
intro 5471
gen 5472
mp 301 993 5473
intro 5474
dne 5475
mp 5446 993 5476
intro 5477
gen 5478
mp 304 5445 5479
intro 5480
dne 5481
mp 561 993 5482
intro 5483
imp 201 826
* 5 0
+ 5486 1
= 5487 17
imp 5488 89
imp 344 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 264 5494
imp 5495 89
imp 5485 5496
imp 5497 89
spec 559 0 993
intro 2803
mp 5485 993 5500
imp 264 3326
spec 199 0 993
spec 5502 1 5503
mp 264 5504 993
mp 3325 5505 3672
intro 5506
dne 5507
intro 5508
mp 5495 5501 5509
intro 5510
mp 5498 5499 5511
intro 5512
mp 561 993 5513
intro 5514
mp 202 5484 5515
intro 5516
dne 5517
gen 5518
gen 5519
mp 563 5431 5520
intro 5521
spec 5502 17 5503
= 260 178
imp 5524 89
all 5525
imp 5526 89
imp 196 264
imp 5527 5528
spec 4798 203 4799
spec 5529 17 5530
spec 4802 1 4803
mp 112 5532 3745
mp 270 5531 5533
mp 298 993 4126
intro 5535
dne 5536
mp 294 5534 5537
mp 315 5523 5538
refl 17
law 5540
subst 310 17 0 993 5541
mp 3406 5539 5542
intro 5543
dne 5544
intro 5545
mp 531 993 5546
spec 542 1 993
mp 299 5548 993
intro 5549
intro 5550
mp 545 5547 5551
intro 5552
intro 5553
gen 5554
gen 5555
gen 5556
gen 5557
mp 553 5522 5558
intro 5559
+ 122 69
+ 0 70
= 5561 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
spec 431 1 993
spec 430 5 5570
+ 137 69
= 5572 5562
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
+ 137 70
= 5561 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
+ 137 158
+ 433 316
= 5588 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
+ 433 158
+ 17 316
= 5597 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
= 5588 5598
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5605 5612
imp 5596 5613
+ 433 467
= 5615 479
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
= 5615 470
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 477 5629
imp 5622 5630
all 5631
spec 465 1 993
spec 464 5 5633
spec 5632 17 5634
spec 5614 0 5635
+ 122 70
= 5572 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
= 417 5589
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5605 5651
spec 489 1 993
spec 488 17 5653
spec 5652 5 5654
+ 433 1966
+ 17 1499
= 5656 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 5605
imp 969 5665
+ 122 1989
+ 17 2435
= 5667 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 477
imp 1045 5676
all 5677
spec 499 1 993
spec 498 122 5679
spec 5678 17 5680
spec 5666 5 5681
mp 513 993 993
intro 5683
intro 5684
mp 515 993 5685
intro 5686
dne 5687
mp 372 993 993
intro 5689
intro 5690
mp 512 5688 5691
intro 5692
dne 5693
mp 372 5682 5694
mp 444 5695 993
mp 5644 5655 5696
mp 5587 5636 5697
spec 502 1 993
spec 501 17 5699
mp 515 993 1158
intro 5701
dne 5702
mp 368 5700 5703
mp 5579 5698 5704
mp 5569 5571 5705
mp 249 993 5706
mp 372 993 5694
imp 793 368
imp 507 5709
all 5710
imp 5711 89
imp 969 5712
imp 5713 89
imp 5714 89
imp 855 5715
mp 5714 993 993
intro 5717
intro 5718
mp 5716 993 5719
intro 5720
dne 5721
mp 5711 993 993
intro 5723
intro 5724
mp 5713 5722 5725
intro 5726
dne 5727
spec 5710 1 5728
+ 433 69
= 5730 5562
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
spec 430 122 5570
= 5730 5580
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
+ 789 158
= 5746 5589
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
= 5746 5598
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5605 5760
imp 5753 5761
+ 1015 467
= 5763 479
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
= 5763 470
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 477 5777
imp 5770 5778
all 5779
spec 464 122 5633
spec 5780 17 5781
spec 5762 0 5782
+ 433 70
= 5572 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
spec 5652 122 5654
= 4325 5668
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 5605
imp 1072 5800
+ 122 2465
+ 17 2356
= 5802 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 477
imp 1406 5811
all 5812
spec 498 137 5679
spec 5813 17 5814
spec 5801 122 5815
mp 507 5816 993
+ 137 1499
= 5656 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
+ 789 1989
= 5826 5668
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
+ 17 1989
+ 789 2435
= 5834 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5833 5842
+ 17 2465
= 5844 4346
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5810 5851
all 5852
spec 489 137 993
spec 5853 122 5854
spec 5843 17 5855
mp 5825 5856 993
mp 4322 5817 5857
mp 5791 5792 5858
mp 5745 5783 5859
mp 368 5700 993
mp 5579 5860 5861
mp 5737 5738 5862
mp 372 5729 5863
mp 507 5864 993
intro 5865
intro 5866
gen 5867
mp 518 5708 5868
intro 5869
mp 521 5707 5870
intro 5871
intro 5872
intro 5873
gen 5874
gen 5875
gen 5876
gen 5877
mp 530 5560 5878
intro 5879
+ 0 469
= 468 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
+ 17 4459
= 5889 418
imp 5890 89
all 5891
imp 5892 89
spec 5886 0 993
+ 5 3760
= 5895 5562
spec 5891 1 993
= 5889 1
+ 0 158
= 1 5899
= 5899 1
+ 0 1193
spec 3 1193 993
= 5899 2
refl 5562
law 5905
subst 5904 70 1193 1205 5906
subst 5901 5902 1193 5903 5907
subst 5900 5562 1193 5908 5906
subst 3753 1193 5562 5909 1205
subst 610 70 5562 5910 3769
+ 5 0
add0 5
law 5913
= 5889 25
refl 5895
law 5916
subst 5915 3760 0 3762 5917
subst 5898 5912 5 5914 5918
subst 5898 5 5562 5911 5919
mp 5896 5897 5920
intro 5921
mp 5893 5894 5922
intro 5923
mp 5888 993 5924
intro 5925
gen 5926
mp 428 993 5927
intro 5928
dne 5929
intro 5930
gen 5931
gen 5932
mp 503 5880 5933
intro 5934
+ 122 1499
= 4314 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
+ 137 2435
= 4325 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
+ 789 2465
+ 433 2356
= 5952 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
* 1015 536
+ 433 5961
= 5962 5944
imp 5963 89
all 5964
imp 5965 89
spec 5958 69 993
* 789 69
+ 137 5968
+ 122 2066
= 5969 5970
spec 5964 70 993
= 5962 1
* 1881 5
+ 137 5974
* 1887 17
+ 433 5976
= 5977 1
+ 433 1881
= 5979 1
= 4314 1
+ 122 1896
* 1887 5
+ 137 5983
= 5984 1
* 1 1447
+ 5986 122
* 1015 158
+ 137 5988
= 1 5989
= 5989 1
+ 122 5986
= 138 4969
spec 15 122 993
spec 5993 5986 5994
= 5989 138
= 5988 1
* 789 1193
* 1015 1195
= 5999 1
* 1 1881
* 5 1887
= 6002 59
spec 2436 17 2437
refl 6001
law 6005
subst 6003 1881 1447 6004 6006
* 2043 17
* 2409 1
* 5 2435
= 6009 6010
spec 85 789 1199
spec 6011 17 6012
* 1499 17
* 1989 122
= 6015 1202
spec 2436 1 2437
refl 6014
law 6018
subst 6016 1499 2043 6017 6019
= 1 6015
spec 2469 1 2470
spec 2070 17 6022
subst 6021 6014 5998 6023 6019
subst 6000 6014 6008 6020 6024
subst 6000 6008 6001 6013 6025
subst 6000 6001 5986 6007 6026
= 5988 2435
refl 2066
law 6029
subst 6028 70 1193 1205 6030
subst 5997 5998 5986 6027 6031
refl 5970
law 6033
subst 5996 2066 5986 6032 6034
subst 5991 5992 5987 5995 6035
subst 5990 5970 5987 6036 6034
= 5984 138
= 5983 1
* 122 1015
* 6040 5
= 6041 1
* 17 2043
* 122 2409
= 6044 1
* 1193 789
spec 1198 789 1200
* 70 789
* 158 1015
= 6049 2419
refl 6048
law 6051
subst 6050 70 1193 1205 6052
= 1 6049
spec 1215 789 1221
subst 6054 6048 6043 6055 6052
subst 6045 6048 6046 6053 6056
subst 6045 6046 5986 6047 6057
* 122 1989
= 6059 316
refl 2053
law 6061
subst 6060 1499 2043 6017 6062
* 6040 1
* 122 2435
= 6064 6065
spec 1219 789 1220
spec 6066 1 6067
subst 6042 2053 6043 6063 6068
subst 6042 6043 5986 6058 6069
= 5983 64
refl 1896
law 6072
subst 6071 1881 1447 6004 6073
subst 6039 2052 5986 6070 6074
refl 5982
law 6076
subst 6038 1896 5986 6075 6077
subst 5985 5992 5987 5995 6078
subst 5985 5987 5970 6037 6079
+ 137 64
= 4314 6081
= 1 1887
refl 1881
law 6084
subst 6083 1881 433 993 6085
refl 437
law 6087
subst 6082 433 1881 6086 6088
subst 5981 5982 5970 6080 6089
subst 5980 437 5970 6090 993
+ 433 1193
= 5977 6092
refl 5975
law 6094
subst 6093 1881 433 993 6095
subst 5978 435 5970 6091 6096
* 5 1447
+ 6098 137
= 1 5977
+ 137 6098
= 3722 4972
spec 15 137 993
spec 6102 6098 6103
= 5977 3722
= 5976 1
* 1447 5
* 6040 17
= 6108 1
* 17 2201
* 122 1415
= 6111 1
* 1136 789
= 1103 1226
spec 2055 17 2056
spec 6114 789 6115
* 69 789
* 536 1015
= 6118 2419
refl 6117
law 6120
subst 6119 69 1136 1504 6121
= 1 6118
= 702 3886
spec 1219 5 1220
spec 6124 789 6125
subst 6123 6117 6110 6126 6121
subst 6112 6117 6113 6122 6127
subst 6112 6113 6098 6116 6128
* 17 1966
* 122 2330
= 6131 316
refl 6130
law 6133
subst 6132 1966 2201 2438 6134
spec 6066 5 6067
subst 6109 6130 6110 6135 6136
subst 6109 6110 6098 6129 6137
= 5976 1193
refl 5974
law 6140
subst 6139 1881 1447 6004 6141
subst 6106 6107 6098 6138 6142
subst 6105 5974 6098 6143 6095
subst 5978 6101 6099 6104 6144
subst 6100 5975 6099 6145 6095
= 5962 3722
= 5961 1
* 789 1136
* 1015 813
= 6150 1
* 5 1881
* 17 1887
= 6153 70
refl 6152
law 6155
subst 6154 1881 1447 6004 6156
* 2201 17
spec 2452 17 2453
* 1966 17
* 2330 122
= 6161 1202
refl 6160
law 6163
subst 6162 1966 2201 2438 6164
= 1 6161
spec 2464 17 2471
subst 6166 6160 6149 6167 6164
subst 6151 6160 6158 6165 6168
subst 6151 6158 6152 6159 6169
subst 6151 6152 6098 6157 6170
= 5961 2435
refl 5968
law 6173
subst 6172 69 1136 1504 6174
subst 6148 6149 6098 6171 6175
refl 5969
law 6177
subst 6147 5968 6098 6176 6178
subst 5973 6101 6099 6104 6179
subst 5973 6099 5975 6146 6180
subst 5973 5975 5970 6097 6181
mp 5971 5972 6182
intro 6183
mp 5966 5967 6184
intro 6185
mp 5960 993 6186
intro 6187
gen 6188
mp 440 993 6189
intro 6190
dne 6191
mp 5951 993 6192
intro 6193
gen 6194
mp 443 993 6195
intro 6196
dne 6197
mp 5943 993 6198
intro 6199
gen 6200
mp 493 993 6201
intro 6202
dne 6203
intro 6204
intro 6205
gen 6206
gen 6207
gen 6208
gen 6209
mp 500 5935 6210
intro 6211
spec 4320 1 993
= 470 468
spec 4308 5 993
+ 137 2117
= 1 6216
refl 468
law 6218
subst 6217 468 470 993 6219
mp 6214 6215 6220
intro 6221
mp 4310 6213 6222
intro 6223
mp 4322 993 6224
intro 6225
gen 6226
mp 473 993 6227
intro 6228
dne 6229
mp 4313 993 6230
intro 6231
gen 6232
mp 476 993 6233
intro 6234
dne 6235
intro 6236
gen 6237
gen 6238
gen 6239
mp 490 6212 6240
intro 6241
= 5656 5936
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
= 5826 5944
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
+ 1015 2465
= 6257 5953
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
+ 1073 2377
* 1428 1
+ 789 6266
= 6265 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
* 1073 143
+ 1015 6275
= 6276 5953
imp 6277 89
all 6278
imp 6279 89
spec 6272 145 993
* 1015 145
+ 789 6282
* 1015 25
+ 137 6284
= 6283 6285
spec 6278 25 993
= 6276 1
+ 789 1887
+ 6289 1989
* 1073 137
+ 1015 6291
+ 6292 2417
= 6293 1
+ 433 2330
+ 6295 1989
+ 789 2337
+ 6297 2417
= 6298 1
+ 4325 2330
+ 789 2417
+ 6301 2337
= 6302 1
+ 5944 2330
+ 433 2465
+ 6305 2337
= 6306 1
+ 1415 137
+ 2419 6308
* 1073 145
+ 433 6310
= 1 6311
= 6311 1
+ 2419 1415
+ 137 6314
* 5 1073
+ 6316 2348
+ 433 6317
= 6318 1
+ 137 1415
+ 2419 6320
+ 433 2348
+ 6316 6322
+ 6316 1
= 6323 6324
spec 6102 1415 6103
refl 6321
law 6327
subst 6325 6320 6308 6326 6328
+ 433 6324
+ 6316 3722
= 6330 6331
+ 789 8
+ 5 4838
= 6333 6334
all 6335
spec 34 137 993
spec 6336 2419 6337
spec 6332 1415 6338
subst 6319 6321 6309 6329 6339
= 6311 3722
= 6310 1
* 1015 42
+ 5 122
* 1073 6344
= 6345 1
+ 2435 2330
+ 2465 2337
= 6348 1
+ 2419 2330
+ 6316 2337
= 6351 6324
refl 6350
law 6353
subst 6352 2330 1415 2370 6354
+ 1 2337
= 6348 6356
spec 2358 1 2359
refl 6347
law 6359
subst 6357 2435 2419 6358 6360
subst 6349 6350 6314 6355 6361
* 1073 8
+ 2465 2356
= 6363 6364
* 1428 8
+ 2377 6266
= 6366 6367
all 6368
spec 74 1015 993
spec 6369 1 6370
spec 6365 17 6371
subst 6346 6347 6314 6362 6372
= 6310 2356
+ 1 122
= 123 6375
spec 15 17 993
spec 6376 1 6377
refl 6284
law 6379
subst 6374 25 42 6378 6380
subst 6342 6343 6314 6373 6381
refl 6285
law 6383
subst 6341 6284 6314 6382 6384
subst 6313 6315 6309 6340 6385
subst 6312 6285 6309 6386 6384
+ 2419 137
+ 6388 1415
+ 6316 433
+ 6390 2348
= 6391 1
+ 6390 1
= 6393 6331
+ 1474 5
+ 6395 1
+ 1474 8
= 6396 6397
all 6398
spec 23 2419 993
spec 6399 137 6400
spec 6394 1415 6401
subst 6392 6321 6309 6329 6402
+ 6388 2330
+ 6390 2337
= 6405 6393
refl 6404
law 6407
subst 6406 2330 1415 2370 6408
= 6306 6356
= 6305 1
+ 137 2419
spec 6102 2419 6103
= 6305 3722
refl 5944
law 6415
subst 6414 2435 2419 6358 6416
subst 6411 6412 6388 6413 6417
refl 6304
law 6419
subst 6410 5944 6388 6418 6420
subst 6307 6404 6389 6409 6421
subst 6307 6389 6309 6403 6422
subst 6307 6309 6285 6387 6423
= 6302 6356
refl 6300
law 6426
subst 6425 4325 5944 993 6427
subst 6303 6304 6285 6424 6428
+ 1415 433
+ 2409 6430
= 1 6302
+ 2409 433
+ 6433 1415
+ 1442 789
+ 6435 2348
= 6436 1
+ 433 1415
+ 2409 6438
+ 789 2348
+ 1442 6440
+ 1442 1
= 6441 6442
+ 1 789
= 4838 6444
spec 15 433 993
spec 6445 1415 6446
refl 6439
law 6448
subst 6443 6438 6430 6447 6449
+ 6435 1
+ 1442 4838
= 6451 6452
* 122 1428
+ 6454 5
+ 6455 1
+ 6454 8
= 6456 6457
all 6458
spec 23 2409 993
spec 6459 433 6460
spec 6453 1415 6461
subst 6437 6439 6431 6450 6462
+ 6433 2330
+ 6435 2337
= 6465 6451
refl 6464
law 6467
subst 6466 2330 1415 2370 6468
= 6301 1
+ 433 2409
spec 6445 2409 6446
= 6301 4838
refl 4325
law 6474
subst 6473 1989 2409 2421 6475
subst 6470 6471 6433 6472 6476
subst 6425 4325 6433 6477 6427
subst 6303 6464 6434 6469 6478
subst 6303 6434 6431 6463 6479
subst 6432 6300 6431 6480 6427
+ 6430 2409
+ 2348 789
+ 6483 1442
= 6484 1
+ 1415 6433
+ 2348 6442
+ 2348 1
+ 1442 6488
= 6487 6489
* 137 1428
+ 6491 8
+ 6491 1
+ 5 6493
= 6492 6494
all 6495
spec 34 1415 993
spec 6496 2409 6497
spec 6490 433 6498
+ 1415 6471
+ 789 1442
+ 2348 6501
= 6502 6488
refl 6500
law 6504
subst 6503 6471 6433 6472 6505
+ 6483 1
+ 2348 4838
= 6507 6508
+ 6491 5
+ 6510 1
= 6511 6492
all 6512
spec 23 1415 993
spec 6513 433 6514
spec 6509 2409 6515
subst 6485 6500 6486 6506 6516
subst 6485 6486 6431 6499 6517
+ 6430 1989
+ 6483 2417
= 6520 6507
refl 6519
law 6522
subst 6521 1989 2409 2421 6523
+ 1 2417
= 6298 6525
= 6297 1
= 6297 4838
refl 6295
law 6529
subst 6528 2330 1415 2370 6530
subst 6527 6438 6430 6447 6531
refl 6296
law 6533
subst 6526 6295 6430 6532 6534
subst 6299 6519 6482 6524 6535
subst 6299 6482 6431 6518 6536
subst 6299 6431 6300 6481 6537
subst 6299 6300 6285 6429 6538
= 6293 6525
refl 6290
law 6541
subst 6540 6289 6295 993 6542
subst 6294 6296 6285 6539 6543
+ 6040 789
+ 2409 6545
= 1 6293
+ 6545 2409
* 137 1073
+ 6549 1015
+ 6550 1442
= 6551 1
+ 2409 789
+ 6040 6553
+ 6549 6442
+ 6549 1
+ 1442 6556
= 6555 6557
* 433 1428
+ 6559 8
+ 6559 1
+ 5 6561
= 6560 6562
all 6563
spec 34 6040 993
spec 6564 2409 6565
spec 6558 789 6566
+ 789 2409
+ 6040 6568
+ 1015 1442
+ 6549 6570
= 6571 6556
+ 1015 1
+ 1 1015
= 6573 6574
spec 15 789 993
spec 6575 2409 6576
refl 6569
law 6578
subst 6572 6568 6553 6577 6579
+ 6550 1
+ 6549 6573
= 6581 6582
+ 6559 5
+ 6584 1
= 6585 6560
all 6586
spec 23 6040 993
spec 6587 789 6588
spec 6583 2409 6589
subst 6552 6569 6554 6580 6590
subst 6552 6554 6546 6567 6591
+ 6545 1989
+ 6550 2417
= 6594 6581
refl 6593
law 6596
subst 6595 1989 2409 2421 6597
= 6292 1
+ 789 6040
spec 6575 6040 6576
= 6292 6573
spec 2358 122 2359
refl 6289
law 6604
subst 6602 1887 6040 6603 6605
subst 6599 6600 6545 6601 6606
subst 6540 6289 6545 6607 6542
subst 6294 6593 6548 6598 6608
subst 6294 6548 6546 6592 6609
subst 6547 6290 6546 6610 6542
+ 2409 6040
+ 789 6612
+ 1442 6549
+ 1015 6614
= 6615 1
+ 2409 6600
+ 1015 6549
+ 1442 6618
= 6619 6442
refl 6617
law 6621
subst 6620 6600 6545 6601 6622
+ 1015 6442
+ 1442 6573
= 6624 6625
+ 1073 8
+ 1073 1
+ 5 6628
= 6627 6629
all 6630
spec 34 789 993
spec 6631 2409 6632
spec 6626 6040 6633
subst 6616 6617 6546 6623 6634
= 6276 6573
= 6275 1
* 1015 6344
+ 17 137
* 1073 6639
= 6640 1
+ 1989 1887
+ 2417 6291
= 6643 1
+ 2409 1887
+ 1442 6291
= 6646 6442
refl 6645
law 6648
subst 6647 1887 6040 6603 6649
+ 1 6291
= 6643 6651
refl 6642
law 6653
subst 6652 1989 2409 2421 6654
subst 6644 6645 6612 6650 6655
* 1073 25
+ 2417 2356
= 6657 6658
spec 6369 5 6370
spec 6659 122 6660
subst 6641 6642 6612 6656 6661
= 6275 2356
spec 5993 5 5994
refl 6282
law 6665
subst 6663 145 6344 6664 6666
subst 6637 6638 6612 6662 6667
refl 6283
law 6669
subst 6636 6282 6612 6668 6670
subst 6288 6613 6546 6635 6671
subst 6288 6546 6290 6611 6672
subst 6288 6290 6285 6544 6673
mp 6286 6287 6674
intro 6675
mp 6280 6281 6676
intro 6677
mp 6274 993 6678
intro 6679
gen 6680
mp 5947 993 6681
intro 6682
dne 6683
mp 6264 993 6684
intro 6685
gen 6686
mp 5950 993 6687
intro 6688
dne 6689
mp 6256 993 6690
intro 6691
gen 6692
mp 440 993 6693
intro 6694
dne 6695
mp 6249 993 6696
intro 6697
gen 6698
mp 443 993 6699
intro 6700
dne 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
mp 466 6242 6708
intro 6709
+ 122 156
= 469 6711
imp 6712 89
all 6713
imp 6714 89
= 469 156
imp 6716 89
all 6717
imp 6718 89
+ 137 5
= 436 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 1595
imp 887 6725
= 1499 18
imp 6727 89
all 6728
imp 6729 89
imp 6730 1955
imp 1503 6731
all 6732
spec 415 122 993
spec 6733 17 6734
spec 6726 158 6735
= 158 158
spec 6717 5 993
mp 6737 6738 3356
intro 6739
mp 6719 6736 6740
= 316 417
spec 6713 1 993
= 467 1
= 1 6711
refl 417
law 6746
subst 6745 417 418 993 6747
+ 0 467
= 1 6749
= 6749 1
+ 0 1202
spec 3 1202 993
= 6749 2
refl 418
law 6755
subst 6754 316 1202 1231 6756
subst 6751 6752 1202 6753 6757
subst 6750 418 1202 6758 6756
subst 6744 1202 418 6759 1231
subst 6744 418 417 6748 6760
mp 6742 6743 6761
intro 6762
mp 6715 6741 6763
mp 494 993 6764
intro 6765
gen 6766
mp 421 993 6767
intro 6768
dne 6769
mp 398 993 6770
intro 6771
gen 6772
mp 424 993 6773
intro 6774
dne 6775
intro 6776
gen 6777
gen 6778
mp 432 6710 6779
intro 6780
+ 5 17
= 316 6782
imp 6783 89
all 6784
imp 6785 89
= 469 18
imp 6787 89
all 6788
imp 6789 89
imp 6790 883
imp 2112 6791
= 436 18
imp 6793 89
all 6794
imp 6795 89
imp 6796 887
imp 1871 6797
all 6798
spec 410 17 993
spec 6799 1 6800
spec 6792 5 6801
mp 406 6802 993
spec 4577 1 4578
subst 883 8 13 6804 993
mp 6786 6803 6805
intro 6806
intro 6807
gen 6808
gen 6809
gen 6810
mp 416 6781 6811
intro 6812
+ 122 17
= 469 6814
imp 6815 89
all 6816
+ 137 122
+ 6818 1
= 6819 137
imp 6820 89
all 6821
imp 6822 89
spec 102 137 993
subst 1503 0 17 5542 6824
intro 6825
= 123 0
imp 6827 89
all 6828
imp 6829 89
spec 244 17 993
+ 122 137
+ 6832 1
+ 0 137
= 6833 6834
imp 6835 89
all 6836
imp 6837 89
+ 6720 1
+ 0 5
= 6839 6840
imp 6841 89
all 6842
imp 6843 89
= 138 0
imp 6845 89
all 6846
imp 6847 89
imp 6844 6848
+ 433 5
+ 6850 1
= 6851 18
imp 6852 89
all 6853
imp 6854 89
imp 6855 3726
all 6856
spec 176 17 993
spec 6857 0 6858
spec 6849 122 6859
= 6819 6834
imp 6861 89
all 6862
imp 6863 89
= 6833 6818
imp 6865 89
all 6866
imp 6867 89
+ 137 433
+ 6869 1
+ 433 137
= 6870 6871
imp 6872 89
all 6873
imp 6874 89
+ 6871 1
= 6876 5
imp 6877 89
all 6878
imp 6879 89
= 6870 5
imp 6881 89
all 6882
imp 6883 89
imp 6880 6884
imp 6875 6885
+ 0 122
+ 433 789
+ 6888 1
= 6889 17
imp 6890 89
all 6891
imp 6892 89
= 6889 5
imp 6894 89
all 6895
imp 6896 89
imp 118 6897
imp 6893 6898
all 6899
+ 17 122
spec 135 6901 993
spec 6900 6814 6902
spec 6886 6887 6903
= 6901 6814
= 6832 1
imp 6906 6884
spec 120 6901 993
spec 6907 6814 6908
= 1 6818
spec 5993 17 5994
refl 6814
law 6912
subst 6910 6814 6901 6911 6913
mp 6905 6909 6914
mp 6868 6904 6915
= 138 6834
imp 6917 89
all 6918
imp 6919 89
= 6876 433
imp 6921 89
all 6922
imp 6923 89
imp 3730 6880
imp 6924 6925
+ 789 433
+ 6927 1
= 6928 17
imp 6929 89
all 6930
imp 6931 89
= 6928 5
imp 6933 89
all 6934
imp 6935 89
imp 118 6936
imp 6932 6937
all 6938
spec 135 6814 993
spec 6939 122 6940
spec 6926 6887 6941
mp 6823 6942 993
= 122 6887
= 137 1
imp 6945 3730
spec 120 122 993
spec 6946 6887 6947
= 1 6834
spec 3 122 993
refl 6887
law 6951
subst 6949 6887 122 6950 6952
mp 6944 6948 6953
mp 6920 6943 6954
mp 6864 6916 6955
mp 6838 6860 6956
mp 6830 6831 6957
mp 309 6826 6958
intro 6959
all 3217
imp 6961 89
= 6819 434
imp 6963 89
all 6964
imp 6965 89
= 6876 1881
imp 6967 89
all 6968
imp 6969 89
= 3230 5
imp 6971 89
all 6972
imp 6973 89
imp 6974 6880
imp 6970 6975
spec 6939 469 6940
spec 6976 122 6977
= 6814 469
= 6818 1
imp 6980 6880
spec 120 6814 993
spec 6981 469 6982
= 1 434
refl 469
law 6985
subst 6984 469 6814 993 6986
mp 6979 6983 6987
mp 6966 6978 6988
all 3295
imp 6990 89
= 1938 2117
imp 6992 89
all 6993
imp 6994 89
= 3230 2122
imp 6996 89
all 6997
imp 6998 89
+ 2122 1
= 7000 5
imp 7001 89
all 7002
imp 7003 89
imp 7004 6974
imp 6999 7005
+ 1887 1
= 7007 17
imp 7008 89
all 7009
imp 7010 89
= 7007 5
imp 7012 89
all 7013
imp 7014 89
imp 118 7015
imp 7011 7016
all 7017
spec 135 469 993
spec 7018 467 7019
spec 7006 122 7020
= 3722 433
imp 7022 89
all 7023
imp 7024 89
= 4838 789
imp 7026 89
all 7027
imp 7028 89
= 3230 1966
imp 7030 89
all 7031
imp 7032 89
imp 118 7033
imp 7029 7034
= 6573 1015
imp 7036 89
all 7037
imp 7038 89
+ 2330 1
= 7040 1989
imp 7041 89
all 7042
imp 7043 89
imp 118 7044
imp 7039 7045
all 7046
= 6628 122
imp 7048 89
all 7049
imp 7050 89
+ 2417 1
= 7052 158
imp 7053 89
all 7054
imp 7055 89
imp 118 7056
imp 7051 7057
all 7058
all 7059
spec 167 137 993
spec 7060 137 7061
spec 7047 1 7062
spec 7035 5 7063
spec 107 137 993
mp 7025 7064 7065
mp 214 7066 5419
mp 6995 7021 7067
= 2117 1
imp 7069 7004
spec 120 467 993
spec 7070 122 7071
mp 2311 7072 993
mp 6991 7068 7073
mp 6962 6989 7074
mp 6823 6960 7075
mp 1331 993 7076
intro 7077
= 1499 137
imp 7079 89
all 7080
imp 7081 89
spec 7080 1 993
= 4306 6818
+ 1 1966
= 7085 4969
= 1966 137
imp 7086 7087
+ 1 2330
= 7089 13
= 2330 5
imp 7090 7091
all 7092
spec 46 436 993
spec 7093 122 7094
spec 7088 137 7095
= 5656 1
+ 2117 436
+ 2122 1966
= 7099 1
* 433 25
* 789 145
= 7102 1
= 7102 1499
refl 7101
law 7105
subst 7104 25 5 993 7106
subst 7103 434 6818 993 7107
= 1 7102
* 789 123
+ 2122 1499
= 7110 7111
* 1015 8
+ 1989 2435
= 7113 7114
all 7115
spec 74 433 993
spec 7116 17 7117
spec 7112 1 7118
subst 7109 7101 7098 7119 7106
subst 7100 7101 6818 7108 7120
= 5656 7085
= 1 2122
refl 2117
law 7124
subst 7123 2117 137 993 7125
refl 4306
law 7127
subst 7122 137 2117 7126 7128
subst 7097 7098 6818 7121 7129
mp 7084 7096 7130
mp 1328 7083 7131
intro 7132
mp 7082 993 7133
intro 7134
gen 7135
mp 117 993 7136
intro 7137
dne 7138
mp 1331 993 7139
intro 7140
mp 210 7078 7141
intro 7142
dne 7143
mp 1331 993 7144
intro 7145
gen 7146
mp 6817 993 7147
intro 7148
dne 7149
mp 2112 993 7150
intro 7151
gen 7152
mp 397 993 7153
intro 7154
dne 7155
intro 7156
intro 7157
gen 7158
gen 7159
gen 7160
mp 411 6813 7161
intro 7162
mp 378 993 993
intro 7164
intro 7165
mp 380 993 7166
intro 7167
dne 7168
mp 249 993 993
intro 7170
intro 7171
mp 377 7169 7172
intro 7173
dne 7174
mp 249 993 7175
mp 380 993 1158
intro 7177
dne 7178
mp 368 993 7179
mp 862 993 993
intro 7181
intro 7182
mp 864 1861 7183
intro 7184
dne 7185
spec 861 1 7186
mp 372 7187 993
mp 368 7188 993
intro 7189
intro 7190
gen 7191
mp 384 7180 7192
intro 7193
mp 387 7176 7194
intro 7195
intro 7196
gen 7197
gen 7198
gen 7199
mp 394 7163 7200
intro 7201
+ 17 51
+ 7203 1
+ 5 51
= 7204 7205
imp 7206 89
all 7207
imp 7208 89
= 6839 18
imp 7210 89
all 7211
imp 7212 89
imp 7213 3811
all 7214
spec 176 5 993
spec 7215 1 7216
spec 174 51 7217
= 179 7205
imp 7219 89
all 7220
imp 7221 89
= 7204 178
imp 7223 89
all 7224
imp 7225 89
+ 122 51
+ 7227 1
= 7228 272
imp 7229 89
all 7230
imp 7231 89
= 7228 5
imp 7233 89
all 7234
imp 7235 89
imp 4110 7236
imp 7232 7237
+ 1 51
+ 137 51
+ 7240 1
= 7241 17
imp 7242 89
all 7243
imp 7244 89
= 7241 5
imp 7246 89
all 7247
imp 7248 89
imp 118 7249
imp 7245 7250
all 7251
spec 135 7205 993
spec 7252 6 7253
spec 7238 7239 7254
= 7205 6
= 7203 1
imp 7257 7236
spec 120 7205 993
spec 7258 6 7259
+ 51 5
= 1 178
= 178 1
spec 4577 51 4578
= 1 7203
s 5912
+ 17 0
s 7267
= 7268 203
refl 7266
law 7270
subst 7269 5912 5 5914 7271
addS 5 0
law 7273
subst 7257 7266 6 7272 7274
refl 7205
law 7276
subst 7265 7205 6 7275 7277
subst 7263 7205 7261 7264 7278
refl 6
law 7280
subst 7262 6 7261 7279 7281
subst 7257 7261 6 7282 7264
mp 7256 7260 7283
mp 7226 7255 7284
= 7 7205
imp 7286 89
all 7287
imp 7288 89
imp 196 4110
imp 4855 7290
= 568 17
imp 7292 89
all 7293
imp 7294 89
imp 118 4793
imp 7295 7296
all 7297
spec 135 6 993
spec 7298 203 7299
spec 7291 7239 7300
mp 183 7301 993
= 203 7239
= 6 1
imp 7304 196
spec 120 203 993
spec 7305 7239 7306
= 1 7205
spec 15 1 993
spec 14 51 7309
refl 7239
law 7311
subst 7308 7239 260 7310 7312
= 7205 1
s 1802
= 7266 203
add0 1
law 7317
refl 7315
law 7319
subst 7316 1802 1 7318 7320
addS 1 0
law 7322
subst 7314 7315 203 7321 7323
subst 7308 7239 203 7324 7312
subst 7304 7239 260 7310 7325
subst 7304 260 7239 7313 7326
mp 7303 7307 7327
mp 7289 7302 7328
mp 7222 7285 7329
mp 7209 7218 7330
intro 7331
gen 7332
gen 7333
mp 364 7202 7334
intro 7335
imp 328 89
all 7337
imp 7338 89
imp 4503 89
all 7340
imp 7341 89
spec 7340 1 993
imp 541 4503
imp 608 4529
all 7345
imp 4623 4556
all 7347
all 7348
spec 332 122 993
spec 7349 17 7350
spec 7346 5 7351
spec 7344 1 7352
mp 299 7353 993
mp 328 7343 7354
intro 7355
mp 7342 993 7356
intro 7357
gen 7358
mp 301 993 7359
intro 7360
dne 7361
mp 7339 993 7362
intro 7363
gen 7364
mp 304 5445 7365
intro 7366
dne 7367
mp 359 993 7368
intro 7369
= 5 5
imp 201 7371
+ 59 17
= 7373 17
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 196 7378
imp 7379 89
imp 264 7380
imp 7381 89
imp 7372 7382
imp 7383 89
spec 357 5 993
intro 3037
mp 7372 993 7386
mp 7381 7387 5509
intro 7388
mp 7384 7385 7389
intro 7390
mp 359 993 7391
intro 7392
mp 202 7370 7393
intro 7394
dne 7395
gen 7396
gen 7397
mp 361 7336 7398
intro 7399
mp 311 993 5546
mp 294 993 5537
spec 319 5 993
mp 298 993 4638
intro 7404
dne 7405
mp 296 7403 7406
intro 7407
mp 321 7402 7408
intro 7409
intro 7410
mp 325 7401 7411
intro 7412
intro 7413
gen 7414
gen 7415
gen 7416
gen 7417
mp 333 7400 7418
intro 7419
spec 265 1 993
mp 264 7421 993
imp 740 89
all 7423
imp 7424 89
imp 4433 89
all 7426
imp 7427 89
subst 335 5 203 993 3037
= 7 178
imp 7430 89
all 7431
imp 7432 89
+ 4871 5
= 7434 137
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 89
all 7442
spec 289 1 993
spec 288 17 7444
+ 4883 1
= 7446 433
imp 7447 89
imp 4094 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
= 7 569
imp 7457 89
all 7458
imp 7459 89
+ 574 1
= 7461 789
imp 7462 89
imp 7460 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
spec 7469 1 993
= 179 272
imp 7473 89
all 7474
imp 7475 89
imp 7476 7436
imp 7477 89
spec 7451 5 993
mp 7476 993 993
mp 7435 7480 993
intro 7481
mp 7478 7479 7482
intro 7483
mp 7453 7472 7484
intro 7485
mp 7471 993 7486
intro 7487
gen 7488
mp 7437 993 7489
intro 7490
dne 7491
intro 7492
mp 7438 993 993
intro 7494
intro 7495
mp 7440 993 7496
intro 7497
dne 7498
mp 7438 7493 7499
intro 7500
mp 7433 993 993
intro 7502
intro 7503
mp 7440 993 7504
intro 7505
dne 7506
mp 7433 7501 7507
intro 7508
mp 7441 7509 993
mp 7456 993 7510
intro 7511
gen 7512
mp 7443 7445 7513
intro 7514
dne 7515
subst 7428 203 5 7429 7516
mp 7425 993 7517
intro 7518
gen 7519
mp 206 7422 7520
intro 7521
dne 7522
intro 7523
gen 7524
gen 7525
mp 308 7420 7526
intro 7527
= 278 178
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 276 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 288 7538
all 7539
= 7434 0
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7433 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
ind 288
+ 58 0
= 7552 0
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 270 7557
imp 7558 89
spec 7548 0 993
spec 270 1 993
mp 270 993 7561
* 203 0
+ 7563 0
= 7564 0
spec 7554 0 993
* 6 0
+ 7567 0
= 7568 1
mul0 203
law 7570
add0 7563
law 7572
subst 7569 7563 0 7571 7573
mp 7565 7566 7574
intro 7575
mp 7556 7562 7576
intro 7577
mp 7559 7560 7578
intro 7579
mp 7550 7551 7580
+ 577 5
= 7582 272
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 4094 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
mp 282 993 993
intro 7593
intro 7594
mp 284 993 7595
intro 7596
dne 7597
* 569 1
+ 7599 5
= 7600 567
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7460 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
= 6 272
imp 7611 89
s 178
+ 7613 1
= 7614 567
imp 7615 89
all 7616
imp 7617 89
+ 577 178
= 7619 272
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
spec 7608 6 993
= 179 567
imp 7628 89
all 7629
imp 7630 89
imp 7263 89
s 272
+ 7633 1
= 7634 5
imp 7635 89
all 7636
imp 7637 89
imp 7632 7638
imp 4110 7639
spec 220 6 993
spec 7640 272 7641
mp 7631 7642 993
mp 7612 7643 993
mp 7618 993 7644
+ 277 6
= 7646 178
spec 7621 1 993
+ 574 178
= 7649 1
s 278
+ 574 17
s 7652
= 7653 203
refl 7651
law 7655
subst 7654 278 17 993 7656
addS 277 5
law 7658
subst 7650 7651 178 7657 7659
mp 7647 7648 7660
intro 7661
mp 7623 7645 7662
intro 7663
mp 7626 7627 7664
intro 7665
mp 7610 993 7666
intro 7667
+ 577 0
= 7669 272
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 4789 7674
imp 7675 89
spec 7608 0 993
spec 270 122 993
mp 4789 993 7678
* 272 203
+ 7680 0
= 7681 178
spec 7671 203 993
+ 5302 0
= 7684 1
+ 277 272
= 5145 1
+ 64 1
+ 64 178
= 7688 7689
= 1 567
subst 7262 6 272 993 7281
refl 272
law 7693
subst 7691 272 6 7692 7694
+ 58 6
refl 7696
law 7697
subst 7690 6 272 7695 7698
subst 7687 7646 178 7660 7699
mulS 272 1
law 7701
add0 7680
law 7703
subst 7685 7680 7686 7702 7704
subst 7685 7686 178 7700 7705
mp 7682 7683 7706
intro 7707
mp 7673 7679 7708
intro 7709
mp 7676 7677 7710
intro 7711
mp 7610 993 7712
intro 7713
mp 7612 7668 7714
intro 7715
dne 7716
mp 7610 993 7717
intro 7718
gen 7719
mp 281 7598 7720
intro 7721
dne 7722
intro 7723
mp 276 993 993
intro 7725
intro 7726
mp 284 993 7727
intro 7728
dne 7729
mp 276 7724 7730
mp 7592 993 7731
intro 7732
gen 7733
mp 287 993 7734
intro 7735
dne 7736
intro 7737
gen 7738
mp 7540 7581 7739
gen 7740
mp 290 7528 7741
intro 7742
gen 5533
mp 271 7743 7744
intro 7745
spec 208 1 993
mp 202 7747 5507
intro 7748
gen 7749
mp 266 7746 7750
intro 7751
mp 102 993 3044
spec 92 1 993
mp 92 993 7754
intro 993
intro 7756
gen 7757
mp 252 7755 7758
intro 7759
mp 255 7753 7760
intro 7761
gen 7762
mp 259 7752 7763
intro 7764
spec 224 1 993
spec 223 0 7766
mp 243 7767 993
mp 112 7768 3745
intro 7769
gen 7770
mp 245 7765 7771
intro 7772
imp 127 89
= 231 230
= 123 137
imp 7776 89
all 7777
imp 7778 89
= 230 1883
imp 7780 4146
imp 7779 7781
= 1883 231
imp 7783 609
imp 3811 7784
all 7785
spec 236 5 993
spec 7786 17 7787
spec 7782 1 7788
imp 3719 89
imp 7790 4077
spec 216 17 993
spec 7791 5 7792
mp 7774 7793 993
mp 687 7789 7794
* 122 6
= 1 7796
refl 230
law 7798
subst 7797 230 231 993 7799
mp 7775 7795 7800
subst 335 5 17 7801 3037
mp 37 993 7802
intro 7803
= 1883 230
imp 7805 3437
imp 142 7806
= 2313 231
imp 7808 4704
imp 3726 7809
all 7810
spec 236 17 993
spec 7811 5 7812
spec 7807 1 7813
mp 127 7814 993
mp 232 7815 993
mp 37 993 7816
intro 7817
mp 7774 7804 7818
intro 7819
dne 7820
intro 7821
gen 7822
gen 7823
gen 7824
mp 240 7773 7825
intro 7826
* 1 6
= 7828 0
= 137 138
+ 137 0
= 1 7831
refl 4463
law 7833
subst 7832 4463 122 4465 7834
subst 7830 0 1 3672 7835
subst 6945 123 17 993 7836
intro 7837
= 7688 0
= 2723 0
imp 7840 201
spec 228 64 993
spec 7841 1 7842
+ 1136 5
= 7844 1
* 5 178
= 1 7846
mulS 1 5
law 7848
refl 7828
law 7850
subst 7847 7828 7688 7849 7851
subst 7845 7828 0 993 7852
mp 7839 7843 7853
mp 201 7838 7854
intro 7855
+ 7796 7828
+ 7796 0
= 7857 7858
+ 1 7846
= 7860 1802
= 7846 0
imp 7861 7862
* 17 272
+ 1 7864
= 7865 13
= 7864 5
imp 7866 7867
all 7868
spec 46 7828 993
spec 7869 0 7870
spec 7863 7796 7871
* 137 178
+ 7873 7846
= 7874 1
* 123 6
* 6720 178
= 7877 1
* 17 6
* 122 178
= 7880 1
+ 7873 0
= 1 7882
add0 7796
law 7884
refl 7858
law 7886
subst 7883 7858 7796 7885 7887
= 1 7873
refl 7796
law 7890
subst 7889 7796 7879 993 7891
subst 7881 7796 7858 7888 7892
* 1 178
= 7877 7894
refl 7876
law 7896
subst 7895 123 17 993 7897
subst 7878 7879 7858 7893 7898
+ 1195 122
+ 64 7900
+ 1 7901
= 1 7877
* 6375 7261
+ 5 137
+ 51 17
* 7905 7906
= 7907 1
+ 1 64
+ 7909 7900
+ 5 1136
+ 7911 1
+ 5 2723
= 7912 7913
spec 23 1 993
spec 22 64 7915
spec 7914 7900 7916
* 1 7261
* 122 7261
+ 7918 7919
* 5 7906
* 137 7906
+ 7921 7922
= 7923 1
+ 7909 7919
+ 7911 7922
= 7926 7912
= 7922 1
+ 122 1195
spec 5993 1195 5994
+ 3796 158
* 137 51
+ 7932 156
= 7933 1
+ 122 158
+ 137 156
= 7936 138
refl 7935
law 7938
subst 7937 158 1195 2079 7939
+ 1 156
= 7933 7941
spec 53 122 993
refl 7931
law 7944
subst 7942 3796 122 7943 7945
subst 7934 7935 7929 7940 7946
* 137 260
+ 7932 469
= 7948 7949
* 433 8
+ 434 436
= 7951 7952
all 7953
spec 74 122 993
spec 7954 51 7955
spec 7950 5 7956
subst 7928 7931 7929 7947 7957
subst 7928 7929 7900 7930 7958
refl 7925
law 7960
subst 7927 7919 7900 7959 7961
+ 1 7922
= 7923 7963
= 7921 1
+ 52 64
+ 3815 1136
+ 1 1136
= 7967 7968
spec 53 1 993
refl 7966
law 7971
subst 7969 52 1 7970 7972
* 5 260
+ 3815 59
= 7974 7975
spec 74 1 993
spec 73 51 7977
spec 7976 5 7978
subst 7965 7966 7909 7973 7979
refl 7920
law 7981
subst 7964 7918 7909 7980 7982
subst 7924 7925 7910 7962 7983
* 7905 1
+ 59 469
= 7985 7986
spec 80 1 993
spec 79 122 7988
spec 7987 7261 7989
subst 7908 7920 7910 7984 7990
subst 7908 7910 7902 7917 7991
* 6375 6
* 7905 178
= 7994 7985
refl 7993
law 7996
subst 7995 6 7261 7279 7997
spec 5993 1 5994
subst 7895 123 6375 7999 7897
subst 7878 7993 7904 7998 8000
subst 7878 7904 7902 7992 8001
subst 7903 7876 7902 8002 7897
+ 7900 7909
+ 808 137
+ 8005 7911
= 8006 1
+ 64 122
+ 1 8008
+ 1195 8009
+ 1136 137
+ 5 8011
+ 808 8012
= 8013 1
+ 1195 8008
+ 1 8015
+ 808 8011
+ 5 8017
= 8018 8
+ 808 2723
+ 808 1
+ 1136 8021
= 8020 8022
+ 1509 8
+ 1509 1
+ 5 8025
= 8024 8026
all 8027
spec 34 1195 993
spec 8028 64 8029
spec 8023 122 8030
refl 8016
law 8032
subst 8019 8015 7901 8031 8033
+ 808 8
+ 5 8021
= 8035 8036
spec 8028 1 8029
spec 8037 8008 8038
subst 8014 8016 7902 8034 8039
+ 122 7909
+ 1195 8041
+ 137 7911
+ 808 8043
= 8044 8021
= 8043 1
+ 122 64
+ 1 8047
+ 137 1136
+ 5 8049
= 8050 8
spec 5993 64 5994
refl 8048
law 8053
subst 8051 8047 8008 8052 8054
+ 137 8
+ 5 138
= 8056 8057
+ 433 8
+ 5 3722
= 8059 8060
all 8061
spec 34 122 993
spec 8062 1 8063
spec 8058 64 8064
subst 8046 8048 8009 8055 8065
refl 8042
law 8067
subst 8045 8041 8009 8066 8068
+ 8005 1
+ 808 138
= 8070 8071
+ 1509 5
+ 8073 1
= 8074 8024
all 8075
spec 23 1195 993
spec 8076 122 8077
spec 8072 7909 8078
subst 8007 8042 8010 8069 8079
subst 8007 8010 7902 8040 8080
+ 7900 7828
+ 8005 7846
= 8083 8070
= 7846 1
= 7846 59
subst 8086 6 7261 7279 7851
subst 8085 7918 7909 7980 8087
refl 8082
law 8089
subst 8084 7828 7909 8088 8090
= 7874 7860
= 7873 1
= 7873 469
subst 8094 6 7261 7279 7891
subst 8093 7919 7900 7959 8095
refl 7857
law 8097
subst 8092 7796 7900 8096 8098
subst 7875 8082 8004 8091 8099
subst 7875 8004 7902 8081 8100
subst 7875 7902 7876 8003 8101
subst 7875 7876 7858 7899 8102
mp 7859 7872 8103
mp 7829 7856 8104
mp 3437 993 8105
intro 8106
gen 8107
mp 126 993 8108
intro 8109
dne 8110
intro 8111
intro 8112
gen 8113
gen 8114
gen 8115
mp 237 7827 8116
intro 8117
+ 5 203
= 8119 0
= 203 0
imp 8120 8121
imp 227 8122
all 8123
= 1802 0
imp 8125 826
ind 227
mp 8126 8127 5500
= 9 0
nz 8
law 8130
s 18
= 8132 1
+ 17 6
= 1 8134
addS 5 1
law 8136
refl 8119
law 8138
subst 8135 8119 9 8137 8139
subst 8133 8119 0 993 8140
mp 8129 8131 8141
intro 8142
dne 8143
intro 8144
intro 8145
gen 8146
mp 8124 8128 8147
gen 8148
mp 229 8118 8149
intro 8150
= 179 17
imp 8152 89
all 8153
imp 8154 89
spec 191 5 993
spec 7298 1 7299
spec 4112 5 8157
imp 611 4110
imp 131 8159
spec 220 5 993
spec 8160 1 8161
mp 118 8162 993
mp 197 8163 993
mp 196 8158 8164
mp 214 8165 993
mp 8155 8156 8166
intro 8167
dne 8168
intro 8169
intro 8170
gen 8171
gen 8172
mp 225 8151 8173
intro 8174
mp 202 7747 993
= 568 122
imp 8177 89
all 8178
imp 8179 89
spec 8178 1 993
+ 567 5
= 8182 1
= 1 143
refl 145
law 8185
subst 8184 145 17 993 8186
subst 310 17 145 8187 5541
= 8182 138
+ 51 6375
+ 122 203
+ 137 6
= 1 8192
= 8192 1
+ 122 260
+ 137 7261
= 8196 1
+ 51 123
+ 51 6720
= 8199 260
refl 8198
law 8201
subst 8200 123 6375 7999 8202
+ 137 260
+ 51 138
= 8204 8205
spec 8062 51 8063
spec 8206 1 8207
subst 8197 8198 8190 8203 8208
= 8192 138
refl 8191
law 8211
subst 8210 203 260 7326 8212
subst 8194 8195 8190 8209 8213
subst 8193 8191 8190 8214 8212
+ 51 122
+ 8216 1
+ 51 137
+ 8218 5
= 8219 1
+ 8218 1
= 8221 8205
+ 7261 1
+ 51 8
= 8223 8224
all 8225
spec 23 51 993
spec 8226 122 8227
spec 8222 1 8228
subst 8220 8198 8190 8203 8229
= 8182 13
= 567 1
spec 5993 51 5994
= 1 7240
= 7240 1
s 4463
s 7831
= 8237 203
refl 8236
law 8239
subst 8238 4463 122 4465 8240
addS 122 0
law 8242
subst 8235 8236 272 8241 8243
refl 7227
law 8245
subst 8234 7227 272 8244 8246
subst 8232 7227 8216 8233 8247
refl 589
law 8249
subst 8231 272 8216 8248 8250
subst 8183 8217 8190 8230 8251
subst 8183 8190 8191 8215 8252
subst 8189 203 5 7429 8253
subst 8183 145 17 8188 8254
mp 4103 8181 8255
intro 8256
mp 8180 993 8257
intro 8258
gen 8259
mp 206 8176 8260
intro 8261
dne 8262
mp 4106 993 8263
intro 8264
= 122 123
= 1 4463
add0 17
law 8268
refl 7267
law 8270
subst 8267 7267 17 8269 8271
subst 8266 0 1 3672 8272
subst 3480 25 5 993 8273
mp 37 993 8274
intro 8275
dne 8276
mp 4106 993 8277
intro 8278
mp 202 8265 8279
intro 8280
dne 8281
mp 4106 993 8282
intro 8283
gen 8284
mp 117 993 8285
intro 8286
dne 8287
intro 8288
intro 8289
gen 8290
gen 8291
mp 221 8175 8292
intro 8293
imp 196 89
= 8 178
imp 8296 89
all 8297
imp 8298 89
imp 8295 8299
all 8300
imp 216 8301
all 8302
imp 112 89
imp 8304 243
all 8305
ind 216
mp 112 993 3745
intro 8308
dne 8309
intro 8310
gen 8311
mp 8306 8307 8312
= 8 567
imp 8314 89
all 8315
imp 8316 89
spec 185 1 993
spec 184 17 8318
spec 7791 1 993
imp 3719 4821
spec 185 17 993
spec 8321 1 8322
mp 131 8323 993
subst 4793 203 5 7429 8324
mp 4106 993 8325
intro 8326
mp 5415 8320 8327
mp 3635 8319 8328
subst 8317 203 5 7429 8329
mp 4008 993 8330
intro 8331
gen 8332
mp 206 8176 8333
intro 8334
dne 8335
mp 8299 993 8336
intro 8337
= 8 272
imp 8339 89
all 8340
imp 8341 89
spec 112 6 993
subst 8342 0 1 3672 8343
mp 8299 993 8344
intro 8345
mp 202 8338 8346
intro 8347
dne 8348
intro 8349
gen 8350
intro 8351
gen 8352
mp 8303 8313 8353
mp 217 8294 8354
intro 8355
imp 8121 89
= 6 203
imp 8358 89
all 8359
imp 8360 89
imp 8357 8361
imp 208 8362
all 8363
imp 826 89
= 0 203
imp 8366 89
all 8367
imp 8368 89
imp 8365 8369
ind 208
mp 826 993 2803
intro 8372
dne 8373
intro 8374
mp 8370 8371 8375
= 203 203
spec 8359 1 993
refl 203
law 8379
mp 8377 8378 8380
intro 8381
intro 8382
intro 8383
gen 8384
mp 8364 8376 8385
mp 209 8356 8386
intro 8387
mp 196 8158 993
spec 120 1 993
spec 119 5 8390
subst 335 5 1 993 3037
mp 2696 8391 8392
mp 214 8389 8393
mp 8155 8156 8394
intro 8395
intro 8396
gen 8397
gen 8398
mp 200 8388 8399
intro 8400
nz 1
law 8402
= 8119 5912
+ 1 6
= 8405 1802
= 6 0
imp 8406 8407
+ 1 178
= 8409 13
= 178 5
imp 8410 8411
all 8412
spec 46 203 993
spec 8413 0 8414
spec 8408 5 8415
= 8134 1
+ 178 5
= 8418 1
= 1 7267
refl 5912
law 8421
subst 8420 5912 5 5914 8422
subst 8419 5 5912 8423 993
+ 51 13
= 1 8418
+ 7906 5
= 8427 1
+ 51 18
= 8429 260
refl 8224
law 8431
subst 8430 8 13 6804 8432
+ 7906 1
+ 51 25
= 8434 8435
spec 8226 5 8227
spec 8436 1 8437
subst 8428 8224 8425 8433 8438
= 8418 13
refl 7
law 8441
subst 8440 6 7261 7279 8442
subst 8419 8223 8425 8439 8443
subst 8426 7 8425 8444 8442
+ 5 260
+ 17 7261
= 8447 1
+ 17 260
= 8449 8435
+ 122 8
+ 5 123
= 8451 8452
all 8453
spec 34 5 993
spec 8454 51 8455
spec 8450 1 8456
subst 8448 8224 8425 8433 8457
= 8134 25
subst 8459 203 260 7326 8139
subst 8417 8446 8425 8458 8460
subst 8417 8425 7 8445 8461
subst 8417 7 5912 8424 8462
mp 8404 8416 8463
mp 8121 8403 8464
mp 89 993 8465
intro 8466
gen 8467
mp 189 993 8468
intro 8469
dne 8470
intro 8471
gen 8472
mp 192 8401 8473
intro 8474
spec 4853 1 993
+ 272 5
= 8477 203
= 1 145
refl 25
law 8480
subst 8479 25 5 993 8481
subst 335 5 25 8482 3037
= 8477 1
+ 51 42
s 25
s 145
= 1 8487
= 8487 1
+ 42 51
+ 6344 51
= 8491 1
+ 1 7906
= 8446 8224
spec 34 1 993
spec 33 51 8495
spec 8494 17 8496
+ 1 7203
+ 5 7227
= 8499 8
spec 6376 51 6377
refl 8498
law 8502
subst 8500 7203 7906 8501 8503
+ 6344 1
= 8505 8452
spec 22 17 7915
spec 8506 51 8507
subst 8492 8498 8493 8504 8508
subst 8492 8493 8485 8497 8509
s 42
= 1 8491
+ 42 0
s 8513
+ 6344 0
s 8515
= 8516 203
add0 42
law 8518
refl 8514
law 8520
subst 8517 8513 42 8519 8521
addS 42 0
law 8523
subst 8492 8514 8511 8522 8524
refl 8490
law 8526
subst 8512 8490 8511 8525 8527
= 8487 203
refl 8486
law 8530
subst 8529 25 42 6378 8531
subst 8489 8511 8490 8528 8532
subst 8489 8490 8485 8510 8533
subst 8488 8486 8485 8534 8531
+ 8216 5
= 8536 1
+ 51 145
= 8538 260
refl 8435
law 8540
subst 8539 25 42 6378 8541
= 8217 8198
spec 8226 17 8227
spec 8543 1 8544
subst 8537 8435 8485 8542 8545
= 8477 13
= 272 1
= 1 7227
= 7227 1
= 8236 203
refl 7268
law 8552
subst 8551 7267 17 8269 8553
addS 17 0
law 8555
subst 8550 7268 178 8554 8556
refl 7203
law 8558
subst 8549 7203 178 8557 8559
subst 8548 7203 7906 8501 8560
refl 179
law 8562
subst 8547 178 7906 8561 8563
subst 8484 8434 8485 8546 8564
subst 8484 8485 8486 8535 8565
subst 8478 25 5 8483 8566
mp 180 8476 8567
intro 8568
mp 4855 993 8569
intro 8570
gen 8571
mp 117 993 8572
intro 8573
dne 8574
intro 8575
gen 8576
gen 8577
mp 186 8475 8578
intro 8579
spec 140 1 993
+ 123 5
= 8582 18
= 6839 123
= 6720 122
imp 8584 8585
+ 433 17
+ 8587 1
= 8588 8
= 8587 5
imp 8589 8590
all 8591
spec 40 123 993
spec 8592 17 8593
spec 8586 5 8594
+ 6720 17
= 8596 1
+ 1 6344
+ 143 5
= 1 8599
= 8599 1
+ 6639 5
= 8602 1
+ 5 6375
spec 8454 1 8455
spec 32 122 8605
+ 17 6720
= 8607 25
refl 8452
law 8609
subst 8608 123 6375 7999 8610
+ 6639 1
+ 17 138
= 8612 8613
= 169 8451
all 8615
spec 23 5 993
spec 8616 122 8617
spec 8614 1 8618
subst 8603 8452 8604 8611 8619
subst 8603 8604 8598 8606 8620
= 8599 13
refl 169
law 8623
subst 8622 145 6344 6664 8624
subst 8601 8505 8598 8621 8625
subst 8600 169 8598 8626 8624
+ 6375 5
+ 7905 17
= 8629 1
+ 1 145
+ 5 143
= 8632 8
refl 8631
law 8634
subst 8633 145 6344 6664 8635
+ 7905 1
= 8637 8057
spec 22 122 7915
spec 8638 5 8639
subst 8630 8631 8598 8636 8640
= 8596 42
refl 8582
law 8643
subst 8642 123 6375 7999 8644
subst 8597 8628 8598 8641 8645
subst 8597 8598 169 8627 8646
subst 8597 169 18 993 8647
mp 8583 8595 8648
mp 124 8581 8649
intro 8650
mp 142 993 8651
intro 8652
gen 8653
mp 172 993 8654
intro 8655
dne 8656
intro 8657
gen 8658
gen 8659
gen 8660
mp 177 8580 8661
intro 8662
= 3204 156
imp 8664 89
all 8665
imp 8666 89
+ 2040 1
= 8668 1691
imp 8669 89
all 8670
imp 8671 89
+ 1195 469
+ 1691 8673
= 8674 156
spec 8670 8673 993
+ 808 64
+ 2040 8677
= 8678 1202
+ 789 17
= 1 8680
refl 6850
law 8682
subst 8681 6850 137 993 8683
subst 4517 137 6850 8684 4983
* 8680 5
+ 808 8686
+ 2040 8687
* 8680 1
= 8688 8689
= 1 6720
refl 123
law 8692
subst 8691 123 17 993 8693
subst 310 17 123 8694 5541
= 8688 1
+ 1195 1509
+ 1492 8697
+ 64 8698
* 6850 123
* 8680 6720
= 1 8701
= 8701 1
+ 5 433
* 8704 6375
+ 17 789
* 8706 7905
= 8707 1
+ 64 1195
+ 1492 1509
+ 8709 8710
+ 1136 808
+ 2201 1514
+ 8712 8713
= 8714 1
+ 1195 8710
+ 64 8716
+ 808 8713
+ 1136 8718
= 8719 2723
+ 2201 1
+ 808 8721
+ 2201 8021
= 8722 8723
spec 8028 1492 8029
spec 8724 1509 8725
refl 8717
law 8727
subst 8720 8716 8698 8726 8728
+ 8712 1
= 8730 8022
+ 813 5
+ 8732 1
+ 813 8
= 8733 8734
all 8735
spec 23 64 993
spec 8736 1195 8737
spec 8731 8710 8738
subst 8715 8717 8699 8729 8739
* 5 6375
* 433 6375
+ 8741 8742
* 17 7905
* 789 7905
+ 8744 8745
= 8746 1
+ 8709 8742
+ 8712 8745
= 8749 8730
= 8745 1
+ 436 1691
+ 1966 2040
= 8753 1
+ 1492 1691
+ 2201 2040
= 8756 8721
refl 8755
law 8758
subst 8757 1691 1509 2046 8759
+ 1 2040
= 8753 8761
refl 8752
law 8763
subst 8762 436 1492 2291 8764
subst 8754 8755 8710 8760 8765
* 789 8
+ 1966 1499
= 8767 8768
spec 7116 1 7117
spec 8769 122 8770
subst 8751 8752 8710 8766 8771
refl 8748
law 8773
subst 8750 8742 8710 8772 8774
+ 1 8745
= 8746 8776
= 8744 1
+ 59 1195
+ 69 808
+ 1 808
= 8780 8781
refl 8779
law 8783
subst 8782 59 64 1795 8784
* 122 8
+ 158 316
= 8786 8787
all 8788
spec 74 5 993
spec 8789 1 8790
spec 72 122 8791
subst 8778 8779 8709 8785 8792
refl 8743
law 8794
subst 8777 8741 8709 8793 8795
subst 8747 8748 8711 8775 8796
* 8706 1
+ 70 1499
= 8798 8799
* 145 1
+ 316 59
= 8801 8802
all 8803
spec 80 5 993
spec 8804 433 8805
spec 8800 6375 8806
subst 8708 8743 8711 8797 8807
subst 8708 8711 8699 8740 8808
* 8704 123
* 8706 6720
= 8811 8798
refl 8810
law 8813
subst 8812 123 6375 7999 8814
* 1 6720
= 8701 8816
spec 6445 5 6446
refl 8700
law 8819
subst 8817 6850 8704 8818 8820
subst 8703 8810 8705 8815 8821
subst 8703 8705 8699 8809 8822
subst 8702 8700 8699 8823 8820
+ 1492 1195
+ 64 8825
+ 1509 8826
+ 2201 808
+ 1136 8828
+ 1514 8829
= 8830 1
+ 1509 8825
+ 64 8832
+ 1514 8828
+ 1136 8834
= 8835 2723
= 8834 1
+ 1509 1195
+ 1492 8838
+ 1514 808
+ 2201 8840
= 8841 8721
+ 1514 1
+ 1 1514
= 8843 8844
spec 15 1509 993
spec 8845 1195 8846
refl 8839
law 8848
subst 8842 8838 8697 8847 8849
+ 1514 8721
+ 2201 8843
= 8851 8852
+ 2343 8
+ 2343 1
+ 5 8855
= 8854 8856
all 8857
spec 34 1509 993
spec 8858 1492 8859
spec 8853 1195 8860
subst 8837 8839 8698 8850 8861
refl 8833
law 8863
subst 8836 8832 8698 8862 8864
+ 1514 2723
+ 1136 8843
= 8866 8867
spec 8858 64 8859
spec 8868 8825 8869
subst 8831 8833 8699 8865 8870
* 6850 1
+ 1195 8872
+ 1509 8873
+ 1514 8687
= 8875 8843
= 8687 1
+ 64 1492
+ 1195 8878
+ 1136 2201
+ 808 8880
= 8881 1
+ 1195 1492
+ 64 8883
+ 808 2201
+ 1136 8885
= 8886 2723
= 8021 8781
spec 15 1195 993
spec 8888 1492 8889
refl 8884
law 8891
subst 8887 8883 8825 8890 8892
spec 8023 1492 8030
subst 8882 8884 8826 8893 8894
= 8687 8021
= 8686 1
* 8704 1
* 8706 5
= 8899 1
+ 59 436
+ 69 1966
= 8902 1
+ 64 436
+ 1136 1966
= 8905 2723
refl 8904
law 8907
subst 8906 436 1492 2291 8908
= 8902 7085
refl 8901
law 8911
subst 8910 59 64 1795 8912
subst 8903 8904 8878 8909 8913
spec 8800 1 8806
subst 8900 8901 8878 8914 8915
= 8686 64
refl 8872
law 8918
subst 8917 6850 8704 8818 8919
subst 8897 8898 8878 8916 8920
refl 8873
law 8922
subst 8896 8872 8878 8921 8923
subst 8877 8879 8826 8895 8924
refl 8874
law 8926
subst 8876 8873 8826 8925 8927
+ 1 8687
= 8688 8929
+ 1691 8873
refl 8931
law 8932
subst 8930 1691 1509 2046 8933
subst 8696 8874 8827 8928 8934
subst 8696 8827 8699 8871 8935
subst 8696 8699 8700 8824 8936
subst 8690 123 17 8695 8937
subst 8679 6850 137 8685 8938
mp 8675 8676 8939
intro 8940
mp 8672 993 8941
intro 8942
gen 8943
mp 126 993 8944
intro 8945
dne 8946
mp 8667 993 8947
intro 8948
gen 8949
mp 141 993 8950
intro 8951
dne 8952
intro 8953
intro 8954
gen 8955
gen 8956
gen 8957
gen 8958
mp 168 8663 8959
intro 8960
+ 433 122
+ 8962 1
= 8963 143
imp 8964 89
all 8965
imp 8966 89
+ 789 137
+ 8968 1
= 8969 8962
imp 8970 89
all 8971
imp 8972 89
+ 8962 8
= 8974 143
spec 8971 8 993
+ 8968 18
= 8977 6375
+ 8680 1
= 8977 8979
= 8977 1
+ 122 433
+ 5 8982
+ 1 8983
+ 6850 123
+ 8680 6720
= 1 8986
= 8986 1
+ 8704 6375
+ 8706 7905
= 8990 1
+ 1 8982
+ 5 8992
spec 32 8982 8605
+ 433 6375
+ 5 8995
+ 789 7905
+ 17 8997
= 8998 25
= 8997 1
+ 1 8962
+ 5 8968
= 9002 8
spec 6445 122 6446
refl 9001
law 9005
subst 9003 8962 8982 9004 9006
+ 1015 8
+ 5 6573
= 9008 9009
all 9010
spec 34 433 993
spec 9011 1 9012
spec 6335 122 9013
subst 9000 9001 8992 9007 9014
refl 8996
law 9016
subst 8999 8995 8992 9015 9017
+ 8706 1
+ 17 4838
= 9019 9020
spec 8616 433 8617
spec 9021 6375 9022
subst 8991 8996 8993 9018 9023
subst 8991 8993 8984 8994 9024
+ 8704 123
+ 8706 6720
= 9027 9019
refl 9026
law 9029
subst 9028 123 6375 7999 9030
+ 1 6720
= 8986 9032
refl 8985
law 9034
subst 9033 6850 8704 8818 9035
subst 8988 9026 8989 9031 9036
subst 8988 8989 8984 9025 9037
subst 8987 8985 8984 9038 9035
+ 8982 13
+ 137 789
+ 9041 6782
= 9042 1
+ 1 8704
+ 122 9044
+ 5 8706
+ 137 9046
= 9047 1
+ 122 8704
+ 1 9049
+ 137 8706
+ 5 9051
= 9052 8
+ 137 25
= 9054 8613
spec 8062 5 8063
spec 9055 433 9056
refl 9050
law 9058
subst 9053 9049 8983 9057 9059
spec 8058 8704 8064
subst 9048 9050 8984 9060 9061
+ 433 13
+ 122 9063
+ 789 6782
+ 137 9065
= 9066 138
= 9065 1
+ 1 6850
+ 5 8680
= 9070 8
refl 9069
law 9072
subst 9071 6850 8704 8818 9073
spec 6335 5 9013
subst 9068 9069 9044 9074 9075
refl 9064
law 9077
subst 9067 9063 9044 9076 9078
+ 9041 1
+ 137 4838
= 9080 9081
= 6851 8059
all 9083
spec 23 122 993
spec 9084 433 9085
spec 9082 13 9086
subst 9043 9064 9045 9079 9087
subst 9043 9045 8984 9062 9088
+ 8982 8
+ 9041 18
= 9091 9080
refl 9090
law 9093
subst 9092 8 13 6804 9094
+ 1 18
= 8977 9096
refl 8974
law 9098
subst 9097 8962 8982 9004 9099
subst 8981 9090 9040 9095 9100
subst 8981 9040 8984 9089 9101
subst 8981 8984 8985 9039 9102
subst 8980 123 17 8695 9103
subst 8978 6850 137 8685 9104
mp 8975 8976 9105
intro 9106
mp 8973 993 9107
intro 9108
gen 9109
mp 126 993 9110
intro 9111
dne 9112
mp 8967 993 9113
intro 9114
gen 9115
mp 141 993 9116
intro 9117
dne 9118
intro 9119
intro 9120
gen 9121
gen 9122
gen 9123
gen 9124
mp 155 8961 9125
intro 9126
= 8056 17
spec 3856 8 993
+ 433 18
= 9130 1
= 9130 13
= 1 8587
refl 6720
law 9134
subst 9133 6720 122 993 9135
subst 3365 122 6720 9136 3367
+ 1 7905
+ 8587 5
= 1 9139
= 9139 1
+ 17 433
+ 9142 5
= 9143 1
+ 5 4969
spec 32 137 8605
+ 17 6850
= 9147 25
spec 6102 1 6103
refl 8057
law 9150
subst 9148 138 4969 9149 9151
+ 9142 1
+ 17 3722
= 9153 9154
spec 8616 137 8617
spec 9155 1 9156
subst 9144 8057 9145 9152 9157
subst 9144 9145 9138 9146 9158
= 9139 13
spec 6102 5 6103
refl 6839
law 9162
subst 9160 6720 7905 9161 9163
subst 9141 8637 9138 9159 9164
subst 9140 6839 9138 9165 9163
+ 137 13
+ 433 6782
= 9168 1
+ 5 8587
= 9170 8
refl 9032
law 9172
subst 9171 6720 7905 9161 9173
spec 6336 1 6337
spec 8061 5 9175
subst 9169 9032 9138 9174 9176
= 9130 3722
refl 8056
law 9179
subst 9178 8 13 6804 9180
subst 9131 9167 9138 9177 9181
subst 9131 9138 6839 9166 9182
subst 9132 6720 122 9137 9183
subst 9131 123 17 8695 9184
mp 9128 9129 9185
intro 9186
mp 3858 993 9187
intro 9188
gen 9189
mp 126 993 9190
intro 9191
dne 9192
mp 3811 993 9193
intro 9194
gen 9195
mp 126 993 9196
intro 9197
dne 9198
intro 9199
intro 9200
gen 9201
gen 9202
gen 9203
mp 136 9127 9204
intro 9205
= 5912 1
spec 116 0 993
= 7267 1
subst 9209 5 1 993 5914
mp 9207 9208 9210
intro 9211
intro 9212
gen 9213
gen 9214
mp 121 9206 9215
intro 9216
spec 110 1 993
mp 3 9218 4653
intro 9219
gen 9220
mp 113 9217 9221
intro 9222
= 1802 1
spec 105 0 993
mp 9224 9225 7318
intro 9226
gen 9227
mp 108 9223 9228
intro 9229
* 1 0
= 9231 0
spec 100 0 993
mul0 1
law 9234
mp 9232 9233 9235
intro 9236
gen 9237
mp 103 9230 9238
intro 9239
spec 95 1 993
spec 56 1 993
mp 56 9241 9242
intro 9243
gen 9244
mp 98 9240 9245
intro 9246
spec 90 51 993
mp 53 9248 7970
intro 9249
gen 9250
mp 93 9247 9251
intro 9252
* 69 203
* 17 231
= 9254 9255
imp 84 9256
all 9257
* 59 0
* 5 9231
= 9259 9260
ind 84
* 69 0
= 9263 1
= 3760 70
= 1 5486
refl 9231
law 9267
subst 9266 9231 0 9235 9268
refl 5486
law 9270
subst 9265 0 9231 9269 9271
= 1 3760
mul0 5
law 9274
subst 9273 5486 0 9275 9271
subst 3325 5486 9260 9272 9276
mul0 59
law 9278
subst 9264 0 9260 9277 9279
mp 9261 9262 9280
* 536 6
= 9282 1
+ 82 69
* 536 5
+ 9285 536
= 9286 1
+ 83 69
* 122 69
+ 9289 536
= 9290 1
+ 59 5
* 17 9292
+ 69 17
* 122 9294
= 9295 316
= 1 7879
mulS 5 1
law 9298
refl 231
law 9300
subst 9297 231 9292 9299 9301
refl 9293
law 9303
subst 9296 9292 231 9302 9304
= 1 9295
* 122 295
+ 9289 316
= 9307 9308
* 137 8
+ 467 469
= 9310 9311
all 9312
spec 74 17 993
spec 9313 59 9314
spec 9309 5 9315
subst 9306 9293 9288 9316 9304
subst 9291 9293 9255 9305 9317
+ 1 536
= 9286 9319
refl 9284
law 9321
subst 9320 82 83 993 9322
subst 9287 9288 9255 9318 9323
mulS 69 1
law 9325
subst 9283 9284 9255 9324 9326
intro 9327
gen 9328
mp 9258 9281 9329
gen 9330
gen 9331
mp 87 9253 9332
intro 9333
* 6814 5
= 9335 1
* 1 18
* 5 6814
= 9338 1
+ 1193 64
+ 1195 1136
= 9341 1
+ 70 64
+ 158 1136
= 9344 733
spec 66 1 993
spec 65 5 9346
refl 9343
law 9348
subst 9345 64 59 9347 9349
= 9341 7968
spec 65 17 9346
refl 9340
law 9353
subst 9351 1193 70 9352 9354
subst 9342 9343 77 9350 9355
* 5 123
+ 1195 59
= 9357 9358
spec 73 17 7977
spec 9359 5 9360
subst 9339 9340 77 9356 9361
* 6814 1
* 1 6814
= 9363 9364
spec 66 18 993
spec 9365 1 9366
subst 9336 9337 77 9362 9367
gen 9368
gen 9369
gen 9370
mp 81 9334 9371
intro 9372
* 17 8119
+ 69 230
= 9374 9375
imp 72 9376
all 9377
* 5 1802
+ 59 5486
= 9379 9380
ind 72
* 17 5912
= 9383 1
+ 59 0
+ 69 0
= 9386 295
refl 9385
law 9388
subst 9387 0 5486 9276 9389
= 1 9386
add0 59
law 9392
subst 9391 9385 59 9393 9389
subst 1279 9385 9380 9390 9394
= 9383 70
refl 9379
law 9397
subst 9396 1802 1 7318 9398
subst 9384 59 9380 9395 9399
mp 9381 9382 9400
* 122 8134
= 9402 1
* 17 9
* 122 8132
= 9405 1
+ 68 17
* 122 18
+ 9408 122
= 9409 1
+ 71 17
+ 536 158
+ 9412 122
= 9413 1
+ 70 17
+ 69 9415
+ 158 122
+ 536 9417
= 9418 537
mulS 17 1
law 9420
subst 7797 230 9415 9421 7799
refl 9416
law 9423
subst 9419 9415 230 9422 9424
+ 9412 1
+ 536 733
= 9426 9427
+ 3443 1
+ 594 8
= 9429 9430
all 9431
spec 23 69 993
spec 9432 70 9433
spec 9428 17 9434
subst 9414 9416 9375 9425 9435
= 9409 6375
refl 9407
law 9438
subst 9437 68 71 993 9439
subst 9410 9411 9375 9436 9440
mulS 17 8
law 9442
subst 9406 9407 9375 9441 9443
= 9402 316
refl 9374
law 9446
subst 9445 8119 9 8137 9447
subst 9403 9404 9375 9444 9448
intro 9449
gen 9450
mp 9378 9401 9451
gen 9452
gen 9453
mp 75 9373 9454
intro 9455
* 203 5
= 231 9457
imp 65 9458
all 9459
= 9231 48
ind 65
= 5486 1
subst 9463 0 48 3375 9235
mp 9461 9462 9464
= 7879 1
= 9294 1
+ 64 5
* 6 17
= 1 9469
spec 62 1 993
spec 61 5 9471
refl 9457
law 9473
subst 9470 9457 9468 9472 9474
= 9294 42
refl 9292
law 9477
subst 9476 59 64 993 9478
subst 9467 9468 9457 9475 9479
subst 9466 9292 9457 9480 9299
intro 9481
gen 9482
mp 9460 9465 9483
gen 9484
mp 67 9456 9485
intro 9486
* 6 203
+ 231 203
= 9488 9489
imp 61 9490
all 9491
+ 9231 0
= 7563 9493
ind 61
= 7567 1
+ 5486 0
= 1 9497
add0 9231
law 9499
refl 9493
law 9501
subst 9498 9493 9231 9500 9502
subst 3325 9231 9493 9503 9269
subst 9496 0 9493 9504 7571
mp 9494 9495 9505
* 178 6
= 9507 1
+ 4868 178
= 9509 1
+ 60 6
+ 69 5
+ 9512 178
= 9513 1
+ 60 5
s 9515
+ 9512 17
s 9517
= 9518 1
+ 9292 1
s 9520
+ 9294 5
s 9522
= 9523 1
+ 9292 203
+ 9294 6
= 9526 8405
refl 9525
law 9528
subst 9527 9292 231 9302 9529
= 1 9526
addS 9292 1
law 9532
subst 9531 9525 9521 9533 9529
subst 9524 9525 9489 9530 9534
= 9518 203
+ 9512 1
+ 295 5
= 9537 9538
+ 4644 1
+ 537 5
= 9540 9541
all 9542
spec 29 59 993
spec 9543 1 9544
spec 9539 5 9545
refl 9516
law 9547
subst 9536 9515 9520 9546 9548
subst 9519 9521 9489 9535 9549
addS 60 5
law 9551
subst 9514 9516 9489 9550 9552
= 9509 8409
subst 9554 58 60 993 7698
subst 9510 9511 9489 9553 9555
mulS 6 1
law 9557
subst 9508 7696 9489 9556 9558
intro 9559
gen 9560
mp 9492 9506 9561
gen 9562
mp 63 9487 9563
intro 9564
* 51 203
= 9566 203
imp 56 9567
all 9568
* 51 0
= 9570 0
ind 56
mul0 51
law 9573
mp 9571 9572 9574
* 51 6
= 9576 1
+ 55 51
+ 1659 51
= 9579 1
+ 55 0
s 9581
+ 1659 0
s 9583
= 9584 1
s 55
s 1659
= 9587 203
refl 9586
law 9589
subst 9588 55 1 993 9590
= 9584 203
add0 55
law 9593
refl 9582
law 9595
subst 9592 9581 55 9594 9596
subst 9585 9586 203 9591 9597
addS 55 0
law 9599
subst 9580 9582 203 9598 9600
mulS 51 1
law 9602
subst 9577 9578 203 9601 9603
intro 9604
gen 9605
mp 9569 9575 9606
mp 57 9565 9607
intro 9608
= 3815 1
+ 9231 1
+ 5486 5
= 9612 1
= 9612 13
refl 9611
law 9615
subst 9614 9231 0 9235 9616
subst 9613 2 1 4653 9617
mulS 1 0
law 9619
subst 9610 9611 1 9618 9620
gen 9621
mp 54 9609 9622
intro 9623
* 0 203
= 9625 0
imp 49 9626
all 9627
* 0 0
= 9629 0
ind 49
mul0 0
law 9632
mp 9630 9631 9633
* 0 6
= 9635 1
+ 48 0
+ 836 0
= 9638 1
add0 48
law 9640
subst 9639 48 0 993 9641
mulS 0 1
law 9643
subst 9636 9637 0 9642 9644
intro 9645
gen 9646
mp 9628 9634 9647
mp 50 9624 9648
intro 9649
= 123 25
imp 9651 3437
= 138 8
imp 9653 4704
all 9654
spec 40 17 993
spec 9655 5 9656
spec 9652 1 9657
= 145 1
= 6344 1
spec 14 5 7309
subst 9660 13 8 9661 993
subst 9659 42 8 9662 6378
mp 36 9658 9663
intro 9664
gen 9665
gen 9666
gen 9667
mp 47 9650 9668
intro 9669
+ 17 203
= 9671 8119
imp 9672 37
imp 38 9673
all 9674
= 5912 1802
imp 9676 114
ind 38
subst 9209 1802 1 7318 993
subst 610 5912 1 9679 8423
intro 9680
mp 9677 9678 9681
= 8486 9
inj 25 8
law 9684
+ 122 6
= 9686 1
subst 9687 8119 9 8137 993
= 1 9686
addS 17 1
law 9690
refl 9671
law 9692
subst 9689 9671 8486 9691 9693
subst 8489 9671 9 9688 9694
mp 9683 9685 9695
mp 36 993 9696
intro 9697
intro 9698
gen 9699
mp 9675 9682 9700
gen 9701
gen 9702
mp 41 9670 9703
intro 9704
+ 122 18
= 9706 1
+ 6814 5
= 9708 1
+ 6782 1
+ 6901 1
+ 17 123
= 9711 9712
spec 8616 17 8617
spec 9713 1 9714
= 9708 13
spec 6376 5 6377
refl 19
law 9718
subst 9716 18 6782 9717 9719
subst 9709 9710 31 9715 9720
= 1 9708
+ 6814 1
+ 122 25
= 9723 9724
= 6839 8056
all 9726
spec 23 17 993
spec 9727 5 9728
spec 9725 1 9729
subst 9722 19 20 9730 9719
subst 9707 19 31 9721 9731
gen 9732
gen 9733
gen 9734
mp 35 9705 9735
intro 9736
+ 17 13
+ 145 17
= 1 9739
spec 9727 1 9728
spec 8615 5 9741
refl 26
law 9743
subst 9740 26 9738 9742 9744
= 9706 123
refl 20
law 9747
subst 9746 8 13 6804 9748
subst 9707 9738 26 9745 9749
subst 9709 20 26 9750 9730
gen 9751
gen 9752
gen 9753
mp 30 9737 9754
intro 9755
+ 18 203
+ 17 8119
= 9757 9758
imp 21 9759
all 9760
+ 8 0
+ 5 1802
= 9762 9763
ind 21
+ 18 0
= 9766 1
= 18 25
= 1 5912
refl 1802
law 9770
subst 9769 1802 1 7318 9771
refl 8
law 9773
subst 9768 1 1802 9772 9774
add0 8
law 9776
subst 9767 8 9763 9775 9777
mp 9764 9765 9778
+ 6814 6
= 9780 1
s 19
s 9708
= 9783 1
s 20
s 9706
= 9786 1
+ 17 9
+ 122 8132
= 9789 123
refl 9788
law 9791
subst 9790 9 8119 8140 9792
= 1 9789
addS 17 8
law 9795
subst 9794 9788 9785 9796 9792
subst 9787 9788 9758 9793 9797
= 9783 203
refl 9782
law 9800
subst 9799 19 20 993 9801
subst 9784 9785 9758 9798 9802
addS 18 1
law 9804
subst 9781 9782 9758 9803 9805
intro 9806
gen 9807
mp 9761 9779 9808
gen 9809
gen 9810
mp 24 9756 9811
intro 9812
+ 203 5
= 8119 9814
imp 14 9815
all 9816
= 1802 2
ind 14
= 1 6840
refl 2
law 9821
subst 9820 2 1 4653 9822
subst 9207 1 2 9823 7318
mp 9818 9819 9824
s 13
+ 6 17
= 1 9827
spec 11 1 993
spec 10 5 9829
refl 9814
law 9831
subst 9828 9814 9826 9830 9832
= 8132 203
refl 9
law 9835
subst 9834 8 13 993 9836
subst 8133 9826 9814 9833 9837
subst 8417 9 9814 9838 8137
intro 9839
gen 9840
mp 9817 9825 9841
gen 9842
mp 16 9813 9843
intro 9844
+ 6 203
s 8119
= 9846 9847
imp 10 9848
all 9849
+ 203 0
= 9851 7315
ind 10
+ 6 0
= 9854 1
subst 8358 1 1802 9772 8380
add0 203
law 9857
subst 9855 203 7315 9856 9858
mp 9852 9853 9859
+ 178 6
= 9861 1
s 7
s 8418
= 9864 1
s 9
s 8132
= 9867 203
refl 9866
law 9869
subst 9868 9 8119 8140 9870
= 9864 203
refl 9863
law 9873
subst 9872 7 9 993 9874
subst 9865 9866 9847 9871 9875
addS 6 1
law 9877
subst 9862 9863 9847 9876 9878
intro 9879
gen 9880
mp 9850 9860 9881
gen 9882
mp 12 9845 9883
intro 9884
+ 0 203
= 9886 203
imp 3 9887
all 9888
+ 0 0
= 9890 0
ind 3
add0 0
law 9893
mp 9891 9892 9894
+ 0 6
= 9896 1
s 2
s 6840
= 9899 203
refl 9898
law 9901
subst 9900 2 1 993 9902
addS 0 1
law 9904
subst 9897 9898 203 9903 9905
intro 9906
gen 9907
mp 9889 9895 9908
mp 4 9885 9909"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 13 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0))))) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))) ∧ ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))))))))) :=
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
