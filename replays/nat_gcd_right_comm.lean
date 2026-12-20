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
  peanis_table% "v n4
v n0
* 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n8
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
v n5
= 15 25
imp 26 5
all 27
imp 28 5
imp 24 29
imp 20 30
all 31
imp 32 5
imp 13 33
imp 34 5
imp 35 5
imp 8 36
imp 37 5
v n3
* 39 1
= 40 0
imp 41 5
all 42
imp 43 5
= 40 25
imp 45 5
all 46
imp 47 5
= 15 9
imp 49 5
all 50
imp 51 5
= 15 0
imp 53 5
all 54
imp 55 5
imp 52 56
imp 29 57
all 58
imp 59 5
imp 48 60
imp 61 5
imp 62 5
imp 44 63
imp 64 5
v n2
* 66 1
= 67 3
imp 68 5
all 69
imp 70 5
= 67 25
imp 72 5
all 73
imp 74 5
= 15 39
imp 76 5
all 77
imp 78 5
imp 52 79
imp 20 80
all 81
imp 82 5
imp 75 83
imp 84 5
imp 85 5
imp 71 86
imp 87 5
= 15 66
imp 89 5
all 90
imp 91 5
imp 24 92
imp 79 93
all 94
imp 95 5
imp 52 96
imp 97 5
imp 98 5
imp 92 99
imp 100 5
= 66 1
imp 101 102
imp 88 103
imp 65 104
imp 38 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
* 107 1
= 209 17
imp 210 89
all 211
imp 212 89
= 209 5
imp 214 89
all 215
imp 216 89
imp 190 217
imp 213 218
all 219
all 220
all 221
= 59 107
imp 223 89
all 224
imp 225 89
* 122 1
= 227 5
imp 228 89
all 229
imp 230 89
= 59 122
imp 232 89
all 233
imp 234 89
= 107 1
imp 235 236
imp 231 237
hyp
spec 207 17 239
spec 238 1 240
v n6
= 209 242
imp 243 89
all 244
imp 245 89
v n7
= 59 247
imp 248 89
all 249
imp 250 89
imp 251 204
imp 226 252
= 59 242
imp 254 89
all 255
imp 256 89
all 253
imp 258 89
imp 257 259
imp 260 89
imp 261 89
imp 204 262
mp 261 239 239
intro 264
intro 265
mp 263 239 266
intro 267
dne 268
mp 258 239 239
intro 270
intro 271
mp 260 269 272
intro 273
dne 274
spec 253 17 275
v n5
= 209 277
imp 278 89
all 279
imp 280 89
= 209 247
imp 282 89
all 283
imp 284 89
v n8
= 59 286
imp 287 89
all 288
imp 289 89
imp 257 226
imp 290 291
= 70 277
imp 293 89
all 294
imp 295 89
all 292
imp 297 89
imp 296 298
= 70 247
imp 300 89
all 301
imp 302 89
imp 299 89
imp 304 89
imp 303 305
mp 304 239 239
intro 307
intro 308
mp 306 239 309
intro 310
dne 311
mp 297 239 239
intro 313
intro 314
mp 299 312 315
intro 316
dne 317
spec 292 17 318
= 227 247
imp 320 89
all 321
imp 322 89
= 209 122
imp 324 89
all 325
imp 326 89
= 227 277
imp 328 89
all 329
imp 330 89
* 277 1
= 332 5
imp 333 89
all 334
imp 335 89
imp 336 231
imp 331 337
= 332 17
imp 339 89
all 340
imp 341 89
imp 190 336
imp 342 343
all 344
spec 221 17 239
spec 345 107 346
spec 338 242 347
= 59 277
imp 349 89
all 350
imp 351 89
imp 257 235
imp 352 353
all 354
imp 355 89
imp 281 356
imp 357 89
imp 358 89
imp 327 359
mp 327 239 239
intro 361
intro 362
mp 360 239 363
intro 364
dne 365
mp 327 348 366
= 227 242
imp 368 89
all 369
imp 370 89
imp 251 352
imp 290 372
all 373
imp 374 89
imp 371 375
imp 376 89
imp 377 89
imp 323 378
mp 323 239 239
intro 380
intro 381
mp 379 239 382
intro 383
dne 384
mp 323 367 385
mp 285 319 386
mp 358 239 239
intro 388
intro 389
mp 360 239 390
intro 391
dne 392
mp 281 239 239
intro 394
intro 395
mp 357 393 396
intro 397
dne 398
mp 281 387 399
mp 213 276 400
spec 338 277 347
mp 327 402 366
mp 377 239 239
intro 404
intro 405
mp 379 239 406
intro 407
dne 408
mp 371 239 239
intro 410
intro 411
mp 376 409 412
intro 413
dne 414
mp 371 403 415
mp 246 401 416
mp 217 241 417
mp 355 239 239
intro 419
intro 420
mp 357 393 421
intro 422
dne 423
spec 354 1 424
mp 374 239 239
intro 426
intro 427
mp 376 409 428
intro 429
dne 430
spec 373 1 431
= 70 107
imp 433 89
all 434
imp 435 89
imp 217 190
imp 436 437
spec 221 1 239
spec 220 5 439
spec 438 242 440
mp 204 239 239
intro 442
intro 443
mp 263 239 444
intro 445
dne 446
mp 204 441 447
mp 303 239 239
intro 449
intro 450
mp 306 239 451
intro 452
dne 453
mp 303 448 454
mp 251 432 455
mp 257 239 239
intro 457
intro 458
mp 260 269 459
intro 460
dne 461
mp 257 456 462
mp 235 425 463
spec 438 122 440
mp 204 465 447
mp 296 239 239
intro 467
intro 468
mp 299 312 469
intro 470
dne 471
mp 296 466 472
mp 352 464 473
mp 226 418 474
intro 475
intro 476
intro 477
intro 478
gen 479
gen 480
gen 481
gen 482
gen 483
gen 484
gen 485
intro 486
= 227 17
imp 488 89
all 489
imp 490 89
= 332 107
imp 492 89
all 493
imp 494 89
* 122 59
= 496 17
spec 493 59 239
* 277 69
= 499 1
* 122 5
* 501 1
* 277 17
* 503 5
= 504 1
= 504 64
refl 502
law 507
subst 506 501 107 239 508
subst 505 209 17 239 509
= 1 504
* 503 1
* 277 70
= 512 513
* 242 5
* 515 1
* 242 59
= 516 517
all 518
spec 86 122 239
spec 519 5 520
spec 514 1 521
subst 511 502 496 522 508
subst 500 502 17 510 523
mp 497 498 524
intro 525
mp 495 239 526
intro 527
gen 528
mp 212 239 529
intro 530
dne 531
mp 491 239 532
intro 533
gen 534
mp 212 239 535
intro 536
dne 537
intro 538
intro 539
gen 540
gen 541
gen 542
mp 222 487 543
intro 544
= 5 0
imp 546 89
= 8 107
imp 548 89
all 549
imp 550 89
= 17 1
imp 551 552
imp 116 553
spec 173 5 239
spec 554 1 555
imp 148 116
imp 217 557
spec 193 5 239
spec 558 1 559
mp 190 560 239
mp 148 561 239
mp 103 556 562
spec 193 1 239
spec 192 5 564
mp 204 565 239
mp 547 566 239
mp 170 563 567
mp 99 239 568
intro 569
= 1 5
= 1 17
refl 5
law 573
subst 572 5 0 239 574
subst 99 0 5 575 239
intro 576
= 48 17
imp 578 89
all 579
imp 580 89
spec 199 5 239
subst 226 1 0 239 239
mp 581 582 583
mp 546 577 584
refl 1
law 586
subst 571 1 5 585 587
mp 99 239 588
intro 589
mp 148 570 590
intro 591
dne 592
mp 99 239 593
intro 594
subst 571 1 0 239 587
subst 552 0 1 596 239
intro 597
spec 199 1 239
subst 204 5 0 239 239
mp 198 599 600
mp 147 598 601
mp 99 239 602
intro 603
mp 547 595 604
intro 605
dne 606
intro 607
intro 608
gen 609
gen 610
mp 208 545 611
intro 612
spec 49 1 239
* 0 5
= 1 615
refl 48
law 617
subst 616 48 5 239 618
subst 552 48 0 614 619
mp 546 239 620
intro 621
gen 622
mp 197 239 623
intro 624
dne 625
intro 626
gen 627
mp 200 613 628
intro 629
+ 130 1
= 631 17
imp 632 89
all 633
imp 634 89
= 108 130
imp 636 89
all 637
imp 638 89
= 123 128
imp 640 89
all 641
imp 642 89
= 129 5
imp 644 89
all 645
imp 646 89
= 123 5
imp 648 89
all 649
imp 650 89
imp 647 651
imp 643 652
+ 277 1
= 654 17
imp 655 89
all 656
imp 657 89
= 654 5
imp 659 89
all 660
imp 661 89
imp 103 662
imp 658 663
all 664
spec 120 17 239
spec 665 70 666
spec 653 5 667
= 123 501
imp 669 89
all 670
imp 671 89
imp 179 672
spec 185 17 239
spec 673 1 674
= 0 1
imp 676 89
imp 677 179
imp 97 678
spec 165 0 239
spec 679 1 680
spec 97 1 239
mp 97 681 682
refl 0
law 684
subst 147 0 1 239 685
mp 147 239 686
intro 687
mp 677 683 688
mp 179 675 689
mp 639 668 690
= 130 1
imp 692 647
spec 105 70 239
spec 693 5 694
mp 187 695 239
mp 635 691 696
intro 697
* 17 0
mul0 17
law 700
= 130 209
refl 70
law 703
subst 702 1 0 239 704
subst 692 699 0 701 705
= 1 130
subst 707 70 5 239 704
subst 552 70 0 706 708
mp 546 239 709
intro 710
mp 148 698 711
mp 112 239 712
intro 713
gen 714
mp 189 239 715
intro 716
dne 717
intro 718
intro 719
gen 720
gen 721
mp 194 630 722
intro 723
* 17 51
+ 725 1
= 726 69
imp 727 89
all 728
imp 729 89
= 25 725
imp 731 89
all 732
imp 733 89
* 107 51
= 108 735
imp 736 89
all 737
imp 738 89
+ 735 1
= 740 5
imp 741 89
all 742
imp 743 89
imp 744 116
imp 739 745
= 123 17
imp 747 89
all 748
imp 749 89
imp 103 651
imp 750 751
all 752
* 5 51
spec 120 5 239
spec 753 754 755
spec 746 59 756
= 5 754
imp 552 116
spec 105 5 239
spec 759 754 760
= 1 725
spec 53 5 239
refl 754
law 764
subst 762 754 5 763 765
mp 758 761 766
mp 734 757 767
= 25 17
imp 769 89
all 770
imp 771 89
= 108 107
imp 773 89
all 774
imp 775 89
= 740 130
imp 777 89
all 778
imp 779 89
imp 179 780
imp 776 781
= 123 122
imp 783 89
all 784
imp 785 89
= 129 501
imp 787 89
all 788
imp 789 89
imp 103 790
imp 786 791
all 792
= 654 107
imp 794 89
all 795
imp 796 89
+ 503 1
= 798 130
imp 799 89
all 800
imp 801 89
imp 103 802
imp 797 803
all 804
all 805
spec 139 5 239
spec 806 5 807
spec 793 51 808
spec 782 1 809
spec 92 5 239
mp 772 810 811
mp 179 812 239
mp 730 768 813
intro 814
gen 815
gen 816
mp 186 724 817
intro 818
= 158 17
imp 820 89
all 821
imp 822 89
spec 145 5 239
s 107
+ 825 1
= 826 17
imp 827 89
all 828
imp 829 89
= 826 5
imp 831 89
all 832
imp 833 89
imp 103 834
imp 830 835
s 122
+ 837 1
= 838 17
imp 839 89
all 840
imp 841 89
= 838 5
imp 843 89
all 844
imp 845 89
imp 103 846
imp 842 847
all 848
spec 120 6 239
spec 849 1 850
spec 836 5 851
imp 552 89
imp 853 834
imp 116 854
spec 165 5 239
spec 855 1 856
mp 103 857 239
mp 156 858 239
mp 162 852 859
mp 170 860 239
mp 823 824 861
intro 862
dne 863
intro 864
intro 865
gen 866
gen 867
mp 174 819 868
intro 869
spec 154 1 239
mp 148 871 239
= 838 107
imp 873 89
all 874
imp 875 89
spec 874 1 239
+ 837 5
= 878 1
+ 107 5
= 1 107
+ 122 17
= 1 882
refl 880
law 884
subst 883 880 17 239 885
refl 17
law 887
subst 881 17 880 886 888
= 878 123
subst 572 5 149 239 574
+ 1 107
+ 51 892
+ 107 149
+ 122 6
= 1 895
= 895 1
+ 107 175
+ 51 5
+ 122 899
= 900 1
+ 51 108
+ 122 5
+ 51 903
= 904 175
+ 1 122
= 123 906
spec 15 107 239
spec 907 1 908
refl 902
law 910
subst 905 108 892 909 911
+ 122 175
+ 51 123
= 913 914
+ 277 8
+ 5 654
= 916 917
all 918
spec 34 107 239
spec 919 51 920
spec 915 1 921
subst 901 902 893 912 922
= 895 123
= 6 1
+ 1 51
spec 15 1 239
spec 14 51 927
+ 5 51
= 1 929
= 929 1
+ 1 0
s 932
+ 5 0
s 934
= 935 149
add0 1
law 937
refl 933
law 939
subst 936 932 1 938 940
addS 1 0
law 942
subst 931 933 149 941 943
refl 926
law 945
subst 930 926 149 944 946
subst 925 926 175 928 947
refl 894
law 949
subst 924 149 175 948 950
subst 897 898 893 923 951
subst 896 894 893 952 950
+ 51 107
+ 954 1
+ 51 122
+ 956 5
= 957 1
+ 956 1
= 959 914
+ 899 1
+ 51 8
= 961 962
all 963
spec 23 51 239
spec 964 107 965
spec 960 1 966
subst 958 902 893 912 967
= 878 13
= 837 1
+ 107 51
spec 907 51 908
+ 122 51
= 1 973
= 973 1
+ 107 0
s 976
+ 122 0
s 978
= 979 149
add0 107
law 981
refl 977
law 983
subst 980 976 107 982 984
addS 107 0
law 986
subst 975 977 825 985 987
refl 971
law 989
subst 974 971 825 988 990
subst 970 971 954 972 991
refl 826
law 993
subst 969 825 954 992 994
subst 879 955 893 968 995
subst 879 893 894 953 996
subst 890 149 5 891 997
subst 879 880 17 889 998
mp 827 877 999
intro 1000
mp 876 239 1001
intro 1002
gen 1003
mp 152 872 1004
intro 1005
dne 1006
mp 830 239 1007
intro 1008
= 107 108
= 1 976
+ 17 0
add0 17
law 1013
refl 1012
law 1015
subst 1011 1012 17 1014 1016
subst 1010 0 1 596 1017
subst 236 25 5 239 1018
mp 37 239 1019
intro 1020
dne 1021
mp 830 239 1022
intro 1023
mp 148 1009 1024
intro 1025
dne 1026
mp 830 239 1027
intro 1028
gen 1029
mp 102 239 1030
intro 1031
dne 1032
intro 1033
intro 1034
gen 1035
gen 1036
mp 166 870 1037
intro 1038
= 149 0
imp 1040 89
= 6 149
imp 1042 89
all 1043
imp 1044 89
imp 1041 1045
imp 154 1046
all 1047
= 0 0
imp 1049 89
= 0 149
imp 1051 89
all 1052
imp 1053 89
imp 1050 1054
ind 154
mp 1049 239 685
intro 1057
dne 1058
intro 1059
mp 1055 1056 1060
= 149 149
spec 1043 1 239
refl 149
law 1064
mp 1062 1063 1065
intro 1066
intro 1067
intro 1068
gen 1069
mp 1048 1061 1070
mp 155 1039 1071
intro 1072
nz 1
law 1074
+ 5 149
= 1076 934
+ 1 6
= 1078 932
= 6 0
imp 1079 1080
+ 1 157
= 1082 13
= 157 5
imp 1083 1084
all 1085
spec 46 149 239
spec 1086 0 1087
spec 1081 5 1088
+ 17 6
= 1090 1
+ 157 5
= 1092 1
= 1 1012
add0 5
law 1095
refl 934
law 1097
subst 1094 934 5 1096 1098
subst 1093 5 934 1099 239
+ 51 13
= 1 1092
+ 51 17
+ 1103 5
= 1104 1
+ 51 18
= 1106 175
= 25 42
spec 15 5 239
spec 1108 1 1109
refl 962
law 1111
subst 1107 8 13 1110 1112
+ 1103 1
+ 51 25
= 1114 1115
spec 964 5 965
spec 1116 1 1117
subst 1105 962 1101 1113 1118
= 1092 13
= 157 1
spec 1108 51 1109
+ 17 51
= 1 1123
= 1123 1
s 1012
= 1126 149
refl 935
law 1128
subst 1127 934 5 1096 1129
addS 5 0
law 1131
subst 1125 935 6 1130 1132
refl 929
law 1134
subst 1124 929 6 1133 1135
subst 1121 929 899 1122 1136
refl 7
law 1138
subst 1120 6 899 1137 1139
subst 1093 961 1101 1119 1140
subst 1102 7 1101 1141 1139
+ 5 175
+ 17 899
= 1144 1
+ 17 175
= 1146 1115
+ 107 8
+ 5 108
= 1148 1149
all 1150
spec 34 5 239
spec 1151 51 1152
spec 1147 1 1153
subst 1145 962 1101 1113 1154
= 1090 25
refl 1076
law 1157
subst 1156 149 175 948 1158
subst 1091 1143 1101 1155 1159
subst 1091 1101 7 1142 1160
subst 1091 7 934 1100 1161
mp 1077 1089 1162
mp 1040 1075 1163
mp 89 239 1164
intro 1165
gen 1166
mp 143 239 1167
intro 1168
dne 1169
intro 1170
gen 1171
mp 146 1073 1172
intro 1173
* 277 107
+ 1175 1
= 1176 128
imp 1177 89
all 1178
imp 1179 89
* 242 122
+ 1181 1
= 1182 1175
imp 1183 89
all 1184
imp 1185 89
* 5 107
+ 1187 227
+ 1175 1188
= 1189 128
spec 1184 1188 239
* 17 122
+ 1192 64
+ 1181 1193
* 1 107
= 1194 1195
+ 277 5
= 1 277
+ 242 17
= 1 1199
refl 1197
law 1201
subst 1200 1197 122 239 1202
refl 122
law 1204
subst 1198 122 1197 1203 1205
* 1199 5
+ 1192 1207
+ 1181 1208
* 1199 1
= 1209 1210
= 1 903
refl 108
law 1213
subst 1212 108 17 239 1214
subst 881 17 108 1215 888
= 1209 1
* 1 277
* 107 277
+ 1187 1219
+ 1218 1220
+ 64 1221
* 1197 108
* 1199 903
= 1 1224
= 1224 1
+ 5 277
* 1227 892
+ 17 242
+ 5 122
* 1229 1230
= 1231 1
+ 64 1187
+ 1218 1219
+ 1233 1234
* 5 17
+ 1236 1192
* 5 242
* 122 242
+ 1238 1239
+ 1237 1240
= 1241 1
+ 1187 1234
+ 64 1243
+ 1192 1240
+ 1236 1245
+ 1236 1
= 1246 1247
+ 1238 1
+ 1192 1249
+ 1192 1
+ 1238 1251
= 1250 1252
+ 1219 8
+ 1219 1
+ 5 1255
= 1254 1256
all 1257
spec 34 1187 239
spec 1258 1218 1259
spec 1253 1219 1260
refl 1244
law 1262
subst 1248 1243 1221 1261 1263
+ 1237 1
+ 1236 1251
= 1265 1266
* 17 107
+ 1268 5
+ 1269 1
+ 1268 8
= 1270 1271
all 1272
spec 23 64 239
spec 1273 1187 1274
spec 1267 1234 1275
subst 1242 1244 1222 1264 1276
* 5 892
* 277 892
+ 1278 1279
* 17 1230
* 242 1230
+ 1281 1282
= 1283 1
+ 1233 1279
+ 1237 1282
= 1286 1265
= 1282 1
+ 332 1175
+ 515 1181
= 1290 1
+ 1218 1175
+ 1238 1181
= 1293 1249
* 242 1
* 1 242
= 1295 1296
spec 66 277 239
spec 1297 107 1298
refl 1292
law 1300
subst 1294 1175 1219 1299 1301
+ 1 1181
= 1290 1303
spec 1297 1 1298
refl 1289
law 1306
subst 1304 332 1218 1305 1307
subst 1291 1292 1234 1302 1308
* 242 8
+ 515 1295
= 1310 1311
* 247 8
* 247 5
* 247 1
+ 1314 1315
= 1313 1316
all 1317
spec 74 277 239
spec 1318 1 1319
spec 1312 107 1320
subst 1288 1289 1234 1309 1321
refl 1285
law 1323
subst 1287 1279 1234 1322 1324
+ 1 1282
= 1283 1326
= 1281 1
+ 59 1187
+ 69 1192
+ 1 1192
= 1330 1331
* 1 17
= 70 1333
spec 66 5 239
spec 1334 1 1335
refl 1329
law 1337
subst 1332 59 64 1336 1338
* 107 8
+ 130 209
= 1340 1341
all 1342
spec 74 5 239
spec 1343 1 1344
spec 72 107 1345
subst 1328 1329 1233 1339 1346
refl 1280
law 1348
subst 1327 1278 1233 1347 1349
subst 1284 1285 1235 1325 1350
* 1229 1
+ 70 1295
= 1352 1353
* 880 1
+ 209 59
= 1355 1356
all 1357
spec 80 5 239
spec 1358 277 1359
spec 1354 892 1360
subst 1232 1280 1235 1351 1361
subst 1232 1235 1222 1277 1362
* 1227 108
* 1229 903
= 1365 1352
refl 1364
law 1367
subst 1366 108 892 909 1368
* 1 903
= 1224 1370
+ 242 1
+ 1 242
= 1372 1373
spec 15 277 239
spec 1374 5 1375
refl 1223
law 1377
subst 1371 1197 1227 1376 1378
subst 1226 1364 1228 1369 1379
subst 1226 1228 1222 1363 1380
subst 1225 1223 1222 1381 1378
+ 1218 1187
+ 64 1383
+ 1219 1384
+ 1238 1192
+ 1236 1386
+ 1239 1387
= 1388 1
+ 1219 1383
+ 64 1390
+ 1239 1386
+ 1236 1392
= 1393 1247
= 1392 1
+ 1219 1187
+ 1218 1396
+ 1239 1192
+ 1238 1398
= 1399 1249
+ 1239 1
+ 1 1239
= 1401 1402
spec 15 1219 239
spec 1403 1187 1404
refl 1397
law 1406
subst 1400 1396 1220 1405 1407
+ 1239 1249
+ 1238 1401
= 1409 1410
* 277 247
+ 1412 8
+ 1412 1
+ 5 1414
= 1413 1415
all 1416
spec 34 1219 239
spec 1417 1218 1418
spec 1411 1187 1419
subst 1395 1397 1221 1408 1420
refl 1391
law 1422
subst 1394 1390 1221 1421 1423
+ 1239 1247
+ 1236 1401
= 1425 1426
spec 1417 64 1418
spec 1427 1383 1428
subst 1389 1391 1222 1424 1429
* 1197 1
+ 1187 1431
+ 1219 1432
+ 1239 1208
= 1434 1401
= 1208 1
+ 64 1218
+ 1187 1437
+ 1236 1238
+ 1192 1439
= 1440 1
+ 1187 1218
+ 64 1442
+ 1192 1238
+ 1236 1444
= 1445 1247
= 1251 1331
spec 15 1187 239
spec 1447 1218 1448
refl 1443
law 1450
subst 1446 1442 1383 1449 1451
+ 1192 1247
= 1453 1266
spec 1258 64 1259
spec 1454 1218 1455
subst 1441 1443 1384 1452 1456
= 1208 1251
= 1207 1
* 1227 1
* 1229 5
= 1461 1
+ 59 332
+ 69 515
= 1464 1
+ 64 332
+ 1236 515
= 1467 1247
refl 1466
law 1469
subst 1468 332 1218 1305 1470
+ 1 515
= 1464 1472
refl 1463
law 1474
subst 1473 59 64 1336 1475
subst 1465 1466 1437 1471 1476
spec 1354 1 1360
subst 1462 1463 1437 1477 1478
= 1207 64
refl 1431
law 1481
subst 1480 1197 1227 1376 1482
subst 1459 1460 1437 1479 1483
refl 1432
law 1485
subst 1458 1431 1437 1484 1486
subst 1436 1438 1384 1457 1487
refl 1433
law 1489
subst 1435 1432 1384 1488 1490
+ 1 1208
= 1209 1492
+ 1175 1432
refl 1494
law 1495
subst 1493 1175 1219 1299 1496
subst 1217 1433 1385 1491 1497
subst 1217 1385 1222 1430 1498
subst 1217 1222 1223 1382 1499
subst 1211 108 17 1216 1500
subst 1196 1197 122 1206 1501
mp 1190 1191 1502
intro 1503
mp 1186 239 1504
intro 1505
gen 1506
mp 111 239 1507
intro 1508
dne 1509
mp 1180 239 1510
intro 1511
gen 1512
mp 126 239 1513
intro 1514
dne 1515
intro 1516
intro 1517
gen 1518
gen 1519
gen 1520
gen 1521
mp 140 1174 1522
intro 1523
+ 122 8
= 1525 17
spec 795 8 239
+ 277 18
= 1528 1
= 1528 13
= 1 122
+ 277 17
= 1 1532
refl 903
law 1534
subst 1533 903 107 239 1535
refl 107
law 1537
subst 1531 107 903 1536 1538
+ 1 1230
+ 903 1
+ 1532 5
= 1 1542
= 1542 1
+ 1230 1
+ 17 277
+ 1546 5
= 1547 1
+ 5 906
spec 1151 1 1152
spec 32 122 1550
+ 5 123
+ 17 1197
= 1553 25
+ 1 277
= 654 1555
spec 15 122 239
spec 1556 1 1557
refl 1552
law 1559
subst 1554 123 906 1558 1560
+ 1546 1
+ 17 654
= 1562 1563
+ 880 1
= 1565 1148
all 1566
spec 23 5 239
spec 1567 122 1568
spec 1564 1 1569
subst 1548 1552 1549 1561 1570
subst 1548 1549 1540 1551 1571
= 1542 13
spec 1556 5 1557
refl 1541
law 1575
subst 1573 903 1230 1574 1576
subst 1544 1545 1540 1572 1577
subst 1543 1541 1540 1578 1576
+ 122 13
+ 5 17
+ 277 1581
= 1582 1
+ 1 903
+ 5 1532
= 1585 8
refl 1584
law 1587
subst 1586 903 1230 1574 1588
+ 242 8
+ 5 1372
= 1590 1591
all 1592
spec 34 122 239
spec 1593 1 1594
spec 918 5 1595
subst 1583 1584 1540 1589 1596
= 1528 654
refl 1525
law 1599
subst 1598 8 13 1110 1600
subst 1529 1580 1540 1597 1601
subst 1529 1540 1541 1579 1602
subst 1530 903 107 1539 1603
subst 1529 108 17 1216 1604
mp 1526 1527 1605
intro 1606
mp 797 239 1607
intro 1608
gen 1609
mp 111 239 1610
intro 1611
dne 1612
mp 750 239 1613
intro 1614
gen 1615
mp 111 239 1616
intro 1617
dne 1618
intro 1619
intro 1620
gen 1621
gen 1622
gen 1623
mp 121 1524 1624
intro 1625
= 934 1
spec 101 0 239
= 1012 1
subst 1629 5 1 239 1096
mp 1627 1628 1630
intro 1631
intro 1632
gen 1633
gen 1634
mp 106 1626 1635
intro 1636
spec 95 1 239
spec 3 1 239
mp 3 1638 1639
intro 1640
gen 1641
mp 98 1637 1642
intro 1643
= 932 1
spec 90 0 239
mp 1645 1646 938
intro 1647
gen 1648
mp 93 1644 1649
intro 1650
* 69 149
* 5 149
* 17 1653
= 1652 1654
imp 84 1655
all 1656
* 59 0
* 1 0
* 5 1659
= 1658 1660
ind 84
* 69 0
= 1663 1
* 5 0
= 699 70
= 1 1665
mul0 1
law 1668
refl 1659
law 1670
subst 1667 1659 0 1669 1671
refl 1665
law 1673
subst 1666 0 1659 1672 1674
= 1 699
mul0 5
law 1677
subst 1676 1665 0 1678 1674
subst 676 1665 1660 1675 1679
mul0 59
law 1681
subst 1664 0 1660 1680 1682
mp 1661 1662 1683
* 107 17
* 1685 6
= 1686 1
+ 82 69
* 1685 5
+ 1689 1685
= 1690 1
+ 83 69
* 107 69
+ 1693 1685
= 1694 1
+ 59 5
* 17 1696
+ 69 17
* 107 1698
= 1699 209
* 17 6
= 1 1701
mulS 5 1
law 1703
refl 1653
law 1705
subst 1702 1653 1696 1704 1706
refl 1697
law 1708
subst 1700 1696 1653 1707 1709
= 1 1699
+ 69 1
* 107 1712
+ 1693 209
= 1713 1714
* 122 8
+ 501 227
= 1716 1717
all 1718
spec 74 17 239
spec 1719 59 1720
spec 1715 5 1721
subst 1711 1697 1692 1722 1709
subst 1695 1697 1654 1710 1723
+ 1 1685
= 1690 1725
refl 1688
law 1727
subst 1726 82 83 239 1728
subst 1691 1692 1654 1724 1729
mulS 69 1
law 1731
subst 1687 1688 1654 1730 1732
intro 1733
gen 1734
mp 1657 1684 1735
gen 1736
gen 1737
mp 87 1651 1738
intro 1739
+ 107 17
* 1741 5
= 1742 1
* 1 18
* 5 1741
= 1745 1
+ 1333 64
+ 1187 1236
= 1748 1
+ 70 64
+ 130 1236
= 1751 631
spec 66 1 239
spec 65 5 1753
refl 1750
law 1755
subst 1752 64 59 1754 1756
+ 1 1236
= 1748 1758
spec 65 17 1753
refl 1747
law 1761
subst 1759 1333 70 1760 1762
subst 1749 1750 77 1757 1763
* 5 108
+ 1187 59
= 1765 1766
spec 74 1 239
spec 73 17 1768
spec 1767 5 1769
subst 1746 1747 77 1764 1770
* 1741 1
* 1 1741
= 1772 1773
spec 66 18 239
spec 1774 1 1775
subst 1743 1744 77 1771 1776
gen 1777
gen 1778
gen 1779
mp 81 1740 1780
intro 1781
* 17 1076
* 17 149
+ 69 1784
= 1783 1785
imp 72 1786
all 1787
* 5 932
+ 59 1665
= 1789 1790
ind 72
* 17 934
= 1793 1
= 69 1
+ 59 0
+ 69 0
= 1797 1712
refl 1796
law 1799
subst 1798 0 1665 1679 1800
= 1 1797
add0 59
law 1803
subst 1802 1796 59 1804 1800
subst 1795 1796 1790 1801 1805
= 1793 70
refl 1789
law 1808
subst 1807 932 1 938 1809
subst 1794 59 1790 1806 1810
mp 1791 1792 1811
* 107 1090
= 1813 1
* 17 9
s 18
* 107 1816
= 1817 1
+ 68 17
* 107 18
+ 1820 107
= 1821 1
+ 71 17
+ 1685 130
+ 1824 107
= 1825 1
+ 70 17
+ 69 1827
+ 130 107
+ 1685 1829
+ 1685 1
= 1830 1831
* 107 6
= 1 1833
mulS 17 1
law 1835
refl 1784
law 1837
subst 1834 1784 1827 1836 1838
refl 1828
law 1840
subst 1832 1827 1784 1839 1841
+ 1824 1
+ 1685 631
= 1843 1844
* 122 107
+ 1846 5
+ 1847 1
+ 1846 8
= 1848 1849
all 1850
spec 23 69 239
spec 1851 70 1852
spec 1845 17 1853
subst 1826 1828 1785 1842 1854
= 1821 892
refl 1819
law 1857
subst 1856 68 71 239 1858
subst 1822 1823 1785 1855 1859
mulS 17 8
law 1861
subst 1818 1819 1785 1860 1862
= 1813 209
addS 5 1
law 1865
refl 1783
law 1867
subst 1864 1076 9 1866 1868
subst 1814 1815 1785 1863 1869
intro 1870
gen 1871
mp 1788 1812 1872
gen 1873
gen 1874
mp 75 1782 1875
intro 1876
* 149 5
= 1653 1878
imp 65 1879
all 1880
= 1659 48
ind 65
= 1665 1
subst 616 48 0 614 618
subst 1884 0 48 1885 1669
mp 1882 1883 1886
= 1701 1
= 1698 1
+ 64 5
* 6 17
= 1 1891
spec 62 1 239
spec 61 5 1893
refl 1878
law 1895
subst 1892 1878 1890 1894 1896
= 1698 42
refl 1696
law 1899
subst 1898 59 64 239 1900
subst 1889 1890 1878 1897 1901
subst 1888 1696 1878 1902 1704
intro 1903
gen 1904
mp 1881 1887 1905
gen 1906
mp 67 1877 1907
intro 1908
* 6 149
+ 1653 149
= 1910 1911
imp 61 1912
all 1913
* 149 0
+ 1659 0
= 1915 1916
ind 61
* 6 0
= 1919 1
+ 1665 0
= 1 1921
add0 1659
law 1923
refl 1916
law 1925
subst 1922 1916 1659 1924 1926
subst 676 1659 1916 1927 1672
mul0 149
law 1929
subst 1920 0 1916 1928 1930
mp 1917 1918 1931
* 157 6
= 1933 1
+ 58 6
* 157 5
+ 1936 157
= 1937 1
+ 60 6
+ 69 5
+ 1940 157
= 1941 1
+ 60 5
s 1943
+ 1940 17
s 1945
= 1946 1
+ 1696 1
s 1948
+ 1698 5
s 1950
= 1951 1
+ 1696 149
+ 1698 6
= 1954 1078
refl 1953
law 1956
subst 1955 1696 1653 1707 1957
= 1 1954
addS 1696 1
law 1960
subst 1959 1953 1949 1961 1957
subst 1952 1953 1911 1958 1962
= 1946 149
+ 1940 1
+ 1712 5
= 1965 1966
+ 1685 5
+ 1968 1
+ 1831 5
= 1969 1970
all 1971
spec 29 59 239
spec 1972 1 1973
spec 1967 5 1974
refl 1944
law 1976
subst 1964 1943 1948 1975 1977
subst 1947 1949 1911 1963 1978
addS 60 5
law 1980
subst 1942 1944 1911 1979 1981
= 1937 1082
refl 1935
law 1984
subst 1983 58 60 239 1985
subst 1938 1939 1911 1982 1986
mulS 6 1
law 1988
subst 1934 1935 1911 1987 1989
intro 1990
gen 1991
mp 1914 1932 1992
gen 1993
mp 63 1909 1994
intro 1995
* 51 149
= 1997 149
imp 56 1998
all 1999
* 51 0
= 2001 0
ind 56
mul0 51
law 2004
mp 2002 2003 2005
* 51 6
= 2007 1
+ 55 51
* 51 5
+ 2010 51
= 2011 1
+ 55 0
s 2013
+ 2010 0
s 2015
= 2016 1
s 55
s 2010
= 2019 149
refl 2018
law 2021
subst 2020 55 1 239 2022
= 2016 149
add0 55
law 2025
refl 2014
law 2027
subst 2024 2013 55 2026 2028
subst 2017 2018 149 2023 2029
addS 55 0
law 2031
subst 2012 2014 149 2030 2032
mulS 51 1
law 2034
subst 2008 2009 149 2033 2035
intro 2036
gen 2037
mp 2000 2006 2038
mp 57 1996 2039
intro 2040
= 754 1
+ 1659 1
+ 1665 5
= 2044 1
= 2044 13
refl 2043
law 2047
subst 2046 1659 0 1669 2048
subst 2045 2 1 1639 2049
mulS 1 0
law 2051
subst 2042 2043 1 2050 2052
gen 2053
mp 54 2041 2054
intro 2055
* 0 149
= 2057 0
imp 49 2058
all 2059
* 0 0
= 2061 0
ind 49
mul0 0
law 2064
mp 2062 2063 2065
* 0 6
= 2067 1
+ 48 0
+ 615 0
= 2070 1
add0 48
law 2072
subst 2071 48 0 239 2073
mulS 0 1
law 2075
subst 2068 2069 0 2074 2076
intro 2077
gen 2078
mp 2060 2066 2079
mp 50 2056 2080
intro 2081
= 108 25
= 107 17
imp 2083 2084
= 123 8
= 122 5
imp 2086 2087
all 2088
spec 40 17 239
spec 2089 5 2090
spec 2085 1 2091
= 880 1
+ 5 107
= 2094 1
spec 14 5 927
subst 2095 13 8 2096 239
= 108 892
spec 15 17 239
spec 2098 1 2099
subst 2093 42 8 2097 2100
mp 36 2092 2101
intro 2102
gen 2103
gen 2104
gen 2105
mp 47 2082 2106
intro 2107
+ 17 149
= 2109 1076
imp 2110 37
imp 38 2111
all 2112
= 934 932
imp 2114 99
ind 38
subst 1629 932 1 938 239
subst 552 934 1 2117 1099
intro 2118
mp 2115 2116 2119
s 25
= 2121 9
inj 25 8
law 2123
s 880
= 2125 1
+ 107 6
= 2127 1
subst 2128 1076 9 1866 239
= 1 2127
addS 17 1
law 2131
refl 2109
law 2133
subst 2130 2109 2121 2132 2134
subst 2126 2109 9 2129 2135
mp 2122 2124 2136
mp 36 239 2137
intro 2138
intro 2139
gen 2140
mp 2113 2120 2141
gen 2142
gen 2143
mp 41 2108 2144
intro 2145
+ 107 18
= 2147 1
+ 1741 5
= 2149 1
+ 1581 1
+ 17 107
+ 2152 1
+ 17 108
= 2153 2154
spec 1567 17 1568
spec 2155 1 2156
= 2149 13
spec 2098 5 2099
refl 19
law 2160
subst 2158 18 1581 2159 2161
subst 2150 2151 31 2157 2162
= 1 2149
+ 1741 1
+ 107 25
= 2165 2166
= 1541 1525
all 2168
spec 23 17 239
spec 2169 5 2170
spec 2167 1 2171
subst 2164 19 20 2172 2161
subst 2148 19 31 2163 2173
gen 2174
gen 2175
gen 2176
mp 35 2146 2177
intro 2178
+ 17 13
+ 880 17
= 1 2181
spec 2169 1 2170
spec 1566 5 2183
refl 26
law 2185
subst 2182 26 2180 2184 2186
= 2147 108
refl 20
law 2189
subst 2188 8 13 1110 2190
subst 2148 2180 26 2187 2191
subst 2150 20 26 2192 2172
gen 2193
gen 2194
gen 2195
mp 30 2179 2196
intro 2197
+ 18 149
+ 17 1076
= 2199 2200
imp 21 2201
all 2202
+ 8 0
+ 5 932
= 2204 2205
ind 21
+ 18 0
= 2208 1
= 18 25
= 1 934
refl 932
law 2212
subst 2211 932 1 938 2213
refl 8
law 2215
subst 2210 1 932 2214 2216
add0 8
law 2218
subst 2209 8 2205 2217 2219
mp 2206 2207 2220
+ 1741 6
= 2222 1
s 19
s 2149
= 2225 1
s 20
s 2147
= 2228 1
+ 17 9
+ 107 1816
= 2231 108
= 1 1090
subst 2233 1076 9 1866 1158
refl 2230
law 2235
subst 2232 9 1076 2234 2236
= 1 2231
addS 17 8
law 2239
subst 2238 2230 2227 2240 2236
subst 2229 2230 2200 2237 2241
= 2225 149
refl 2224
law 2244
subst 2243 19 20 239 2245
subst 2226 2227 2200 2242 2246
addS 18 1
law 2248
subst 2223 2224 2200 2247 2249
intro 2250
gen 2251
mp 2203 2221 2252
gen 2253
gen 2254
mp 24 2198 2255
intro 2256
+ 149 5
= 1076 2258
imp 14 2259
all 2260
= 932 2
ind 14
+ 0 5
= 1 2264
refl 2
law 2266
subst 2265 2 1 1639 2267
subst 1627 1 2 2268 938
mp 2262 2263 2269
= 1816 1
s 13
+ 6 17
= 1 2273
spec 11 1 239
spec 10 5 2275
refl 2258
law 2277
subst 2274 2258 2272 2276 2278
= 1816 149
refl 9
law 2281
subst 2280 8 13 239 2282
subst 2271 2272 2258 2279 2283
subst 1091 9 2258 2284 1866
intro 2285
gen 2286
mp 2261 2270 2287
gen 2288
mp 16 2257 2289
intro 2290
+ 6 149
s 1076
= 2292 2293
imp 10 2294
all 2295
+ 149 0
= 2297 933
ind 10
+ 6 0
= 2300 1
subst 1042 1 932 2214 1065
add0 149
law 2303
subst 2301 149 933 2302 2304
mp 2298 2299 2305
+ 157 6
= 2307 1
s 7
s 1092
= 2310 1
s 9
s 1816
= 2313 149
refl 2312
law 2315
subst 2314 9 1076 2234 2316
= 2310 149
refl 2309
law 2319
subst 2318 7 9 239 2320
subst 2311 2312 2293 2317 2321
addS 6 1
law 2323
subst 2308 2309 2293 2322 2324
intro 2325
gen 2326
mp 2296 2306 2327
gen 2328
mp 12 2291 2329
intro 2330
+ 0 149
= 2332 149
imp 3 2333
all 2334
+ 0 0
= 2336 0
ind 3
add0 0
law 2339
mp 2337 2338 2340
+ 0 6
= 2342 1
s 2
s 2264
= 2345 149
refl 2344
law 2347
subst 2346 2 1 239 2348
addS 0 1
law 2350
subst 2343 2344 149 2349 2351
intro 2352
gen 2353
mp 2335 2341 2354
mp 4 2331 2355"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n3 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n3 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n3) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n5 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n5 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = n6)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n3 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n3 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n3))))))) → (((∃ n7 : Nat, ((n4 * n7) = n3)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → ((∃ n8 : Nat, ((n7 * n8) = n2)) → (∃ n8 : Nat, ((n7 * n8) = n4))))))) → (((∃ n7 : Nat, ((n5 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n5 * n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n2)) → (∃ n8 : Nat, ((n7 * n8) = n5))))))) → (((∃ n7 : Nat, ((n6 * n7) = n5)) ∧ ((∃ n7 : Nat, ((n6 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n6))))))) → (n4 = n6)))))))))))) :=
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
